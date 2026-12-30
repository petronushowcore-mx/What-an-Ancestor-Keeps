"""Checks for the paper "What an Ancestor Keeps".

    python verify.py            run every check
    python verify.py --first    stop at the first check that does not pass
    python verify.py --list     print the names of the checks in order

The line of a check begins with ok, with RED when a comparison of it failed, or with CRASH when it could not finish.
Behind the name stands the number of its comparisons or what has failed. The name says the main point of a check. A check
compares what this point rests on as well, so what a red line means stands in its message. A message is cut after 300
characters, and three points say so.
Standard library only, exact rational arithmetic, no randomness, no network.

Almost every check compares what the paper states (a function of model.py) with an independent
computation from the definitions, made here by enumeration, or with cases that a rule has to
accept and to refuse. Three ask the model the same question twice, two of them in another unit and one in numbers that
a machine rounds, while a fraction refuses to become a number of the machine, to be rounded or to have its denominator
limited. Whole division stays open, because the counts need it. So another check asks the same questions where their answers
turn, changes every number in turn by 10 ** -40, and computes each answer once more without the model. Every check says how many
comparisons it makes, and a run in which it makes another number fails. Some checks read the text of the paper as well. They recompute its tables and
compare several of its printed examples with the model. The last one compares claims.json with the headings
of the paper, with the checks that were actually run and with the functions that they called. Six checks
test this runner and the reading of a run in mutations.py. The file claims.json says which statement
each check belongs to, what the enumeration covers and what it does not.

The proofs are in the paper. A finite enumeration can refute a statement, it does not prove one. And a change of the code that
shows only outside the ranges that claims.json gives goes unnoticed.
"""

import doctest
import inspect
import json
import re
import sys
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from decimal import Decimal
from fractions import Fraction as Q
from functools import lru_cache, partial, wraps
from io import StringIO
from itertools import chain, combinations, permutations, product
from math import lcm
from numbers import Rational
from operator import delitem, setitem
from os import environ
from os.path import join
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
# Python stores a translation of a module and may take it for a text that was changed later. So none is stored here, and stored ones
# are looked for inside this file, where none can lie. The two modules are read from their texts in every run.
sys.dont_write_bytecode, sys.pycache_prefix = True, str(HERE / "verify.py")
sys.path.insert(0, str(HERE))  # with PYTHONSAFEPATH Python does not look beside the script by itself

import model as m
import mutations

CHECKS, RAN, MADE = [], {}, [0]
ENDLESS = float("inf")  # written here once more, so that the reference does not follow the model
NO_NUMBER = float("nan")


def check(comparisons):
    """Register a check with the number of comparisons that it makes.

    A loop that runs over nothing compares nothing and would stay green. So the number stands beside the check, where it can
    be held against the ranges of the loops, and it is compared after every run. When the check has come to its end, its name is
    written down with the functions of the model that were called from this file meanwhile. The last check reads this, and the
    runner calls no check passed whose name is missing, the last one included.
    """
    def register(function):
        @wraps(function)
        def recorded():
            before = MADE[0]
            CALLED.clear()
            function()
            made = MADE[0] - before
            need(made == comparisons, "the check has made", made, "comparisons and not", comparisons)
            RAN[function.__name__] = set(CALLED)
            return made
        CHECKS.append(recorded)
        return recorded
    return register


def reported(function, name):
    """The same function, which writes its name down whenever this file calls it."""
    @wraps(function)
    def call(*args, **kwargs):
        if sys._getframe(1).f_globals is globals():
            CALLED.add(name)
        return function(*args, **kwargs)
    return call


CALLED, TAKES = set(), {}  # what is called, and the names of what every function takes
for home in (m, m.Field, m.Ledger):
    for name, part in list(vars(home).items()):
        if inspect.isfunction(part):
            TAKES[part.__qualname__.replace(".__init__", "")] = set(inspect.signature(part).parameters)
            setattr(home, name, reported(part, part.__qualname__.replace(".__init__", "")))


def claims():
    return json.loads((HERE / "claims.json").read_text(encoding="utf-8"))


class Mismatch(Exception):
    """A comparison that failed. Every other error is a crash, an assertion inside the code included."""


def said(part):
    """A part of a message in words, a function by its name. What has no order is put into one, so that every run prints the same."""
    if isinstance(part, (set, frozenset)):
        return "{%s}" % ", ".join(sorted(map(said, part)))
    if isinstance(part, dict):
        return "{%s}" % ", ".join(sorted("%s: %s" % (said(key), said(value)) for key, value in part.items()))
    if isinstance(part, (list, tuple)):
        return "[%s]" % ", ".join(map(said, part))
    return str(getattr(part, "__name__", part))


def told_by(failure):
    """What a failure says, on one line. The folder of the package is left out, since every copy of it lies in another one."""
    words, folder = str(failure) if isinstance(failure, Mismatch) else "%s: %s" % (type(failure).__name__, failure), join(HERE.parent, "")
    return mutations.plain(words.replace(repr(folder)[1:-1], "").replace(folder, ""))  # inside an error Python writes a path as repr does


def need(condition, *context):
    """One comparison. The context is printed when it fails."""
    MADE[0] += 1
    if not condition:
        raise Mismatch(" ".join(map(said, context)))


# --------------------------------------------------------------------------
# Independent computations from the definitions
# --------------------------------------------------------------------------

def counts_steps(count, first, step, limit):
    """Whether so many of first, first + step, first + 2 * step and so on are at most the limit, and not one more."""
    return count == 0 if first > limit else count % 1 == 0 and first + (count - 1) * step <= limit < first + count * step


def raw_words(steps):
    """Every word but the empty one, with its total holding and its sites, read from the declared steps."""
    found = {}
    for word in steps:
        total, sites = Q(0), set()
        for n in range(1, len(word) + 1):
            total += steps[word[:n]][0]
            sites |= steps[word[:n]][1]
        found[word] = (total, sites)
    return found


def walks_of(edges, holding=lambda state: 1):
    """The steps of all walks of at most four steps from the state 0. The model is not asked."""
    steps, layer = {}, [()]
    for _ in range(4):
        layer = [walk + (state,) for walk in layer for state in edges.get(walk[-1] if walk else 0, ())]
        steps.update({walk: (holding(walk[-1]), {walk[-1]}) for walk in layer})
    return steps


def raw_closure(words, level):
    """Size of a least closing set, found by trying the sets of sites in the order of their size."""
    reaching = [sites for total, sites in words.values() if total >= level]
    if not reaching:
        return 0
    names = sorted(set().union(*reaching), key=repr)
    for size in range(1, len(names) + 1):
        for chosen in combinations(names, size):
            if all(sites.intersection(chosen) for sites in reaching):
                return size
    return ENDLESS


def raw_disjoint(words, level):
    """The greatest number of continuations that share no site, found by trying the families in the order of their size."""
    reaching = {frozenset(sites) for total, sites in words.values() if total >= level}
    reaching = sorted(reaching, key=lambda s: (len(s), sorted(map(repr, s))))
    best = 0
    for size in range(1, len(reaching) + 1):
        found = any(sum(map(len, family)) == len(frozenset().union(*family))
                    for family in combinations(reaching, size))
        if not found:
            break
        best = size
    return best


ORDER = (1, 2, 3, 4)
FORWARD = [(i, j) for i in ORDER for j in ORDER if i < j]


def ordered_graphs():
    """Every choice of entries into four states and of edges that go forward in their order, 1024 graphs."""
    for doors in product((0, 1), repeat=len(ORDER)):
        for ways in product((0, 1), repeat=len(FORWARD)):
            edges = {0: tuple(s for s, on in zip(ORDER, doors) if on)}
            for (i, j), on in zip(FORWARD, ways):
                if on:
                    edges[i] = edges.get(i, ()) + (j,)
            yield edges


# the references are computed before the model gets the graphs, so that they cannot read what it has changed
GRAPHS = list(ordered_graphs())
UNEVEN = {1: 1, 2: 3, 3: 2, 4: 2}
WORDS = [raw_words(walks_of(edges)) for edges in GRAPHS]
UNEVEN_WORDS = [raw_words(walks_of(edges, UNEVEN.get)) for edges in GRAPHS]
FIELDS = [m.field_of_graph(edges, 0, 4) for edges in GRAPHS]
UNEVEN_FIELDS = [m.field_of_graph(edges, 0, 4, UNEVEN.get) for edges in GRAPHS]


# --------------------------------------------------------------------------
# Two potentials
# --------------------------------------------------------------------------

@check(5 + 1)
def field_takes_exactly_what_its_definition_allows():
    def rejected(steps):
        return refused(lambda: m.Field(steps), ValueError)

    need(not rejected({("a",): (0, {1}), ("a", "b"): (1, {1})}), "a field in order")
    need(rejected({(): (1, {1})}), "a step without a name")
    need(rejected({("a",): (1, ())}), "a step without a site")
    need(rejected({("a",): (-1, {1})}), "a negative holding")
    need(rejected({("a", "b"): (1, {1})}), "a word without its beginning")
    need(refused(lambda: setitem(m.Field({("a",): (1, {1})}).steps, ("b",), (9, {1})), TypeError), "a step that is written into a field later")


class OneStep:
    """A field of one word in any form. As the key of a dict it could stand in some forms only."""
    def __init__(self, word, step):
        self.word, self.step = word, step

    def items(self):
        return [(self.word, self.step)]


def letters(things):
    """A text that Python would take apart into these things, as far as each of them is written with one letter."""
    return "".join(str(thing) if len(str(thing)) == 1 else "1" for thing in things)


FORMS = {"a list": list, "an iterator": iter, "a dict": dict.fromkeys, "a set": set, "a text": letters, "bytes": lambda things: letters(things).encode()}


def put_into(form, things):
    """These arguments once for every tuple among them and inside them, with this tuple in another form."""
    for place, part in enumerate(things):
        if isinstance(part, tuple):
            for other in (form(part), *put_into(form, part)):
                yield (*things[:place], other, *things[place + 1:])


def told(question, things):
    """The answer of the model, or that it refuses these things. A field is told by its steps."""
    answer = answered(question, things)
    return getattr(answer, "steps", answer)


@check(1 + 15 * (4 + 4) + 1)
def nothing_is_said_behind_a_history_that_the_field_does_not_contain():
    field = m.Field({("on",): (1, {"door"}), ("on", "end"): (1, {"key"})})
    questions = {
        "Field.next_words": [field.next_words], "Field.holding": [field.holding],
        "Field.reservoir": [lambda start: field.reservoir(1, start), lambda start: field.reservoir(0, start)],  # the second level is spent, here and below
        "Field.used": [lambda word: field.used(word, word), field.used, lambda start: field.used(("on", "end"), start)],
        "Field.trajectory_potential": [lambda start: field.trajectory_potential(("end",), start), lambda start: field.trajectory_potential((), start)],
        "Field.closure_number": [lambda start: field.closure_number(1, start), lambda start: field.closure_number(0, start)],
        "Field.sustained": [lambda start: field.sustained(1, 1, start), lambda start: field.sustained(0, 1, start)],
        "Field.gate": [lambda start: field.gate(1, 1, start), lambda start: field.gate(1, 1, start, kept_up=True)]}
    taken = {name for name, parts in TAKES.items() if name.startswith("Field.") and parts & {"word", "start"} and not name.split(".")[-1].startswith("_")}
    need(questions.keys() == taken, "the functions of a field that take a history", questions.keys() ^ taken)
    for name, question in ((name, question) for name, asked in questions.items() for question in asked):
        for start in (("of",), ("end",), ("on", "on"), ("on", "end", "end")):
            need(refused(lambda: question(start), ValueError), name, "behind", start)
        for start in ((), ("on",), ["on"], ("on", "end")):
            need(not refused(lambda: question(start), ValueError), name, "gets no answer behind", start)
    need(refused(lambda: m.field_of_graph({0: (1,), 1: (0,)}, "0", 3), ValueError), "walks begin at a state that the graph does not contain")


def roads_with_common_sites(bits):
    """Three roads of two steps. Every step has a site of its own and may use p, q or both besides.
    A first step holds one or nothing, a second step holds a half."""
    steps = {}
    for road in range(3):
        for part in range(2):
            code = bits >> 2 * (2 * road + part) & 3
            common = {name for n, name in enumerate("pq") if code >> n & 1}
            idle = bits >> 12 + road & 1
            steps[(road,) + ("on",) * part] = (Q(1, 2) if part else 1 - idle, {(road, part)} | common)
    return steps


def held_first(words, level):
    """The words that hold this level, above zero, while the word before their last step does not."""
    return {word for word, (total, _) in words.items() if total >= level > (words[word[:-1]][0] if word[:-1] else 0)}


@check(1 + 1024 * 5 * 2 + 619 * 4 * 2 + 1)
def closure_number_is_the_least_closing_set_of_the_words_that_hold_the_level():
    need(len({tuple(sorted(edges.items())) for edges in GRAPHS}) == 1024, "some of the graphs are alike")
    for edges, field, words in zip(GRAPHS, FIELDS, WORDS):
        for level in (1, 2, 3, 4, 5):
            need(field.closure_number(level) == raw_closure(words, level), "the closure number", edges, level)
            need(field.reservoir(level) == held_first(words, level), "the words that hold the level", edges, level)
    unlike = set()
    for bits in range(0, 1 << 15, 53):
        steps = roads_with_common_sites(bits)
        unlike.add(frozenset((word, holding, frozenset(sites)) for word, (holding, sites) in steps.items()))
        words, field = raw_words(steps), m.Field(steps)  # in this order, for the same reason
        for level in (Q(1, 2), Q(2, 3), 1, Q(3, 2)):
            need(field.closure_number(level) == raw_closure(words, level), "common sites", bits, level)
            need(field.reservoir(level) == held_first(words, level), "the words of roads with common sites that hold the level", bits, level)
    need(len(unlike) == 619, "some of the roads are alike", len(unlike))


@check(1024)
def best_potential_is_the_last_level_with_a_closure():
    for edges, words in zip(GRAPHS, UNEVEN_WORDS):
        best = max([total for total, _ in words.values()], default=0)
        profile = [(level, raw_closure(words, level)) for level in range(1, 10)]
        need(m.best_from_profile(profile) == best, "the best potential read off the profile", edges, profile, best)


@check(1024 * 4 * 4 + 619 * 2 * 4)
def closure_number_does_not_rise_and_lies_between_the_exact_numbers_of_disjoint_ways_and_open_steps():
    common = [roads_with_common_sites(bits) for bits in range(0, 1 << 15, 53)]
    for edges, field, words, levels in chain(((*case, (1, 2, 3, 4)) for case in zip(GRAPHS, FIELDS, WORDS)),
                                             ((steps, m.Field(steps), raw_words(steps), (1, Q(3, 2))) for steps in common)):
        for level in levels:
            number = raw_closure(words, level)
            ways = field.disjoint_number(level)
            need(ways == raw_disjoint(words, level), "disjoint", edges, level)
            open_steps = {word[0] for word, (total, _) in words.items() if total >= level}
            need(field.support(level) == open_steps, "open steps", edges, level)
            need(ways <= number <= len(open_steps), "the closure number lies outside the two counts", edges, level, number)
            need(raw_closure(words, level + 1) <= number, "the profile rises", edges, level)


@check(4)
def example_of_three_states_is_as_the_text_says():
    field = m.three_in_order()
    words = raw_words(field.steps)
    ways = {frozenset(sites) for total, sites in words.values() if total >= 2}
    whole = {frozenset(sites) for word, (total, sites) in words.items() if total >= 2 and not any(longer[:-1] == word for longer in words if longer)}
    need(whole == ways, "the whole tails that hold two are not the ways that hold two", whole)
    need(ways == set(map(frozenset, ((1, 2), (1, 3), (2, 3)))), "the ways that the text names", ways)
    need(raw_disjoint(words, 2) == 1, "disjoint", raw_disjoint(words, 2))
    need(raw_closure(words, 2) == 2, "closure", raw_closure(words, 2))


@check(1024 * (2 + 8))
def own_sites_change_no_word_and_leave_only_the_open_steps():
    for edges, field, words in zip(GRAPHS, UNEVEN_FIELDS, UNEVEN_WORDS):
        own = m.with_own_sites(field)
        need({word: total for word, (total, _) in raw_words(own.steps).items()} == {word: total for word, (total, _) in words.items()},
             "the words or their holdings have changed", edges)
        behind = {}
        for word, (_, sites) in own.steps.items():
            behind.setdefault(word[0], set()).update(sites)
        need((len(behind), sum(map(len, behind.values()))) == (len(edges[0]), len(set().union(*behind.values()))), "a first step is missing, or a site is used behind two of them", edges)
        for level in range(1, 9):
            open_steps = {word[0] for word, (total, _) in words.items() if total >= level}
            need(own.closure_number(level) == len(open_steps), "not the number of open steps", edges, level)


@check(3 * 512 + 2 + 6 + 1)
def telling_level_is_the_first_at_which_every_finite_graph_has_settled():
    states, unsettled, unlike = (1, 2, 3), 0, set()
    pairs = [(i, j) for i in states for j in states]
    for doors in ((1,), (1, 2), (1, 2, 3)):
        for bits in range(1 << len(pairs)):
            edges = {0: doors}
            for n, (i, j) in enumerate(pairs):
                if bits >> n & 1:
                    edges[i] = edges.get(i, ()) + (j,)
            unlike.add(tuple(sorted(edges.items())))
            endless = least_set_against_endless_walks(edges, states)
            level = m.telling_level(len(states))
            field = m.field_of_graph(edges, 0, level)
            need(field.closure_number(level) == endless, "not settled at the telling level", edges, endless)
            unsettled += field.closure_number(level - 1) != endless
    need(unsettled, "one level less would do for every graph")
    for count in range(1, 7):  # a chain without a loop, entered at its first state, gives as many steps as it has states
        edges, level = {"door": (1,), **{state: (state + 1,) for state in range(1, count)}}, m.telling_level(count)
        field = m.field_of_graph(edges, "door", level)
        need([field.closure_number(level - 1), field.closure_number(level)] == [1, 0], "a chain of states", count, level)
    need(len(unlike) == 3 * 512, "some of the graphs are alike", len(unlike))
    need(refused(lambda: m.telling_level(Q(5, 2)), ValueError), "a graph with two states and a half is told a level")


def entered(edges, start):
    """States that a walk of one or more steps from the start can enter."""
    seen, stack = set(), [start]
    while stack:
        for target in edges.get(stack.pop(), ()):
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def meets_a_cycle(edges, start):
    return any(state in entered(edges, state) for state in entered(edges, start) | {start})


def least_set_against_endless_walks(edges, states):
    """Least number of states whose loss leaves no cycle within reach of the entry."""
    for size in range(len(states) + 1):
        for lost in combinations(states, size):
            left = {s: [t for t in targets if t not in lost] for s, targets in edges.items()}
            if not meets_a_cycle(left, 0):
                return size
    raise AssertionError("some set of states always works")


@check(3)
def plan_stops_at_its_first_refused_step():
    field = m.field_of_graph({0: (1, 2), 1: (3,), 2: (3,), 3: (4,)}, 0, 4)
    need(field.trajectory_potential((1, 3, 4)) == 3, "an admitted plan")
    need(field.trajectory_potential((1, 2, 3, 4)) == 1, "a refused step is skipped")
    need(field.trajectory_potential((4, 1, 3)) == 0, "something is held after a refused first step")


@check(4 * 512 * 2 + 6 * 256 * 3 + 4 * 128 * 4 + 64 * 5)
def potential_is_spent_along_its_own_trajectory():
    for edges, field, words in zip(GRAPHS, UNEVEN_FIELDS, UNEVEN_WORDS):
        for word, (total, _) in words.items():
            for n in range(len(word) + 1):
                walked = words[word[:n]][0] if n else 0
                rest = field.trajectory_potential(word[n:], word[:n])
                need(rest == total - walked, "what is left of the potential", edges, word, n)


@check(24 * 2)
def ceiling_is_what_the_free_capacity_of_one_carrier_buys():
    for capacity, opening, floor, size in product((6, 7), (0, 2), (1, 2, 3), (Q(1), Q(1, 2))):
        best, layer = 0, {(Q(opening), 0)}
        while layer:
            following = set()
            for load, held in layer:
                best = max(best, held)
                for extra in (0, 1):
                    if load + floor * size + extra <= capacity:
                        following.add((load + floor * size + extra, held + size))
            layer = following
        ceiling = m.holding_ceiling(capacity, opening, floor)
        need(best <= ceiling < best + size, "the ceiling and the most that whole steps of this size hold", capacity, opening, floor, size, best, ceiling)
        need(opening + Q(ceiling) * floor == capacity, "the ceiling does not use up the capacity", capacity, opening, floor, ceiling)


@check(6 * 2)
def same_beginning_different_potential():
    for shared, gap in product((1, 3, 6), (1, 4)):
        short, long = m.forked_after(shared, gap)
        first = [short.steps[("step",) * n] for n in range(1, shared + 1)]
        second = [long.steps[("step",) * n] for n in range(1, shared + 1)]
        need(first == second, "the shared steps differ")
        held = [field.trajectory_potential(("step",) * 99) for field in (short, long)]
        need(held == [shared, shared + gap], "the two trajectories that share these steps", shared, gap, held)


# --------------------------------------------------------------------------
# They do not determine each other
# --------------------------------------------------------------------------

@check(1 + 1024)
def list_of_potentials_has_one_entry_for_every_word_that_cannot_go_on():
    need(m.Field({}).potentials() == [0], "the empty field has one trajectory, which holds nothing", m.Field({}).potentials())
    for edges, field, words in zip(GRAPHS, UNEVEN_FIELDS, UNEVEN_WORDS):
        begun = {word[:-1] for word in words}
        ends = [total for word, (total, _) in words.items() if word not in begun]
        need(field.potentials() == (sorted(ends) or [0]), "the list", edges, field.potentials(), sorted(ends))


@check(3 * 5)
def equal_lists_and_supports_different_closure():
    for count in (2, 3, 5):
        joined, apart = m.roads(count, True), m.roads(count, False)
        need(joined.potentials() == apart.potentials() == [2] * count, "lists", count)
        for level in (1, 2):
            need(joined.support(level) == apart.support(level) == set(range(1, count + 1)), "supports")
        need(raw_closure(raw_words(joined.steps), 2) == joined.closure_number(2) == 1, "joined", count, joined.closure_number(2))
        need(raw_closure(raw_words(apart.steps), 2) == apart.closure_number(2) == count, "apart", count, apart.closure_number(2))


@check(4 * 2 + 1)
def equal_profiles_different_lists():
    plain, more = m.roads_with_dead_end()
    totals = {total for field in (plain, more) for total, _ in raw_words(field.steps).values()}
    for level in totals | {max(totals) + 1}:  # between two of these levels neither number can change
        for name, field in (("plain", plain), ("more", more)):
            need(raw_closure(raw_words(field.steps), level) == field.closure_number(level) == (2 if level <= 2 else 0), "the profile", name, level)
    need(plain.potentials() == [2, 2] and more.potentials() == [Q(3, 2), 2, 2], "the lists", plain.potentials(), more.potentials())


@check(2)
def equal_closure_at_a_level_different_best():
    short, long = m.one_road(1), m.one_road(4)
    closed = [(raw_closure(raw_words(field.steps), 1), field.closure_number(1)) for field in (short, long)]
    need(closed == [(1, 1)] * 2, "the closure numbers at level one", closed)
    best = [max(field.potentials()) for field in (short, long)]
    need(best == [1, 4], "the best potentials", best)


@check(4 * 2)
def closure_falls_at_a_choice_and_rises_past_a_bridge():
    for count in (2, 4):
        for field, first, numbers in ((m.roads(count, False), (1,), (count, 1)),
                                      (m.bridge_then_roads(count), ("over",), (1, count))):
            left = 2 - field.holding(first)
            need(left == 1, "what is left after the first step is not one unit", first, left)
            need((field.closure_number(2), field.closure_number(left, first)) == numbers, "the closure numbers before and after the first step", first, numbers)


# --------------------------------------------------------------------------
# Shown and sustained breadth, the gate
# --------------------------------------------------------------------------

EVEN = {state: 1 for state in ORDER}


def walker_wins(edges, state, level, losses, holding=EVEN):
    """The game itself. Before every step the opponent removes up to losses open steps, and the walker takes one that is left."""
    if level <= 0:
        return True
    open_steps = edges.get(state, ())
    for size in range(min(losses, len(open_steps)) + 1):
        for lost in combinations(open_steps, size):
            if not any(walker_wins(edges, t, level - holding[t], losses, holding) for t in open_steps if t not in lost):
                return False
    return True


@check(1024 * 18 + 619 * 2 * 4)
def sustained_is_the_value_of_the_loss_game():
    for edges, even, uneven in zip(GRAPHS, FIELDS, UNEVEN_FIELDS):
        for level, breadth in product((1, 2, 3), (1, 2, 3)):
            need(even.sustained(level, breadth) == walker_wins(edges, 0, level, breadth - 1), "equal holdings", edges, level, breadth)
        for level, breadth in product((2, 4, 5), (1, 2, 3)):
            need(uneven.sustained(level, breadth) == walker_wins(edges, 0, level, breadth - 1, UNEVEN),
                 "unequal holdings", edges, level, breadth)
    for bits in range(0, 1 << 15, 53):  # a step that uses several sites is still one step
        steps = roads_with_common_sites(bits)
        words, field = {(): (Q(0), set()), **raw_words(steps)}, m.Field(steps)
        for level, breadth in product((1, Q(3, 2)), (1, 2, 3, 4)):
            need(field.sustained(level, breadth) == outlasts(words, (), level, breadth - 1), "common sites", bits, level, breadth)


@check(1056 + 1)
def sustained_breadth_gives_closure_with_separate_doors_and_not_with_one_door():
    for edges, words in zip(GRAPHS, WORDS):
        for level, breadth in product((1, 2, 3), (2, 3)):
            if walker_wins(edges, 0, level, breadth - 1):
                need(raw_closure(words, level) >= breadth, "sustained, and yet fewer losses close the level", edges, level, breadth)
    doors = m.one_door_two_names()
    told = [doors.potentials(), doors.sustained(1, 2), raw_closure(raw_words(doors.steps), 1)]
    need(told == [[1, 1], True, 1], "one door under two names, its potentials, whether breadth two is sustained, and the closure number", told)


@check(3 * 2)
def closure_does_not_give_sustained():
    for count in (2, 3, 6):
        field = m.wide_then_narrow(count)
        need(raw_closure(raw_words(field.steps), 2) == count, "closure", count)
        need(not field.sustained(2, 2), "sustained", count)


@check(1024 * 8)
def gate_at_breadth_one_is_the_support():
    for edges, field, words in zip(GRAPHS, UNEVEN_FIELDS, UNEVEN_WORDS):
        for level in range(1, 9):
            reached = {word[0] for word, (total, _) in words.items() if total >= level}
            need(field.gate(level, 1) == reached, "the mask at breadth one", edges, level)


@check(1024 * 12 + 256 * 2 + 1)
def gate_asks_for_the_breadth_of_what_is_left():
    for edges, even, uneven in zip(GRAPHS, FIELDS, UNEVEN_FIELDS):
        walks = walks_of(edges)
        for field, holding, levels in ((even, EVEN, (1, 2, 3)), (uneven, UNEVEN, (3, 5, 7))):
            for level, breadth in product(levels, (2, 3)):
                expected = set()
                for first in edges[0]:
                    behind = {walk: (sum(holding[state] for state in walk[1:]), set(walk[1:]))
                              for walk in walks if walk[0] == first and len(walk) > 1}
                    rest = level - holding[first]
                    if rest <= 0 or raw_closure(behind, rest) >= breadth:
                        expected.add(first)
                need(field.gate(level, breadth) == expected, "the mask", edges, level, breadth)
    for shared in product(((), ("p",), ("q",), ("p", "q")), repeat=4):  # one step and three behind it, each with a site of its own and some in common
        steps = {("on",): (1, {"on", *shared[0]}), **{("on", n): (1, {n, *shared[n]}) for n in (1, 2, 3)}}
        number = raw_closure(raw_words({(n,): steps["on", n] for n in (1, 2, 3)}), 1)
        for breadth in (2, 3):
            need(m.Field(steps).gate(2, breadth) == ({"on"} if number >= breadth else set()), "the mask before common sites", shared, breadth, number)
    need(m.one_road(1).gate(1, 10 ** 6) == {0}, "a step that completes the level is refused at a great breadth")


@check(1 + 2 * 2 * 10 + 5 * 2)
def gate_and_recursion_refuse_what_nobody_can_declare_and_take_a_great_breadth():
    need(not refused(lambda: m.one_road(1).gate(1, Decimal("1e28")), ArithmeticError), "a great whole breadth is taken for one that nobody can declare")
    no_breadths = (0, Q(3, 2), NO_NUMBER, Decimal("NaN"), ENDLESS)
    declarations = [(level, 1) for level in (0, -1, NO_NUMBER, Decimal("NaN"), ENDLESS)] + [(1, breadth) for breadth in no_breadths]
    for field, kept_up in product((m.Field({}), m.one_road(2)), (False, True)):  # an empty field has no step that would compute with the level
        for level, breadth in declarations:
            need(refused(lambda: field.gate(level, breadth, kept_up=kept_up), (ValueError, OverflowError)), "a level or a breadth that nobody can declare",
                 level, breadth, kept_up)
    for breadth, level in product(no_breadths, (1, 0)):  # a level that is already reached does not make the breadth one that can be declared
        need(refused(lambda: m.one_road(2).sustained(level, breadth), (ValueError, OverflowError)), "the recursion takes a breadth that nobody can declare", breadth, level)


@check(147 * (2 + 8 * (4 + 3 * 3)))
def answers_do_not_depend_on_the_unit_in_which_holding_is_counted():
    """Every seventh of the fields with unequal holdings once more, with every holding and every level a third as great."""
    for edges, field in zip(GRAPHS[::7], UNEVEN_FIELDS[::7]):
        thirds = m.Field({word: (holding / 3, sites) for word, (holding, sites) in field.steps.items()})
        need(thirds.potentials() == [total / 3 for total in field.potentials()], "the list", edges)
        profile = [(Q(level, 3), field.closure_number(level)) for level in range(1, 9)]
        need(m.best_from_profile(profile) == Q(max(field.potentials(), default=0), 3), "the best potential", edges)
        for level in range(1, 9):
            part = Q(level, 3)
            need(thirds.closure_number(part) == field.closure_number(level), "the closure number", edges, level)
            need(thirds.disjoint_number(part) == field.disjoint_number(level), "the disjoint ways", edges, level)
            need(thirds.support(part) == field.support(level), "the open steps", edges, level)
            need(thirds.renewed_walks(part, 1) == field.renewed_walks(level, 1), "the walks with a renewed level", edges, level)
            for breadth in (1, 2, 3):
                need(thirds.sustained(part, breadth) == field.sustained(level, breadth), "sustained", edges, level, breadth)
                need(thirds.gate(part, breadth) == field.gate(level, breadth), "the shown gate", edges, level, breadth)
                need(thirds.gate(part, breadth, kept_up=True) == field.gate(level, breadth, kept_up=True), "the sustained gate", edges, level, breadth)


@check(2)
def one_mask_two_opposite_strongest_steps():
    first, second = m.mirrored_pair()
    masks = [field.gate(3, 1) for field in (first, second)]
    need(masks == [{"left", "right"}] * 2, "the two masks", masks)
    strongest = []
    for field in (first, second):
        words = raw_words(field.steps)
        best = max(total for total, _ in words.values())
        strongest.append({word[0] for word, (total, _) in words.items() if total == best})
    need(strongest == [{"left"}, {"right"}], "the strongest first steps", strongest)


@check(2 * 2 + 1)
def one_mask_can_tell_the_strongest_step_to_one_who_knows_the_roads():
    for field, longer, shorter in zip(m.entrances_to_two_roads(), ("left", "right"), ("right", "left")):
        words = raw_words(field.steps)
        best = max(total for total, _ in words.values())
        missing = {word[0] for word in words} - field.gate(6, 1)
        need(missing == {(shorter, 1)}, "the entrances that the mask leaves out", missing)
        strongest = {word[0] for word, (total, _) in words.items() if total == best}
        need(strongest == {(longer, 3)}, "the strongest first step", strongest)
    # The road alone does not tell it. With other entrances the same three of four are open and the road of the missing one is the stronger.
    behind, holds = {"left": 3, "right": 5}, {("left", 1): 3, ("left", 2): 3, ("right", 1): Q(1, 2), ("right", 2): 1}
    field = m.Field({**{(way,): (holds[way], {way}) for way in holds}, **{(way, "on"): (behind[way[0]], {way[0]}) for way in holds}})
    need(set(holds) - field.gate(6, 1) == {("right", 1)}, "the entrance that the mask leaves out before the stronger road", field.gate(6, 1))


@check(3)
def example_with_one_strong_road_admits_only_the_other_step():
    field = m.one_strong_many_middle()
    best = max(field.ends(), key=field.holding)
    need([best[0], field.holding(best)] == ["strong", 10], "the strongest word", best[0], field.holding(best))
    masks = [field.gate(5, breadth) for breadth in (2, 6)]
    need(masks == [{"middle"}] * 2, "the masks at breadths two and six", masks)
    need(field.closure_number(4, ("strong",)) == 1, "the closure number after the strongest first step", field.closure_number(4, ("strong",)))


def only_masks(words, asked):
    """An object that answers with the masks at breadth one, read from these words, and with nothing else.

    Every question is written down in asked. To ask for anything else, or a hundred times, is a comparison that fails.
    """
    class Masks:
        def gate(self, level, breadth):
            asked.append(level)
            if breadth != 1 or len(asked) > 99:
                raise Mismatch("a question that the search has no use for, level %s and breadth %s" % (level, breadth))
            return {word[0] for word, (total, _) in words.items() if total >= level}

        def __getattr__(self, name):
            raise Mismatch("the masks are not all that is read, but also " + name)

    return Masks()


@check(1024 * 2 + 960 * 2)
def best_potential_is_found_from_the_masks_alone_and_admits_only_the_strongest_as_level_and_as_unit():
    for edges, field, words in zip(GRAPHS, UNEVEN_FIELDS, UNEVEN_WORDS):
        best = max([total for total, _ in words.values()], default=0)
        found, _ = m.strongest_level(only_masks(words, []), 9)
        need(found == best, "the best potential that the questions find", edges, found, best)
        below, _ = m.strongest_level(only_masks(words, []), Q(7, 2))
        need(below == min(best, 3), "the search under a ceiling between two whole numbers", edges, below, best)
        if best:
            strongest = {word[0] for word, (total, _) in words.items() if total == best}
            need(field.gate(found, 1) == strongest, "the mask at the best potential", edges, found)
            in_parts = m.Field({word: (holding / best, sites) for word, (holding, sites) in field.steps.items()})
            need(in_parts.gate(1, 1) == strongest, "holding is counted in parts of the best potential", edges)


def one_step_that_holds(holding):
    return raw_words({("step",): (holding, {"site"})})


@check((3 * 147 + 560 + 4) * 3)
def questions_for_the_best_level_are_counted_and_halve_the_range():
    """Under the first 32 ceilings every answer occurs. Where two questions halve a range equally well, it is left open which of them is asked."""
    small = [(ceiling, one_step_that_holds(best)) for ceiling in range(1, 33) for best in range(ceiling + 1)]
    great = [(2 ** 54, one_step_that_holds(best)) for best in (2 ** 53 - 1, 2 ** 53 + 1, 2 ** 54 - 2, 2 ** 54 - 1)]
    for ceiling, words in [*small, *product((8, 9, 15), UNEVEN_WORDS[::7]), *great]:
        best = max([total for total, _ in words.values()], default=0)
        asked, low, high, uneven = [], 0, ceiling, []
        answer = m.strongest_level(only_masks(words, asked), float(ceiling))  # not every whole number below the last ceiling is a number of the machine
        need(answer == (best, len(asked)), "the best potential and the number of questions", ceiling, answer, best, len(asked))
        need(2 ** len(asked) < 2 * (ceiling + 1), "more questions than the logarithm allows", ceiling, len(asked))
        for level in asked:
            uneven += [(low, high, level)] * (abs((level - low) - (high - level + 1)) > 1)
            low, high = (level, high) if level <= best else (low, level - 1)
        need(not uneven, "a question does not halve the range", ceiling, uneven[:1])


def game_mask(edges, state, level, breadth):
    """Steps after which the walker still wins the game of losses for what is left of the level. Every step holds one."""
    return {t for t in edges.get(state, ()) if walker_wins(edges, t, level - 1, breadth - 1)}


@check(12832)
def sustained_mask_is_that_of_the_game_and_stays_open_while_the_level_is_spent():
    for edges, field in zip(GRAPHS, FIELDS):
        for level, breadth in product((2, 3), (1, 2)):
            walks = {()}
            for left in range(level, 0, -1):
                following = set()
                for word in walks:
                    mask = field.gate(left, breadth, word, kept_up=True)
                    need(mask == game_mask(edges, word[-1] if word else 0, left, breadth), "mask", edges, word, left)
                    need(not word or len(mask) >= breadth, "after an admission", edges, word, left, breadth)
                    following |= {word + (step,) for step in mask}
                walks = following


@check(2)
def shown_mask_can_be_empty_although_nothing_is_lost():
    field = m.step_then_two_roads()
    need(field.gate(3, 2) == {"on"}, "the first step is refused", field.gate(3, 2))
    need(field.gate(2, 2, ("on",)) == set(), "something is still admitted after it", field.gate(2, 2, ("on",)))


def ahead(words, start):
    """The words that begin with this one, each with what it holds behind it."""
    return {word: total - words[start][0] for word, (total, _) in words.items() if word[:len(start)] == start}


def outlasts(words, word, level, losses):
    """Whether a walker behind this word can still hold the level when so many of the open steps are removed before every step."""
    if level <= 0:
        return True
    longer = [w for w in words if len(w) == len(word) + 1 and w[:-1] == word]
    return all(any(outlasts(words, w, level - (words[w][0] - words[word][0]), losses) for w in longer if w not in gone)
               for gone in combinations(longer, min(losses, len(longer))))


def renewed_ends(words, level, breadth, kept_up):
    """Where the walks end when the whole level is declared again at every step, from the definitions alone.

    For the shown gate the breadth is one or two, and every step uses the state that it enters and no other site.
    """
    ends, stack = set(), [()]
    while stack:
        word = stack.pop()
        admitted = []
        for longer in (w for w in words if len(w) == len(word) + 1 and w[:-1] == word):
            rest = level - (words[longer][0] - words[word][0])
            if kept_up:
                passes = outlasts(words, longer, rest, breadth - 1)
            else:  # a breadth of two asks that no single state is in every way
                ways = [set(w[len(longer):]) for w, held in ahead(words, longer).items() if held >= rest]
                passes = rest <= 0 or bool(ways) and (breadth == 1 or not set.intersection(*ways))
            if passes:
                admitted.append(longer)
        stack.extend(admitted)
        if not admitted:
            ends.add(word)
    return ends


@check(342 * 8 + 3976 * 2 + 1)
def walks_with_a_renewed_level_end_with_all_but_a_step_of_it_open():
    seen = Counter()
    for edges, field, walks_and_sites in zip(GRAPHS[::3], UNEVEN_FIELDS[::3], UNEVEN_WORDS[::3]):
        words = {(): (Q(0), set()), **walks_and_sites}
        for level, breadth, kept_up in product((2, 4), (1, 2), (False, True)):
            walks = field.renewed_walks(level, breadth, kept_up)
            need(walks == renewed_ends(words, level, breadth, kept_up), "the walks", edges, level, breadth, kept_up)
            for walk in filter(None, walks):
                left = max(ahead(words, walk).values())
                need(left >= level - UNEVEN[walk[-1]], "less is left than the level without the last step", edges, walk, level, breadth)
                need(breadth > 1 or left < level, "refused too early", edges, walk, level)
                seen[breadth, kept_up] += left > 0
    need(min(seen[case] for case in product((1, 2), (False, True))) > 40, "too few walks end with something still ahead", seen)


@check(27 + 3976 + 3)
def steps_with_a_renewed_level_are_bounded_by_an_exact_count():
    for best, level, least in product((Q(1), Q(5, 2), Q(4)), (Q(1), Q(3, 2), Q(3)), (Q(1, 2), Q(2, 3), Q(1))):
        need(counts_steps(m.renewed_steps_bound(best, level, least), level, least, best), "not the count of the steps", best, level, least)
    for edges, field, words in zip(GRAPHS[::3], UNEVEN_FIELDS[::3], UNEVEN_WORDS[::3]):
        best = max([total for total, _ in words.values()], default=0)
        for level, breadth, kept_up in product((2, 4), (1, 2), (False, True)):
            for walk in filter(None, field.renewed_walks(level, breadth, kept_up)):
                need(len(walk) <= m.renewed_steps_bound(best, level, 1), "too long", edges, walk, level, breadth)
    for size in (Q(1), Q(1, 2), Q(2)):
        road = m.Field({("on",) * n: (size, {n}) for n in range(1, 7)})
        longest = max(len(walk) for walk in road.renewed_walks(1, 1))
        need(longest == m.renewed_steps_bound(6 * size, 1, size), "the bound is not reached", size, longest)


def shape(steps):
    """What the last step of every word holds, and for every site the words whose last step uses it. The names of the sites do not count."""
    users = {}
    for word, (_, sites) in steps.items():
        for site in sites:
            users.setdefault(site, set()).add(word)
    return {word: holding for word, (holding, _) in steps.items()}, Counter(map(frozenset, users.values()))


def drawn(words, *together):
    """The same for a list of words whose last steps hold one each. Such a step has a site of its own unless its word stands in a group that uses one together."""
    alone = [{word} for word in words if not any(word in group for group in together)]
    return dict.fromkeys(words, 1), Counter(map(frozenset, [*together, *alone]))


# --------------------------------------------------------------------------
# The accounts of a handover
# --------------------------------------------------------------------------

def handover_runs():
    """Three handovers with every combination of small charges, shares and takeover charges."""
    return product((1, 3), (0, 2), product((0, Q(1, 2), 1), repeat=3))


@check(108 * (3 * 2 + 1))
def books_balance_exactly_when_the_working_load_is_the_line_total_minus_what_is_kept():
    for own, takeover, shares in handover_runs():
        ledger = m.Ledger({name: 100 for name in range(4)})
        ledger.open_first(0, 2)
        laid, left, load = Q(2), Q(0), Q(2)
        for name, share in enumerate(shares, start=1):
            ledger.charge(own)
            laid, load = laid + own, load + own
            passed = share * load
            ledger.hand_over(name, passed, takeover)
            left, laid, load = left + load - passed, laid + takeover, passed + takeover
            need((ledger.working, ledger.line_total, ledger.kept_total) == (load, laid, left), "the three accounts",
                 own, takeover, shares)
            need(ledger.balanced(), "balance", own, takeover, shares)
        ledger.kept_total += 1
        need(not ledger.balanced(), "a wrong account goes unnoticed", own, takeover, shares)


@check(108 * 3 * 2)
def register_says_of_every_handover_what_happened():
    for own, takeover, shares in handover_runs():
        ledger, load, told = m.Ledger({name: 100 for name in range(4)}), Q(2), []
        ledger.open_first(0, 2)
        for name, share in enumerate(shares, start=1):
            ledger.charge(own)
            closing, passed = load + own, share * (load + own)
            load = passed + takeover
            told.append({"bearer": name - 1, "successor": name, "closing": closing, "passed": passed, "kept": closing - passed,
                         "returned": 0, "takeover": takeover, "outside": 0, "opening": load})
            need(ledger.hand_over(name, passed, takeover) == told[-1], "the statement", own, takeover, shares)
            need(list(ledger.register) == told, "the register", own, takeover, shares)


@check(4 * 5 * 2 + 1)
def books_and_closing_statements_can_only_be_read():
    ledger = ledger_at(6)
    returned = ledger.hand_over("b", 2, 1)
    for written in (returned, ledger.register[0], ledger.carried, ledger.left):
        before, key = dict(written), next(iter(written))
        for change in (lambda s: setitem(s, key, 0), lambda s: delitem(s, key), lambda s: s.update({key: 0}), lambda s: s.pop(key), lambda s: s.clear()):
            need(refused(lambda: change(written), (TypeError, AttributeError)), "it can be changed", before)
            need(written == before, "it has changed", before)
    need(answered(lambda: ledger.hand_over("c", ledger.carried)["kept"], []) == 0, "the book of the parts does not say that all of them pass")


@check(108 * 3 * 2 * (4 + 1))
def no_account_falls_while_every_successor_is_new():
    for own, takeover, shares in handover_runs():
        ledger = m.Ledger({name: 100 for name in range(4)})
        ledger.open_first(0, 2)
        seen = ({k: ledger.account(k) for k in range(4)}, ledger.line_total, ledger.kept_total)
        for name, share in enumerate(shares, start=1):
            for act in ("charge", "hand over"):
                if act == "charge":
                    ledger.charge(own)
                else:
                    ledger.hand_over(name, share * ledger.working, takeover)
                now = ({k: ledger.account(k) for k in range(4)}, ledger.line_total, ledger.kept_total)
                for bearer, account in seen[0].items():
                    need(now[0][bearer] >= account, "a bearer", bearer, own, takeover, shares)
                need(now[1] >= seen[1] and now[2] >= seen[2], "the line", own, takeover, shares)
                seen = now


@check(5)
def register_refuses_an_entry_out_of_order():
    need(refused(lambda: m.Ledger({None: 5}).charge(1)), "a charge before the line is opened, although a bearer is called None")
    need(refused(lambda: m.Ledger({"a": 5, "b": 5}).hand_over("b", 0)), "a handover before the line is opened")
    need(refused(lambda: ledger_at(6).open_first("b", 0)), "a line that is opened again and forgets its account")
    nameless = m.Ledger({None: 5, "b": 5})
    nameless.open_first(None, 4)
    need(refused(lambda: nameless.open_first("b", 0)), "the same after a first carrier whose name is None")
    empty = m.Ledger({"a": 5, "b": 5})
    empty.open_first("a", 0)
    need(refused(lambda: empty.open_first("b", 0)), "the same after a first carrier that has opened without a load")


@check(5)
def register_refuses_an_amount_below_zero():
    need(refused(lambda: m.Ledger({"a": 5}).open_first("a", -1)), "an account that begins below zero")
    need(refused(lambda: ledger_at(6).charge(-1)), "a charge that gives load back")
    need(refused(lambda: ledger_at(6).hand_over("b", 6, -1)), "a charge of taking over that gives load back")
    need(refused(lambda: ledger_at(6).hand_over("b", 6, 2, -1)), "a load from outside that is less than nothing")
    need(refused(lambda: ledger_at(6).hand_over("b", 3, -1, 2)), "a charge of taking over below zero beside a greater load from outside")


@check(108 * 3)
def working_load_falls_by_what_is_kept_beyond_the_takeover():
    for own, takeover, shares in handover_runs():
        ledger = m.Ledger({name: 100 for name in range(4)})
        ledger.open_first(0, 2)
        for name, share in enumerate(shares, start=1):
            ledger.charge(own)
            before = ledger.working
            statement = ledger.hand_over(name, share * before, takeover)
            need(m.relief(statement["kept"], takeover) == before - ledger.working, "the relief", own, takeover, shares)


def printed_once(words):
    paper = (HERE.parent / claims()["paper"]).read_text(encoding="utf-8")
    need(paper.count(words) == 1, "not printed once in the text", words)


def table_under(*headings):
    """Rows of the table of the paper that has exactly these headings in this order."""
    header, rows = "| %s |" % " | ".join(headings), []
    printed_once(header)
    paper = (HERE.parent / claims()["paper"]).read_text(encoding="utf-8")
    for line in paper.split(header, 1)[1].splitlines()[2:]:
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(cells) != len(headings):
            break
        rows.append(cells)
    return rows


@check(3 + 5)
def account_table_of_the_paper_agrees_with_the_register():
    capacity, service, heir, takeover = 12, 3, 1, 1
    printed_once("has capacity $%s$, passes half of the closing load, and charges $%s$ for service, $%s$ for the heir and $%s$ for taking over."
                 % (capacity, service, heir, takeover))
    rows = table_under("carrier", "opens", "closes", "passes", "keeps", "line account", "account of the ancestors")
    need([row[0] for row in rows] == ["0", "1", "2", "3", "4"], "the rows", len(rows))
    ledger = m.Ledger({n: capacity for n in range(6)})
    ledger.open_first(0, 0)
    for n, row in enumerate(rows):
        opens, line_total, kept_total = ledger.working, ledger.line_total, ledger.kept_total
        ledger.charge(service)
        ledger.charge(heir)
        statement = ledger.hand_over(n + 1, ledger.working / 2, takeover)
        printed = [Q(cell) for cell in row[1:]]
        need(printed == [opens, statement["closing"], statement["passed"], statement["kept"], line_total, kept_total],
             "row", n, printed)


def refused(action, kind=m.Refusal):
    """Whether the action is refused. An error of another kind is no answer and is left to the runner."""
    try:
        action()
    except kind:
        return True
    return False


def ledger_at(load, capacity=20):
    ledger = m.Ledger({"a": capacity, "b": capacity, "c": capacity})
    ledger.open_first("a", 0)
    ledger.charge(load)
    return ledger


KNOWN, NEW = frozenset("ab"), frozenset("b")


def called_back(first_passed):
    """Bearer a closes at 6, bearer b takes over what is passed at a charge of 1 and serves 4. Now a may return."""
    ledger = ledger_at(6)
    ledger.hand_over("b", first_passed, 1)
    ledger.charge(4)
    return ledger


@check(7 + 8)
def returning_bearer_opens_with_its_own_account_counted_once():
    for passed in range(7):
        need(ledger_at(6).hand_over("a", passed, 1)["opening"] == 7, "a bearer that takes over from itself", passed)
    need(called_back(2).carried == {KNOWN: 2, NEW: 5}, "what b bears and who has borne it")
    need(called_back(2).hand_over("a", {KNOWN: 2, NEW: 3})["opening"] == 9, "its 6, and the 3 it did not have")
    need(called_back(2).hand_over("a", {NEW: 5})["opening"] == 11, "its 6, and the 5 it did not have")
    need(called_back(2).hand_over("a", 0)["opening"] == 6, "its own account and nothing else")
    ledger = ledger_at(1)  # a leaves its 1, b earns 1, leaves it, comes back with it and passes it on
    ledger.hand_over("b", 0)
    ledger.charge(1)
    ledger.hand_over("c", 0)
    need(ledger.hand_over("b", 0)["opening"] == 1, "b comes back with what it has earned")
    need(ledger.hand_over("a", 1)["opening"] == 2, "what b has brought back was never on a")
    ledger = ledger_at(5)  # a passes its 5, b leaves them, comes back with them and passes them on
    ledger.hand_over("b", 5)
    ledger.hand_over("c", 0)
    need(ledger.hand_over("b", 0)["opening"] == 5, "b comes back with what it has taken over")
    need(ledger.hand_over("a", 5)["opening"] == 5, "what b has brought back is what a has carried")


CUTS = (lambda loads: loads[:0], lambda loads: loads,
        lambda loads: loads[:len(loads) // 2], lambda loads: loads[len(loads) // 2:])


@check(3)
def what_comes_from_outside_is_entered_apart_from_the_takeover():
    dear, laden = ledger_at(4), ledger_at(4)
    first, second = dear.hand_over("b", 2, 1, 0), laden.hand_over("b", 2, 0, 1)
    loads = [first["opening"], second["opening"], dear.working, laden.working]
    need(loads == [3] * 4, "the loads", loads)
    books = [(ledger.line_total, ledger.balanced()) for ledger in (dear, laden)]
    need(books == [(5, True)] * 2, "the books", books)
    entries = [(statement["takeover"], statement["outside"]) for statement in (first, second)]
    need(entries == [(1, 0), (0, 1)], "the two entries", entries)


@check(15552 * (1 + 3 * 8) + 7776 * (1 + 5 * 8) + 1)
def register_agrees_with_loads_counted_one_by_one():
    """Here every unit of load is an object, and an account is the set of the objects ever carried."""
    def parts(units):
        return Counter(frozenset(name for name in "abc" if unit in borne[name]) for unit in units)

    returns = 0
    short = product(((3, 3, 3), (0, 3, 0), (3, 0, 3)), ((0, 0), (1, 0), (0, 2)), product("abc", repeat=3), product(CUTS, repeat=3))
    long = product([(1, 1, 1, 1, 1)], [(0, 0)], product("abc", repeat=5), product(CUTS[:2], repeat=5))
    for lives, (takeover, outside), names, cuts in chain(short, long):
        ledger = m.Ledger({name: 100 for name in "abc"})
        ledger.open_first("a", 2)
        borne, now = {"a": {("first", 0), ("first", 1)}, "b": set(), "c": set()}, "a"
        need(ledger.account("a") == 2, "the account of the first carrier")
        for n, (life, name, cut) in enumerate(zip(lives, names, cuts)):
            ledger.charge(life)
            borne[now] |= {("service", n, i) for i in range(life)}
            before, passed, old = len(borne[now]), set(cut(sorted(borne[now]))), len(borne[name])
            statement = ledger.hand_over(name, parts(passed), takeover, outside)
            brought = len(borne[name] - passed)
            borne[name] = borne[name] | passed | {("taking over", n, i) for i in range(takeover)} | {("outside", n, i) for i in range(outside)}
            closes, now, laid = now, name, borne["a"] | borne["b"] | borne["c"]
            case = (lives[:n + 1], takeover, outside, names[:n + 1])
            need(ledger.working == len(borne[now]) >= old, "opens", *case)
            need(statement == {"bearer": closes, "successor": now, "closing": before, "passed": len(passed), "kept": before - len(passed),
                               "returned": brought, "takeover": takeover, "outside": outside, "opening": len(borne[now])}, "the statement", *case)
            for bearer in "abc":
                need(ledger.account(bearer) == len(borne[bearer]), "an account", bearer, *case)
            need(ledger.line_total == len(laid) and ledger.kept_total == len(laid - borne[now]), "the line", *case)
            need(ledger.carried == parts(borne[now]) and ledger.left == parts(laid - borne[now]), "the parts", *case)
            need(m.relief(statement["kept"], takeover + outside, statement["returned"]) == before - ledger.working, "relief", *case)
            returns += statement["returned"] > 0
    need(returns > 1000, "too few bearers bring anything back", returns)


def three_bearers():
    """Of the 10 that c bears, a, b and c have carried 3, b and c have carried 2, and only c has carried 5."""
    ledger = m.Ledger({name: 20 for name in "abcd"})
    ledger.open_first("a", 0)
    ledger.charge(6)
    ledger.hand_over("b", {frozenset("a"): 4})
    ledger.charge(3)
    ledger.hand_over("c", {KNOWN: 3, NEW: 2})
    ledger.charge(5)
    return ledger


@check(16 * 2 + 6)
def amount_without_names_counts_only_the_overlap_that_the_books_show():
    def after(ledger, successor, passed):
        ledger.hand_over(successor, passed)
        return ledger.working, ledger.register, ledger.carried, ledger.left

    for first_passed in (0, 2, 6):  # b bears so much that a has carried, and 5 that a has not
        for passed in sorted({0, 1, Q(7, 2), 5, 5 + Q(first_passed, 2), 5 + first_passed}):
            divisions = [{KNOWN: passed - Q(n, 2), NEW: Q(n, 2)} for n in range(11) if 0 <= passed - Q(n, 2) <= first_passed]
            highest = max((after(called_back(first_passed), "a", division) for division in divisions), key=lambda books: books[0])
            plain = after(called_back(first_passed), "a", passed)
            need(plain[0] == highest[0], "a division of the same amount opens the returning bearer higher", first_passed, passed, plain[0], highest[0])
            need(plain == highest, "the books", first_passed, passed)
    half = Q(1, 2)
    for successor, passed, shares in (("d", 5, (half, half, half)), ("a", Q(7, 2), (0, half, half)), ("a", Q(17, 2), (half, 1, 1)),
                                      ("b", Q(5, 2), (0, 0, half)), ("b", Q(15, 2), (half, half, 1)), ("c", 5, (half, half, half))):
        named = {frozenset(names): share * amount for names, share, amount in zip(("abc", "bc", "c"), shares, (3, 2, 5))}
        need(after(three_bearers(), successor, passed) == after(three_bearers(), successor, named), "the shares of the parts", successor, passed)


@check(18 + 153 + 1710 + 462 * 3)
def return_is_refused_where_its_overlap_is_hidden_and_opens_elsewhere_as_high_as_any_course_allows():
    """Every unit of load is an object, and an amount without names may be any units of this number. So a line has many possible courses.

    A course names for each of three bearers the units that it has ever carried. The units of the one in service are its load. A bearer is
    hidden once the courses have passed different numbers of units that it has not carried.
    """
    def follow(courses, now, hidden, line):
        for there, successor in enumerate("abc"):
            for amount in range(max(len(course[now]) for course in courses) + 1) if len(line) < 3 else (1,):
                ways = [(course, frozenset(units)) for course in courses for units in combinations(sorted(course[now]), amount)]
                ledger = ledger_at(2)
                for (name, passed), service in zip(line, (second, 1, 1)):
                    ledger.hand_over(name, passed)
                    ledger.charge(service)
                answer = REFUSED if refused(lambda: ledger.hand_over(successor, amount)) else ledger.working
                right = REFUSED if there in hidden else max(len(course[there] | units) for course, units in ways)
                need(answer == right, "the opening", *line, (successor, amount), answer, right)
                still = hidden | {x for x in range(3) if len({len(units - course[x]) for course, units in ways}) > 1}
                still, taken = still - {there}, [*line, (successor, amount)]
                if there not in hidden and len(taken) < (4 if still else 3):  # where somebody is hidden, one more handover is tried
                    served = {len(taken) + 1} if second or len(taken) > 1 else set()
                    follow({tuple(course[x] | units | served if x == there else course[x] for x in range(3)) for course, units in ways},
                           there, still, taken)

    for second in (1, 0):  # the service of the second carrier. Without any, the first and the second have carried all of its load
        follow({(frozenset({0, 1}), frozenset(), frozenset())}, 0, frozenset(), [])


@check(9)
def register_refuses_a_load_above_capacity():
    need(refused(lambda: ledger_at(6, 10).charge(5)), "service above capacity")
    need(not refused(lambda: ledger_at(6, 10).charge(4)), "service up to capacity")
    need(refused(lambda: ledger_at(10, 10).hand_over("b", 10, 1)), "opening above capacity")
    need(refused(lambda: ledger_at(10, 10).hand_over("a", 3, 1)), "a bearer that takes over from itself and opens above capacity")
    need(refused(lambda: m.Ledger({"a": 5}).open_first("a", 6)), "first opening above capacity")
    narrow, wide = m.Ledger({"a": 10, "b": 5}), m.Ledger({"a": 5, "b": 10})
    narrow.open_first("a", 9)
    wide.open_first("a", 5)
    need(refused(lambda: narrow.hand_over("b", 6)), "a load that only the former carrier can bear")
    need(not refused(lambda: wide.hand_over("b", 5, 3)), "a load that only the successor can bear")
    need(not refused(lambda: wide.charge(2)), "service up to the capacity of the successor")
    need(refused(lambda: wide.charge(1)), "service above the capacity of the successor")


@check(2 + 3 + 2 + 3)
def register_refuses_a_bearer_without_a_declared_capacity():
    need(refused(lambda: m.Ledger({"a": 5}).open_first("b", 0)), "a first carrier without a declared capacity")
    need(refused(lambda: ledger_at(6).hand_over("d", 0)), "a successor without a declared capacity")
    for capacity in (NO_NUMBER, ENDLESS, -ENDLESS):
        need(refused(lambda: m.Ledger({"a": capacity}), (ValueError, OverflowError)), "a capacity that is no finite number", capacity)
        later = ledger_at(6)
        later.capacities["later"] = capacity
        need(refused(lambda: later.hand_over("later", 6), (ValueError, OverflowError)), "a capacity that is no finite number and is declared later", capacity)
    for name in ("A", frozenset("a")):  # another name, and the one under which the books keep a part
        need(refused(lambda: ledger_at(6).account(name)), "an account under a name that nobody has declared", name)


@check(9 + 2 + 1 + 5 * 2)
def passed_part_is_a_part_of_the_closing_load_and_an_empty_load_has_none():
    need(refused(lambda: ledger_at(6).hand_over("b", 7, 0)), "more than the closing load")
    need(refused(lambda: ledger_at(6).hand_over("b", -1, 2)), "less than nothing")
    need(refused(lambda: ledger_at(0).hand_over("b", 1)), "something of an empty load")
    emptied = ledger_at(6)
    emptied.hand_over("b", 0)
    need(refused(lambda: emptied.hand_over("c", 1)), "something of an empty load, although a former carrier keeps enough")
    later = ledger_at(6)
    later.hand_over("b", 1, 0)
    later.charge(2)
    need(refused(lambda: later.hand_over("c", 4, 0)), "more than the closing load, although former carriers keep enough")
    need(refused(lambda: called_back(2).hand_over("a", {KNOWN: 3})), "more of a part than the carrier bears")
    need(refused(lambda: called_back(2).hand_over("a", {KNOWN: -1})), "less than nothing of a part")
    need(refused(lambda: called_back(2).hand_over("a", {KNOWN: -1, NEW: 4})), "less than nothing of a part beside more of another")
    need(refused(lambda: called_back(0).hand_over("a", {KNOWN: 1})), "a part that the former carrier has kept")
    for names in ("ab", ("a", "b")):  # a part that no book holds, and nothing of it is asked for
        need(refused(lambda: called_back(2).hand_over("a", {names: 0})), "a part under a name that is no frozen set", names)
    fresh = m.Ledger({"a": 5, "b": 5})
    fresh.open_first("a", 0)
    need(fresh.carried == {}, "an opening without a load is entered as a part of it", fresh.carried)
    for ledger, successor, whole in ((fresh, "b", 0), (ledger_at(0), "b", 0), (ledger_at(6), "b", 6), (later, "c", 3), (called_back(2), "a", {KNOWN: 2, NEW: 5})):
        need(not refused(lambda: ledger.hand_over(successor, whole)), "a load that passes whole", whole)
        need([ledger.bearer, ledger.register[-1]["kept"]] == [successor, 0], "the one in service and what is kept", whole, ledger.bearer, ledger.register[-1])


@check(6 * 2)
def refused_entry_leaves_the_books_as_they_were():
    for entry in (lambda ledger: ledger.charge(99), lambda ledger: ledger.hand_over("c", 99), lambda ledger: ledger.hand_over("a", 3, 99),
                  lambda ledger: ledger.hand_over("c", 3, -1), lambda ledger: ledger.open_first("c", 1), lambda ledger: ledger.hand_over("c", {KNOWN: 9})):
        ledger, untouched = called_back(2), called_back(2)
        need(refused(lambda: entry(ledger)), "an entry that has to be refused")
        need(vars(ledger) == vars(untouched), "the books have changed", vars(ledger))


@check(2 * 3 * 4 * 3 * 2 * 2 + 1)
def trial_says_what_the_handover_enters_and_enters_nothing():
    def answer(entry, *handover):
        try:
            return dict(entry(*handover))
        except m.Refusal as refusal:
            return str(refusal)

    seen = set()
    for books, *handover in product((lambda: ledger_at(6, 9), lambda: called_back(2)), "abc", (0, 5, {NEW: 4}, 99), (0, 4, 16), (0, 1)):
        tried, untouched, entered = books(), books(), books()
        said = answer(tried.trial, *handover)
        need(said == answer(entered.hand_over, *handover), "what a trial says and what is entered", *handover, said)
        need(vars(tried) == vars(untouched), "a trial has changed the books", *handover, vars(tried))
        seen.add(type(said))
    need(seen == {dict, str}, "trials that are admitted and trials that are refused", seen)


@check(4)
def every_number_is_entered_exactly():
    # the number that a machine writes as 0.1 is a fraction too, and sums of such numbers are rounded unless they are taken as fractions
    ledger = m.Ledger({name: 9 for name in "abc"})
    ledger.open_first("a", 0.1)
    ledger.charge(0.7)
    need(ledger.working == Q(0.1) + Q(0.7), "the first load and a charge", ledger.working)
    ledger.hand_over("b", {frozenset("a"): 0.6}, 0.1, 0.7)
    need(ledger.working == Q(0.6) + Q(0.1) + Q(0.7), "a named part and what is laid on the successor", ledger.working)
    own, inherited = Q(0.1) + Q(0.7), Q(0.6)
    ledger.hand_over("c", 0.9)
    need(ledger.carried == {names: part * Q(0.9) / (own + inherited) for names, part in ((frozenset("abc"), inherited), (frozenset("bc"), own))},
         "an amount without names", ledger.carried)
    need(ledger.balanced() and ledger.line_total == 2 * own, "the books", ledger.line_total, ledger.kept_total)


@check(2 * 2 * 9 * 8 * 6)
def line_holds_what_ancestors_keep_beyond_the_price_of_the_change():
    for opening, outside, shares, lives, names in product((0, 2), (0, 3), product((0, Q(1, 3), 1), repeat=2),
                                                          product((1, 4), repeat=3), product("ab", "abc")):
        ledger = m.Ledger({name: 100 for name in "abc"})
        ledger.open_first("a", opening)
        preparation, takeover, handovers = 2, 1, []
        for name, share, life in zip(names, shares, lives):
            ledger.charge(life)
            ledger.charge(preparation)
            statement = ledger.hand_over(name, share * ledger.working, takeover, outside)
            handovers.append((statement["kept"], preparation, takeover + outside, statement["returned"]))
        ledger.charge(lives[-1])
        ledger.charge(3)
        held = m.line_holding(opening, ledger.working, 3, handovers)
        need(held == sum(lives), "the holding of the line", opening, outside, shares, lives, names, held)


@check(3 * 3)
def finite_stock_gives_a_counted_number_of_terms():
    for stock in (((5, 0), (7, 2)), ((4, 1), (4, 0), (9, 3)), ((3, 3), (2, 0))):
        for floor in (1, 2, Q(3, 2)):
            need(m.stock_terms(stock, floor) == longest_rotation(stock, Q(floor)), "the number of terms", stock, floor)


def longest_rotation(stock, floor):
    """The most terms that any order of calling the bearers gives when every term costs the floor and nothing else is added to an account."""
    best, layer = 0, {tuple(Q(load) for _, load in stock)}
    while layer:
        following = set()
        for loads in layer:
            for n, (capacity, _) in enumerate(stock):
                if loads[n] + floor <= capacity:
                    following.add(loads[:n] + (loads[n] + floor,) + loads[n + 1:])
        if following:
            best += 1
        layer = following
    return best


# --------------------------------------------------------------------------
# The boundary of a line
# --------------------------------------------------------------------------

TOP = 4


def monotone_rules():
    """Every non-decreasing least closing load and passing rule on whole loads up to TOP."""
    never = 99  # a load that nobody can bear
    closings = [c for c in product(range(TOP + 1), repeat=TOP + 1) if list(c) == sorted(c)]
    least = [c for c in product(list(range(TOP + 1)) + [never], repeat=TOP + 1)
             if list(c) == sorted(c) and all(c[n] >= n for n in range(TOP + 1))]
    passings = [p for p in closings if all(p[n] <= n for n in range(TOP + 1))]
    for n, (closing, passing, takeover) in enumerate(product(least, passings, (0, 1, 2))):
        none = (never, ENDLESS)[n % 2]  # where no service fits, a rule writes such a load, or that there is none
        yield (lambda load, c=dict(enumerate(none if c == never else c for c in closing)), none=none: c.get(load, none),
               lambda load, p=dict(enumerate(passing)): p[load], takeover)


MANY = TOP + 3


def longest_line(least_closing, passing, takeover, opening):
    """The most carriers that any choice of admissible closing loads gives, counted up to MANY.

    The openings are whole loads up to TOP, so a line of TOP + 2 carriers has opened twice at one load and can repeat itself.
    """
    layer, carriers = {opening}, 0
    while layer and carriers < MANY:
        layer = {passing(closing) + takeover for load in layer if load <= TOP
                 for closing in range(TOP + 1) if closing >= least_closing(load)}
        carriers += bool(layer)
    return carriers


RULES = list(monotone_rules())


@check(1 + 16632 * 3 + 202454)
def least_line_closes_as_low_as_it_may_and_lasts_as_long_as_any_line():
    unlike = {tuple(least_closing(n) for n in range(TOP + 1)) + tuple(passing(n) for n in range(TOP + 1)) + (takeover,)
              for least_closing, passing, takeover in RULES}
    need(len(unlike) == len(RULES), "some of the rules are alike", len(unlike))
    for least_closing, passing, takeover in RULES:
        for opening in (0, 1, 3):
            line, load = m.least_line(opening, least_closing, passing, takeover, TOP, MANY), opening
            rules = [least_closing(n) for n in range(TOP + 1)], [passing(n) for n in range(TOP + 1)], takeover, opening
            need(len(line) == longest_line(least_closing, passing, takeover, opening), "the length of the least line", *rules)
            for closing in line:
                need(closing == least_closing(load), "not the least closing load", line, *rules)
                load = passing(closing) + takeover


@check(16632 * 2 * 2)
def shelter_levels_are_recognised_and_exist_exactly_for_an_endless_line():
    for least_closing, passing, takeover in RULES:
        after = [passing(least_closing(load)) + takeover if least_closing(load) <= TOP else MANY for load in range(TOP + 1)]
        for opening in (0, 2):
            shelters = [level for level in range(TOP + 1) if m.is_shelter(level, opening, least_closing, passing, takeover, TOP)]
            need(shelters == [level for level in range(opening, TOP + 1) if max(after[:level + 1]) <= level], "not the shelters", after, opening, shelters)
            need(bool(shelters) == (longest_line(least_closing, passing, takeover, opening) == MANY), "a shelter without an endless line or the reverse",
                 [least_closing(n) for n in range(TOP + 1)], [passing(n) for n in range(TOP + 1)], takeover, opening)


@check(16632 - 126)
def no_dead_end_is_decided_at_the_full_load():
    for least_closing, passing, takeover in RULES:
        if least_closing(0) > TOP:
            continue
        stuck, layer = False, {0}
        for _ in range(TOP + 2):
            closings = {c for load in layer for c in range(TOP + 1) if load <= TOP and c >= least_closing(load)}
            layer = {passing(c) + takeover for c in closings}
            stuck = stuck or any(load > TOP or least_closing(load) > TOP for load in layer)
        need(m.no_dead_end(least_closing, passing, takeover, TOP) == (not stuck), "the verdict on dead ends",
             [least_closing(n) for n in range(TOP + 1)], [passing(n) for n in range(TOP + 1)], takeover)


@check(3 * (2 + 2))
def rule_that_closes_below_its_opening_or_passes_more_than_there_is_gets_no_answer():
    def served(opening):
        return opening + 3

    def whole(closing):
        return closing
    for question, *answers in ((lambda takeover, *rules: m.least_line(0, *rules, takeover, 10, 9), [3, 6, 9], [0] * 9),
                               (lambda takeover, *rules: m.is_shelter(4, 0, *rules, takeover, 10), False, True), (lambda takeover, *rules: m.no_dead_end(*rules, takeover, 10), False, True)):
        for closing_rule, answer in zip((served, whole), answers):
            need(answered(question, (0, closing_rule, whole)) == answer, "another answer although nothing closes below its opening and no more passes than there is", answer)
        need(answered(question, (1, lambda opening: 3, whole)) == REFUSED, "a rule that writes the service alone")
        need(answered(question, (1, served, lambda closing: 2 * closing)) == REFUSED, "a rule that passes the load twice")


@check(3)
def long_service_can_strand_a_successor_while_the_least_line_goes_on():
    least_closing, passing, takeover, capacity = m.late_handover_rule()
    line = m.least_line(Q(0), least_closing, passing, takeover, capacity, 30)
    need(line == [3] + [4] * 29, "the least line", line[:3])
    printed_once("The least line from $0$ closes at $%s$ and then at $%s$ for ever." % (line[0], line[1]))
    need(least_closing(passing(capacity) + takeover) > capacity, "the successor of a full service is not stranded")


@check(1 + 80 + 1680 * 2 + 6 * 2)
def rational_loads_can_leave_an_endless_line_without_a_shelter():
    """Both rules are continuous from the left at every rational load. In whole units the same line has a shelter where closing loads are
    rounded down, and it ends where they are rounded up."""
    least_closing, passing, takeover, capacity = m.rational_rule()
    line = m.least_line(Q(0), least_closing, passing, takeover, capacity, 80)
    need([len(line), line == sorted(set(line)), line[-1] < capacity] == [80, True, True], "not eighty closing loads that rise below the full one", len(line), line[-1])
    for before, after in zip([Q(0)] + line, line):
        need(2 - after ** 2 == 2 * (2 - before ** 2) / (before + 2) ** 2 > 0, "the way to the root of two is another one", before, after)
    for d in range(1, 41):
        for n in range(2 * d + 1):
            need(least_closing(Q(n, d)) == (Q(2 * n + 2 * d, n + 2 * d) if n * n < 2 * d * d else m.INFINITE), "the rule gives another closing load at", Q(n, d))
            need(not m.is_shelter(Q(n, d), Q(0), least_closing, passing, takeover, capacity), "a shelter", Q(n, d))
    for unit, up in product((1, 2, 3, 5, 12, 100), (False, True)):
        def in_units(opening):
            closing = least_closing(opening)
            return closing if closing == m.INFINITE else Q(-(-closing * unit // 1) if up else closing * unit // 1, unit)
        sheltered = any(m.is_shelter(Q(n, unit), Q(0), in_units, passing, takeover, capacity) for n in range(2 * unit + 1))
        line = m.least_line(Q(0), in_units, passing, takeover, capacity, 3 * unit + 3)
        need([sheltered, len(line) == 3 * unit + 3] == [not up] * 2, "in whole units a shelter and an endless line do not go together", unit, up, sheltered, len(line))


@check(169 * 2 + 24 * 2 + 22 * 2)
def handover_in_several_kinds_is_entered_in_every_register_or_in_none():
    """In two and in three registers. The load that is laid on the successor is the charge of the change in every second kind and comes from
    outside in the others, and a zero is left out, so an entry holds one, two or three numbers. With two kinds the registers and the entries
    stand in lists and each entry in a tuple, and with three it is the other way round. What has none of these forms is refused before anything is tried."""
    def lines(count, bearer="old"):
        registers = [m.Ledger({"old": 10, "other": 10, "new": 10}) for _ in range(count)]
        for register in registers:
            register.open_first(bearer, 2)
        return registers

    def state(registers):
        return [dict(vars(register)) for register in registers]
    for loads in [*product(range(13), repeat=2), *(order for loads in ((1, 2, 11), (0, 5, 10), (1, 2, 3), (11, 12, 0)) for order in permutations(loads))]:
        registers, single = lines(len(loads)), lines(len(loads))
        entries = [(0,) if not load else (0, load) if n % 2 else (0, 0, load) for n, load in enumerate(loads)]
        if len(loads) == 3:
            registers, entries = tuple(registers), tuple(map(list, entries))
        told = answered(m.hand_over_in_every_kind, [registers, "new", entries])
        need(refuses(told) == (max(loads) > 10), "a handover in several kinds is taken or refused where it should not be", loads)
        if told == REFUSED:
            need(state(registers) == state(single), "a refused handover has changed a register", loads)
        else:
            alone = [register.hand_over("new", *entry) for register, entry in zip(single, entries)]
            need([told, state(registers)] == [alone, state(single)], "the handover does not stand in every register as it stands there alone", loads)
    every = one, other, elsewhere, unopened = *lines(2), *lines(1, "other"), m.Ledger({"old": 10, "new": 10})
    two, forms = [(0,), (0,)], (iter, dict.fromkeys, set)
    for n, (registers, entries) in enumerate([
            ((one, other), [(0,)]), ((one,), two), ((one, one), two), ((one, other), []), ((), []), ((one, elsewhere), two), ((one, unopened), two),
            *(((one,), [entry]) for entry in ("1", b"1", {"1": 1}, {1}, iter((1,)), 1, (), (0, 0, 0, 0))), ((one, other), "11"),
            *((form((one, other)), two) for form in forms), *(((one, other), form(((0,), (1,)))) for form in forms)]):
        before = state(every)
        need(answered(m.hand_over_in_every_kind, [registers, "new", entries]) == REFUSED, "a handover is entered that no register can read, call", n)
        need(state(every) == before, "a call that is refused has changed a register, call", n)


@check(1 + 80 + 129)
def jump_can_leave_an_endless_line_without_a_shelter():
    least_closing, passing, takeover, capacity = m.jump_rule()
    line = m.least_line(Q(0), least_closing, passing, takeover, capacity, 80)
    need([len(line), line == sorted(line), line[-1] < capacity] == [80, True, True], "not eighty closing loads that rise below the full one", len(line), line[-1])
    for n, closing in enumerate(line):
        need(2 - closing == (2 - line[0]) / 2 ** n, "the gap does not halve", n)
    for n in range(129):
        need(not m.is_shelter(Q(n, 64), Q(0), least_closing, passing, takeover, capacity), "a shelter", Q(n, 64))


SHARES = (Q(0), Q(1, 4), Q(1, 3), Q(1, 2), Q(3, 5), Q(9, 10))
PRICES = (Q(1, 2), Q(1), Q(2), Q(3), Q(4), Q(5), Q(8), Q(9))
FROM_ZERO = (Q(0),) + PRICES
CAPACITIES = (Q(4), Q(6), Q(10), Q(12))


def simulated_carriers(first_closing, share, price, capacity, cap):
    """The carriers of the least line, counted one by one up to the cap."""
    closing, count = Q(first_closing), 0
    while closing <= capacity and count < cap:
        count += 1
        closing = share * closing + price
    return count


def enough_carriers(first_closing, share, price, capacity):
    """A number of carriers that no least line reaches unless it goes on without end.

    Let some closing load e fit and the next one, share * e + price, not. Then price - (1 - share) * capacity is above zero,
    so it is at least 1/unit for a common denominator of the data, and every closing load exceeds the one before by at least 1/unit.
    """
    unit = lcm(Q(price).denominator, Q(capacity).denominator, (Q(share) * capacity).denominator)
    return 2 + int((Q(capacity) - Q(first_closing)) * unit)


@lru_cache(maxsize=None)
def goes_on(first_closing, share, price, capacity):
    """Whether the least line goes on without end, found by following it as far as this has to be done."""
    if first_closing > capacity:
        return False
    cap = enough_carriers(first_closing, share, price, capacity)
    return simulated_carriers(first_closing, share, price, capacity, cap) == cap


@check(7 * 31 + 1)
def boundary_is_what_a_full_carrier_does_not_pass():
    for share, price, capacity in product(SHARES + (Q(1),), FROM_ZERO, CAPACITIES):
        if price <= capacity:
            need(m.share_line_endless(share, price, capacity) == goes_on(price, share, price, capacity), "the verdict", share, price, capacity)
    close = 1 + Q(1, 100)
    need(goes_on(1, Q(1, 2), 1, 2) and not goes_on(close, Q(1, 2), close, 2), "the reference at the boundary and just above it")


@check(6 * 9 * (1 + 12))
def resting_load_leaves_exactly_the_price_and_is_approached_from_below():
    for share, price in product(SHARES, FROM_ZERO):
        rest = m.resting_load(share, price)
        need(rest - share * rest == price, "kept at rest", share, price)
        closing, gap = price, rest - price
        for _ in range(12):
            closing, gap = share * closing + price, share * gap
            need(rest - closing == gap >= 0, "approach", share, price)


@check(6 * 9 * 4 * 6 + 1)
def carriers_before_the_end_are_counted_exactly():
    for share, price, capacity in product(SHARES, FROM_ZERO, CAPACITIES):
        for first in (Q(0), Q(1), price, price + 1, capacity, capacity + 1):
            count = ENDLESS if goes_on(first, share, price, capacity) else simulated_carriers(first, share, price, capacity, 10 ** 6)
            need(m.share_line_carriers(first, share, price, capacity) == count, "the number of carriers", share, price, capacity, first, count)
    near = Q(4001, 1000)
    counts = [m.share_line_carriers(near, Q(1, 2), near, 8), simulated_carriers(near, Q(1, 2), near, 8, 10 ** 6)]
    need(counts == [11, 11], "not the eleven carriers of the text", counts)


@check(397 * 2 + 179 + 1)
def latest_closing_load_is_the_last_that_a_successor_can_follow():
    none = 0
    for share, price, capacity, least in product(SHARES[1:] + (Q(1),), PRICES, CAPACITIES, (0, 3, 6)):
        last = m.latest_closing(least, share, price, capacity)
        if last is None:
            need(least > capacity or share * least + price > capacity, "a handover is possible", share, price, capacity, least)
            none += 1
            continue
        need(least <= last <= capacity and share * last + price <= capacity, "a closing load that does not fit", share, price, capacity, last)
        need(last == capacity or share * last + price == capacity, "not the last", share, price, capacity, last)
    need(none > 50, "too few settings without a handover", none)


@check(2 + 2 + 28 + 2 + 2)
def late_handover_can_cost_the_line_most_of_its_holding():
    share, price, capacity = m.dear_line()
    late = [m.latest_closing(price, share, price, capacity), capacity]
    early = m.least_line(Q(0), lambda opening: opening + price, lambda closing: share * closing, Q(0), capacity, 99)
    totals = []
    for line in (late, early):
        opening = held = Q(0)
        for closing in line:
            need(opening + price <= closing <= capacity, "a term that does not fit", line, closing)
            held += closing - opening
            opening = share * closing
        need(opening + price > capacity, "somebody could still follow", line)
        need(held == m.line_holding(0, line[-1], 0, [((1 - share) * e, 0, 0, 0) for e in line[:-1]]), "the holding of the line", line)
        totals.append(held)
    need(len(late) == 2 and totals[0] < 11, "not two carriers that hold less than eleven", len(late), totals)
    need(len(early) == 28 and totals[1] == Q(294, 10), "not twenty-eight carriers that hold 29.4", len(early), totals)


@check(224 + 475 + 421 * 3 + 1)
def bound_of_every_line_is_counted_from_the_excess_over_the_boundary():
    whole = 0
    for share, price, capacity in product(SHARES + (Q(1),), PRICES, CAPACITIES):
        for first in (Q(0), Q(1, 2), price, capacity, capacity + 1):
            bound = answered(m.share_line_bound, (first, share, price, capacity))
            if first > capacity:
                need(bound == 0, "a line without a carrier", share, price, capacity, first, bound)
            elif price <= (1 - share) * capacity:
                need(bound == ENDLESS, "a line that is not above the boundary", share, price, capacity, first, bound)
            else:
                count = simulated_carriers(first, share, price, capacity, 10 ** 6)
                need(count <= bound, "more carriers than the bound", share, price, capacity, first, count, bound)
                need(counts_steps(bound, first, price - (1 - share) * capacity, capacity), "not the count of the excess", share, price, capacity, first, bound)
                need(share < 1 or count == bound, "not reached at share one", price, capacity, first, count, bound)
                whole += share == 1
    need(whole > 100, "too few lines on which everything is passed", whole)


@check(1 + 7 * (1 + 841))
def published_division_threshold_is_recovered():
    need(m.division_model_limit(Q(1, 2)) == Q(1, 6), "equal halves")
    for share in (Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2), Q(2, 3), Q(3, 4), Q(9, 10)):
        limit = m.division_model_limit(share)
        need(greatest_rate(share / (1 + share), share) == limit, "the level a/(1+a) does not give the limit", share, limit)
        for level in (Q(n, 840) for n in range(841)):
            need(greatest_rate(level, share) <= limit, "another level gives more than the limit", share, limit, level)


def greatest_rate(level, share):
    """The greatest damage rate x at which the level s is a shelter.

    The share a of the closing load 1 - sqrt((1 - s)^2 - 2 x) is at most s exactly when the root is at least 1 - s/a.
    """
    return ((1 - level) ** 2 - max(1 - level / share, 0) ** 2) / 2


# --------------------------------------------------------------------------
# Several kinds of load
# --------------------------------------------------------------------------

@check(16 * 25)
def every_kind_of_load_must_stay_inside_its_own_boundary():
    for shares, prices in product(product((Q(0), Q(1, 2), Q(4, 5), Q(1)), repeat=2), product((0, 1, 2, 4, 5), repeat=2)):
        capacities, closing, alive = (6, 8), [Q(1), Q(1)], 0
        cap = max(enough_carriers(1, a, c, k) for a, c, k in zip(shares, prices, capacities))
        while alive < cap and all(z <= k for z, k in zip(closing, capacities)):
            alive += 1
            closing = [a * z + c for a, z, c in zip(shares, closing, prices)]
        need(m.kinds_endless(shares, prices, capacities) == (alive == cap), "the verdict", shares, prices)


@check(8 * 4 * 3 * 3)
def what_passes_whole_ends_the_line_at_a_counted_carrier():
    for price, capacity, first in product(PRICES, CAPACITIES, (0, 1, 2)):
        for closing in (first + price, capacity, capacity + first + price):
            need(m.whole_line_carriers(closing, price, capacity)
                 == simulated_carriers(closing, Q(1), price, capacity, 10 ** 6), "the number of carriers", price, capacity, closing)


@check(96 + 1)
def one_unit_ends_although_the_wear_of_its_carriers_does_not():
    without_end = 0
    for share, price, opening, floor, capacity in product((Q(0), Q(1, 3), Q(1, 2), Q(4, 5)), (1, 3), (1, 2), (Q(1, 2), 1, 2), (5, 9)):
        closing, load, alive = Q(price), Q(opening), 0
        while closing <= 6 and load <= capacity:
            alive += 1
            closing, load = share * closing + price, load + floor
        wear, burden = (price, share, price, 6), (opening, floor, capacity)
        need(m.unit_line_carriers(wear, burden) == alive, "the number of carriers", share, price, opening, floor, capacity, alive)
        without_end += m.share_line_carriers(*wear) == ENDLESS
    need(without_end > 20, "too few settings in which the wear alone would let the line go on", without_end)


def mixed_line(matrix, first, prices, capacities):
    """The number of carriers of the least line of two mixing kinds, counted up to 500."""
    (a, b), (c, d) = matrix
    z, count = first, 0
    while z[0] <= capacities[0] and z[1] <= capacities[1] and count < 500:
        count += 1
        z = (a * z[0] + b * z[1] + prices[0], c * z[0] + d * z[1] + prices[1])
    return count


@check(3 * 2 * 3)
def weighted_bound_is_reached_when_both_kinds_end_at_one_carrier():
    prices, whole = (Q(1), Q(1, 2)), ((1, 0), (0, 1))
    for weights, second, first in product(((1, 1), (1, 2), (2, 1)), (Q(3), Q(13, 4)), (prices, (Q(2), Q(1)), (Q(7), Q(7, 2)))):
        capacities = (Q(6), second)
        need(mixed_line(whole, first, prices, capacities) == m.weighted_bound(weights, first, prices, capacities), "the bound is not reached", weights, second, first)


@check(876 * 2 + 1)
def weighted_bound_is_counted_exactly_and_no_mixing_line_escapes_it():
    cases, prices = 0, (Q(1), Q(1, 2))
    for a, b, c, d in product((Q(0), Q(1, 2), Q(1)), repeat=4):
        for (v, w), second, first in product(((1, 1), (1, 2), (2, 1), (1, 0), (0, 1)), (Q(3), Q(13, 4)),
                                             (prices, (Q(4), Q(1, 4)), (Q(0), Q(2)))):
            if v * a + w * c >= v and v * b + w * d >= w:
                count = mixed_line(((a, b), (c, d)), first, prices, (Q(6), second))
                bound = m.weighted_bound((v, w), first, prices, (Q(6), second))
                need(count <= bound, "more carriers than the bound", a, b, c, d, v, w, second, first, count, bound)
                total, step = v * first[0] + w * first[1], v * prices[0] + w * prices[1]
                need(counts_steps(bound, total, step, v * 6 + w * second), "not the count of the weighted total", v, w, second, first, bound)
                cases += 1
    need(cases > 40, "too few settings meet the premise", cases)


@check(512 * (225 + 60) + 1)
def shelters_for_mixing_kinds_are_recognised_and_never_left():
    prices, capacities, found = (Q(1), Q(1, 2)), (Q(6), Q(3)), 0
    grid = list(product([Q(n, 2) for n in range(15)], [Q(n, 4) for n in range(15)]))
    for first, a, b, c, d in product((prices, (Q(3), Q(1, 4))), *[(Q(0), Q(1, 4), Q(1, 2), Q(1))] * 4):
        shelters = []
        for s, t in grid:
            holds = first[0] <= s <= 6 and first[1] <= t <= 3 and a * s + b * t + 1 <= s and c * s + d * t + Q(1, 2) <= t
            need(m.kinds_shelter(((a, b), (c, d)), (s, t), first, prices, capacities) == holds, "a shelter", first, a, b, c, d, s, t)
            shelters += [(s, t)] * holds
        z = first
        for _ in range(60):
            need(sum(z[0] <= s and z[1] <= t for s, t in shelters) == len(shelters), "the line leaves it", first, a, b, c, d, z)
            z = (a * z[0] + b * z[1] + prices[0], c * z[0] + d * z[1] + prices[1])
        found += bool(shelters)
    need(80 < found < 512, "the settings with a shelter", found)


@check(6 + 2 * 2 * (3 + 5 + 4) + 2 + 2)
def kind_that_is_missing_from_one_of_the_lists_is_refused():
    free, one, room = [(0, 0), (0, 0)], [1, 1], [4, 4]
    # Every function is asked twice, the second time with a first kind that settles the answer by itself.
    for function, lists, answer in ((m.kinds_endless, [(0, 0), one, room], True), (m.kinds_endless, [(1, 0), one, room], False),
                                    (m.kinds_shelter, [free, one, one, one, room], True), (m.kinds_shelter, [free, one, [2, 1], one, room], False),
                                    (m.weighted_bound, [one, one, one, room], 4), (m.weighted_bound, [one, [9, 1], one, room], 0)):
        need(function(*lists) == answer, function, "two kinds in every list", lists)
        for n, whole in enumerate(lists):
            for other in (whole[:1], [*whole, whole[1]]):
                need(refused(lambda: function(*lists[:n], other, *lists[n + 1:]), ValueError), function, "takes", len(other), "kinds in list", n, "and two in the others")
    for function, takes in ((m.kinds_endless, 3), (m.kinds_shelter, 5)):
        need(refused(lambda: function(*[()] * takes), ValueError), function, "answers although there is no kind of load")
    for row in ((0,), (0, 0, 0)):
        need(refused(lambda: m.kinds_shelter([(0, 0), row], one, one, one, room), ValueError), "a row of the matrix is not as long as the level", row)


# --------------------------------------------------------------------------
# One stock, two potentials
# --------------------------------------------------------------------------

def linear(heirs):
    return heirs


def steep(heirs):
    return Q(heirs * (heirs + 1), 4)


def first_free(heirs):
    return heirs - 1


# with no service, nothing for taking over and a first heir that costs nothing a generation has the price zero
PLANS = list(product((0, 5), (Q(0), Q(1, 3), Q(4, 5)), (0, 1, 3), (0, 1), (linear, steep, first_free), (8, 12, 20)))


def most_heirs(opening, share, service, takeover, preparation, capacity, later):
    """Greatest first number of heirs below forty for which the line goes on when every later carrier prepares later(first)."""
    return max((heirs for heirs in range(1, 40) if goes_on(
        opening + service + preparation(heirs), share, takeover + service + preparation(later(heirs)), capacity)), default=0)


@check(324)
def heirs_kept_ready_for_ever_are_paid_in_every_generation():
    for plan in PLANS:
        need(m.sustained_heirs(*plan) == most_heirs(*plan, later=lambda heirs: heirs), "heirs kept ready", *plan)


@check(324)
def heirs_shown_at_the_first_handover_are_paid_once():
    for plan in PLANS:
        need(m.shown_heirs(*plan) == most_heirs(*plan, later=lambda heirs: 1), "heirs shown", *plan)


@check(2 * 2)
def search_for_heirs_says_when_its_ceiling_is_too_low():
    for search, answer in ((m.sustained_heirs, 4), (m.shown_heirs, 9)):
        ending_at = partial(search, 0, Q(1, 3), 3, 1, linear, 12)
        need(not refused(lambda: ending_at(answer), ValueError) and ending_at(answer) == answer, "a search whose ceiling is the answer", search)
        need(refused(lambda: ending_at(answer - 1), ValueError), "a search whose ceiling is too low", search)


@check(2 * 2)
def heirs_shown_once_give_a_breadth_that_is_not_sustained():
    for width, numbers in ((9, [9] * 3), (10, [0] * 3)):
        field = m.kin_field(0, Q(1, 3), 3, 1, linear, 12, (width, 1, 1, 1))
        profile = [field.closure_number(level) for level in (1, 2, 3)]
        need(profile == numbers, "the profile", width, profile)
        need(not field.sustained(2, 2), "sustained", width)


@check(2 * (5 + 5 + 4 + 4 + 4 + 3) + 4 + 4 + 3 + 3 + 3 + 2)
def equal_plans_give_a_rectangle_of_width_and_length():
    capacity, share, service, takeover = 12, Q(1, 3), 3, 1
    for heirs, depth in ((1, 5), (2, 5), (3, 4), (4, 4), (5, 4), (6, 3)):
        price = m.generation_price(service, linear, heirs, takeover)
        length = simulated_carriers(price - takeover, share, price, capacity, depth)
        field = m.kin_field(0, share, service, takeover, linear, capacity, (heirs,) * depth)
        for level in (Q(n, 2) for n in range(1, 2 * depth + 1)):
            need(field.closure_number(level) == (heirs if level <= length - 1 else 0), "the closure number", heirs, level)
        for level in range(1, depth):
            need(field.sustained(level, heirs) == (level < length), "sustained", heirs, level)


@check(576 * 2)
def tree_of_heirs_follows_every_declared_quantity():
    for *plan, widths in product((0, 2, 6), (Q(0), Q(1, 2)), (1, 3), (0, 2), (linear, steep), (8, 12),
                                 ((1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3), (1, 1, 10, 1), (3, 1, 2, 1), (2, 3, 1, 9))):
        opening, share, service, takeover, preparation, capacity = plan
        length, load = 0, Q(opening)
        for width in widths:  # carrier after carrier, each with the heirs of its own generation
            if load + service + preparation(width) > capacity:
                break
            length, load = length + 1, share * (load + service + preparation(width)) + takeover
        field = m.kin_field(*plan, widths)
        heirs = [word for n in range(1, length) for word in product(*(range(1, width + 1) for width in widths[:n]))]
        need(shape(field.steps) == drawn(heirs), "an heir is missing, stands twice or shares a site", *plan, widths)
        profile = [field.closure_number(level) for level in (1, 2, 3)]
        need(profile == [widths[0] if level < length else 0 for level in (1, 2, 3)], "the profile", *plan, widths, profile)


@check(3 + 10 * 4)
def table_of_the_paper_agrees_with_the_model():
    capacity, share, service, takeover = 12, Q(1, 3), 3, 1
    printed_once("For capacity $%s$, share $%s$, service $%s$, taking over $%s$, one unit of load per heir and an empty first carrier, $(1-a)C=%s$."
                 % (capacity, share, service, takeover, (1 - share) * capacity))
    rows = table_under("heirs", "price of a generation", "carriers", "shown by the first carrier", "kept ready for ever")
    need([row[0] for row in rows] == [str(n) for n in range(1, 11)], "the rows", len(rows))
    for heirs, price, carriers, shown, kept in rows:
        heirs = int(heirs)
        computed = m.generation_price(service, linear, heirs, takeover)
        need(str(computed) == price, "price", heirs, computed)
        count = m.share_line_carriers(computed - takeover, share, computed, capacity)
        need(carriers == ("without end" if count == ENDLESS else str(count)), "carriers", heirs, count)
        plan = 0, share, service, takeover, linear, capacity
        need(shown == ("yes" if heirs <= m.shown_heirs(*plan) else "no"), "shown", heirs)
        need(kept == ("yes" if heirs <= m.sustained_heirs(*plan) else "no"), "kept", heirs)


# --------------------------------------------------------------------------
# Division and kin
# --------------------------------------------------------------------------

@check(45 * 2 + 2)
def unequal_division_opens_a_regime_where_only_some_lines_go_on():
    seen = set()
    for lighter, price, capacity in product((Q(1, 10), Q(1, 4), Q(1, 2)), PRICES, (Q(8), Q(10))):
        if price > capacity:
            continue
        shares = (lighter, 1 - lighter)
        some = goes_on(price, shares[0], price, capacity)
        every = goes_on(price, shares[1], price, capacity)  # the heavier heir bears the most in every generation
        expected = "every line can go on" if every else "some lines can go on" if some else "every line ends"
        need(m.division_verdict(shares, price, capacity) == expected, "the verdict", lighter, price, capacity, expected)
        need(m.division_verdict(shares[::-1], price, capacity) == expected, "the order of the heirs", lighter, price)
        seen.add((lighter == Q(1, 2), expected))
    need((False, "some lines can go on") in seen, "no middle regime was seen")
    need((True, "some lines can go on") not in seen, "a middle regime with equal halves")


@check(384 + 117 + 2 + 4 + 1)
def division_in_which_every_heir_has_to_open_can_end_a_line_sooner():
    sooner = 0
    for shares, service, takeover, capacity, first in product(((Q(1, 3), Q(2, 3)), (Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1, 2)), (Q(3, 5), Q(1, 5), Q(1, 5))),
                                                              (1, 2), (0, 3, 5, 6), (9, 10, 12), (1, 6, 9, 13)):
        closing, opened = Q(first), 0  # with these shares sixty handovers show whatever a line of the lightest heir will ever meet
        while opened < 60 and closing <= capacity and max(shares) * closing + takeover <= capacity:
            opened += 1
            closing = min(shares) * closing + takeover + service
        price, endless = service + takeover, opened == 60
        need(m.division_endless_if_all_open(shares, first, price, takeover, capacity) == endless, "the verdict", shares, service, takeover, capacity, first, opened)
        sooner += not endless and goes_on(first, min(shares), price, capacity)
        if goes_on(first, max(shares), price, capacity):
            need(endless, "every line can go on and yet an heir cannot open", shares, service, takeover, capacity, first)
    for price, handovers in ((Q(6), 99), (6 + Q(1, 3 ** 65), 67)):  # the heavier heir opens ever closer to the capacity, or in the end a little above it
        closing, opened = Q(1), 0
        while opened < 99 and Q(2, 3) * closing + 6 <= 12:
            closing, opened = closing / 3 + price, opened + 1
        verdict = m.division_endless_if_all_open((Q(1, 3), Q(2, 3)), 1, price, 6, 12)
        need([opened, verdict] == [handovers, handovers == 99], "an opening that tends to the capacity, or to a little more", price, opened, verdict)
    for shares, capacity, endless in (((1, 1), 5, True), ((1, 1), 4, False), ((0, 1), 5, True), ((Q(1, 2),), 5, True)):  # nothing is charged, so no load rises
        need(m.division_endless_if_all_open(shares, 5, 0, 0, capacity) == endless, "the verdict on lines that pay nothing", shares, capacity)
    need(sooner > 20, "too few settings in which the two rules differ", sooner)


@check(8 * 6 * 4)
def accounts_of_a_kin_are_right_for_a_divided_and_for_a_copied_load():
    for opening, own, takeover in product((0, 2), (1, 3), (0, 1)):
        for shares in ((Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1, 2)), (Q(1, 3), Q(1, 3), Q(1, 3)), (Q(1, 5),), (Q(1), Q(1)), (Q(2, 3), Q(2, 3))):
            need(m.kin_accounts(opening, shares, own, takeover, 0) == (opening, 0, opening), "the books before any carrier has closed", opening, own, takeover, shares)
            laid, kept, held = m.kin_accounts(opening, shares, own, takeover, 4)
            carriers = sum(len(shares) ** n for n in range(4))
            need(laid == opening + carriers * (own + len(shares) * takeover), "laid", opening, own, takeover, shares)
            open_loads = Q(opening)
            for heirs in (len(shares) ** n for n in range(4)):
                open_loads = sum(shares) * (open_loads + heirs * own) + heirs * len(shares) * takeover
            need(held == open_loads, "held by the open carriers", opening, own, takeover, shares)
            if sum(shares) <= 1:
                need(laid == kept + held, "balance", opening, own, takeover, shares)
            else:
                need(kept == 0 and held > laid, "a copied load, of which nothing is kept and more is held than was laid", opening, own, takeover, shares, "|", kept, held, laid)


@check(3 * 2)
def heir_number_n_heads_a_line_of_n_carriers():
    for count in (3, 5, 8):
        field = m.heirs_of_unequal_reach(count)
        need(sorted((word[0], len(word)) for word in field.ends()) == [(heir, heir) for heir in range(1, count + 1)], "one line for each heir", count)
        need([field.closure_number(level) for level in range(1, count + 2)]
             == [count - level + 1 for level in range(1, count + 2)], "profile", count)


# --------------------------------------------------------------------------
# One witness on successive carriers, finite states, intervals
# --------------------------------------------------------------------------

@check(1 + 8 + 384)
def load_line_and_witness_are_answered_rightly_and_separately():
    def answers(opening, own, share, takeover, capacity, carried):
        closing = Q(opening) + own
        after = share * closing + takeover
        if closing > capacity or after > capacity:
            return None
        return after < closing, goes_on(closing, share, own + takeover, capacity), carried

    cases = m.handover_cases()
    need({answers(*case) for case in cases} == set(product((True, False), repeat=3)), "not all eight answers", cases)
    for case in cases + list(product((0, 3, 6), (1, 4), (Q(0), Q(1, 2), Q(3, 4), Q(1)), (0, 1, 2, 3), (7, 12), (True, False))):
        need(m.handover_answers(case) == answers(*case), "one handover", case, m.handover_answers(case))


@check(1 + 2 * (2 * 2 + 1) + 1)
def carriers_can_be_prepared_in_batches():
    share, service, takeover, capacity, cost = m.batches_of_carriers()
    need(not m.share_line_endless(share, m.generation_price(service, cost, 2, takeover), capacity), "two in every life")
    for load in (Q(0), Q(4)):
        ready = 0
        for new, top in ((3, 12), (1, 9)):
            ready, load = ready + new, load + service + cost(new)
            need(load <= top <= capacity, "closes too high", new, load)
            need(ready >= 2, "too few prepared carriers at the handover", new, ready)
            ready, load = ready - 2, share * load + takeover  # one takes over and one is lost
        need(ready == 0 and load <= 4, "after two lives prepared carriers are left or the load is above the highest one tried", ready, load)
    need(load == 4, "the opening load 4 does not come back after two lives", load)


@check(13108 + 1)
def dead_end_deletion_finds_the_nodes_from_which_a_line_never_ends():
    nodes = (0, 1, 2, 3)
    pairs = [(i, j) for i in nodes for j in nodes]
    unlike = set()
    for bits in range(0, 1 << len(pairs), 5):
        edges = {i: tuple(j for n, (s, j) in enumerate(pairs) if s == i and bits >> n & 1) for i in nodes}
        unlike.add(tuple(edges.items()))
        long = set()
        for node in nodes:
            layer = {node}
            for _ in range(len(nodes)):
                layer = {t for s in layer for t in edges[s]}
            if layer:
                long.add(node)
        cyclic = {node for node in nodes if meets_a_cycle(edges, node)}
        survive = m.surviving_nodes(edges)
        need(survive == cyclic == long, "the nodes that survive", edges, survive, cyclic, long)
    need(len(unlike) == 13108, "some of the graphs are alike", len(unlike))


@check(216 * 10 + 1106 * 2 + 463)
def interval_verdict_is_silent_exactly_when_both_ends_occur_and_names_a_setting_for_each():
    shares, prices, capacities = (Q(1, 5), Q(1, 2), Q(3, 5)), (Q(0), Q(4), Q(6)), (Q(8), Q(10), Q(12))
    pairs = [(x, y) for x in range(3) for y in range(3) if x <= y]
    for (a, b), (c, d), (e, f) in product(pairs, repeat=3):
        inside = shares[a:b + 1], prices[c:d + 1], capacities[e:f + 1]
        box = (shares[a], shares[b]), (prices[c], prices[d]), (capacities[e], capacities[f])
        # The load at which the next carrier can close. First it is known, then nothing but its two ends, and last it is an opening load with the
        # whole price as service, so that it moves with this price.
        known = [list(product([first], *inside)) for first in (prices[d], capacities[e], capacities[e] + 1, capacities[f], capacities[f] + 1)]
        apart = [list(product(ends, *inside)) for ends in ((capacities[e], capacities[e] + 1), (capacities[f], capacities[f] + 1))]
        moving = [[(opening + price, share, price, capacity) for share, price, capacity in product(*inside)] for opening in (0, 3, 6)]
        for settings in known + apart + moving:
            closing = min(first for first, *_ in settings), max(first for first, *_ in settings)
            found = {goes_on(*setting) for setting in settings}
            expected = "undecided" if len(found) == 2 else "endless" if True in found else "ends"
            verdict = m.interval_verdict(closing, *box)
            need(verdict == expected, "the next carrier closes between", closing, box, verdict, expected)
            reported = m.opposite_settings(closing, *box)
            if verdict == "undecided":
                need(set(reported) <= set(settings), "a setting from outside the intervals", closing, box, reported)
                need([goes_on(*setting) for setting in reported] == [True, False], "the settings to report", closing, box)
            if verdict == "ends":
                bound, longest = m.share_line_bound(*reported[0]), max(simulated_carriers(*setting, 99) for setting in settings)
                need(longest <= bound < ENDLESS, "the bound at the first setting", closing, box, longest, bound)


@check(2 * 4)
def interval_with_exchanged_ends_is_refused():
    box = [(Q(1), Q(2)), (Q(0), Q(1)), (Q(1), Q(2)), (Q(9), Q(10))]
    for n in range(4):
        turned = box[:n] + [box[n][::-1]] + box[n + 1:]
        need(refused(lambda: m.interval_verdict(*turned), ValueError), "a verdict on", turned)
        need(refused(lambda: m.opposite_settings(*turned), ValueError), "two settings from", turned)


@check(1 + 1682 + 3)
def interval_verdict_survives_change_from_generation_to_generation():
    # the first carrier is empty and the whole price is service, so it can close at the price
    shares, prices, capacities = (Q(1, 5), Q(1, 2)), (Q(2), Q(4)), (Q(8), Q(9))
    need(m.interval_verdict(prices, shares, prices, capacities) == "endless", "the certified case")
    layer = set(prices)
    for _ in range(6):
        for load in layer:
            need(load <= capacities[0], "a line inside the certificate broke", load)
        layer = {share * load + price for load, share, price in product(layer, shares, prices)}
    shares, prices, capacities = (Q(1, 2), Q(3, 5)), (Q(6), Q(7)), (Q(9), Q(10))
    need(m.interval_verdict(prices, shares, prices, capacities) == "ends", "the refuted case")
    line, closing = [], prices[0]
    while closing <= capacities[1] and len(line) < 12:
        line.append(closing)
        closing = min(share * closing + price for share, price in product(shares, prices))
    need(line == [6, 9], "the least line of the refuted case", line)
    bound = m.share_line_bound(*m.opposite_settings(prices, shares, prices, capacities)[0])
    need(len(line) <= bound < 12, "the bound for a line on which everything may change", bound)


# --------------------------------------------------------------------------
# The text and the map of statements
# --------------------------------------------------------------------------

NUMBER_WORDS = {11: "eleven", 28: "twenty-eight"}


@check(4 * 2 + 3 + 6 * (4 + 2) + 3 + 1 + 2)
def longer_lists_and_chains_are_answered_like_short_ones():
    for place in (None, 0, 1, 2):
        prices = [5 if n == place else 4 for n in range(3)]
        need(m.kinds_endless([Q(1, 2)] * 3, prices, [8] * 3) == (place is None), "three kinds of load, of which one ends the line", place)
        half = [[Q(1, 2) if row == column else 0 for column in range(3)] for row in range(3)]
        need(m.kinds_shelter(half, [8] * 3, [0] * 3, prices, [8] * 3) == (place is None), "three kinds of load, of which one closes above the level", place)
    for turn in range(3):
        lists = [row[turn:] + row[:turn] for row in ([1, 2, 4], [3, 1, 2], [1, 2, 1], [9, 8, 7])]
        need(m.weighted_bound(*lists) == 5, "three kinds of load, 13 and then 9 more each time, up to 53", turn, m.weighted_bound(*lists))
    for shares in permutations((Q(1, 5), Q(3, 10), Q(1, 2))):
        for price, verdict in ((5, "every line can go on"), (6, "some lines can go on"), (8, "some lines can go on"), (9, "every line ends")):
            need(m.division_verdict(shares, price, 10) == verdict, "three heirs", shares, price, m.division_verdict(shares, price, 10))
        for takeover, endless in ((5, True), (7, False)):
            need(m.division_endless_if_all_open(shares, 1, takeover + 1, takeover, 10) == endless, "three heirs that all have to open", shares, takeover)
    chain = {n: (n + 1,) if n < 11 else () for n in range(12)}
    need(m.surviving_nodes(chain) == set(), "a chain of twelve that leads nowhere", m.surviving_nodes(chain))
    back = {-n: tuple(-target for target in targets) for n, targets in chain.items()}
    need(m.surviving_nodes(back) == set(), "the same chain under other names", m.surviving_nodes(back))
    need(m.surviving_nodes({**chain, 11: (11,)}) == set(range(12)), "the same chain with a loop at its end")
    pairs = m.Field({(pair,): (1, set(pair)) for pair in ("ac", "ad", "bc", "de", "df", "ef")})
    need(pairs.closure_number(1) == raw_closure(raw_words(pairs.steps), 1) == 3, "six roads of two sites, three of which close them all", pairs.closure_number(1))
    ledger = m.Ledger({name: 9 for name in "abcde"})
    ledger.open_first("a", 4)
    for successor in "bcd":
        ledger.hand_over(successor, 4)
    ledger.hand_over("e", 0)
    need(ledger.hand_over("a", 0)["opening"] == 4, "a part that four bearers have carried does not come back with the first of them", ledger.working)
    need([ledger.kept_total, ledger.line_total, ledger.balanced()] == [0, 4, True], "the books after that", ledger.kept_total, ledger.line_total)


def decimal(number):
    """A fraction written as a decimal number. It has to end within the twenty-eight digits that the module decimal keeps."""
    return str(Decimal(number.numerator) / number.denominator)


@check(3 * 8 + 10)
def examples_are_the_fields_that_the_paper_describes():
    for count in (2, 3, 5):
        roads = [(road,) + end for road in range(1, count + 1) for end in ((), ("over",))]
        need(shape(m.roads(count, True).steps) == drawn(roads, {word for word in roads if len(word) == 2}), "one bridge", count)
        need(shape(m.roads(count, False).steps) == drawn(roads), "a bridge for each road", count)
        need(shape(m.bridge_then_roads(count).steps) == drawn([("over",)] + [("over", road) for road in range(1, count + 1)]), "past a bridge", count)
        need(shape(m.wide_then_narrow(count).steps)
             == drawn([(heir,) + end for heir in range(1, count + 1) for end in ((), ("only",))]), "heirs with one heir each", count)
        need(shape(m.heirs_of_unequal_reach(count).steps)
             == drawn([(heir,) * n for heir in range(1, count + 1) for n in range(1, heir + 1)]), "heirs of unequal reach", count)
        need(shape(m.one_road(count).steps) == drawn([tuple(range(n)) for n in range(1, count + 1)]), "one road", count)
        for gap in (0, 4):
            need([shape(field.steps) for field in m.forked_after(count, gap)]
                 == [drawn([("step",) * n for n in range(1, last + 1)]) for last in (count, count + gap)], "a fork behind shared steps", count, gap)
    plain, more = m.roads_with_dead_end()
    roads = [(1,), (1, "over"), (2,), (2, "over")]
    need(shape(plain.steps) == drawn(roads), "two roads")
    holdings, sites = drawn(roads + [(1, "aside")])
    need(shape(more.steps) == ({**holdings, (1, "aside"): Q(1, 2)}, sites), "a dead end of half a unit beside the first road")
    ways = [way for size in (1, 2) for way in combinations((1, 2, 3), size)]
    need(shape(m.three_in_order().steps) == drawn(ways, *({way for way in ways if way[-1] == state} for state in (1, 2, 3))), "three states in order")
    on = [("on",)] + [("on", road) + end for road in (1, 2) for end in ((), ("end",))]
    need(shape(m.step_then_two_roads().steps) == drawn(on), "a step before two roads")
    doors = [("left",), ("right",)]
    need(shape(m.one_door_two_names().steps) == drawn(doors, set(doors)), "one door under two names")
    for field, reach in zip(m.mirrored_pair(), ({"left": 5, "right": 3}, {"left": 3, "right": 5})):
        need(shape(field.steps) == drawn([(side,) * n for side in reach for n in range(1, reach[side] + 1)]), "two roads of unequal length", reach)
    for field, reach in zip(m.entrances_to_two_roads(), ({"left": 5, "right": 3}, {"left": 3, "right": 5})):
        ways = [((side, cost),) + end for side in reach for cost in (1, 3) for end in ((), (side,))]
        _, sites = drawn(ways, *({way for way in ways if way[1:] == (side,)} for side in reach))
        need(shape(field.steps) == ({way: reach[way[1]] if way[1:] else way[0][1] for way in ways}, sites), "two entrances to each road", reach)
    strong = [("strong",) + tuple(range(1, n)) for n in range(1, 11)]
    middle = [("middle",)] + [("middle",) + (road,) * n for road in range(1, 7) for n in range(1, 5)]
    need(shape(m.one_strong_many_middle().steps) == drawn(strong + middle), "one long road and six shorter ones")


@check(7 + 16)
def examples_of_the_text_carry_the_numbers_of_the_model():
    first, second = m.mirrored_pair()
    left, right = (first.trajectory_potential((side,) * 9) for side in ("left", "right"))
    exchanged = [second.trajectory_potential((side,) * 9) for side in ("right", "left")]
    need(exchanged == [left, right], "the roads are not exchanged", exchanged)
    printed = ["Let the left road hold $%s$ and the right road $%s$, then exchange them." % (left, right)]
    behind, _ = m.entrances_to_two_roads()
    printed.append("Let the left road hold $%s$ and the right road $%s$, let both of them end, and let each road have two entrances, one that holds $%s$ and one that holds $%s$. "
                   "At $T=6$ and $q=1$ the mask contains three of the four entrances."
                   % tuple(behind.steps[word][0] for word in ((("left", 1), "left"), (("right", 1), "right"), (("left", 1),), (("left", 3),))))
    cases = m.handover_cases()
    for opening, own, share, takeover, capacity, _ in cases[:6]:
        printed.append("closing load $%s$, $a=%s$, $b=%s$ and $C=%s$" % (opening + own, share, takeover, capacity))
    for changed, last in zip(cases[6:], cases[4:6]):
        need(changed == last[:2] + (1,) + last[3:], "more than the share is changed", changed, last)
    printed.append("With $a=1$ in the last example")
    share, service, takeover, capacity, cost = m.batches_of_carriers()
    need({cost(n) for n in range(2, 99)} == {cost(2)}, "one price for two to ninety-eight new carriers")
    printed.append("Let $C=%s$, $a=%s$, $w=%s$, $b=%s$, $G(1)=%s$ and $G(n)=%s$ for every $n\\ge2$."
                   % (capacity, share, service, takeover, cost(1), cost(2)))
    share, price, capacity = m.dear_line()
    printed.append("Take $a=%s$, $C=%s$ and $c=%s$" % (share, capacity, price))
    early = m.least_line(Q(0), lambda opening: opening + price, lambda closing: share * closing, Q(0), capacity, 99)
    printed.append("If every carrier closes as early as it may, the line has %s carriers and holds $%s$."
                   % (NUMBER_WORDS[len(early)], decimal(len(early) * price)))
    near = Q(4001, 1000)
    printed.append("With $a=1/2$, $C=8$, $c=%s$ and $e_0=c$ the price exceeds the boundary by one part in four thousand, "
                   "and no line has more than %s carriers." % (decimal(near), NUMBER_WORDS[m.share_line_carriers(near, Q(1, 2), near, 8)]))
    need((near - 4) / 4 == Q(1, 4000), "one part in four thousand")
    least_closing, passing, takeover, capacity = m.late_handover_rule()
    printed.append("Let $C=%s$, $E(\\varphi)=\\varphi+%s$ and $b=%s$" % (capacity, least_closing(0), takeover))
    loads = [Q(n, 1000) for n in range(1000 * int(capacity) + 1)]
    lost = [closing for closing in loads if passing(closing) == 0]
    need([passing(closing) for closing in loads[len(lost):]] == loads[len(lost):], "everything above")
    little = Q(1, 10 ** 9)
    need(passing(max(lost) + little) == max(lost) + little, "what is passed just above the greatest tried load at which nothing is", max(lost), passing(max(lost) + little))
    printed.append("Let nothing be passed at closing loads up to $%s$, and everything above." % max(lost))
    least_closing, _, takeover, capacity = m.jump_rule()
    printed.append("take $C=%s$, $b=%s$, $E(\\varphi)=\\varphi+%s$" % (capacity, takeover, least_closing(0)))
    for words in printed:
        printed_once(words)


def stated_in_the_paper():
    """The names of all definitions, propositions, theorems and corollaries, in the order of the paper."""
    paper = (HERE.parent / claims()["paper"]).read_text(encoding="utf-8")
    return re.findall(r"^\*\*((?:Definition|Proposition|Theorem|Corollary) \d+(?:\.\d+)?)\b", paper, re.MULTILINE)


def part_of_the_model(name):
    """The function, class or method of model.py that a dotted name stands for."""
    found = m
    for part in name.split("."):
        found = getattr(found, part, None)
    return found


@check(2 * 2 + 1 + 1)
def modules_are_found_here_and_read_from_their_texts_in_every_run():
    for module in (m, mutations):
        stored = Path(module.__spec__.cached)
        need(Path(module.__file__).resolve().parent == HERE, "another folder", Path(module.__file__).parent.name)
        need(stored.is_relative_to(HERE / "verify.py") and not stored.exists(), "a stored translation may be taken for the text", stored.parent.name)
    need(sys.dont_write_bytecode, "a translation is stored")
    listing = mutations.run_checks(HERE.parent, "--list", "-I")
    need(listing.stdout.split() == [function.__name__ for function in CHECKS], "nothing beside the script is found", listing.stderr[-200:])


@check(1 + 7)
def runner_tells_a_crash_from_a_failed_comparison_in_words_that_every_run_prints_alike():
    def compares():
        need(False, "one is not", chr(946), "and so on" * 40)

    def cannot_run():
        (HERE / "nothing.txt").read_text(encoding="utf-8")

    def cannot_answer():
        need(not refused(lambda: 1 // 0), "refused")

    def stops_inside():
        raise AssertionError("not a comparison of a check")

    with redirect_stdout(StringIO()) as told:
        answer = main([], [compares, cannot_run, cannot_answer, stops_inside], list)
    need(told.getvalue().isascii() and "one is not" in told.getvalue(), "a message is lost, or not every stream can write it", told.getvalue().encode())
    need(told.getvalue().splitlines()[0].endswith(" ..."), "a message is cut and does not say so", len(told.getvalue().splitlines()[0]))
    # Python puts a path with an apostrophe between double quotes
    need(re.search(r"""(['"])harness[\\/]+nothing[.]txt\1""", told.getvalue().splitlines()[1]), "a missing file is named with the folder of one copy of the package")
    need(said({frozenset("abcdefghij")}) == "{{a, b, c, d, e, f, g, h, i, j}}", "a message in which the order is left to chance")
    script = "from os import environ as e; raise ValueError(e.get('PYTHON_COLORS'), e.get('NO_COLOR'))"
    with TemporaryDirectory() as folder, patch.dict(environ, {"PYTHON_COLORS": "1", "FORCE_COLOR": "1"}):  # a shell that asks for coloured errors
        (Path(folder) / "harness").mkdir()
        (Path(folder) / "harness" / "verify.py").write_text(script, encoding="utf-8")
        error = mutations.run_checks(Path(folder), "--list").stderr
    need("ValueError: ('0', '1')" in error, "an error may come in the colours that the shell asks for", error.replace(folder, "that folder"))
    need('File "verify.py", line 1' in error and Path(folder).name not in error, "a message without its file or with the folder of one run",
         error.replace(folder, "that folder").replace(chr(92), "/"))
    words = [line.split()[:2] for line in told.getvalue().splitlines()]
    need(answer == 1 and words == [["RED", "compares"], ["CRASH", "cannot_run"], ["CRASH", "cannot_answer"], ["CRASH", "stops_inside"],
                                   ["checks:", "0/4"]], "the lines and the exit code", answer, words)


@check(5)
def run_that_has_lost_a_check_has_failed_and_says_why():
    def passes():
        RAN["passes"] = set()
        return 1

    for some, named, code, words in (
            ([passes], lambda: ["passes"], 0, ""),
            ([passes], lambda: ["passes", "another"], 1, "named in claims.json and not among the checks: another"),
            ([], list, 1, ""),
            ([passes], named_in_the_map, 1, ", ".join(sorted(function.__name__ for function in CHECKS))),
            ([passes], lambda: json.loads("{"), 1, "claims.json does not say which checks there have to be: JSONDecodeError")):
        with redirect_stdout(StringIO()) as printed, redirect_stderr(StringIO()) as told:
            answer = main([], some, named)
        need([answer, printed.getvalue().splitlines()[-1]] == [code, "checks: %d/%d" % (len(some), len(some))] and words in told.getvalue()
             and bool(words) == bool(told.getvalue()), "a run with", len(some), "checks ends with", answer, printed.getvalue(), told.getvalue())
    del RAN["passes"]


@check(3 * (1 + 1) + 3)
def check_that_makes_another_number_of_comparisons_than_it_declares_has_failed():
    def compares_once():
        need(True)

    for declared, code in ((1, 0), (0, 1), (2, 1)):
        counted = check(declared)(compares_once)
        CHECKS.remove(counted)  # it belongs to no statement of the paper
        with redirect_stdout(StringIO()):
            answer = main([], [counted], lambda: ["compares_once"])
        need(answer == code, "a check that declares", declared, "and makes one comparison ends with", answer)
    del RAN["compares_once"]


@check(3 + 1)
def runners_refuse_what_is_not_one_of_their_commands():
    for words in (["--first", "--list"], ["--frist"], ["--list", "--list"]):
        with redirect_stdout(StringIO()):
            answer = main(words)
        need(answer == 2, "accepted", words, answer)
    with redirect_stdout(StringIO()) as told:
        answer = mutations.main([chr(946)])
    need(answer == 1 and told.getvalue().isascii(), "the runner of the breaks and a name that no check has", answer, told.getvalue().encode())


@check(2 + 4 + 22)
def verdict_on_a_break_needs_a_finished_run_whose_lines_agree_and_its_message_is_cut_openly():
    for length, words in ((300, "-" * 300), (301, "... " + "-" * 300)):
        need(mutations.ending("-" * length) == words, "the end of a message of so many letters", length, mutations.ending("-" * length))
    first, second = "ok   first | comparisons 3", "ok   second | comparisons 20"
    red, crash = "RED   second | a comparison", "CRASH second | an error"
    for code, lines, verdict in (
            (1, [first, red, "checks: 1/2"], "second"), (1, [first, crash, "checks: 1/2"], "crash in second"),
            (1, ["RED   first | a comparison", "checks: 0/2"], "first"), (0, [first, second, "checks: 2/2"], "green")):
        need(mutations.verdict(code, "\n".join(lines), ["first", "second"]) == verdict, code, lines, "is not read as", verdict)
    for code, lines, why in (
            (-15, [first, red], "it was stopped"), (1, [first, red], "it has no last line"), (1, [], "it says nothing"),
            (0, [first, red, "checks: 1/2"], "the exit code calls a failed run green"), (1, [first, second, "checks: 2/2"], "the exit code calls a green run failed"),
            (0, ["checks: 0/0"], "no check ran"), (1, ["checks: 0/2"], "no check is named"), (0, [first, "checks: 1/1"], "a check is missing"),
            (0, [first, "checks: 1/2"], "it ended too early"), (1, [red, "checks: 0/2"], "the first check left no line"),
            (1, ["ok   other | comparisons 3", red, "checks: 1/2"], "there is no such check"), (1, [first, "RED   other | a comparison", "checks: 1/2"], "no such check failed"),
            (1, ["RED   first | a comparison", red, "checks: 0/2"], "it went on after a failure"), (0, ["CRASH first | an error", second, "checks: 2/2"], "a crash stands in a green run"),
            (1, [first, red, "checks: 0/2"], "the count of the passed ones is wrong"), (1, [first, red, "checks: 1/9"], "the count of the checks is wrong"),
            (1, ["noise", first, red, "checks: 1/2"], "a line is no record of a check"), (1, [first, "RED   second", "checks: 1/2"], "the failure has no words"),
            (1, [first, "RED   second |  ", "checks: 1/2"], "the failure has blanks for words"),
            (0, [first, "ok   second | comparisons 0", "checks: 2/2"], "the last check has compared nothing"),
            (0, ["ok   first", second, "checks: 2/2"], "a passed check does not say how much it has compared"),
            (1, [first, "", red, "checks: 1/2"], "an empty line stands between them")):
        found = mutations.verdict(code, "\n".join(lines), ["first", "second"])
        need(found.startswith("no verdict"), "believed although", why, "|", code, lines, found)


def answers_in(factor, opening, service, takeover, capacity, share):
    """What the model answers about one plan when every load is multiplied by this factor, as it is in another unit. The loads among the answers are divided by it."""
    def load(amount):
        return Q(amount) * factor

    def back(answer):
        return [back(part) for part in answer] if isinstance(answer, (list, tuple)) else None if answer is None else answer / factor

    def least_closing(first):
        return first + load(service)

    def passing(closing):
        return share * closing

    price, second = service + takeover, (Q(1, 2), Q(1, 4))
    line = (load(opening), least_closing, passing, load(takeover), load(capacity))
    plan = (load(opening), share, load(service), load(takeover), load, load(capacity))
    kinds, firsts = ((load(price), load(1)), (load(capacity), load(4))), (load(price + opening), load(2))
    ranges = ((share, share + Q(1, 10)), (load(price), load(price + 1)), (load(capacity - 1), load(capacity)))
    ledger, refused, tried = m.Ledger({name: load(capacity) for name in "ab"}), [], []
    for entry in (lambda: ledger.open_first("a", load(capacity + 1)), lambda: ledger.open_first("a", load(opening)), lambda: ledger.charge(load(service)),
                  lambda: tried.extend(map(ledger.trial("b", passing(ledger.working), load(takeover), load(1)).get, ("opening", "kept", "outside"))),
                  lambda: m.hand_over_in_every_kind([ledger], "b", [(passing(ledger.working), load(takeover), load(1))]),
                  lambda: ledger.charge(load(capacity) - ledger.working), lambda: ledger.charge(load(1)),
                  lambda: ledger.hand_over("a", load(1), load(takeover))):
        try:
            entry()
            refused.append(False)
        except m.Refusal:
            refused.append(True)
    return {
        "the ceiling": m.holding_ceiling(load(capacity), load(opening), load(service)),
        "the refusals": refused,
        "the trial": back(tried),
        "the books": back([ledger.working, ledger.account("a"), ledger.account("b"), ledger.line_total, ledger.kept_total]),
        "the relief": back(m.relief(load(capacity), load(service), load(opening))),
        "the holding of the line": back(m.line_holding(load(opening), load(capacity), load(1), [(load(service), load(1), load(takeover), load(1))])),
        "the terms of the stock": m.stock_terms([(load(capacity), load(opening)), (load(5), load(0))], load(service)),
        "the least line": back(m.least_line(*line, 9)),
        "the shelters": [m.is_shelter(load(level), *line) for level in range(capacity + 1)],
        "no dead end": m.no_dead_end(*line[1:]),
        "the price": back(m.generation_price(load(service), load, 2, load(takeover))),
        "endless": m.share_line_endless(share, load(price), load(capacity)),
        "the resting load": back(m.resting_load(share, load(price))),
        "the carriers": m.share_line_carriers(load(price), share, load(price), load(capacity)),
        "the latest closing load": [back(m.latest_closing(load(least), share, load(price), load(capacity))) for least in (1, 4, 9)] if share else [],
        "the carriers of a whole load": m.whole_line_carriers(load(price), load(price), load(capacity)),
        "the bound": m.share_line_bound(load(price), share, load(price), load(capacity)),
        "the carriers of a Unit": m.unit_line_carriers((load(price), share, load(price), load(capacity)), (load(1), load(1), load(5))),
        "endless in both kinds": m.kinds_endless((share, Q(1, 2)), *kinds),
        "the shelters of two kinds": [m.kinds_shelter(((share, 0), second), (load(s), load(t)), firsts, *kinds)
                                      for s, t in product(range(capacity + 2), range(6))],
        "the weighted bound": m.weighted_bound((1, 2), firsts, *kinds),
        "the breadth that is shown": m.shown_heirs(*plan),
        "the breadth that is kept": m.sustained_heirs(*plan),
        "the tree of heirs": m.kin_field(*plan, (2, 1, 1)).steps,
        "the division": m.division_verdict((share, Q(9, 10)), load(price), load(capacity)),
        "the stricter division": m.division_endless_if_all_open((share, Q(9, 10)), load(capacity), load(price), load(takeover), load(capacity)),
        "the books of a kin": back(m.kin_accounts(load(opening), (share, Q(1, 10)), load(service), load(takeover), 2)),
        "the verdict on intervals": [m.interval_verdict((load(least), load(greatest)), *ranges)
                                     for least, greatest in ((price, price), (price, capacity), (capacity, capacity + 1), (capacity + 1, capacity + 1))],
        "the two settings": [(e / factor, a, c / factor, k / factor) for e, a, c, k in m.opposite_settings((load(1), load(2)), *ranges)],
        "the three answers": m.handover_answers((load(opening), load(service), share, load(takeover), load(capacity), True)),
    }


@check(2 * 2 * 2 * 3 * 3 * (1 + 30))
def answers_do_not_depend_on_the_unit_in_which_load_is_counted():
    for plan in product((0, 2), (1, 4), (0, 1), (6, 7, 10), (Q(0), Q(1, 2), Q(4, 5))):
        capacity, share = plan[3:]
        whole, thirds = answers_in(1, *plan), answers_in(Q(1, 3), *plan)
        sizes = {"the refusals": 8, "the trial": 0 if whole["the refusals"][3] else 3, "the books": 5, "the shelters": capacity + 1, "the latest closing load": 3 if share else 0,
                 "the shelters of two kinds": (capacity + 2) * 6, "the books of a kin": 3, "the verdict on intervals": 4, "the two settings": 2}
        need({name: len(whole[name]) for name in sizes} == sizes and whole["the refusals"][:3] == [True, False, False], "not every question was asked", *plan)
        for name, answer in whole.items():
            need(thirds[name] == answer, name, "with a third of every load and with the loads as they are", *plan, "|", thirds[name], "|", answer)


def on_one_road(*holdings):
    """A field of one road with these holdings. Every step has a site of its own."""
    return m.Field({tuple(range(n + 1)): (holding, {n}) for n, holding in enumerate(holdings)})


def books(capacity, first, own, named, takeover, outside, passed):
    """The register and the books of a line that hands over a part by its name and then an amount."""
    ledger = m.Ledger({name: capacity for name in "abc"})
    ledger.open_first("a", first)
    ledger.charge(own)
    m.hand_over_in_every_kind([ledger], "b", [({frozenset("a"): named}, takeover, outside)])
    ledger.hand_over("c", passed)
    return [*map(dict, ledger.register), ledger.carried, ledger.left, ledger.line_total, ledger.kept_total, ledger.account("a")]


def one_handover(own, named, takeover, outside):
    """What the second bearer would open with, what it opens with, and what the first has kept, when a part passes by its name. The capacities are far away."""
    ledger = m.Ledger({name: 9 for name in "ab"})
    ledger.open_first("a", 0)
    ledger.charge(own)
    tried = ledger.trial("b", {frozenset("a"): named}, takeover, outside)["opening"]
    ledger.hand_over("b", {frozenset("a"): named}, takeover, outside)
    return [tried, ledger.working, ledger.kept_total]


def books_of_a_return(capacity, first, own, named, takeover, passed):
    """A line on which the first bearer takes over again from the second. What it opens with and brings back, and the two accounts of the line."""
    ledger = m.Ledger({name: capacity for name in "ab"})
    ledger.open_first("a", first)
    ledger.charge(own)
    ledger.hand_over("b", {frozenset("a"): named}, takeover)
    returned = ledger.hand_over("a", passed)["returned"]
    return [ledger.working, returned, ledger.line_total, ledger.kept_total]


# Questions in numbers whose sums and products a machine rounds. Many of the answers turn at an edge.
IN_MACHINE_NUMBERS = {
    "the holding of a step": [lambda a: m.Field({("step",): (a, {"site"})}).potentials(), (0.3,)],
    "what is sustained": [lambda a, b, c, d: on_one_road(a, b, c).sustained(d, 1), (0.1, 1.4, 0.5, 2.0)],
    "the mask": [lambda a, b, c: on_one_road(a, b).gate(c, 1), (0.6, 1.9, 2.5)],
    "the mask that is kept up": [lambda a, b, c: on_one_road(a, b).gate(c, 1, kept_up=True), (0.6, 1.9, 2.5)],
    "the potential of a plan": [lambda a, b: on_one_road(a, b).trajectory_potential((0, 1)), (0.1, 0.7)],
    "the words that hold a level": [lambda a, b, c: on_one_road(a, b).reservoir(c), (0.1, 0.7, 0.3)],
    "the closure number": [lambda a, b, c: on_one_road(a, b).closure_number(c), (0.1, 0.7, 0.3)],
    "the separate ways": [lambda a, b, c: on_one_road(a, b).disjoint_number(c), (0.1, 0.7, 0.3)],
    "the open steps": [lambda a, b, c: on_one_road(a, b).support(c), (0.1, 0.7, 0.3)],
    "the walks with a renewed level": [lambda a, b, c: on_one_road(a, b).renewed_walks(c, 1), (0.1, 0.7, 0.3)],
    "the steps with a renewed level": [m.renewed_steps_bound, (2.6, 0.4, 0.2)],
    "the potentials in a graph": [lambda a, b: m.with_own_sites(m.field_of_graph({0: (1,), 1: (2,)}, 0, 2, {1: a, 2: b}.get)).potentials(), (0.1, 0.7)],
    "the best potential of a profile": [lambda a, b: m.best_from_profile([(a, 2), (b, 1)]), (0.1, 0.7)],
    "the best potential from the masks": [lambda a, b: m.strongest_level(on_one_road(a), b)[0], (3.7, 4.2)],
    "the ceiling": [m.holding_ceiling, (0.8, 0.1, 0.3)],
    "the register and the books": [books, (9.0, 0.1, 0.7, 0.6, 0.1, 0.7, 0.9)],
    "a handover": [one_handover, (0.7, 0.6, 0.1, 0.7)],
    "the return of a bearer": [books_of_a_return, (9.0, 0.1, 0.7, 0.6, 0.1, 0.4)],
    "the relief": [m.relief, (0.8, 0.1, 0.3)],
    "the holding of a line": [lambda a, b, c, *handover: m.line_holding(a, b, c, [handover]), (0.1, 2.3, 0.2, 0.7, 0.1, 0.3, 0.1)],
    "the terms of a stock": [lambda a, b, c: m.stock_terms([(a, b)], c), (2.6, 0.2, 0.2), (2.8, 1.9, 0.3)],
    "the least line": [lambda a, b, c, d: m.least_line(a, lambda opening: opening + 1, lambda closing: b, c, d, 2), (0.1, 0.7, 0.1, 9.0)],
    "a shelter": [lambda a, b, c, d, e: m.is_shelter(a, e, lambda opening: opening + 1, lambda closing: b, c, d), (2.8, 1.1, 1.7, 9.0, 0.3), (0.4, 0.1, 0.1, 1.4, 0.3)],
    "the least line when a rule goes on from what another has written": [
        lambda a: m.least_line(0, lambda opening: a if opening <= 3 * Q(0.1) / 4 else 9, lambda closing: 3 * closing / 4, 0, 1, 2), (0.1,)],
    "a shelter when a rule goes on from what another has written": [
        lambda a, b: m.is_shelter(b, 0, lambda opening: a, lambda closing: 3 * closing / 4, 0, 1), (0.1, 3 * Q(0.1) / 4)],
    "no dead end, judged by what another has written": [lambda a, b: m.no_dead_end(lambda opening: a, lambda closing: closing / 2, 0, b), (0.7, 1.0)],
    "no dead end": [lambda a, b, c: m.no_dead_end(lambda opening: opening, lambda closing: a, b, c), (0.9, 0.1, 1.0)],
    "no dead end when a third is passed": [lambda a, b: m.no_dead_end(lambda opening: opening + 1, lambda closing: closing / 3, a, b), (0.6, 2.4)],
    "the rules of the jump": [lambda a, b, c: [m.jump_rule()[0](a), *map(m.jump_rule()[1], (b, c))], (0.1, 0.7, 2.6)],
    "the rules for rational loads": [lambda a, b: [m.rational_rule()[0](a), m.rational_rule()[1](b)], (0.1, 0.7)],
    "the rules of the late handover": [lambda a, b, c: [m.late_handover_rule()[0](a), *map(m.late_handover_rule()[1], (b, c))], (0.1, 0.7, 6.3)],
    "the price": [lambda a, b, c: m.generation_price(a, lambda heirs: b, 1, c), (0.1, 0.7, 0.1)],
    "endless": [m.share_line_endless, (0.1, 2.7, 3.0)],
    "the resting load": [m.resting_load, (0.7, 0.2)],
    "the carriers": [m.share_line_carriers, (1.0, 0.3, 2.7, 3.0), (0.4, 0.5, 0.8, 1.0), (0.5, 0.4, 1.8, 2.6)],
    "the latest closing load": [m.latest_closing, (0.3, 0.1, 0.9, 1.0)],
    "the carriers of a whole load": [m.whole_line_carriers, (0.4, 0.3, 2.8)],
    "the bound": [m.share_line_bound, (0.5, 0.3, 1.7, 2.4)],
    "the carriers of one Unit": [lambda *n: m.unit_line_carriers(n[:4], n[4:]), (0.4, 0.5, 0.8, 1.0, 0.4, 0.3, 2.8)],
    "two kinds": [lambda *n: m.kinds_endless(n[:2], n[2:4], n[4:]), (0.1, 0.2, 2.7, 0.8, 3.0, 1.0)],
    "the shelter of one kind": [lambda a, b, c: m.kinds_shelter([[a]], [b], [0], [c], [9]), (0.2, 1.0, 0.8)],
    "the shelter of two kinds": [lambda *n: m.kinds_shelter((n[:2], n[2:4]), n[4:6], n[6:8], n[8:10], n[10:]),
                                 (0.2, 0.1, 0.1, 0.2, 1.0, 1.0, 0.7, 0.7, 0.7, 0.7, 1.4, 1.4)],
    "the weighted bound of two kinds": [lambda *n: m.weighted_bound(n[:2], n[2:4], n[4:6], n[6:]), (1.0, 2.0, 0.9, 0.3, 0.7, 0.1, 2.3, 1.1)],
    "the heirs that are shown": [lambda a, b, c, d, e, f: m.shown_heirs(a, e, b, f, lambda heirs: c if heirs < 3 else 9, d), (0.8, 0.1, 0.5, 1.4, 0.3, 0.2)],
    "the heirs that are kept": [lambda a, b, c, d, e, f: m.sustained_heirs(a, e, b, f, lambda heirs: c if heirs < 3 else 9, d), (0.8, 0.1, 0.5, 1.4, 0.3, 0.2)],
    "the tree of heirs": [lambda a, b, c, d, e, f: m.kin_field(a, b, c, d, lambda heirs: e, f, (1, 1, 1)).steps, (0.3, 0.1, 1.4, 0.9, 0.3, 2.8), (0.3, 0.1, 0.4, 0.2, 0.3, 1.4)],
    "the division": [lambda a, b, c, d: m.division_verdict((a, b), c, d), (0.1, 0.6, 2.7, 3.0)],
    "the stricter division": [lambda a, b, *rest: m.division_endless_if_all_open((a, b), *rest),
                              (0.1, 0.9, 1.0, 0.4, 0.3, 1.2), (0.2, 0.1, 0.1, 0.9, 0.3, 1.0)],
    "the books of a kin": [lambda a, b, c, d, e: m.kin_accounts(a, (b, c), d, e, 2), (0.2, 0.3, 0.4, 0.1, 0.7)],
    "the end of an interval": [lambda a, b, c: m.interval_verdict((0, 0), (a, a), (b, b), (c, c)), (0.1, 2.7, 3.0)],
    "an interval without an end": [lambda a, b, c: m.interval_verdict((0, 0), (0, a), (0, b), (c, 9)), (0.1, 2.7, 3.0)],
    "the verdict on four intervals": [lambda *n: m.interval_verdict(n[:2], n[2:4], n[4:6], n[6:]), (0.4, 0.6, 0.1, 0.3, 0.2, 0.7, 2.9, 3.0)],
    "the two settings": [lambda *n: m.opposite_settings(n[:2], n[2:4], n[4:6], n[6:]), (0.4, 0.6, 0.1, 0.3, 0.2, 0.7, 2.9, 3.0)],
    "the limit of the known model": [m.division_model_limit, (0.7,)],
    "the three answers": [lambda *case: m.handover_answers((*case, True)), (0.9, 1.9, 0.2, 0.5, 2.8), (0.4, 0.6, 0.9, 0.5, 1.4),
                          (0.4, 1.1, 0.4, 0.9, 1.9), (0.3, 0.8, 0.5, 0.6, 2.8)],
}


REFUSED = "refused"


def named_books(entries):
    """A book of parts without the empty ones."""
    return {frozenset(names): amount for names, amount in entries if amount}


def books_kept_here(capacity, first, own, named, takeover, outside, passed):
    """What books answers. The last successor is new to the line, so an amount without names takes the same share of every part."""
    closing, new = first + own, takeover + outside
    opening, laid = named + new, closing + new
    if min(first, own, named, takeover, outside, passed) < 0 or named > closing or passed > opening or max(closing, opening) > capacity:
        return REFUSED
    share = passed / opening
    return [{"bearer": "a", "successor": "b", "closing": closing, "passed": named, "kept": closing - named, "returned": 0, "takeover": takeover,
             "outside": outside, "opening": opening},
            {"bearer": "b", "successor": "c", "closing": opening, "passed": passed, "kept": opening - passed, "returned": 0, "takeover": 0,
             "outside": 0, "opening": passed},
            named_books([("abc", share * named), ("bc", share * new)]),
            named_books([("a", closing - named), ("ab", (1 - share) * named), ("b", (1 - share) * new)]), laid, laid - passed, closing]


def return_counted_here(capacity, first, own, named, takeover, passed):
    """What books_of_a_return answers. The amount without names is taken first from what the first bearer has not carried, the charge of taking over."""
    closing, between = first + own, named + takeover
    if min(first, own, named, takeover, passed) < 0 or named > closing or passed > between:
        return REFUSED
    returned = closing - max(passed - takeover, 0)
    return REFUSED if max(closing, between, passed + returned) > capacity else [passed + returned, returned, closing + takeover, closing + takeover - passed - returned]


def kin_counted_here(opening, lighter, heavier, own, takeover):
    """What is laid on a founder, two heirs and their four heirs, what of it is kept if nothing is passed twice, and what the four bear."""
    both, closing = lighter + heavier, opening + own
    closings = both * closing + 2 * takeover + 2 * own
    return opening + 3 * own + 6 * takeover, max(1 - both, 0) * (closing + closings), both * closings + 4 * takeover


def carriers_counted_here(first, share, price, capacity):
    return ENDLESS if first <= capacity and price <= (1 - share) * capacity else simulated_carriers(first, share, price, capacity, 999)


def tree_drawn_here(opening, share, service, takeover, preparation, capacity):
    """The tree of a founder, its one heir and the one heir of this heir."""
    there = simulated_carriers(opening + service + preparation, share, takeover + service + preparation, capacity, 3)
    return {(1,) * n: (1, {(1,) * n}) for n in range(1, there)}


def division_judged_here(a, b, price, capacity):
    going_on = [price <= (1 - share) * capacity for share in (a, b)]
    return "every line can go on" if all(going_on) else "some lines can go on" if any(going_on) else "every line ends"


def intervals_judged_here(least, greatest, a, b, c, d, e, f):
    """The verdict when the closing load lies between the first two numbers, the share between a and b, the price between c and d and the capacity between e and f."""
    if least > greatest or a > b or c > d or e > f:
        return REFUSED
    return "ends" if least > f or c > (1 - a) * f else "endless" if greatest <= e and d <= (1 - b) * e else "undecided"


def handover_judged_here(opening, own, share, takeover, capacity):
    closing = opening + own
    following = share * closing + takeover
    return None if max(closing, following) > capacity else (following < closing, own + takeover <= (1 - share) * capacity, True)


# Every one of these questions answered without the model, and behind the answer the settings at which it turns. The functions are right at these
# settings and close to them. Carriers are counted one by one.
COMPUTED_HERE = {
    "the holding of a step": (lambda a: [a] if a >= 0 else REFUSED, "0"),
    "what is sustained": (lambda a, b, c, d: a + b + c >= d, "1/3 2/7 1/2 47/42"),
    "the mask": (lambda a, b, c: REFUSED if c <= 0 else {0} if a + b >= c else set(), "1/3 2/7 13/21", "1/3 2/7 0"),
    "the mask that is kept up": (lambda a, b, c: REFUSED if c <= 0 else {0} if a + b >= c else set(), "1/3 2/7 13/21", "1/3 2/7 0"),
    "the potential of a plan": (lambda a, b: a + b, "1/3 2/7"),
    "the words that hold a level": (lambda a, b, c: {(0,)} if a >= c else {(0, 1)} if a + b >= c else set(), "1/3 2/7 13/21", "1/3 2/7 1/3"),
    "the closure number": (lambda a, b, c: int(a + b >= c), "1/3 2/7 13/21"),
    "the separate ways": (lambda a, b, c: int(a + b >= c), "1/3 2/7 13/21"),
    "the open steps": (lambda a, b, c: {0} if a + b >= c else set(), "1/3 2/7 13/21"),
    "the walks with a renewed level": (lambda a, b, c: {()} if a + b < c else {(0,)} if b < c else {(0, 1)}, "1/3 2/7 13/21", "1/3 2/7 2/7"),
    "the steps with a renewed level": (lambda a, b, c: simulated_carriers(b, 1, c, a, 999), "25/21 1/3 2/7"),
    "the potentials in a graph": (lambda a, b: [a + b], "1/3 2/7"),
    "the best potential of a profile": (max, "1/3 2/7", "2/7 1/3"),
    "the best potential from the masks": (lambda a, b: min(a, b) // 1, "3 4", "4 3"),
    "the ceiling": (lambda a, b, c: (a - b) / c if b <= a else REFUSED, "6/7 1/3 2/5", "1/3 1/3 2/5"),
    "the register and the books": (books_kept_here, "71/105 1/4 1/6 1/3 1/5 1/7 1/2", "71/105 1/3 12/35 1/3 1/5 1/7 71/105", "1 1/4 1/6 5/12 1/5 1/7 1/2",
                                   "1 0 1/2 1/3 0 0 1/3", "1 1/2 0 0 1/5 1/7 0"),
    "a handover": (lambda own, named, takeover, outside: [named + takeover + outside, named + takeover + outside, own - named] if 0 <= named <= own and min(takeover, outside) >= 0 else REFUSED,
                   "1/2 0 0 0", "1/2 1/2 1/3 1/5"),
    "the return of a bearer": (return_counted_here, "7/10 1/3 1/6 1/4 1/5 9/20", "7/10 1/3 1/6 1/4 1/3 1/5"),
    "the relief": (lambda a, b, c: a - b - c, "6/7 1/3 2/5"),
    "the holding of a line": (lambda a, b, c, kept, prepared, laid, returned: b - a - c + kept - prepared - laid - returned, "1/7 5/2 1/5 2/3 1/11 1/3 1/13"),
    "the terms of a stock": (lambda a, b, c: simulated_carriers(b + c, 1, c, a, 999), "25/21 1/3 2/7"),
    "the least line": (lambda a, b, c, d: [] if a + 1 > d else [a + 1, b + c + 1][:1 + (b + c + 1 <= d)], "1/3 1/4 1/5 29/20", "1/3 1/4 1/5 4/3"),
    "a shelter": (lambda a, b, c, d, e: e <= a and a + 1 <= d and b + c <= a, "13/21 1/3 2/7 34/21 13/21"),
    "the least line when a rule goes on from what another has written": (lambda a: [a] * (1 + (a <= Q(0.1))), "1/20"),
    "a shelter when a rule goes on from what another has written": (lambda a, b: a <= 1 and 3 * a / 4 <= b, "4/9 1/3", "1 3/4"),
    "no dead end, judged by what another has written": (lambda a, b: a <= b, "1/3 1/3"),
    "no dead end": (lambda a, b, c: a + b <= c, "1/3 2/7 13/21"),
    "no dead end when a third is passed": (lambda a, b: b / 3 + a + 1 <= b, "1/3 2"),
    "the rules of the jump": (lambda a, b, c: [a + 1, *(closing if closing >= 2 else closing / 2 for closing in (b, c))], "1/3 2 5/7"),
    "the rules for rational loads": (lambda a, b: [(2 * a + 2) / (a + 2) if a * a < 2 else ENDLESS, b], "1/3 2/7"),
    "the rules of the late handover": (lambda a, b, c: [a + 3, *(closing if closing > 6 else 0 for closing in (b, c))], "1/3 6 50/7"),
    "the price": (lambda a, b, c: a + b + c, "1/3 2/7 1/5"),
    "endless": (lambda a, b, c: b <= (1 - a) * c, "1/3 6/7 9/7"),
    "the resting load": (lambda a, b: b / (1 - a), "1/3 2/7"),
    "the carriers": (carriers_counted_here, "1/3 1/2 2/7 43/84", "1/3 1/2 2/7 1/3", "1/7 1/2 1/6 1/3"),
    "the latest closing load": (lambda a, b, c, d: min(d, (d - c) / b) if a <= min(d, (d - c) / b) else None, "2/7 1/2 2/7 3/7", "1/7 1/2 1/7 3/7"),
    "the carriers of a whole load": (lambda a, b, c: simulated_carriers(a, 1, b, c, 999), "1/3 2/7 25/21"),
    "the bound": (lambda a, b, c, d: 0 if a > d else ENDLESS if c <= (1 - b) * d else simulated_carriers(a, 1, c - (1 - b) * d, d, 999), "4/7 1/2 9/14 1", "3/7 1/2 3/14 3/7"),
    "the carriers of one Unit": (lambda a, b, c, d, e, f, g: min(simulated_carriers(a, b, c, d, 999), simulated_carriers(e, 1, f, g, 999)), "1/3 1/2 2/7 43/84 1/3 2/7 19/21"),
    "two kinds": (lambda a, b, c, d, e, f: c <= (1 - a) * e and d <= (1 - b) * f, "1/3 1/2 6/7 1/6 9/7 1/3"),
    "the shelter of one kind": (lambda a, b, c: b <= 9 and a * b + c <= b, "1/3 3/7 2/7", "1/3 9 5"),
    "the shelter of two kinds": (lambda a, b, c, d, s, t, x, y, p, q, e, f: x <= s <= e and y <= t <= f and a * s + b * t + p <= s and c * s + d * t + q <= t,
                                 "1/3 1/4 1/5 1/2 3/7 2/5 3/7 2/5 13/70 4/35 3/7 2/5"),
    "the weighted bound of two kinds": (lambda v, w, a, b, c, d, e, f: simulated_carriers(v * a + w * b, 1, v * c + w * d, v * e + w * f, 999),
                                        "1/2 1/3 1/5 1/7 1/2 1/4 47/35 3/7"),
    "the heirs that are shown": (lambda a, b, c, d, e, f: 2 * (b + c + f <= (1 - e) * d and a + b + c <= d), "1/2 1/3 1/6 1 5/14 1/7"),
    "the heirs that are kept": (lambda a, b, c, d, e, f: 2 * (b + c + f <= (1 - e) * d and a + b + c <= d), "1/2 1/3 1/6 1 5/14 1/7"),
    "the tree of heirs": (tree_drawn_here, "1/3 1/2 1/5 1/3 1/7 71/60", "1/3 1/5 1/5 1/10 1/7 71/105"),
    "the division": (division_judged_here, "1/3 1/2 1/7 2/7", "1/3 1/2 4/21 2/7"),
    "the stricter division": (lambda a, b, c, d, e, f: REFUSED if e > d else c <= f and d <= (1 - min(a, b)) * f and max(a, b) * max(c, d / (1 - min(a, b))) + e <= f,
                              "1/3 1/2 1/7 4/7 3/7 6/7", "1/5 1/2 5/7 1/2 1/2 6/7", "1/3 1/2 6/7 2/7 1/7 6/7"),
    "the books of a kin": (kin_counted_here, "1/5 1/3 1/4 1/7 1/2", "1/5 1/3 2/3 1/7 1/2"),
    "the end of an interval": (lambda a, b, c: intervals_judged_here(0, 0, a, a, b, b, c, c), "1/3 6/7 9/7"),
    "an interval without an end": (lambda a, b, c: intervals_judged_here(0, 0, 0, a, 0, b, c, 9), "1/3 6/7 9/7"),
    "the verdict on four intervals": (intervals_judged_here, "1/7 3/7 1/3 1/2 1/7 3/14 3/7 1", "1/2 4/7 1/3 1/2 1/3 2/5 1/4 1/2"),
    "the two settings": (lambda s, t, a, b, c, d, e, f: ((s, a, c, f), (t, b, d, e)) if s <= t and a <= b and c <= d and e <= f else REFUSED,
                         "1/9 1/8 1/5 1/3 1/7 1/4 1/2 2/3", "1/9 1/9 1/5 1/5 1/7 1/7 1/2 1/2"),
    "the limit of the known model": (lambda a: (1 - a) / (2 * (1 + a)), "1/3"),
    "the three answers": (handover_judged_here, "1/3 1/6 1/2 1/12 1/2", "1/3 1/6 1/2 1/4 1", "1/3 1/6 1/2 3/4 1"),
}


class Rounded(Exception):
    """A fraction was asked to become a number of the machine, to be rounded or to have its denominator limited."""


NEAR = [name for name in ("__float__", "__round__", "__trunc__", "__int__", "__floor__", "__ceil__", "limit_denominator") if hasattr(Q, name)]


def unrounded(question, numbers):
    """The answer while a fraction refuses to become a number of the machine, to be rounded or to have its denominator limited. Rounded, if
    this was asked of one. Whole division stays open, because the counts need it."""
    def refuse(*_):
        raise Rounded

    kept = {name: getattr(Q, name) for name in NEAR}
    for name in NEAR:
        setattr(Q, name, refuse)
    try:
        return question(*numbers)
    except Rounded:
        return Rounded
    finally:
        for name, method in kept.items():
            setattr(Q, name, method)


NO_LOADS = {"self", "word", "start", "plan", "field", "families", "edges", "states", "count", "length", "one_bridge", "shared_steps", "gap", "bearer"}


def silent():
    """The functions of the model that this check has not called, although they take something that may be a load, a holding, a level, a share or a price."""
    return {name for name, taken in TAKES.items() if not name.split(".")[-1].startswith("_") and taken - NO_LOADS and name not in CALLED}


class Elsewhere:
    """A whole number of another package. It says which number it is, and whoever computes with it gets an error, since its products may wrap around."""
    def __init__(self, number):
        self.number = number

    def __index__(self):
        return self.number


@Rational.register
class FromElsewhere:
    """A fraction of two such numbers."""
    def __init__(self, number):
        self.numerator, self.denominator = map(Elsewhere, Q(number).as_integer_ratio())


def machine_numbers(answer):
    """The numbers of the machine inside an answer, without the one that says that there is no end."""
    if isinstance(answer, dict):
        return machine_numbers([*answer.items()])
    if isinstance(answer, (list, tuple, set, frozenset)):
        return [number for part in answer for number in machine_numbers(part)]
    return [answer] if isinstance(answer, float) and answer != ENDLESS else []


@check(64 * 3 + 3 + len(NEAR))
def numbers_of_a_machine_are_taken_as_the_fractions_that_they_are():
    for name, (question, *cases) in IN_MACHINE_NUMBERS.items():
        for numbers in cases:
            written, exact = unrounded(question, numbers), question(*map(Q, numbers))
            need(written == exact, name, "from", numbers, "as a machine writes them and as fractions", written, exact)
            need(not machine_numbers(written), name, "is answered in numbers of a machine", written)
            need(answered(question, [*map(FromElsewhere, numbers)]) == exact, name, "is answered in another way from the same numbers of another package", numbers)
    for near in NEAR:
        need(unrounded(lambda number: getattr(Q(number), near)(), (0.1,)) is Rounded, "a fraction is replaced by a near number, and nobody notices", near)
    need(sorted(machine_numbers([{1: (0.5, ENDLESS)}, {0.25, Q(3)}])) == [0.25, 0.5], "a number of the machine inside an answer is not found")
    need(shape(on_one_road(Q(1, 2), 1).steps) == ({(0,): Q(1, 2), (0, 1): 1}, Counter([frozenset([(0,)]), frozenset([(0, 1)])])), "another road")
    need(not silent(), "functions that have got no load", silent())


class Fault(str):
    """The name of an error of Python, which is neither an answer nor a refusal."""


def refuses(answer):
    """Whether this is a refusal. For an error of Python it is not known, and so the comparison that asks fails."""
    if isinstance(answer, Fault):
        raise Mismatch("Python says %s in the place of an answer" % answer)
    return answer == REFUSED


def answered(question, numbers):
    """The answer of the model, or that it refuses the numbers, or the error of Python."""
    try:
        return question(*numbers)
    except (m.Refusal, ValueError):
        return REFUSED
    except (ArithmeticError, LookupError, TypeError) as error:
        return Fault(type(error).__name__)


@check(2 + 55 + 84 + 2 * 352)
def every_number_is_used_as_it_is_given():
    """The same questions at settings where their answers turn. Every number in turn is changed by 10 ** -40 in both directions, and the model answers what is
    computed here without it. For each number of a question there is a setting at which this change alone makes another answer."""
    need(COMPUTED_HERE.keys() == IN_MACHINE_NUMBERS.keys(), "not the same questions", COMPUTED_HERE.keys() ^ IN_MACHINE_NUMBERS.keys())
    for name, (question, *_) in IN_MACHINE_NUMBERS.items():
        here, *settings = COMPUTED_HERE[name]
        telling, places = set(), range(len(settings[0].split()))
        for setting in settings:
            numbers = [*map(Q, setting.split())]
            for place, change in [(0, 0), *product(places, (Q(1, 10 ** 40), -Q(1, 10 ** 40)))]:
                changed = [number + change * (n == place) for n, number in enumerate(numbers)]
                found, computed = answered(question, changed), here(*changed)
                need(found == computed, name, "from", setting, "with the number at place", place, "changed by", float(change), "by the model and without it", found, computed)
                if computed != here(*numbers):
                    telling.add(place)
        need(telling == set(places), name, "is asked at no setting that tells whether these numbers are used as they are given", set(places) - telling)
    need(not silent(), "functions that have got no load", silent())


# Questions that are settled before every number has been looked at.
SETTLED_EARLY = {
    "the closure number of a single step": [lambda a: on_one_road(1).closure_number(a), (0.3,)],
    "the closure number of an empty field": [lambda a: m.Field({}).closure_number(a), (0.3,)],
    "what is sustained in an empty field": [lambda a: m.Field({}).sustained(a, 1), (0.3,)],
    "a profile": [lambda a, b: m.best_from_profile([(a, b)]), (0.7, 2.0)],
    "a profile in which nothing is reached": [lambda a: m.best_from_profile([(a, 0)]), (0.7,)],
    "a stock without a bearer": [lambda a: m.stock_terms([], a), (0.3,)],
    "an interval for the next carrier": [lambda a: m.interval_verdict((a, a), (0, 0), (1, 1), (9, 9)), (0.3,)],
    "the carriers of a line whose first carrier does not fit": [lambda a, b: m.share_line_carriers(9, a, b, 1), (0.3, 0.7)],
    "the bound for a line that goes on": [lambda a: m.share_line_bound(a, 0, 1, 9), (0.3,)],
    "a shelter whose carrier does not fit": [lambda a, b: m.is_shelter(1, a, lambda opening: 9, lambda closing: 0, b, 2), (0.3, 0.1)],
    "a level below the opening load": [lambda a, b: m.is_shelter(a, 1, lambda opening: b, lambda closing: 0, 0, 2), (0.3, 0.7)],
    "two kinds of which the first ends the line": [lambda a, b, c: m.kinds_endless((1, a), (1, b), (1, c)), (0.3, 0.1, 0.9)],
    "two kinds of which the first is above its level": [lambda a, b, c: m.kinds_shelter(((0, 0), (0, 0)), (0, a), (1, b), (0, 0), (2, c)), (0.3, 0.1, 0.9)],
    "the heirs that are shown on a line that ends": [lambda a, b: m.shown_heirs(a, 1, 1, 0, lambda heirs: 1, b), (0.3, 0.9)],
    "the heirs that are shown behind a carrier that does not fit": [lambda a: m.shown_heirs(9, a, 1, 0, lambda heirs: heirs, 9), (0.3,)],
    "the heirs that are kept behind a carrier that does not fit": [lambda a, b, c, d: m.sustained_heirs(9, a, c, b, lambda heirs: d, 9), (0.3, 0.1, 0.7, 0.9)],
    "the tree of a founder that does not fit": [lambda a: m.kin_field(9, a, 1, 0, lambda heirs: heirs, 9, (1, 1)).steps, (0.3,)],
    "a division in which every line can go on": [lambda a, b: m.division_verdict((a, b), 0, 9), (0.3, 0.1)],
    "the stricter division when every line ends": [lambda a, b, c: m.division_endless_if_all_open((1, c), a, 1, b, 0.5), (0.3, 0.1, 0.7)],
    "the books of a kin that has one carrier": [lambda a, b: m.kin_accounts(0, (a, b), 1, 1, 0), (0.3, 0.1)],
    "an interval of shares when the carrier fits no capacity": [lambda a: m.interval_verdict((9, 9), (a, a), (1, 1), (5, 5)), (0.3,)],
    "a handover above the capacity": [lambda a: m.handover_answers((0, 9, a, 0, 5, True)), (0.3,)],
    "a handover of nothing": [lambda a: m.handover_answers((0, 0, a, 0, 5, True)), (0.3,)],
    "a handover of nothing to a successor that cannot open": [lambda a: m.handover_answers((0, 0, a, 6, 5, True)), (0.3,)],
    "the bound for a line whose first carrier does not fit": [lambda a, b: m.share_line_bound(9, a, b, 5), (0.3, 0.7)],
    "a bearer that never serves": [lambda a: m.Ledger({"a": a}).capacities, (0.3,)],
}
# Where an endless number says something, that is that no service fits or that no finite set of sites closes the level. The place, and the answer.
ENDLESS_SPEAKS = {"the least line when a rule goes on from what another has written": (0, []), "a shelter when a rule goes on from what another has written": (0, False),
                  "no dead end, judged by what another has written": (0, False), "a level below the opening load": (1, False), "a profile": (1, Q(0.7))}


def twelve_steps_twice():
    """A field of two steps with twelve next steps at each place, and a site for every step."""
    return m.Field({word: (1, {word}) for length in (1, 2) for word in product(range(12), repeat=length)})


# Questions about a count, which may stay unanswered in the words of Python for what is no finite number.
COUNTS = {
    "the breadth of the recursion": lambda n: twelve_steps_twice().sustained(2, n),
    "the breadth of the mask": lambda n: twelve_steps_twice().gate(2, n),
    "the breadth of the mask that is kept up": lambda n: twelve_steps_twice().gate(2, n, kept_up=True),
    "the breadth of the walks with a renewed level": lambda n: twelve_steps_twice().renewed_walks(1, n),
    "the level at which a graph has settled": m.telling_level,
    "the depth of a field": lambda n: m.field_of_graph({1: (1,)}, 1, n),
    "the length of the least line": lambda n: m.least_line(0, lambda opening: opening + 1, lambda closing: 0, 0, 5, n),
    "the heirs that are tried for the first carrier": lambda n: m.shown_heirs(0, 0, 3, 1, lambda heirs: heirs, 12, n),
    "the heirs that are tried for every generation": lambda n: m.sustained_heirs(0, 0, 3, 1, lambda heirs: heirs, 12, n),
    "the generations of a kin": lambda n: m.kin_accounts(0, (0, 1), 1, 1, n),
    "the heirs whose price does not depend on their number": lambda n: m.generation_price(3, lambda heirs: 1, n, 1),
    "the heirs that are tried where the line ends": lambda n: m.shown_heirs(0, 1, 1, 0, lambda heirs: heirs, 9, n),
    "the heirs that the last generation of a tree prepares": lambda n: m.kin_field(0, 0, 1, 0, lambda heirs: 1, 5, (1, n)),
    "the heirs behind a founder that does not fit": lambda n: m.kin_field(9, 0, 1, 0, lambda heirs: 1, 5, (1, n)),
    "the heirs that the first generation of a tree prepares": lambda n: m.kin_field(0, 0, 1, 0, lambda heirs: 1, 5, (n, 1)),
    "the new carriers that are prepared at once": m.batches_of_carriers()[4],
    "the length of one road": m.one_road,
    "the steps that two fields share": lambda n: [field.steps for field in m.forked_after(n, 2)],
    "the steps by which the second field is longer": lambda n: [field.steps for field in m.forked_after(2, n)],
    "the roads with a bridge each": lambda n: m.roads(n, one_bridge=False),
    "the roads behind one bridge": m.bridge_then_roads,
    "the heirs that have a single heir": m.wide_then_narrow,
    "the heirs of unequal reach": m.heirs_of_unequal_reach,
}
# Those of them that get no answer with a zero. A breadth and the heirs of a plan are at least one, somebody pays for new carriers that there are,
# and a search that may count nobody finds an heir who can be paid for.
AT_LEAST_ONE = {"the breadth of the recursion", "the breadth of the mask", "the breadth of the mask that is kept up", "the breadth of the walks with a renewed level",
                "the heirs that are tried for the first carrier", "the heirs that are tried for every generation", "the heirs whose price does not depend on their number",
                "the heirs that the last generation of a tree prepares", "the heirs behind a founder that does not fit", "the heirs that the first generation of a tree prepares",
                "the new carriers that are prepared at once"}


@check(3 * 260 + 3 * 23 + 1)
def what_is_no_finite_number_gets_no_answer():
    for name, (question, numbers, *_) in {**IN_MACHINE_NUMBERS, **SETTLED_EARLY}.items():
        for place, value in product(range(len(numbers)), (NO_NUMBER, ENDLESS, -ENDLESS)):
            changed = [*numbers[:place], value, *numbers[place + 1:]]
            if (place, value) == (ENDLESS_SPEAKS.get(name, (None,))[0], ENDLESS):
                need(question(*changed) == ENDLESS_SPEAKS[name][1], name, "from", changed, question(*changed))
            else:
                need(refused(lambda: question(*changed), (ValueError, OverflowError)), name, "is answered from", changed)
    for (name, question), value in product(COUNTS.items(), (NO_NUMBER, ENDLESS, -ENDLESS)):
        need(refused(lambda: question(value), (ValueError, OverflowError, TypeError)), name, "is answered from", value)
    need(not silent(), "functions that have got no load", silent())


# Places at which the number of a question is a passed share. Every other number may lie above one.
SHARES_AT = {
    "endless": (0,), "the resting load": (0,), "the carriers": (1,), "the latest closing load": (1,), "the bound": (1,), "the carriers of one Unit": (1,), "two kinds": (0, 1),
    "the heirs that are shown": (4,), "the heirs that are kept": (4,), "the tree of heirs": (1,), "the division": (0, 1), "the stricter division": (0, 1), "the books of a kin": (1, 2),
    "the end of an interval": (0,), "an interval without an end": (0,), "the verdict on four intervals": (2, 3), "the two settings": (2, 3), "the limit of the known model": (0,),
    "the three answers": (2,), "the carriers of a line whose first carrier does not fit": (0,), "two kinds of which the first ends the line": (0,),
    "the heirs that are shown behind a carrier that does not fit": (0,), "the heirs that are kept behind a carrier that does not fit": (0,),
    "the tree of a founder that does not fit": (0,), "a division in which every line can go on": (0, 1), "the stricter division when every line ends": (2,),
    "the books of a kin that has one carrier": (0, 1), "an interval of shares when the carrier fits no capacity": (0,), "a handover above the capacity": (0,), "a handover of nothing": (0,),
    "a handover of nothing to a successor that cannot open": (0,), "the bound for a line whose first carrier does not fit": (0,)}
# The place at which a question has a level that may be zero or less, since every history sustains such a level.
LEVELS = {"what is sustained": 3, "the words that hold a level": 2, "the closure number": 2, "the closure number of a single step": 0,
          "the closure number of an empty field": 0, "what is sustained in an empty field": 0}
# Places at which a zero gets no answer, because something would be divided by it or because it is a level that is declared or counted up to.
ABOVE_ZERO = {"the mask": (2,), "the mask that is kept up": (2,), "the separate ways": (2,), "the open steps": (2,), "the walks with a renewed level": (2,),
              "the steps with a renewed level": (1, 2), "the ceiling": (2,), "the terms of a stock": (2,), "a stock without a bearer": (0,), "the latest closing load": (1,),
              "the carriers of a whole load": (1,), "the carriers of one Unit": (5,)}
# Places at which a zero and those at which a two does not go with the other numbers. More would be passed than there is, an interval would begin
# with its greater value, the charge of taking over would be greater than the price of which it is a part, or a carrier would open above its capacity
# or close below its opening load.
NOT_WITH = {"the register and the books": ((0, 2, 3, 5), (3, 6)), "a handover": ((0,), (1,)), "the return of a bearer": ((0, 2, 3), (3, 5)),
            "the verdict on four intervals": ((1, 3, 5, 7), (0, 4, 7)), "the two settings": ((1, 3, 5, 7), (0, 4, 7)), "the stricter division": ((3,), (4,)),
            "the stricter division when every line ends": ((), (1,)), "the ceiling": ((0,), (1,)), "the least line": ((), (1,)),
            "a shelter when a rule goes on from what another has written": ((0,), (1,)), "no dead end, judged by what another has written": ((0,), (1,)),
            "no dead end": ((2,), (0,)), "a level below the opening load": ((1,), (0,))}
# The place at which a share of one gets no answer. What passes whole has no resting load and its carriers are counted in another way, or an
# interval would begin with its greater value.
NOT_WHOLE = {"the resting load": 0, "the carriers": 1, "the carriers of one Unit": 1, "the verdict on four intervals": 2, "the two settings": 2}


@check(81 + 260 * 5 + 40 * 3 + 23 * 3 + 1 + 1)
def number_outside_its_bounds_gets_no_answer():
    near = Q(1, 10 ** 40)
    for name, (question, numbers, *_) in {**IN_MACHINE_NUMBERS, **SETTLED_EARLY}.items():
        need(not refuses(answered(question, numbers)), name, "gets no answer from", numbers)
        no_zero, no_two = NOT_WITH.get(name, ((), ()))
        for place in range(len(numbers)):
            zero, two, *below = (answered(question, [*numbers[:place], number, *numbers[place + 1:]]) for number in (0, 2, -1, -near))
            share = place in SHARES_AT.get(name, ())
            need(refuses(zero) == (place in ABOVE_ZERO.get(name, ()) or place in no_zero), name, "with a zero at place", place, zero)
            need(refuses(two) == (share or place in no_two), name, "with a two at place", place, two)
            need(answered(question, [*numbers[:place], True, *numbers[place + 1:]]) == REFUSED, name, "with True in the place of number", place)
            for answer in below:
                need(answer == (zero if place == LEVELS.get(name) else REFUSED), name, "with less than zero at place", place, answer)
            for number in (1, 1 + near, 50) if share else ():
                answer = answered(question, [*numbers[:place], number, *numbers[place + 1:]])
                need(refuses(answer) == (number > 1 or place == NOT_WHOLE.get(name)), name, "with a share of", number, "at place", place, answer)
    for name, question in COUNTS.items():
        need(answered(question, [-1]) == REFUSED, name, "is answered from a count below zero")
        need(answered(question, [True]) == REFUSED, name, "is answered from True in the place of a count")
        need(refuses(answered(question, [0])) == (name in AT_LEAST_ONE), name, "with a count of zero")
    need(answered(m.weighted_bound, [(1, 1), (0, 0), (0, 0), (9, 9)]) == REFUSED, "carriers are counted although no kind has a price")
    need(not silent(), "functions that have got no load", silent())


@check(23 * (1 + 7 + 2) + 1 + 1)
def count_is_taken_however_it_is_written():
    for name, question in COUNTS.items():
        ten = told(question, [10])
        need(ten is not None and not isinstance(ten, str), name, "gets no answer from ten", ten)
        for written in ("10", "10.0", "20/2", Q(10), Decimal("10.0"), 10.0, FromElsewhere(10)):
            need(told(question, [written]) == ten, name, "is answered in another way from", type(written).__name__, written)
        for part in (Q(21, 2), "10.5"):
            need(told(question, [part]) == REFUSED, name, "is answered from", part)
    need(answered(m.kin_field, [0, 0, 1, 0, lambda heirs: heirs, 9, ()]) == REFUSED, "a plan without a generation")
    need(answered(m.best_from_profile, [[(2, Q(3, 2))]]) == REFUSED, "a closure number that is not whole")


@check(28 + 56 * 6 + 1)
def several_things_are_taken_from_a_tuple_or_a_list_and_from_no_other_form():
    walks = m.Field({("a",): (1, {"door"}), ("a", "b"): (1, {"key"})})
    in_order = [
        (lambda word: m.Field(OneStep(word, (1, {"door"}))), ("a",)), (lambda step: m.Field(OneStep(("a",), step)), (1, frozenset(["door"]))), (walks.next_words, ("a",)), (walks.holding, ("a",)), (walks.used, ("a", "b"), ("a",)),
        (walks.trajectory_potential, ("b",), ("a",)), (lambda start: walks.reservoir(1, start), ("a",)), (lambda start: walks.closure_number(1, start), ("a",)),
        (lambda start: walks.sustained(1, 1, start), ("a",)), (lambda start: walks.gate(1, 1, start), ("a",)), (m.best_from_profile, ((2, 3), (4, 1))),
        (lambda handovers: m.line_holding(0, 9, 0, handovers), ((3, 1, 2, 0), (4, 1, 2, 0))), (lambda stock: m.stock_terms(stock, 3), ((9, 0), (8, 1))),
        (m.unit_line_carriers, (4, 0, 5, 8), (1, 2, 9)), (m.kinds_endless, (0, 1), (5, 0), (9, 8)),
        (m.kinds_shelter, ((0, 1), (1, 0)), (4, 3), (2, 1), (1, 0), (5, 6)), (m.weighted_bound, (1, 2), (2, 1), (1, 2), (8, 9)),
        (lambda widths: m.kin_field(0, 0, 3, 1, linear, 9, widths), (3, 2)), (lambda shares: m.division_verdict(shares, 5, 9), (0, 1)),
        (lambda shares: m.division_endless_if_all_open(shares, 5, 5, 1, 9), (0, 1)), (lambda shares: m.kin_accounts(0, shares, 1, 1, 2), (0, 1)),
        (m.interval_verdict, (5, 6), (0, 1), (4, 5), (8, 9)), (m.opposite_settings, (5, 6), (0, 1), (4, 5), (8, 9)), (m.handover_answers, (3, 4, 0, 2, 9, True))]
    names = [  # their order says nothing
        (lambda sites: m.Field(OneStep(("a",), (1, sites))), ("door", "key")), (m.least_hitting_size, (("a",), ("a", "b"))),
        (lambda targets: m.field_of_graph({0: targets, 1: (0,), 2: (0,)}, 0, 2), (1, 2)), (lambda targets: m.surviving_nodes({0: targets, 1: (0,)}), (0, 1))]
    for n, (question, *things) in enumerate(in_order + names):
        right = told(question, things)
        need(not refuses(right), "question", n, "gets no answer from tuples")
        for form, put in FORMS.items():
            taken = form == "a list" or form == "a set" and n >= len(in_order)
            for place, changed in enumerate(put_into(put, things)):
                need(told(question, changed) == (right if taken else REFUSED), "question", n, "with its tuple", place, "in the form of", form)
    several = {"word", "start", "plan", "families", "profile", "handovers", "stock", "wear", "shares", "matrix", "weights", "widths", "case"}
    asked = {name for name, parts in TAKES.items() if parts & several and not name.split(".")[-1].startswith("_")}
    need(asked | {"interval_verdict", "opposite_settings", "surviving_nodes"} <= CALLED, "functions that take several things and are not asked", asked - CALLED)


@check(4 * (2 + 4))
def yes_and_no_are_taken_as_true_and_false_alone():
    walks = m.step_then_two_roads()
    for question in (lambda answer: walks.gate(3, 2, (), answer), lambda answer: walks.renewed_walks(3, 1, answer), lambda answer: m.roads(3, answer),
                     lambda answer: m.handover_answers((0, 4, 0, 1, 9, answer))):
        for answer in (True, False):
            need(not refuses(answered(question, [answer])), "no answer with", answer)
        for answer in (0, None, "no", ("on",)):
            need(answered(question, [answer]) == REFUSED, "taken for True or False", answer)


# What the other functions of the model use and no statement speaks of.
HELPERS = {"Field.next_words", "Field.holding", "Field.used", "Field.ends", "least_hitting_size"}


@check(2)
def examples_of_the_readme_give_the_answers_that_it_prints():
    blocks = re.findall(r"^```python\n(.*?)^```$", (HERE.parent / "README.md").read_text(encoding="utf-8"), re.DOTALL | re.MULTILINE)
    said, examples = StringIO(), doctest.DocTestParser().get_doctest("\n".join(blocks), {}, "README.md", None, 0)
    failed, tried = doctest.DocTestRunner().run(examples, out=said.write)
    need(tried == 16, "the number of the examples", tried)
    need(not failed, "an answer of the README", " ".join(said.getvalue().split("Failed example:")[-1].split()))


@check(4 + 31 * 5 + 183 * 2 + 111)
def map_of_statements_fits_the_paper_the_model_and_the_checks_that_ran():
    records = claims()["claims"]
    named = [claim["statement"] for claim in records if not claim["statement"].startswith("Section")]
    need(named == stated_in_the_paper() and len(named) > 20, "the statements of the paper", named)
    mapped = [name for claim in records for name in claim["checks"]]
    ran = [*RAN, CHECKS[-1].__name__]  # the last one is this, and it has not come to its end
    need(sorted(mapped) == sorted(ran), "the checks of the map and those that ran", (Counter(mapped) - Counter(ran)) + (Counter(ran) - Counter(mapped)))
    need("generation_price" not in RAN["heirs_kept_ready_for_ever_are_paid_in_every_generation"], "a call that only the model makes is counted")
    public = {name for name in TAKES if not name.split(".")[-1].startswith("_")}
    unnamed = public - {name for claim in records for name in claim["model"]}
    need(unnamed == HELPERS, "functions of the model that stand in no record, or helpers that stand in one", unnamed ^ HELPERS)
    for claim in records:
        for key in ("statement", "says", "covers", "leaves"):
            need(claim.get(key), claim.get("statement"), "says nothing under", key)
        called = [RAN[name] for name in claim["checks"] if name in RAN]
        for name in claim["model"]:
            need(part_of_the_model(name) is not None, "nothing in model.py has this name", name)
            need(not called or any(name in names for names in called), claim["statement"], "no check of it calls", name)
        for names in called:
            need(names & set(claim["model"]) if claim["model"] else not names, claim["statement"], "a check of it calls nothing that it names", names)
        need(bool(claim["checks"]) != (claim["statement"] == "Definition 4"), claim["statement"], "only Definition 4 has no check of its own")


def named_in_the_map():
    return [name for claim in claims()["claims"] for name in claim["checks"]]


def main(arguments, checks=CHECKS, named=named_in_the_map):
    """Run the checks. A run without any check has failed, and so has one that has lost a check that claims.json names, or that cannot read
    which checks it names."""
    if arguments not in ([], ["--first"], ["--list"]):
        print("usage: python verify.py [--first | --list]")
        return 2
    if "--list" in arguments:
        for function in checks:
            print(function.__name__)
        return 0
    green = 0
    for function in checks:
        try:
            made = function()
            if function.__name__ not in RAN:
                raise Mismatch("this check has not come to its end")
        except Exception as failure:
            word = "RED  " if isinstance(failure, Mismatch) else "CRASH"
            text = told_by(failure)
            print("%s %s | %s" % (word, function.__name__, text if len(text) <= 300 else text[:300] + " ..."))
            if "--first" in arguments:
                break
        else:
            green += 1
            print("ok   %s | comparisons %d" % (function.__name__, made))
    try:
        lost = ", ".join(sorted(set(named()) - {function.__name__ for function in checks}))
        trouble = lost and "named in claims.json and not among the checks: " + lost
    except Exception as failure:
        trouble = "claims.json does not say which checks there have to be: " + told_by(failure)
    if trouble:
        print(trouble, file=sys.stderr)
    print("checks: %d/%d" % (green, len(checks)))
    return 0 if green == len(checks) > 0 and not trouble else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
