"""Exact reference model for the paper "What an Ancestor Keeps".

Standard library only. Every load, holding, level, share and price is turned into the fraction that it is exactly, also when
a machine writes it as 0.1, before it is compared with another one or used. A rule that is handed over as a function gets
loads as fractions and a number of heirs as a whole number. So nothing is rounded outside such a rule, and what is no finite
number raises an error and gets no answer. There are two exceptions. A rule may write INFINITE for a closing load, which says
that no service fits, and a closure number may be INFINITE. An amount below zero gets no answer either, nor a share above
one, nor a zero by which something would have to be divided. A level has to be above zero where it is declared and where
ways that reach it are counted. Elsewhere a level that is asked for may be zero or less, since every history sustains such a
level, and a profile lists none below zero. A count is taken however it is written, as long as it is whole, and a breadth and
the heirs of a plan are at least one. True and False are no numbers. Several things stand in a tuple or a list, and names
whose order says nothing may stand in a set as well. Any other form raises an error, because Python would take a text apart
into its letters and a dict into its keys, a set has no order, and an iterator can be read only once. The parts that pass at
a handover stand in a dict under frozen sets of names.

Part A  a field of continuations, its two potentials and the gate
Part B  the accounts of a handover and the register of closed carriers
Part C  the boundary of a line, kinds of load, heirs, division, intervals
Part D  the examples that the paper uses to separate its notions
"""

import copy
from fractions import Fraction
from types import MappingProxyType

INFINITE = float("inf")


def _exact(number):
    """The fraction that this number is, in whole numbers of Python, because those of another package may wrap around.

    ValueError for True and False. For what is no finite number Python itself raises an error.
    """
    if isinstance(number, bool):
        raise ValueError("True and False are no numbers")
    number = Fraction(number)
    return Fraction(int(number.numerator), int(number.denominator))


def _amount(number):
    """The fraction that this amount is. ValueError for one below zero."""
    number = _exact(number)
    if number < 0:
        raise ValueError("no amount is below zero")
    return number


def _amounts(*numbers):
    return [*map(_amount, numbers)]


def _whole(number):
    """The count that this is. ValueError for what is not whole."""
    number = _amount(number)
    if number.denominator > 1:
        raise ValueError("a count is a whole number")
    return number.numerator


def _share(number):
    """The passed share that this is. ValueError for what does not lie between zero and one."""
    share = _amount(number)
    if share > 1:
        raise ValueError("a share lies between zero and one")
    return share


def _above_zero(number):
    """The number that this is, for one to divide by and for a level that is declared or counted up to. ValueError for zero."""
    number = _amount(number)
    if not number:
        raise ValueError("this number has to be above zero")
    return number


def _yes_or_no(answer):
    """True or False. ValueError for anything else, which Python would count as one of them."""
    if not isinstance(answer, bool):
        raise ValueError("the answer is True or False")
    return answer


def _listed(things):
    """These things in the order in which they stand in a tuple or a list. ValueError for any other form."""
    if not isinstance(things, (tuple, list)):
        raise ValueError("several things stand in a tuple or a list")
    return tuple(things)


def _names(names):
    """These names in a tuple. Their order says nothing, so they may stand in a set as well."""
    return tuple(names) if isinstance(names, (set, frozenset)) else _listed(names)


def _whole_breadth(breadth):
    """The whole number of at least one that this is, for a breadth and for the heirs of a plan. ValueError for any other."""
    breadth = _exact(breadth)
    if breadth < 1 or breadth.denominator > 1:
        raise ValueError("a breadth and the heirs of a plan are a whole number of at least one")
    return breadth.numerator


# --------------------------------------------------------------------------
# Part A. A field of continuations
# --------------------------------------------------------------------------

class Field:
    """A finite prefix-closed set of admitted words.

    steps maps every non-empty admitted word to a pair (holding, sites) that
    belongs to its last step. A word is a tuple of step names. One site stands in braces or in a tuple of one, also when its name is a
    tuple itself. The steps can only be read. A beginning that holds a level counts
    for it, whatever follows. A search may have to look at all that is there, and some call themselves again
    for every step or every site, so they are meant for small fields.
    """

    def __init__(self, steps):
        self.steps = {}
        for word, step in steps.items():
            holding, sites = _listed(step)
            word, holding, sites = _listed(word), _exact(holding), frozenset(_names(sites))
            if not word or holding < 0 or not sites:
                raise ValueError("a step has a name, a non-negative holding and at least one site")
            self.steps[word] = (holding, sites)
        self._next = {}
        for word in sorted(self.steps, key=lambda w: (len(w), repr(w))):
            if len(word) > 1 and word[:-1] not in self.steps:
                raise ValueError("the field is not prefix closed")
            self._next.setdefault(word[:-1], []).append(word)
        self.steps = MappingProxyType(self.steps)

    def _history(self, start):
        """The word behind which something is asked. ValueError for one that the field does not contain, since nothing is known behind it."""
        start = _listed(start)
        if start and start not in self.steps:
            raise ValueError("the field does not contain this history")
        return start

    def next_words(self, start=()):
        """The words of the field that are one step longer than start."""
        return list(self._next.get(self._history(start), []))

    def holding(self, word):
        """Holding gained along a word of the field."""
        word = self._history(word)
        return sum((self.steps[word[:n]][0] for n in range(1, len(word) + 1)), Fraction(0))

    def used(self, word, start=()):
        """Sites used along a word of the field behind its beginning start. ValueError if the word begins in another way."""
        word, start = self._history(word), _listed(start)
        if word[:len(start)] != start:
            raise ValueError("the word does not begin with this history")
        sites = frozenset()
        for n in range(len(start) + 1, len(word) + 1):
            sites |= self.steps[word[:n]][1]
        return sites

    def trajectory_potential(self, plan, start=()):
        """Holding collected behind start along a declared plan, until its first refused step."""
        word, total = self._history(start), Fraction(0)
        for step in _listed(plan):
            longer = word + (step,)
            if longer not in self.steps:
                break
            total += self.steps[longer][0]
            word = longer
        return total

    def ends(self):
        """Words of the field that admit no further step."""
        return sorted((word for word in ((), *self.steps) if word not in self._next), key=repr)

    def potentials(self):
        """The list of trajectory potentials, one for every maximal word."""
        return sorted(map(self.holding, self.ends()))

    def reservoir(self, level, start=()):
        """Words that go on from start, start included, each cut at the first moment at which it holds the level behind start."""
        found, stack, level = set(), [(self._history(start), Fraction(0))], _exact(level)
        while stack:
            word, total = stack.pop()
            if total >= level:
                found.add(word)
                continue
            for longer in self.next_words(word):
                stack.append((longer, total + self.steps[longer][0]))
        return found

    def support(self, level):
        """First steps through which a level above zero can be reached."""
        return {word[0] for word in self.reservoir(_above_zero(level))}

    def closure_number(self, level, start=()):
        """The least number of sites whose loss ends every continuation of start that reaches the level."""
        return least_hitting_size([self.used(word, start) for word in self.reservoir(level, start)])

    def disjoint_number(self, level):
        """The greatest number of continuations that reach a level above zero and share no site."""
        families = [self.used(word) for word in self.reservoir(_above_zero(level))]
        return _greatest_disjoint(sorted(set(families), key=lambda f: (len(f), repr(sorted(map(repr, f))))))

    def sustained(self, level, breadth, start=()):
        """Can the level be reached from start when up to breadth - 1 open steps are lost before every step.

        An error if the breadth is no whole number of at least one.
        """
        breadth = _whole_breadth(breadth)
        level, start = _exact(level), self._history(start)
        if level <= 0:
            return True
        good = 0
        for longer in self.next_words(start):
            if self.sustained(level - self.steps[longer][0], breadth, longer):
                good += 1
        return good >= breadth

    def gate(self, level, breadth, start=(), kept_up=False):
        """The mask of admitted next steps behind start at the declared level and breadth.

        The shown gate asks for the closure number of what is left of the level. With kept_up the sustained gate
        asks instead that the breadth can be sustained after the step. An error if the level or the breadth cannot be declared.
        """
        breadth, kept_up = _whole_breadth(breadth), _yes_or_no(kept_up)
        level = _above_zero(level)
        admitted = set()
        for longer in self.next_words(start):
            rest = level - self.steps[longer][0]
            if kept_up:
                passes = self.sustained(rest, breadth, longer)
            else:
                passes = self.closure_number(rest, longer) >= breadth
            if passes:
                admitted.add(longer[-1])
        return admitted

    def renewed_walks(self, level, breadth, kept_up=False):
        """Walks through the gate with the whole level declared again at every step, up to an empty mask."""
        ended, stack = set(), [()]
        while stack:
            word = stack.pop()
            mask = self.gate(level, breadth, word, kept_up)
            if not mask:
                ended.add(word)
            stack.extend(word + (step,) for step in mask)
        return ended


def _count_within(first, step, limit):
    """How many of first, first + step, first + 2 * step and so on are at most the limit, for a step above zero."""
    return max(0, 1 + (_amount(limit) - _amount(first)) // _above_zero(step))


def renewed_steps_bound(best, level, least_holding):
    """No walk through a gate with a renewed level takes more steps than this. It need not be reached.

    Every step has to hold at least least_holding, and this is above zero.
    """
    return _count_within(_above_zero(level), least_holding, best)


def least_hitting_size(families):
    """Size of a least set that meets every one of these sets of names, 0 if there are none, infinite if one of them is empty."""
    families = {frozenset(_names(family)) for family in _names(families)}
    if not families:
        return 0
    if frozenset() in families:
        return INFINITE
    size = 1
    while not _can_hit(families, size):
        size += 1
    return size


def _can_hit(families, size):
    if not families:
        return True
    if size == 0:
        return False
    pick = min(families, key=lambda f: (len(f), repr(sorted(map(repr, f)))))
    return any(_can_hit([f for f in families if site not in f], size - 1) for site in pick)


def _greatest_disjoint(families):
    if not families:
        return 0
    first, rest = families[0], families[1:]
    without = _greatest_disjoint(rest)
    taken = 1 + _greatest_disjoint([f for f in rest if not (f & first)])
    return max(without, taken)


def best_from_profile(profile):
    """The greatest listed level that something still reaches, read off pairs (level, closure number), and 0 if there is none.

    It is the best potential when some word of the field holds this potential and the list contains it.
    """
    profile = [(_amount(level), number if number == INFINITE else _whole(number)) for level, number in map(_listed, _listed(profile))]
    return max([level for level, number in profile if number >= 1], default=0)


def with_own_sites(field):
    """The same words, with sites that continuations beginning with different steps never share."""
    return Field({word: (holding, {(word[0], word[-1])}) for word, (holding, _) in field.steps.items()})


def field_of_graph(edges, start, depth, holding=lambda state: 1):
    """Walks of at most depth steps in a directed graph. A step holds what the state entered is worth, and this state is its site. A state without an entry in edges has no successors. ValueError for a start without one."""
    if start not in edges:
        raise ValueError("the graph does not contain this state")
    steps, layer = {}, [((), start)]
    for _ in range(_whole(depth)):
        following = []
        for word, state in layer:
            for target in _names(edges.get(state, ())):
                longer = word + (target,)
                steps[longer] = (holding(target), {target})
                following.append((longer, target))
        layer = following
    return Field(steps)


def telling_level(states):
    """A level at which the closure number of a finite graph has settled when every step holds one and uses the state that it enters."""
    return _whole(states) + 1


def strongest_level(field, ceiling):
    """The greatest whole level up to the ceiling at which the gate still admits a step, 0 if there is none, and the questions that this took.

    The range is halved with every question, and nothing but the masks is used.
    """
    low, high, queries = 0, _amount(ceiling) // 1, 0
    while low < high:
        middle = (low + high + 1) // 2
        queries += 1
        if field.gate(middle, 1):
            low = middle
        else:
            high = middle - 1
    return low, queries


def holding_ceiling(capacity, opening, floor):
    """No carrier that opens at this load within its capacity holds more, when every step is charged at least the floor times what it holds.

    The floor is above zero. A carrier that serves in whole steps can hold less than this. ValueError for an opening load above the capacity.
    """
    return _amount(_amount(capacity) - _amount(opening)) / _above_zero(floor)


# --------------------------------------------------------------------------
# Part B. The accounts of a handover
# --------------------------------------------------------------------------

class Refusal(Exception):
    """An entry that the register does not accept."""


def _joined(*books):
    """Several books of parts in one, without empty parts. It can only be read."""
    total = {}
    for book in books:
        for names, amount in book.items():
            if amount:
                total[names] = total.get(names, Fraction(0)) + amount
    return MappingProxyType(total)


def _sum(book):
    return sum(book.values(), Fraction(0))


class Ledger:
    """One line of service, its books and the register of closing statements.

    The load is kept in parts. A part is an amount with the set of the bearers that have carried it. So
    the books show what a returning bearer has carried before, and none of it is counted twice. The books are only read. Whoever
    wants to say how much of every part passes writes it into a dict of its own.

    carried     the parts on the carrier in service
    left        the parts that stayed behind and have not been brought back
    line_total  everything ever laid on the line, the first load included, entered once
    kept_total  everything kept at the handovers less everything brought back
    register    the closing statements, which are only read
    unclear     the former carriers of which it is not shown how much of the load they have carried
    """

    def __init__(self, capacities):
        self.capacities = {name: _amount(capacity) for name, capacity in capacities.items()}
        self.bearer, self.opened, self.carried, self.left, self.register = None, False, _joined(), _joined(), ()
        self.line_total = self.kept_total = Fraction(0)
        self.unclear = frozenset()

    @property
    def working(self):
        """The load of the carrier in service."""
        return _sum(self.carried)

    def account(self, bearer):
        """Everything that this bearer has carried so far. Refusal for one without a declared capacity."""
        self._capacity(bearer)
        return sum((amount for book in (self.carried, self.left)
                    for names, amount in book.items() if bearer in names), Fraction(0))

    def _in_service(self):
        if not self.opened:
            raise Refusal("the line has not been opened")

    def _capacity(self, bearer):
        if bearer not in self.capacities:
            raise Refusal("the bearer has no declared capacity")
        return _amount(self.capacities[bearer])

    def _admit(self, bearer, load):
        if load > self._capacity(bearer):
            raise Refusal("the load exceeds the capacity of the bearer")

    def open_first(self, bearer, load):
        if self.opened:
            raise Refusal("a line has one first carrier")
        load = _exact(load)
        if load < 0:
            raise Refusal("an account does not begin below zero")
        self._admit(bearer, load)
        self.bearer, self.opened, self.line_total = bearer, True, load
        self.carried = _joined({frozenset([bearer]): load})

    def charge(self, amount):
        self._in_service()
        amount = _exact(amount)
        if amount < 0:
            raise Refusal("a charge is not negative")
        self._admit(self.bearer, self.working + amount)
        self.carried = _joined(self.carried, {frozenset([self.bearer]): amount})
        self.line_total += amount

    def hand_over(self, successor, passed, takeover=0, outside=0):
        """Close the carrier in service and open the successor. Returns the closing statement.

        passed is a dict of amounts under the frozen sets of the bearers that have carried them. Or it is an
        amount. Then all parts that the successor has not carried pass in the same share, and only what goes
        beyond them is taken from the parts that it has carried. So the successor opens as high as any
        division of this amount allows. Unless the amount is zero or the whole load, it is not shown then which
        parts have passed. Every other bearer that has carried some parts of the divided load and not all of them
        is therefore refused from now on, also where nothing is passed to it, since the doubt would go on to the
        accounts of the others.

        A successor that has served before opens with all that it has carried. takeover is what the change
        itself costs. outside is what the successor brings from outside the line, and this contains what has
        been laid on it since it last closed here. Together they are the charge of taking over of the paper.
        """
        self._in_service()
        if successor in self.unclear:
            raise Refusal("an amount has passed without names, and how much of the load the successor has carried is not shown")
        closing, takeover, outside, unclear = self.working, _exact(takeover), _exact(outside), self.unclear
        if not isinstance(passed, (dict, MappingProxyType)):
            passed = _exact(passed)
            if not 0 <= passed <= closing:
                raise Refusal("the passed part is a part of the closing load")
            if 0 < passed < closing:
                unclear |= frozenset.union(*self.carried) - frozenset.intersection(*self.carried)
            fresh = _sum({names: amount for names, amount in self.carried.items() if successor not in names})
            again = max(passed - fresh, 0)
            passed = {names: amount * again / (closing - fresh) if successor in names else amount * (passed - again) / fresh
                      for names, amount in self.carried.items()}
        if not all(isinstance(names, frozenset) for names in passed):
            raise Refusal("a part is named by the frozen set under which the books keep it")
        passed = {names: _exact(amount) for names, amount in passed.items()}
        if not all(0 <= amount <= self.carried.get(names, 0) for names, amount in passed.items()):
            raise Refusal("only a part that the carrier bears can be passed")
        if takeover < 0 or outside < 0:
            raise Refusal("what is laid on the successor is not negative")
        kept = {names: amount - passed.get(names, 0) for names, amount in self.carried.items()}
        behind = _joined(self.left, kept)
        back = {names: amount for names, amount in behind.items() if successor in names}
        opening = _sum(passed) + _sum(back) + takeover + outside
        self._admit(successor, opening)
        statement = MappingProxyType({"bearer": self.bearer, "successor": successor, "closing": closing, "passed": _sum(passed),
                                      "kept": _sum(kept), "returned": _sum(back), "takeover": takeover, "outside": outside,
                                      "opening": opening})
        self.register += (statement,)
        self.left = _joined({names: amount for names, amount in behind.items() if successor not in names})
        self.carried = _joined(*({names | {successor}: amount} for names, amount in _joined(passed, back).items()),
                               {frozenset([successor]): takeover + outside})
        self.kept_total += _sum(kept) - _sum(back)
        self.line_total += takeover + outside
        self.unclear = unclear - {successor}
        self.bearer = successor
        return statement

    def trial(self, successor, passed, takeover=0, outside=0):
        """The closing statement that hand_over would enter, or its refusal. Nothing is entered.

        A handover in several kinds of load is first tried in the register of every kind. If one of them refuses, it is
        entered in none, and otherwise in every one before anything else is. No register knows of the others.
        """
        return copy.copy(self).hand_over(successor, passed, takeover, outside)

    def balanced(self):
        """Theorem 7(a) for these books."""
        return self.working == self.line_total - self.kept_total


def hand_over_in_every_kind(registers, successor, entries):
    """One handover of one line in several kinds of load, with one register for every kind.

    entries holds a tuple or a list for every register in turn, with what hand_over needs there besides the successor, that is
    the passed part and, where they are not zero, the charge of the change and what comes from outside.
    The handover is first tried in every register. If one of them refuses, this refusal is raised and nothing is entered
    anywhere. Otherwise it is entered in every one, and the closing statements are returned in the same order.
    """
    registers, entries = _listed(registers), [*map(_listed, _listed(entries))]
    if len({id(register) for register in registers}) != len(registers) or len(entries) != len(registers):
        raise ValueError("every kind of load needs one register and one entry of its own")
    if not all(1 <= len(entry) <= 3 for entry in entries):
        raise ValueError("an entry holds one, two or three things that hand_over takes")
    if len({register.bearer for register in registers}) != 1:
        raise Refusal("a line has one carrier in service, and it is the same in every one of its registers")
    for register, entry in zip(registers, entries):
        register.trial(successor, *entry)
    return [register.hand_over(successor, *entry) for register, entry in zip(registers, entries)]


def relief(kept, laid, returned=0):
    """By how much the working load falls at a handover.

    laid is everything that is laid on the successor when it takes over, a load from outside included.
    """
    return _amount(kept) - _amount(laid) - _amount(returned)


def line_holding(opening, last_closing, last_preparation, handovers):
    """Holding of a line when a unit of holding costs a unit of load.

    handovers lists (kept, preparation, laid, returned), one entry for each handover. As in relief, laid is
    everything that is laid on the successor when it takes over.
    """
    gain = sum((relief(kept, laid, returned) - _amount(preparation) for kept, preparation, laid, returned in map(_listed, _listed(handovers))), Fraction(0))
    return _amount(last_closing) - _amount(opening) - _amount(last_preparation) + gain


def stock_terms(stock, floor):
    """No order of service gives more terms than this when every term costs at least the floor, which is above zero.

    It is reached when every term costs exactly the floor and a handover adds nothing to the account of the successor.
    stock lists the pairs (capacity, load already on the account).
    """
    floor = _above_zero(floor)
    return sum(_count_within(_amount(load) + floor, floor, capacity) for capacity, load in map(_listed, _listed(stock)))


# --------------------------------------------------------------------------
# Part C. The boundary of a line
#
# As in Sections 7 and 9 of the paper, the rules least_closing, passing and preparation do not decrease. This is not tested, and
# for other rules the answers mean nothing. Where no service fits, least_closing answers INFINITE or a load above the capacity. It
# writes the whole closing load, so a load below the opening load raises an error, and so does a passed part above the closing load.
# --------------------------------------------------------------------------

def _closing(least_closing, opening):
    """What this rule writes for an opening load, as a fraction, or INFINITE if no service fits. ValueError for less than the opening load."""
    closing = least_closing(opening)
    if closing == INFINITE:
        return closing
    closing = _amount(closing)
    if closing < opening:
        raise ValueError("no carrier closes below its opening load")
    return closing


def _passed(passing, closing):
    """What this rule passes at a closing load, as a fraction. ValueError for more than this load."""
    passed = _amount(passing(closing))
    if passed > closing:
        raise ValueError("no more can pass than the closing load")
    return passed


def least_line(opening, least_closing, passing, takeover, capacity, limit):
    """Closing loads of the line in which every carrier closes as low as its rule allows.

    The list ends with the last carrier that can close within capacity, whether or not anybody can follow it, and it ends
    sooner if it has reached the limit, which is a number of carriers.
    """
    closings, (opening, takeover, capacity) = [], _amounts(opening, takeover, capacity)
    for _ in range(_whole(limit)):
        closing = _closing(least_closing, opening)
        if closing > capacity:
            break
        closings.append(closing)
        opening = _passed(passing, closing) + takeover
    return closings


def is_shelter(level, opening, least_closing, passing, takeover, capacity):
    """Whether this level is a shelter for a line from the given opening.

    It is not below this opening. A carrier that opens at a shelter can close within capacity and need not leave more than the
    shelter to its successor.
    So the least line never opens above it. A line may stay below a level that is no shelter.
    """
    level, opening, takeover, capacity = _amounts(level, opening, takeover, capacity)
    closing = _closing(least_closing, level)
    if level < opening or closing > capacity:
        return False
    return _passed(passing, closing) + takeover <= level


def no_dead_end(least_closing, passing, takeover, capacity):
    """Whether every carrier that closes within capacity has a successor that can hand over in its turn, once the first carrier fits.

    Only the full load is tried. This is enough because the rules do not decrease.
    """
    takeover, capacity = _amounts(takeover, capacity)
    return _closing(least_closing, _passed(passing, capacity) + takeover) <= capacity


def generation_price(service, preparation, heirs, takeover):
    """What one generation adds to the line when it keeps the given number of heirs ready."""
    return _amount(service) + _amount(preparation(_whole_breadth(heirs))) + _amount(takeover)


def share_line_endless(share, price, capacity):
    """Whether a line can go on for ever with a constant passed share and a constant price, once its first carrier fits."""
    share, (price, capacity) = _share(share), _amounts(price, capacity)
    return price <= (1 - share) * capacity


def resting_load(share, price):
    """The closing load that reproduces itself from one carrier to the next, for a share below one."""
    return _amount(price) / _above_zero(1 - _share(share))


def share_line_carriers(first_closing, share, price, capacity):
    """Exact number of carriers of the least line when a share below one is passed. They are counted one by one, which takes long for a share close to one."""
    share, (closing, price, capacity) = _share(share), _amounts(first_closing, price, capacity)
    if closing > capacity:
        return 0
    if share_line_endless(share, price, capacity):
        return INFINITE
    limit = resting_load(share, price)
    ratio = (limit - capacity) / (limit - closing)
    count, power = 1, share
    while power >= ratio:
        count += 1
        power *= share
    return count


def latest_closing(least, share, price, capacity):
    """The greatest closing load that lets a new successor complete its term, for a share above zero and one capacity for both carriers.

    least is the least load at which the carrier in service can close. None if no closing load will do.
    """
    share, (least, price, capacity) = _above_zero(_share(share)), _amounts(least, price, capacity)
    last = min(capacity, (capacity - price) / share)
    return last if least <= last else None


def whole_line_carriers(first_closing, price, capacity):
    """Exact number of carriers of the least line when the whole load is passed and the price is above zero."""
    return _count_within(first_closing, price, capacity)


def share_line_bound(first_closing, share, price, capacity):
    """A bound on the number of carriers of any line. It is 0 if the first carrier does not fit, and infinite for every other line that is not above the boundary."""
    share, (first_closing, price, capacity) = _share(share), _amounts(first_closing, price, capacity)
    if first_closing > capacity:
        return 0
    if share_line_endless(share, price, capacity):
        return INFINITE
    return _count_within(first_closing, price - (1 - share) * capacity, capacity)


def unit_line_carriers(wear, burden):
    """Exact number of carriers of the least line of one Unit.

    wear    first closing load, passed share below one, price and capacity of what the carriers wear
    burden  first closing load, price above zero and capacity of the burden of the Unit, which passes whole
    """
    return min(share_line_carriers(*_listed(wear)), whole_line_carriers(*_listed(burden)))


def kinds_endless(shares, prices, capacities):
    """Whether every line can go on when each kind of load has its own share, least price and capacity.

    One service charges the least prices of all kinds at once, and the first carrier fits. ValueError if the lists are not of one length, also where a single kind would settle the answer, and if there is no kind, here and in the next two functions.
    """
    kinds = [(_share(a), *_amounts(c, k)) for a, c, k in zip(*map(_listed, (shares, prices, capacities)), strict=True)]
    if not kinds:
        raise ValueError("a line has at least one kind of load")
    return all(share_line_endless(a, c, k) for a, c, k in kinds)


def kinds_shelter(matrix, level, first, prices, capacities):
    """Whether these closing loads are a shelter for a line of mixing kinds with the given first closing loads.

    They are not below these, they fit into the capacities, and the least closing loads that follow on them are not above
    them. Row i of the matrix says how much of every kind goes into kind i. No entry is below zero, so the least line never closes above them. An entry may lie above one, since a
    load of one kind can add more than itself to another kind. A line may stay below loads that are no shelter.
    """
    first, level, capacities = (_amounts(*_listed(loads)) for loads in (first, level, capacities))
    after = [sum((_amount(a) * s for a, s in zip(_listed(row), level, strict=True)), _amount(c)) for row, c in zip(_listed(matrix), _listed(prices), strict=True)]
    kinds = [*zip(first, level, capacities, after, strict=True)]
    if not kinds:
        raise ValueError("a line has at least one kind of load")
    return all(z <= s <= k and t <= s for z, s, k, t in kinds)


def weighted_bound(weights, first, prices, capacities):
    """A bound on the carriers when kinds of load mix and the weighted total never shrinks in passing.

    Every generation adds at least the prices, and their weighted total is above zero. The weights are not negative.
    """
    top, now, step = (sum(_amount(v) * _amount(amount) for v, amount in zip(_listed(weights), _listed(amounts), strict=True))
                      for amounts in (capacities, first, prices))
    return _count_within(now, step, top)


def _first_carrier_fits(opening, service, preparation, heirs, capacity):
    """Whether a carrier with this opening load can serve and prepare this many heirs within its capacity."""
    return _amount(opening) + _amount(service) + _amount(preparation(heirs)) <= _amount(capacity)


def _most_heirs(affordable, ceiling):
    """The greatest affordable number of heirs. More heirs never cost less, so the search stops at the first refusal.

    It asks about one heir more than the ceiling, because only this refusal shows that the ceiling is itself the answer.
    Raises ValueError when more heirs than the ceiling of the search are affordable.
    """
    for heirs in range(1, _whole(ceiling) + 2):
        if not affordable(heirs):
            return heirs - 1
    raise ValueError("more heirs are affordable than the search may count")


def shown_heirs(opening, share, service, takeover, preparation, capacity, ceiling=1000):
    """The greatest breadth that some plan shows at every level. ValueError if it lies above the ceiling of the search."""
    opening = _amount(opening)
    goes_on = share_line_endless(share, generation_price(service, preparation, 1, takeover), capacity)
    return _most_heirs(lambda heirs: goes_on and _first_carrier_fits(opening, service, preparation, heirs, capacity), ceiling)


def sustained_heirs(opening, share, service, takeover, preparation, capacity, ceiling=1000):
    """The greatest number of heirs of whom some plan can lose all but one at every handover for ever.

    ValueError if it lies above the ceiling of the search.
    """
    share, takeover = _share(share), _amount(takeover)
    return _most_heirs(
        lambda heirs: _first_carrier_fits(opening, service, preparation, heirs, capacity)
        and share_line_endless(share, generation_price(service, preparation, heirs, takeover), capacity), ceiling)


def kin_field(opening, share, service, takeover, preparation, capacity, widths):
    """The tree of heirs when the carriers of generation k prepare widths[k] heirs, at least one. ValueError for any other plan and for an empty one.

    A handover is admitted when the heir can serve and prepare its own heirs.
    One handover is one unit of holding. The sites are the heirs themselves. The heirs that the last generation of the
    list prepares are paid for and do not stand in the tree.
    """
    share, (takeover, capacity), widths = _share(share), _amounts(takeover, capacity), [*map(_whole_breadth, _listed(widths))]
    if not widths:
        raise ValueError("a plan has at least one generation")
    price = [_amount(service) + _amount(preparation(width)) for width in widths]
    closing = _amount(opening) + price[0]
    steps = {}
    layer = [((), closing)] if closing <= capacity else []
    for generation in range(1, len(widths)):
        following = []
        for word, load in layer:
            after = share * load + takeover + price[generation]
            if after > capacity:
                continue
            for name in range(1, widths[generation - 1] + 1):
                longer = word + (name,)
                steps[longer] = (1, {longer})
                following.append((longer, after))
        layer = following
    return Field(steps)


def division_verdict(shares, price, capacity):
    """What a kin can do when every heir takes over a fixed share and the first carrier fits.

    An heir that cannot open or cannot close within capacity ends its own line and no other.
    """
    shares = [*map(_share, _listed(shares))]
    if share_line_endless(max(shares), price, capacity):
        return "every line can go on"
    if share_line_endless(min(shares), price, capacity):
        return "some lines can go on"
    return "every line ends"


def division_endless_if_all_open(shares, first_closing, price, takeover, capacity):
    """Whether some line is endless when a handover takes place only if each of its heirs can open.

    first_closing is the least closing load of the first carrier. takeover is a part of the price. ValueError for a greater one.
    """
    shares, (first_closing, price, takeover, capacity) = [*map(_share, _listed(shares))], _amounts(first_closing, price, takeover, capacity)
    if takeover > price:
        raise ValueError("the charge of taking over is a part of the price")
    lightest, heaviest = min(shares), max(shares)
    if first_closing > capacity or not share_line_endless(lightest, price, capacity):
        return False
    # where nothing is charged no closing load rises above the first, also where everything is passed and no load rests
    return heaviest * max(first_closing, price and resting_load(lightest, price)) + takeover <= capacity


def kin_accounts(opening, shares, own, takeover, generations):
    """Totals of a kin after a number of generations. Every carrier adds its own charge and passes the same shares of its closing load.

    An heir opens with its share and the charge of taking over.

    Shares that add up to at most one are read as a division that passes no part twice. A greater sum copies parts of the load,
    and nothing is kept.
    Returns what was ever laid on the kin, what closed carriers keep and what open carriers bear. Every heir is followed by itself, so
    the time grows with their number.
    """
    shares, (opening, own, takeover) = [*map(_share, _listed(shares))], _amounts(opening, own, takeover)
    laid, kept, loads = opening, Fraction(0), [opening]
    for _ in range(_whole(generations)):
        following = []
        for load in loads:
            closing = load + own
            laid += own + len(shares) * takeover
            kept += max(closing - sum(share * closing for share in shares), 0)
            following.extend(share * closing + takeover for share in shares)
        loads = following
    return laid, kept, sum(loads)


def _least_first(closing, share, price, capacity):
    """The same intervals in fractions. ValueError if one of them begins with its greater value."""
    intervals = [_amounts(*_listed(closing)), [*map(_share, _listed(share))], _amounts(*_listed(price)), _amounts(*_listed(capacity))]
    if any(low > high for low, high in intervals):
        raise ValueError("an interval has to begin with its least value")
    return intervals


def interval_verdict(closing, share, price, capacity):
    """The boundary when closing load, share, price and capacity are only known to lie in intervals, each given with its least value first.

    ValueError if one of them begins with the greater value, here and in the next function.

    closing is the least load at which the next carrier can close. It contains the service of this carrier, which is a part of
    the price, so it may lie between two numbers as well. What is known exactly is given twice. The answer is about a line that goes
    on with this carrier. If the lesser of the two loads fits no capacity, there is no such line, share_line_bound is 0, and another
    successor may still fit. Only a carrier that fits the least capacity with the greater one can be told that its line goes on
    whatever values occur.
    """
    closing, share, price, capacity = _least_first(closing, share, price, capacity)
    if closing[0] > capacity[1] or price[0] > (1 - share[0]) * capacity[1]:
        return "ends"
    if closing[1] <= capacity[0] and price[1] <= (1 - share[1]) * capacity[0]:
        return "endless"
    return "undecided"


def opposite_settings(closing, share, price, capacity):
    """Two settings from the same intervals. When the verdict is undecided, a line can go on at the first and ends at the second.

    When the verdict is that the line ends, share_line_bound at the first setting bounds the carriers whatever values occur.
    """
    closing, share, price, capacity = _least_first(closing, share, price, capacity)
    return (closing[0], share[0], price[0], capacity[1]), (closing[1], share[1], price[1], capacity[0])


def surviving_nodes(edges):
    """Delete dead ends until none is left. What survives can go on for ever. edges names the successors of every node in a list, a tuple or a set. A successor that is no node itself is a dead end."""
    alive = set(edges)
    changed = True
    while changed:
        changed = False
        for node in sorted(alive, key=repr):
            if not any(target in alive for target in _names(edges[node])):
                alive.discard(node)
                changed = True
    return alive


def division_model_limit(share):
    """The greatest damage rate at which the lineage of the followed daughter of an undamaged founder is endless.

    The model is that of Chao (2010), with a share between zero and one.

    There a cell with the opening load f closes at 1 - sqrt((1 - f)^2 - 2 rate), where rate is the damage
    rate of a lifetime, and the followed daughter opens at the passed share of the closing load.
    """
    share = _share(share)
    return (1 - share) / (2 * (1 + share))


# --------------------------------------------------------------------------
# Part D. The examples that separate the notions
# --------------------------------------------------------------------------

def forked_after(shared_steps, gap):
    """Two fields that agree on the first steps. The first field ends there, and the second goes on for a number of steps."""
    shared_steps, gap, fields = _whole(shared_steps), _whole(gap), []
    for further in (0, gap):
        word, steps = (), {}
        for n in range(shared_steps + further):
            word += ("step",)
            steps[word] = (1, {n})
        fields.append(Field(steps))
    return fields


def roads(count, one_bridge):
    """A number of roads of two steps. Their second step is one bridge, or a bridge for each."""
    steps, one_bridge = {}, _yes_or_no(one_bridge)
    for road in range(1, _whole(count) + 1):
        steps[(road,)] = (1, {("road", road)})
        steps[(road, "over")] = (1, {"bridge"} if one_bridge else {("bridge", road)})
    return Field(steps)


def roads_with_dead_end():
    """Two separate roads of two steps, and the same roads with a short dead end beside the first."""
    plain = roads(2, one_bridge=False)
    steps = dict(plain.steps)
    steps[(1, "aside")] = (Fraction(1, 2), {("aside", 1)})
    return plain, Field(steps)


def one_road(length):
    """One road on which every step holds one and has a site of its own."""
    word, steps = (), {}
    for n in range(_whole(length)):
        word += (n,)
        steps[word] = (1, {n})
    return Field(steps)


def three_in_order():
    """At most two of the states 1, 2, 3, entered in this order."""
    return field_of_graph({0: (1, 2, 3), 1: (2, 3), 2: (3,)}, 0, 2)


def bridge_then_roads(count):
    """One bridge first, then a number of separate roads."""
    steps = {("over",): (1, {"bridge"})}
    for road in range(1, _whole(count) + 1):
        steps[("over", road)] = (1, {("road", road)})
    return Field(steps)


def step_then_two_roads():
    """One step that leads to two separate roads of two steps."""
    steps = {("on",): (1, {"on"})}
    for road in (1, 2):
        steps[("on", road)] = (1, {("road", road)})
        steps[("on", road, "end")] = (1, {("end", road)})
    return Field(steps)


def one_door_two_names():
    """Two first steps that use the same site."""
    return Field({("left",): (1, {"door"}), ("right",): (1, {"door"})})


def wide_then_narrow(count):
    """Many heirs, each of whom has a single heir."""
    steps = {}
    for heir in range(1, _whole(count) + 1):
        steps[(heir,)] = (1, {heir})
        steps[(heir, "only")] = (1, {(heir, "only")})
    return Field(steps)


def mirrored_pair():
    """Two fields with one mask at level 3 whose strongest first steps are opposite."""
    fields = []
    for left, right in ((5, 3), (3, 5)):
        steps = {}
        for name, length in (("left", left), ("right", right)):
            word = ()
            for n in range(length):
                word += (name,)
                steps[word] = (1, {(name, n)})
        fields.append(Field(steps))
    return fields


def entrances_to_two_roads():
    """Two fields. The left and the right road hold 5 and 3, or 3 and 5, each in one step behind two entrances that hold 1 and 3.

    An entrance is named by its road and by what it holds. Both entrances to a road lead to the same step and the same site.
    """
    fields = []
    for left, right in ((5, 3), (3, 5)):
        steps = {}
        for road, length in (("left", left), ("right", right)):
            for entrance in (1, 3):
                steps[((road, entrance),)] = (entrance, {(road, entrance)})
                steps[((road, entrance), road)] = (length, {road})
        fields.append(Field(steps))
    return fields


def one_strong_many_middle():
    """The first step 'strong' opens one road of ten steps in all. The first step 'middle' opens six roads of five steps in all."""
    steps = {("strong",): (1, {"strong"}), ("middle",): (1, {"middle"})}
    word = ("strong",)
    for n in range(1, 10):
        word += (n,)
        steps[word] = (1, {("strong", n)})
    for road in range(1, 7):
        word = ("middle",)
        for n in range(1, 5):
            word += (road,)
            steps[word] = (1, {("middle", road, n)})
    return Field(steps)


def heirs_of_unequal_reach(count):
    """Heir i heads a line of exactly i carriers."""
    steps = {}
    for heir in range(1, _whole(count) + 1):
        word = ()
        for n in range(heir):
            word += (heir,)
            steps[word] = (1, {(heir, n)})
    return Field(steps)


def jump_rule():
    """Capacity 2, a unit of service, and a passed part that jumps at the full load."""
    def least_closing(opening):
        return _amount(opening) + 1

    def passing(closing):
        closing = _amount(closing)
        return closing if closing >= 2 else closing / 2

    return least_closing, passing, Fraction(0), Fraction(2)


def rational_rule():
    """Capacity 2, everything is passed, for rational loads only. Below the root of two the least closing load lies higher, and above it no service fits."""
    def least_closing(opening):
        opening = _amount(opening)
        return (2 * opening + 2) / (opening + 2) if opening * opening < 2 else INFINITE

    return least_closing, _amount, Fraction(0), Fraction(2)


def late_handover_rule():
    """Capacity 10, a service of 3. Nothing is passed at closing loads up to 6, everything above."""
    def least_closing(opening):
        return _amount(opening) + 3

    def passing(closing):
        closing = _amount(closing)
        return closing if closing > 6 else 0

    return least_closing, passing, Fraction(1), Fraction(10)


def dear_line():
    """Share, price and capacity of a line above the boundary. The whole price is service."""
    return Fraction(9, 10), Fraction(21, 20), Fraction(10)


def batches_of_carriers():
    """Share, service, charge of taking over, capacity, and a cost at which three new carriers are as dear as two.

    A carrier that is left over waits for the next handover at no further cost.
    """
    return Fraction(1, 3), 3, 1, 12, lambda count: 1 if _whole_breadth(count) == 1 else 5


def handover_cases():
    """Eight handovers, each with its opening load, own charge, share, charge of taking over and capacity, and whether the witness is carried."""
    third, much = Fraction(1, 3), Fraction(3, 5)
    return [
        (0, 4, third, 1, 12, True), (0, 4, third, 1, 12, False),
        (0, 2, third, 3, 12, True), (0, 2, third, 3, 12, False),
        (0, 4, much, 1, 10, True), (0, 4, much, 1, 10, False),
        (0, 4, 1, 1, 10, True), (0, 4, 1, 1, 10, False),
    ]


def handover_answers(case):
    """Does the working load fall, can the line go on for ever, is the witness carried. The own charge of the case is the least one, for
    every later carrier too.

    None if there is no such handover, because a carrier would close or open above its capacity.
    """
    opening, own, share, takeover, capacity, carried = _listed(case)
    share, (opening, own, takeover, capacity) = _share(share), _amounts(opening, own, takeover, capacity)
    closing = opening + own
    falls = relief(closing - share * closing, takeover)
    if max(closing, closing - falls) > capacity:
        return None
    return falls > 0, share_line_endless(share, own + takeover, capacity), _yes_or_no(carried)
