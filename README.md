# What an Ancestor Keeps

Load handed from carrier to carrier, and two potentials of a field of continuations.

Maksim Barziankou (MxBv) · The Urgrund Laboratheory  
Navigational Cybernetics 2.5 · Version 0.2 · Poznań · December 2026  
research@petronus.eu  

Version 0.1 of 30 December 2026 was published too early. This version replaces it. Please read and cite this one.

![One solid human figure stands at the centre. Around it run three rings woven of translucent figures who hold on to one another. The first ring is the brightest, and the last almost dissolves into the dark.](cover.png)

This is one work of the Navigational Cybernetics 2.5 corpus. It takes its premises from the Axiomatic Core NC2.5 v2.1, DOI 10.17605/OSF.IO/NHTC5. It is also published at [petronus.eu](https://petronus.eu/blog/what-an-ancestor-keeps/).

It is continued by *Name the Level and the Price of Forever*, which asks how anybody can know that such a line never ends, and how many answers it costs to find out. That work is published on [GitHub](https://github.com/petronushowcore-mx/Name-the-Level) and at [petronus.eu](https://petronus.eu/blog/name-the-level/).

The paper divides the load of a closing carrier into a part that its successor takes over and a part that the former carrier keeps, and follows what this division does to a line of carriers. It keeps apart two potentials of a field of admissible continuations, that of one trajectory and that of the whole bundle, and shows where one stock pays for both.

### New in version 0.2

- Theorem 10(c) now says which numbers loads are. An endless least line has a shelter level when loads are real numbers and both rules are continuous from the left everywhere, or when loads are counted in whole units. Over the rational numbers this can fail, and the proof gives an example. The first version did not say that loads are real numbers. The Lean file now proves both cases and both examples without a shelter.
- Section 13 says that a handover in several kinds of load is entered in every register or in none, and the model has a function for it. It also says what the sustained gate answers where its recursion does not settle a step, and when an answer about whole tails is settled. Its instructions name cases that the first version left out, among them a load from outside that nobody has measured, a successor that fits only from an opening lower than the entered one, a part that is exchanged in the middle of a term, and rules that decrease somewhere, for which Theorem 10 says nothing.
- Theorems 11, 13 and 18 no longer ask for a least price above zero. Their proofs never used it.
- Some sentences around the theorems said more than the theorems. They now carry their conditions.
- The abstract says that the burden of a Unit passes whole by the premises of the paper, and its sentence on a gate with a renewed level now asks for a first step. The text after Theorem 8 says which lines are compared there.
- The model refuses what it used to misread without a word. It takes several numbers or names from a tuple or a list, and names whose order says nothing from a set as well. It no longer takes a text apart into its letters. Its books can only be read, a rule may not write a closing load below the opening load, and True is no number.

## Contents

| Path | What it is |
|---|---|
| `what-an-ancestor-keeps.md` | The paper with its proofs and its limits. |
| `What-an-Ancestor-Keeps.html` | The same paper as one self-contained page with its formulas set. |
| `harness/model.py` | The executable model in exact rational arithmetic. |
| `harness/verify.py` | The checks. Almost every one compares a statement with an independent computation from the definitions, or a rule with cases that it has to accept and to refuse. Some read the paper as well, that is its tables, several of its printed examples and its headings, and one runs the examples below. So whoever rewords one of these printed examples has to change its words in this file too, and in `mutations.py` where a break quotes them. Six test the runners themselves. Every check declares how many comparisons it makes. |
| `harness/mutations.py` | The breaks. Each changes the package in one way, confirms that the check named for the break is the first to fail, and that it fails by a comparison and not by a crash. Most of them falsify a stated fact in the model or in the paper. Some take away a guard of the checks themselves, such as the count of their comparisons. Up to 300 characters of the failed comparison are printed. |
| `harness/claims.json` | The map from the definitions and statements of the paper to the functions and the checks, with what each enumeration covers and what it leaves open. |
| `lean/AncestorKeeps.lean` | The kernels of the proofs in Lean 4 with Mathlib. |
| `REPRODUCE.json` | One pair of versions with which the package was run in full, and the one command that repeats the checks. |
| `LICENSE.md` | The licences of the text, of the cover and of the code. |
| `SHA256SUMS` | The SHA-256 of every file above and of the cover. |
| `PETRONUS-Research-public-key.asc` | The public key of PETRONUS Research. |

These commands check the files against the sums and the signatures.

```sh
gpg --import PETRONUS-Research-public-key.asc
gpg --verify SHA256SUMS.sig SHA256SUMS
sha256sum -c SHA256SUMS
ots verify SHA256SUMS.ots
```

The paper and its HTML rendering also carry detached signatures of their own. The primary fingerprint of the signing key is `9E80 3F80 37EE 98E5 846C E38B 0C7F 9CBB 6D54 185D`. The file `.gitattributes` keeps every file byte for byte on checkout, so the signatures verify on any platform.

## Running it

The code is written for CPython 3.10 or later and was run with 3.12 and 3.14. It needs nothing outside the standard library. From the folder `harness`

```
python verify.py
python mutations.py
```

The first command prints one line for every check and ends with the number of checks that passed. The second makes sure that the first one passes, then runs it on edited copies in temporary folders, and takes longer. Both end with exit code 0 when everything is as stated.

The Lean file was compiled with Lean 4.36.0-rc2 and Mathlib at commit 9d581dff. It ends with a list of the axioms that each main theorem uses.

## Questions that it answers

The model can be asked about a plan or a line of one's own. It measures nothing. The numbers come from whoever has measured them, and all loads, prices and capacities of one question are given in the same unit. A share is given as a number between zero and one. A decimal is given as a fraction or as a string, because a machine rounds 0.9 before the model sees it. The lines below are typed from the folder `harness`, and `verify.py` runs them and compares the answers.

```python
>>> from fractions import Fraction
>>> import model
```

How many losses stop a plan? Every step has a name, a holding and the set of things that it depends on. Three suppliers look like three ways to the end. Two of them deliver through one warehouse, so two losses are enough.

```python
>>> plan = model.Field({
...     ("A",): (1, {"A"}), ("A", "delivery"): (1, {"warehouse"}),
...     ("B",): (1, {"B"}), ("B", "delivery"): (1, {"warehouse"}),
...     ("C",): (1, {"C"}), ("C", "delivery"): (1, {"van"})})
>>> len(plan.potentials()), plan.closure_number(2)
(3, 2)
```

After which first step is there still a way to the end, and after which are there two that no single loss closes?

```python
>>> plan = model.Field({
...     ("quick",): (1, {"quick"}), ("quick", "end"): (1, {"key"}),
...     ("careful",): (1, {"careful"}), ("careful", "end"): (1, {"key"}), ("careful", "other end"): (1, {"second key"})})
>>> sorted(plan.gate(2, 1)), sorted(plan.gate(2, 2))
(['careful', 'quick'], ['careful'])
```

What does a change of carrier leave behind? The old carrier has been charged 6 and passes 3, and the change costs 1. So the new one opens at 4, and 3 stay with the old one.

```python
>>> books = model.Ledger({"old": 10, "new": 10})
>>> books.open_first("old", 0)
>>> books.charge(6)
>>> said = books.hand_over("new", passed=3, takeover=1)
>>> int(said["opening"]), int(said["kept"]), books.balanced()
(4, 3, True)
```

How many carriers can a line have? The capacity is 10, half of the load is passed, and the first carrier closes at 5. A generation that costs 5 can be repeated without end. At 5.1 the fifth carrier is the last, and at 6 the second.

```python
>>> [model.share_line_carriers(5, Fraction(1, 2), price, 10) for price in (5, Fraction("5.1"), 6)]
[inf, 5, 2]
```

How many heirs can the first carrier show, and how many can be kept ready for ever? The capacity is 12, a third of the load is passed, service costs 3, the change 1 and every heir 1.

```python
>>> model.shown_heirs(0, Fraction(1, 3), 3, 1, lambda heirs: heirs, 12)
9
>>> model.sustained_heirs(0, Fraction(1, 3), 3, 1, lambda heirs: heirs, 12)
4
```

What can be said when the price and the capacity are only known to lie between two numbers? The next carrier opens at 1 and passes half of its load. The whole price is service, so the load at which this carrier can close lies between two numbers as well.

```python
>>> half, capacity = (Fraction(1, 2), Fraction(1, 2)), (10, 11)
>>> [model.interval_verdict((1 + low, 1 + high), half, (low, high), capacity) for low, high in ((4, 5), (5, 6), (6, 7))]
['endless', 'undecided', 'ends']
```

## What a green run says

A finite enumeration can refute a statement. It does not prove one. And a change of the code that shows itself only outside the ranges given in `claims.json` goes unnoticed. The proofs are in the paper, and the kernels named in its Section 15 are also checked by Lean. Nothing here measures the load of a real carrier.

## Licences

The text, its HTML rendering and the cover are published under CC BY-NC-ND 4.0. The code in `harness` and `lean` and the file `REPRODUCE.json` are published under the MIT licence. See `LICENSE.md`.
