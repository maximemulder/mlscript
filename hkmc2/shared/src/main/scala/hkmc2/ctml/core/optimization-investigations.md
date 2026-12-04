# CTML optimization investigations

Earlier reports cover [closing recursive consumer schemes through `fix`](inference/recursive-consumer-performance.md)
and [provenance-based search cuts and budgets](subtyping/provenance-experiment.md).

## 2026-12-03 — Repeated complement checks in RSA `and_`

**Baseline** `4c751cc72`. **Outcome** An exponential family of failed subtyping checks was
isolated. The local guard-opening experiment was reverted after an implicit caller regressed.
The [sibling-sharing experiment](#2026-12-03--sharing-completed-complement-checks) follows below.

### A reproducer with only record fields

Let `Z = {z: Bool}` and `Fₙ = Fₙ₋₁ ∧ {fₙ: Bool}`, starting with `F₁ = {f₁: Bool}`.
Ask whether `Z ≤ ¬Fₙ`. A record containing all the fields witnesses failure. With
`:ctml-cfg profile-search search-steps 400000`, the baseline reports these solver call counts.

| Fields | 1 | 2 | 3 | 4 | 8 | 10 | 12 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Calls | 2 | 9 | 26 | 63 | 1,251 | 5,085 | 20,439 | 163,790 |

De Morgan exposes the target as `¬Fₙ₋₁ ∨ ¬{fₙ: Bool}`. Two branches recursively traverse
the same prefix.

1. `joinMerge` checks whether the target covers every value. One of its two comparisons is
   `{fₙ: Bool} ≤ ¬Fₙ₋₁`.
2. When the merge fails, union choice tries to prove `Z ≤ ¬Fₙ₋₁`.

In each branch the source field is distinct from every field in the remaining prefix. Both
branches therefore run the width-`n−1` problem to completion. The reverse merge comparison
splits a left intersection of `n−1` fields and costs `3(n−1)−1` calls. The current entry and
the ordinary comparison with the last field cost three more. This gives
`Q(1) = 2` and `Q(n) = 2Q(n−1) + 3n−1`, matching every measured width. Trying union choice
first would still explore both failing branches. See [target splitting](subtyping/split.scala),
[complement checks](combine/join.scala), and [union choice in `subtypeStructural`](subtyping/constraining.scala).

### How the recursive tail multiplies the work

The [Nofib RSA term](../../../../../test/mlscript/ctml/nofib/rsa.mls) returns `true` for
`LNil()` and recurses on the tail of `LCons(h, t)` when `h` holds. Closing its inferred
scheme through `fix` relates the tail type `T` to the scrutinee type `X`. The following
standalone judgment isolates the search with both variables rigid.

```text
C = ({head: Bool} ∧ {tail: T}) ∧ LCons
g = (T ≤ X, T ≤ C)
G = C ∧ (LNil ∨ ¬(g ⇒ ¬C))

G ≤ ({X ≤ G} ⇒ LNil)
```

The checker finds no proof in 34,393 calls. Of these, 32,598 belong to the first optional
`subtractStep` query, `C ≤ (g ⇒ ¬C)`, under `X ≤ G`. After two guard introductions, all
32,596 remaining calls see the same effective bounds, `T ≤ C ∧ X` and `T ≤ X ≤ G`.
The trace contains 107 distinct goal pairs. Counting the ordered clause list, hypotheses,
level, trail, and checking mode as well gives 2,733 distinct states in the 32,598-call subtree.
Resource counters were excluded from this count. The standalone run recorded zero cuts.

Two paths explain how the checker returns to the cell comparison.

- Comparing `{tail: T}` with an unrelated negated field can fall through to the record
  emptiness rule, which tries `T ≤ ⊥`. Following the upper bound through `X` exposes
  `C ∧ ¬(g ⇒ ¬C)` again. Five sibling-branch visits to `T ≤ ⊥` each cost 1,773 calls.
- Comparing `{tail: T} ≤ ¬{tail: T}` directly asks for `T ≤ ¬T`. Its first visit costs
  23,697 calls. The trail cuts a variable judgment that repeats along one path. Siblings
  repeat the search after that path returns.

As a control, issue `C ≤ ({X ≤ G, T ≤ X, T ≤ C} ⇒ ¬C)` directly. This takes 32,599 calls.
Replacing `{tail: T}` with `{tail: Bool}` everywhere in that same judgment takes 43 calls.
The trace of actual `and_` inference also reaches the same-field comparison. One visit to
the tail variable's `T ≤ ¬T` takes 3,847 calls. A later visit is still in progress when
the 20,000-call tracing budget expires. This accounts for part of the term's search.

### Experiments and follow-up

**Guard opening (reverted).** Opening a negated constrained conjunct on the left before
splitting, in an all-rigid context, reduced the standalone judgment from 34,393 to 189 calls.
The `and_` definition went from exceeding 400,000 calls to finishing in 42,612, but its
inferred domain still rejected `LCons(true, LNil())`. The empty-input `readChar` call succeeded.
The reason to drop the rule was an independent implicit caller. With
`val n = length(LNil()) as Int`, the result retained additional constraints and `[n, n]`
went from zero solver calls to exhausting 20,000.

**Sharing completed checks (offline replay).** A depth-first replay recorded unsuccessful
optional `joinMerge` checks after their subtrees returned. When a later check matched the
recorded state exactly, the replay counted one hit and skipped the descendants. The
32,598-call subtree took 11,694 expanded nodes plus 1,996 hits, or 13,690 visits in total.

A checker experiment would need to distinguish completed failure from an inconclusive
query and account for trail dependence, fresh variables, budget consumption, and the cost
of comparing states. Use the field-width curve to measure search growth, the guarded judgment
to measure repeated work under fixed bounds, and implicit callers of both `and_` and
`length` to check that the inferred schemes remain usable.

### Reproducing the baseline counts

This Python snippet emits a diff-test worksheet with the closed-field family, the standalone
judgment, and the recursive-tail control. It expands the abbreviations textually to preserve
the measured syntax and association. Save its output as
`hkmc2/shared/src/test/mlscript/ctml/nofib/complementProbe.mls`, run
`sbt --client "dtest ctml/nofib/complementProbe"`, and read the `@ctml-search calls=`
line under each judgment.

```python
print(":ctml\n:ctml-cfg profile-search search-steps 400000")

def query(judgment):
    print("\n:te")
    print(judgment)

fields = "{f1: Bool}"
for n in range(1, 16):
    if n > 1:
        fields = f"({fields} & {{f{n}: Bool}})"
    if n <= 8 or n in (10, 12, 15):
        query(f"{{z: Bool}} <:< ~{fields}")

print("\ndata class LNil()\ndata class LCons(head, tail)\n\ntype T\ntype X")
for tail in ("T", "Bool"):
    cell = f"(({{head: Bool}} & {{tail: {tail}}}) & LCons)"
    guard = f"T <:< X, T <:< {cell}"
    bound = f"({cell} & (LNil | ~([{guard}] => ~{cell})))"
    if tail == "T":
        query(f"{bound} <:< ([X <:< {bound}] => LNil)")
    query(f"{cell} <:< ([X <:< {bound}, {guard}] => ~{cell})")
```

## 2026-12-03 — Sharing completed complement checks

**Baseline** `8e8c23ffa`. **Outcome** Sharing removes the measured exponential growth on the
closed-field family. It also makes RSA `and_` inference faster at a fixed local check budget.
The definition still exceeds Nofib's operation budget and rejects a valid singleton.

To reproduce the comparison, select `:ctml-cfg no-share-optional-checks` for the original
measurements and `:ctml-cfg share-complement-checks` for the shared measurements. The latter shares
the Boolean subtype premise of [union complement merging](combine/join.scala) and
[intersection subtraction](subtyping/negation.scala). Both sites can use the same answer.
In this mode, other optional checks and required solving keep their ordinary search.

### Solver calls and elapsed time

| Operation | Original calls | Shared calls | Original median | Shared median |
| --- | ---: | ---: | ---: | ---: |
| 8 distinct fields | 1,251 | 177 | | |
| 12 distinct fields | 20,439 | 409 | | |
| 15 distinct fields | 163,790 | 646 | 96 ms | 0.95 ms |
| Guarded standalone judgment above | 34,393 | 7,095 | 57 ms | 20 ms |
| Direct guarded cell comparison | 32,599 | 7,039 | | |
| Direct comparison with a Boolean tail | 43 | 39 | | |
| RSA `and_` definition | 418,611 | 158,093 | 2,335 ms | 840 ms |
| ANSI empty `readChar` as `Str` | 52,588 | 22,105 | 421 ms | 141 ms |
| `fix(lengthStep)` | 19,223 | 16,671 | 84 ms | 77 ms |
| `length(LNil()) as Int` | 11,276 | 10,120 | 135 ms | 127 ms |

The measured field widths fit `3n² − 2n + 1` solver calls with sharing. At width 15 the
table holds 28 entries and answers 182 repeated queries. The ordinary union choices still
compare distinct source fields with shorter prefixes. The additional full traversal of a
prefix for each repeated merge check disappears.

Counts use `profile-search`. Timings are separate local JVM measurements with search profiling
off, alternating sharing on and off in each worksheet and discarding the first pair. The
table gives medians of eight runs per setting, six for RSA. Standalone timings cover the
solver call through its return or exception, before rendering the error tree. Term timings
use `profile-infer`. For RSA, each repetition defines the same recursive body with a fresh
function name. The operation limits were raised to 1,500,000 for RSA and 200,000 for the
ANSI timing so both modes finished. Both kept Nofib's `check-steps 20000`. The `length`
worksheet used the suite's `search-steps 20000 check-steps 128`.

### Which checks account for the gain

On the 34,393-call standalone judgment, sharing failed union checks by operand and clause-list
object identity took 21,469 calls. Recognizing rebuilt literal syntax and rebuilt clause lists
brought that to 12,417. On the direct comparison, this version used 11,695 calls and 1,996
cache hits, matching the offline replay for the optional subtree plus one outer call.
Adding failed subtraction checks brought the standalone judgment to 7,095. Reusing completed
successes as well gave the same counts on these judgments and a smaller additional gain on
real terms. The empty ANSI call went from 22,429 to 22,105.

The [table](subtyping/optionalChecks.scala) belongs to one operation. Its key includes both types
with binder names and provenance, the ordered declarations and bounds, the hypothesis scope,
level, and path-dependent trail. A completed failure only declines the optional simplification.
A query that allocated a fresh name, encountered a cut, or went through an inconclusive
subquery is ineligible. For a bounded optional check the table records the logical solver
cost, including nested hits. A hit consumes that allowance. If the cost exceeds the remaining
allowance the checker runs the query so it can cut at the same point. The operation budget
counts actual solver entries. On the six-field example, sharing preserved the number of
cuts at each of ten local limits from 1 to 512.

### Implicit callers and remaining work

- **RSA.** Both modes infer the same domain bound `α ≤ LNil`. The empty call returns `Bool`,
  the valid `and_(LCons(true, LNil()))` fails, and the malformed-tail control fails. Both modes
  exceed the suite's 20,000 operation limit. Removing the local check limit changes the
  experiment substantially. Even with sharing, the isolated definition exhausts 1,500,000
  solver calls, with 305,252 hits and 87,519 distinct entries retained at exhaustion.
- **ANSI.** The valid empty call still exceeds 20,000. Both wrong-result controls reach an
  ordinary type error in 11,294 calls each, down from 31,375. At the higher operation limit
  the valid call returns `Str` in both modes.
- **Length.** The empty call returns `Int`. Binding that result to `n` preserves `n + n` at
  12 calls and `[n, n]` at zero. Both callers were sensitive to the guard-opening experiment.
- **Tests.** The suite comparison covers all 109 pre-existing CTML files. With sharing enabled
  the only existing golden changes were search counters. One parallel run timed out in
  `ctmlMatchWrapping` and disconnected from sbt. The file passed alone in 2.6 s, and a full
  rerun passed all 110 files, including the new test, in 17.4 s. The
  [regression test](../../../../../test/mlscript/ctml/ctmlComplementSharing.mls) exercises
  changed bounds, changed hypotheses, and a partially spent optional budget. Deliberately
  omitting clauses and hypotheses from the key made two valid judgments fail and one invalid
  judgment succeed.

The remaining question for RSA is which goals consume the 158,093 calls after identical
complement checks are shared. The table also retains syntax and contexts until the operation
returns. Retained heap size and the effect on larger unbounded searches remain unmeasured.

### Suite-wide comparison on the budget baseline

Baseline `30e1f405f` records 3,410 search operations across 108 worksheets. The CTML suite
passes all 111 files with the complement regression included. Disabling sharing at worksheet
startup reproduces every committed golden. Enabling it changes counters in 66 worksheets, with
the same budgets in both runs. All previously successful operations retain their printed results.

| Scope | Operations | Calls without sharing | Calls with sharing | Reduction |
| --- | ---: | ---: | ---: | ---: |
| Whole CTML suite | 3,410 | 10,111,926 | 8,551,588 | 15.4% |
| Nofib | 2,012 | 7,830,518 | 7,299,829 | 6.8% |

428 operations use fewer calls, 2 use more, and 2,980 use the same number. Both increases are
downstream of newly inferred definitions. `redstar` gets past `spri` and fails on the missing
type of `red`. `dotMultSndLz` gets past the lookup of `dotMult` and exhausts its operation
budget. In Boyer and Lambda, `rewrite` and `eval` get far enough to report the missing types of
`applySubst` and `lookupVar`. Nofib operation-budget exhaustions fall from 233 to 229.
Total cuts rise from 27,338 to 29,327. Every increase occurs in a block that exhausted the
operation budget without sharing. Counts at exhaustion measure only the explored prefix.

Three Nofib definitions cross the default 20,000-call threshold. In isolated copies with a
100,000-call definition budget, both modes produce identical printed schemes. The caller probes
below use implicit instantiation and the default 20,000-call budget in both modes.

| Definition | Calls without sharing | Calls with sharing | Caller probes |
| --- | ---: | ---: | --- |
| `clausify.spri` | 34,416 | 14,198 | Empty stack and `Ast` above `Lex("&")` both return `Int`. |
| `power.dotMult` | 23,702 | 17,683 | Forcing the result on zero and one-coefficient series exhausts the budget. |
| `preludeDeferred.mapLz` | 25,304 | 19,045 | Forcing the result of mapping `x => x + 1` on empty and singleton lazy lists exhausts the budget. |

The largest savings are on `f7(1)` in `ctmlFlowRefinement` (510,807 to 158,983),
the nested match in `ctmlMatchWrapping` (507,472 to 205,136), and RSA `and_` (418,611 to
158,093). The valid RSA singleton still fails. The four operations that already inferred at
a raised limit and now fit 20,000 calls are `g11("Hello")`, `classify(1)`, and the Minimax
definitions `showEvaluation` and `showPiece`.

One warm full-suite run per mode with four active JVM processors and no golden rewrites took
25.43 seconds without sharing and 26.58 seconds with sharing. This pair does not establish
a wall-clock improvement for the whole suite.

## 2026-12-04 — Sharing all optional subtype checks

The checker shares completed optional subtype queries by default. All callers of
[checkSubtypeResult](subtyping/constraining.scala) participate, including join and meet
subsumption, equality and guard endpoint checks. Use `:ctml-cfg no-share-optional-checks`
to disable sharing, or `:ctml-cfg share-complement-checks` for the complement-only behavior
of baseline `d90803989`. Use `:ctml-cfg share-optional-checks` to restore the default.

A replay uses the same ordered clause scope, hypotheses, operand syntax and provenance,
level, path and budget mode. The [table](subtyping/optionalChecks.scala) stores the full
`Proven` or `NotProved` outcome so guard consumers can distinguish a completed failure from
an inconclusive search. The eligibility and budget rules from the complement experiment apply.
An operation that stops at its global limit can explore a different prefix with sharing.

| Fixed-budget comparison across 111 existing worksheets | Complement only | All optional |
| --- | ---: | ---: |
| Solver calls, 3,414 operations | 8,551,682 | 8,062,360 |
| Nofib solver calls | 7,299,829 | 7,087,299 |
| Operation-budget exhaustions | 230 | 228 |
| Warm suite time, median of three runs per mode | 24.75 s | 26.87 s |

Of the 356 operations initially using 1,000 through 20,000 calls, 346 improved. Their total
fell 10.9%. The nested match in `ctmlMatchWrapping` fell from 205,136 to 99,961 calls and
`f7(1)` from 158,983 to 86,582. The suite times used the same JVM server with four active
processors, the same budgets, and precomputed goldens for each mode. In separate paired
inference timings, `f7(1)` improved from 421 to 306 ms and a three-way classifier from
17.9 to 14.8 ms. A 43-call expression incurred extra lookup cost, going from 1.30 to 1.76 ms.

- ANSI's empty `readChar` caller returns `Str` in 19,936 calls, down from 22,105. Asking
  for `Int` still produces a type error.
- Mate's nested pattern on the result of `forcesColoured` finishes in 17,988 calls, down
  from 25,493. The result can be used as `Int`. The checker rejects its use as `Str`.
- The lazy `filterLz` definition finishes in 16,337 calls, down from 29,301 with the same
  printed scheme. Forcing the empty or singleton result still exhausts 20,000 calls.
- Pretty's `ppAboves` still exhausts 20,000. At exhaustion the maximum observed goal grew
  from 352 to 3,896 nodes. Its median inference time grew from 263 ms to 1,611 ms.

The exact cache frequently misses on the same operands in different states. Of the optional
solver calls on the RSA `and_` definition, 136,321 of 148,681 were attributed to such misses.
For the empty lazy-map caller at a 100,000-call budget the count was 88,586 of 99,898.
Each solver call was attributed to its closest enclosing optional check. Knowing which
declarations, bounds, hypotheses and trail entries a search consulted would help distinguish
irrelevant state differences from those that change the answer. The guard regression in
`ctmlComplementSharing.mls` demonstrates how a change of scope can reverse the answer.

## 2026-12-04 — Replaying optional answers after validating their reads

After an exact miss, the checker considers the latest eligible execution of the same optional
query. It can reuse either completed answer if the sibling agrees on the bounds and trail entries
that the execution consulted. This includes absent entries and dependencies inherited from nested
cache hits. Declarations, classes, hypotheses, level, goal syntax and budget mode still match.
An arbitrary scan of the incoming clauses requires the full scope to match. The optional budget
is charged the original logical cost. Use `:ctml-cfg no-replay-validated-checks` to keep only
exact hits. Use `:ctml-cfg replay-validated-checks` to re-enable validation. The existing
`share-complement-checks` and `no-share-optional-checks` options control which queries participate.

| Original 3,419 operations at their committed budgets | Exact cache | Validated replay |
| --- | ---: | ---: |
| Solver calls | 8,062,502 | 7,530,274 |
| Nofib solver calls | 7,087,299 | 6,761,845 |
| Operation-budget exhaustions | 228 | 226 |
| Search cuts | 30,269 | 32,166 |
| Warm suite time, median | 46.40 s | 45.87 s |

Each mode ran three timed passes of the original worksheets with four active JVM processors
and precomputed goldens. The exact cache ranged from 43.33 to 55.79 seconds and validated replay
from 44.94 to 45.99 seconds. The difference between the medians is within run-to-run variation.

1,292 operations use fewer calls, including 96 that save at least 1,000. The largest individual
saving is RSA's `and_` (149,001 to 70,670). The only increase is Puzzle's `stateEq`, which can
use the inferred `bankEq` and proceeds from a missing binding to the 20,000-call budget.
223 operations exhaust that budget in both modes. Their longer explored prefixes account for
1,866 of the 1,897 additional cuts.

Fish's `q_tile` and Puzzle's `bankEq` now infer at the default budget, using 18,295 and 16,946
calls. At a 100,000-call definition budget, both modes produce identical printed types. The
implicit calls `head(q_tile) as Segment` and `bankEq(LeftBank(), RightBank()) as Bool` succeed
in both modes and both reject an `as Str` result. Sorting's `quickSort2` reaches the missing
`geList` binding before its budget runs out. One Circsim error tree changes fresh variable names.
