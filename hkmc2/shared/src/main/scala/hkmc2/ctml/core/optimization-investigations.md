# CTML optimization investigations

Earlier reports cover [closing recursive consumer schemes through `fix`](inference/recursive-consumer-performance.md)
and [provenance-based search cuts and budgets](subtyping/provenance-experiment.md).

## 2026-12-03 — Repeated complement checks in RSA `and_`

**Baseline** `4c751cc72`. **Outcome** An exponential family of failed subtyping checks was
isolated. The local guard-opening experiment was reverted after an implicit caller regressed.
Sharing completed complement checks remains an open experiment.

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
