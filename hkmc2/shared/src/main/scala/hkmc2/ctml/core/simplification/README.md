# Type simplification

Simplification operates on either an open inference result `(Type, SubClauses)` or a type whose
variables and bounds are already available in a `SubContext`. It does not close polymorphism
levels: solving, wrapping constraints, and quantifying the remaining variables belong to
`inference/level.scala`.

## Entry points

- `simplifyLevel` first simplifies an open result, then simplifies its type under the remaining
  clauses. These passes run in this order so that type simplification sees the substituted bounds.
- `simplifyClauses` removes eligible local variables from an open result. It tries ordinary
  polarity inlining before elimination with recovered bounds, and restarts after each removal.
  Clauses store the most recent declarations first; candidates are tried from the oldest one.
  Each successful step removes a declaration, so the iteration terminates.
- `Type.simplify` recursively simplifies type constructors under a context. Constrained bodies
  use the consequences of assuming their guard. A guard with two possible solutions may entail
  neither solution individually. Each endpoint and any decision to remove the guard are checked
  in the ambient context.
- `eliminateLocalVars` prepares branch clauses for a context join. It discards effective bounds
  and eliminates branch-local variables before the join nests them in guards at both polarities.
  There is no result type at this boundary, so elimination uses `TTop` as an empty observation.

Each branch projection fixes the caller and preserves the existence of its own private witnesses.
The join then forms rows for the surviving declarations. Row construction itself observes which
variables have bounds. For left branch `Int ≤ X ≤ B` with private `X`, and right branch
`Str ≤ B`, projecting first yields `B ≥ Int ∩ Str`. At `B = ⊥` this row holds. Constructing
rows for both `X` and `B` first would guard their bounds by each other, leaving no valid `X`
there. The finite-model test exercises both computations. Comparing the order matters because
the Scala join omits each variable's own bound from its guard.

At the final wrap of a level, `packageLevel` projects a remaining private variable that occurs
only as an independent interval. For `L ≤ H ≤ U` with no other use of `H`, it exports the single
guard `L ≤ U`, even when both endpoints are compound types. Any old witness entails this guard
by transitivity, and choosing `H = L` recovers the old interval. Scanning restarts at the oldest
remaining declaration after each removal. Declarations belonging to an outer level, and
identities protected by effective level, survive. Quantified endpoints keep their intermediate
witness for subsequent solver instantiation, including the recursive producer in Nofib
`constraints`. The inner wrap feeds a second open simplification and uses its ordinary clauses.

Opening the returned type gives every hoisted binder a name distinct from free variables of
the input, caller declarations and other opened binders. This preserves, for example, the free
parameter in `A → (∀A. A → A)`. Hoisting then solving guards is a separate inference step.
When a lambda returns a directly nested lambda, its leading guards can refer to variables
declared by the caller and to witnesses packaged by the inner level. Keep a guard inside the
outer arrow if all its free variables are caller declarations. Continue through the prefix so
that the enclosing solver sees the other guards, including bounds on recursive result witnesses.
At an ordinary result arrow, a guard can move only if it mentions a binder opened from that
result and none of its free variables are caller declarations.

## Widening inferred curried domains

After packaging a lambda, inference calls `widenCurriedDomain` for an unannotated parameter
when the body is another lambda. In `∀P. P → ((P ≤ D) ⇒ R)`, choosing `P = D` discharges
the guard and gives `D → R` if the bound and remaining result are independent of `P`.
Several direct upper bounds at the same lambda give their intersection as the domain.
Level solving usually combines them first. If another guard still mentions `P`, Scala keeps
the quantified scheme. Lean can also widen when it proves that guard from the direct bounds.
The guard can occur on a later lambda in the same definition. Other binders and guards stay
in scope. A parameter shared with the result retains its polymorphic relationship.
Inference returns the chosen scheme to every caller, including partial applications.

For `conditionalResult : ∀P. P → ((P ≤ Int) ⇒ Str)`, the wrapper
`(x, u) => conditionalResult(x) as Str` exports `Int → ⊤ → Str`. Supplying a string fails
at the first argument, even when the partial application is discarded. Without the ascription
the guard belongs to the final result, and the full string call still checks at `⊤`.
`ctmlSimplification.mls` exercises both behaviors and a declared function-valued result.

## Variable transformations

For one step fix every other variable and choose one witness for the private variable `X`.
Apply that same witness to the result and to every surviving bound. To establish the forward
direction, a least witness decreases the result, decreases the left of each residual inequality
and increases its right. A greatest witness has the dual variance. For mixed occurrences,
equivalent endpoints force a single value. A surviving inequality that opposes the result
variance can also be checked directly at the proposed witness under the original assumptions.

Ordinary inlining in `inlineVars.scala` follows the result and its guard dependencies as well as
the surviving bounds. Recovered-bound elimination in `eliminateVar.scala` splits direct relations
before checking variance. For instance, `Y ≥ X ∨ T` contributes the upper bound `X ≤ Y` and the
residual observation `Y ≥ T`. A reference to `X` under a field remains an observation. Both
strategies call `projectVariable` and use the same rewrite and interval checks.

The reverse direction chooses that witness and must satisfy the original interval. For
`A ≤ X ≤ B`, substituting `A` still requires `A ≤ B`. Retain that inequality on a flexible
endpoint if the remaining context cannot already prove it. A rigid alias can also carry the obligation. If a flexible
dependency of the opposite endpoint has a structured bound ready for substitution, defer this
step to let the next solver level see that structure. For closed endpoints such as
`Int` and `Str`, keeping `X` preserves the obligation. With a recursive bound, independent
components can propose a witness. For example, `X ≥ Int ∨ F(X)` proposes `Int` and must establish
`F(Int) ≤ Int` to remove `X`. A recursive lower bound equal to the upper bound can have multiple
solutions, so equality alone cannot force an independent component as its witness.

`interval.scala` proves common consequences of propagation, including function domains and
results and witnesses already present for a quantified guard. It also allows a bounded read-only
subtyping query. For a positive recursive alias `C = ∀X. (F(X) ≤ X) ⇒ X`, `carrierInterval.scala`
uses `F(C) ≤ C` to check concrete list and stream fields against one unfolding at a time.
Multiple lower guards on the binder define F by their union. A source returning its own binder
under lower guards G can instantiate at C when `G(C) ≤ F(C)`. G can use its binder in either
variance. A failed check leaves the obligation explicit. Rewriting a surviving inequality uses
only the ambient context and residual facts independent of `X`. If two inequalities are both
being rewritten, neither can justify discarding the other.

## Invariants and contexts

- Open transformations receive output clauses with no effective bounds. Level processing
  summarizes effective bounds; the branch boundary removes them because they may rely on branch
  assumptions. Both transformations assert this precondition and validate the resulting state.
- Candidates must be declared in the output clauses. Level simplification additionally checks
  their effective level and `NoInlineVars`, preserving dependencies on an enclosing scope.
- Bound substitution reads the eliminated variable's replacement before hiding the bounded
  variable's own bounds during the rewrite: using them through a cycle could erase the cycle's
  nonrecursive base cases. Only direct reflexive operands of the rewritten bound are removed.
  A self-reference inserted beneath a constructor remains a structural obligation; removing it
  from the replacement before substitution would lose that obligation. Bound lookups must respect
  the temporary overrides.
- A positive observation favors the lower bound for the whole state and a negative observation
  favors the upper bound. Negations and function parameters reverse polarity. In a constrained type
  `{L ≤ U} ⇒ B`, L and B inherit the enclosing polarity and U has the opposite polarity.
  This applies to occurrence analysis, dependency tracking, and substitution.

## Rebuilding types

The `make*Type` constructors in `core/constraint.scala` perform local normalization. Simplification
uses them directly where that is sufficient. Context-dependent rules for joints, quantifiers, and
constraints are shared by recursive simplification and inlining.

A universal introduces a fresh rigid variable. If its name is already in scope, renaming the
binder keeps any reference introduced from an ambient bound free. In `∀X. {L ≤ X} ⇒ X`, the
instance `X = L` attains the lower bound when `X` is absent from `L`. A recursive list bound
mentions `X` beneath its tail field and must keep that dependency.

A bounded arrow can use its quantified input at several instances. For example,
`∀X. {X ≤ A ∨ B} ⇒ X → (({X ≤ A} ⇒ R) ∧ ({X ≤ B} ⇒ R))` simplifies to `(A ∨ B) → R`.
The two instances supply `A → R` and `B → R`. Conversely, the ordinary arrow returns `R` under
the outer guard, so it satisfies both result promises. For nested promises the input must satisfy
every guard on the path to a result. On a path with domain `D` and outer bound `U`, instantiate at
`U ∧ D`. The paths suffice when their union covers `U`, which is top for an unbounded input.
Every guard domain and the common result must be independent of `X`. The structural check uses
union inclusion, intersection and complementary alternatives without consulting caller bounds.

Two quantified variables can also bound one another through promises and receipts. For
`∀X,Y. {X ≤ U, L ≤ Y} ⇒ X → Y`, the upper bound supplies a candidate union of classes `D`
and the lower bound supplies a class `R` below every promised payload. Under both guards,
`X ≤ D` and `R ≤ Y` give one direction of arrow subtyping. For the other direction, substitute
each arm of `D` for `X` and the same `R` for `Y`, then verify both original guards. Building
a receipt pays its guard at that assignment. Once every arm succeeds, arrow distribution gives
`D → R`. Checking the whole scheme before descending into the guards avoids separately
simplifying the same promises at many different scopes.

A joint is checked for an operand equal to the other operand's effective bound both before and
after recursively simplifying its operands. The first check preserves the exact shape of the
recorded bound; the second handles bounds exposed by recursion or substitution. General
subsumption checks then delegate to `combine` and subtyping. Subtyping search is an incomplete
simplification oracle, so failure to establish a relation leaves the type intact.
