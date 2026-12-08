# Constrained recursive types

This note gives the finite derivation and the Scala checking examples for the constrained
encoding. The [recursive subtyping and inference roadmap][roadmap] tracks the current proof
coverage, the MLScript `ctml` baseline, experiments on other branches, and open questions.

[roadmap]: https://github.com/maximemulder/ctml/blob/recursive-contract-inference/lean/CTMLCore/notes/recursion.md

## Outcome and scope

CTML can check the finite fold/unfold derivations for the constrained encoding of lists without
adding a recursive type constructor or a coinductive subtyping rule. The examples use three operations:

1. Capture-avoiding substitution of arbitrary types for quantified variables.
2. Explicit term-level type arguments, including impredicative and partial instantiation.
3. A target-directed instance for universals whose body, after leading guards, is their bound
   variable. The instance is checked by proving every substituted guard.

The regression examples check the concrete list equation, equivalence with the equality-bounded
encoding, element covariance, mixed-element lists, checked fold/unfold functions, a recursive
generator, `length`, and `map`. These are type-checking tests, not executions of the programs.

The Lean core proves the declarative carrier, fold, unfold and equality-bounded laws.
The supplied list contracts below exercise checking. Inferring reusable contracts for
unannotated recursive consumers remains a separate problem. [Lean derivations][lean-mu]

[lean-mu]: https://github.com/maximemulder/ctml/blob/c451114/lean/CTMLCore/CTMLCore/Declarative/Recursive.lean

## Declarative construction

Write `F(T)` for a type expression with one distinguished argument, not for a new object-language
type operator. Assume it is well formed, commutes with the required renamings/substitutions, and
is monotone in every context used by the derivation:

```text
Γ ⊢ S ≤ T  implies  Γ ⊢ F(S) ≤ F(T).
```

Define, with the bound variable chosen fresh:

```text
R_F = ∀X. {F(X) ≤ X} ⇒ X.
```

For lists, fix an element type `A` and take:

```text
F_A(X) = Nil ∨ (Cons ∧ {head: A} ∧ {tail: X}).
```

Monotonicity follows from covariance of immutable fields, unions, and intersections. No
inheritance relationship between `List` and its constructors is assumed. `Nil` and `Cons` are
ordinary disjoint tags, and payload requirements remain structural.

### Elimination into a closed carrier

If `Γ ⊢ F(Y) ≤ Y`, universal elimination at `Y` gives:

```text
Γ ⊢ R_F ≤ ({F(Y) ≤ Y} ⇒ Y) ≤ Y.
```

The second step is constrained-left elimination using the supplied proof of the guard. This
establishes that `R_F` is below every definable `F`-closed carrier, without unfolding any recursive
definition.

### Fold

Choose a fresh `X` and assume `F(X) ≤ X`. The preceding elimination gives `R_F ≤ X`. Monotonicity
and transitivity then give:

```text
Γ, X, F(X) ≤ X ⊢ F(R_F) ≤ F(X) ≤ X.
```

Discharge the guard and generalize `X` to obtain `Γ ⊢ F(R_F) ≤ R_F`. The freshness condition is
`X ∉ FV(Γ, F(R_F))`; the binder inside `R_F` is alpha-renamed independently.

The generalized introduction used here is derivable from the paper's primitive rules. Starting
with `Γ, X, c ⊢ S ≤ T`, use constrained covariance and constrained-right introduction to derive
`Γ, X ⊢ S ≤ {c} ⇒ T`. Then use universal covariance, universal-right introduction, and
transitivity, with `X` fresh for `Γ,S`, to derive `Γ ⊢ S ≤ ∀X. {c} ⇒ T`.

### Unfold

Apply monotonicity to the already established fold judgment:

```text
Γ ⊢ F(F(R_F)) ≤ F(R_F).
```

Thus `F(R_F)` is a closed carrier. Elimination into that carrier gives:

```text
Γ ⊢ R_F ≤ F(R_F).
```

The witness is the impredicative type `F(R_F)`. The proof is finite: it uses the previously proved
fold judgment and does not assume the unfold judgment being proved. Together these results show
that `R_F` is a least fixed point with respect to derivable subtyping among the admissible
carriers. They do not establish termination of terms or a dependent induction principle.

### Equality-bounded variant

For the original proposal, define:

```text
E_F = ∀X. {F(X) ≤ X, X ≤ F(X)} ⇒ X.
```

Under its two guards, the first guard suffices to derive `R_F ≤ X`; introduction gives
`R_F ≤ E_F`. Conversely, instantiate `E_F` at `R_F`. Both guards are the established fold and
unfold judgments, so `E_F ≤ R_F`. Hence `E_F ≡ R_F` for monotone `F`.

The one-sided construction is preferable as the primary definition because its elimination
principle requires only a closed carrier. The equality-bounded variant needs the fixed-point
lemmas to exhibit the useful instance.

### Precedent

Jenkins and Stump's *Monotone Recursive Types and Recursive Data Representations in Cedille*,
Section 3.4 and Figure 15, uses `∀X. Cast (F X) X ⇒ X`, where the inclusion evidence is erased.
Its roll/unroll operators erase to identity functions. This is a close precedent for replacing
erased inclusion evidence by CTML constraints; it does not transfer Cedille's metatheory to
CTML. The derivations above are the proposed adaptation to CTML's rules.

Reference: <https://arxiv.org/abs/2001.02828>.

## Implementation rules

### Explicit type application

`ETypeApp` represents expressions such as `id[Int](1)`, `pair[Int][Str]`, and
`fix[IntList -> Int](...)`. The parser translates the existing MLscript type-application syntax;
no shared parser or elaborator changes are needed.

`core/inference/instantiation.scala` consumes supplied arguments against leading universal
binders, exposing transparent rigid aliases and retaining intervening guards. Inference then
proves the remaining leading guards in source order and returns their body. For one binder,
the derived rule has the shape:

```text
Γ ⊢ e : ∀X. {c₁, ..., cₙ} ⇒ T
Γ ⊢ cᵢ[S/X]   for each i
-------------------------------------
Γ ⊢ e[S] : T[S/X]
```

This combines ordinary universal elimination, constrained-left elimination, and subsumption.
Generated guard obligations are retained in the returned inference clauses, together with all
obligations from the operand expression. An invalid bound cannot be assumed or discarded merely
because the result is unused. Guards beneath an uninstantiated universal remain beneath it.

Explicit instantiation requires a visible universal, possibly under transparent aliases or
guards. It does not guess a universal from an arbitrary inference variable or subtype bound.
Too many type arguments and arguments applied to a monomorphic type are rejected. Operationally,
type application is erased. Free-variable analysis, recursive-initializer classification, and
safe UCS substitution treat it accordingly.

### Target-directed subtyping

For the general syntactic shape `∀X. {c₁, ..., cₙ} ⇒ X`, the checker tries the target `T` itself
as a witness:

```text
Γ ⊢ cᵢ[T/X]   for each i
-----------------------------------------
Γ ⊢ (∀X. {c₁, ..., cₙ} ⇒ X) ≤ T
```

There is no test for a list name, recursive equation, or positive occurrence here. This is a
sound derived universal-elimination rule for arbitrary guards, provided their checking is sound.
Monotonicity is required by the mathematical fixed-point theorem, not by this instantiation rule.

The displayed rule is declarative. In the algorithm, a guard can generate output clauses rather
than be discharged in the input context alone. Guard `i` is constrained in the context extended
by the preceding outputs, and the candidate returns their concatenation. Its soundness claim is
therefore conditional on those output obligations, with the existing treatment of fresh-variable
scopes. This distinction also applies to explicit type application; the new code does not treat
successful constraint generation as a separate proof that every output system is satisfiable.

The attempt occurs before replacing a rigid target by its bound or choosing a union branch. It
also tries a whole universal target before right-universal introduction, which is necessary to
use the one-sided encoding itself as the witness in the equality-encoding comparison. Failure
falls back to the existing rules: the target is a useful candidate, not the only legal instance.

The helper discharges the substituted guards directly. Sending the guarded identity instance
back through ordinary subtyping would allow target decomposition to hide the chosen witness
again. The result body is already the target by construction, so reflexivity supplies the final
step.

`SubtypingTrail.instances` records attempts on the current search path. Repeating an attempt
skips that candidate; it never proves its guard or the enclosing judgment. The existing
variable-judgment trail remains separate. Contexts are immutable, so bounds from a failed
candidate are not retained by the fallback. This is a local repetition guard, not a proof that
all impredicative subtype search terminates.

### Substitution

`core/type_/impls/substitute.scala` accepts an arbitrary replacement type. It stops beneath a
binder shadowing the substituted variable, and renames an intervening binder if it would capture
a free variable of the replacement. Both operands of every constraint are traversed. Existing
fresh-variable instantiation uses the same operation with `TVar` replacements.

For example, substituting a free `Y` for `X` in `∀Y. X -> Y -> X` must produce
`∀Z. Y -> Z -> Y`, not `∀Y. Y -> Y -> Y`. This matters for both explicit arguments and
target-directed witnesses.

## Program examples and remaining inference work

The tests use ordinary `LNil` and `LCons` constructors and the encoded `IntList`, with
`IntLayer = F_Int(IntList)`. `roll` and `unroll` are checked identity functions, not declared
coercions. Explicit unfolding is expressed as `(xs as IntList)[IntLayer]`.

The recursive generator checks with a supplied fixed-point type. Consumers additionally need
their recursive-function invariant established outside the pattern branches, with ascriptions
at uses that would otherwise generate more general branch-dependent constraints. For example:

```mlscript
val length = fix[IntList -> Int]((self: IntList -> Int) => xs =>
  if (xs as IntLayer) is
    LNil() then 0
    LCons(_, tail) then 1 + (self as (IntList -> Int))(tail))
```

`mapInt` is checked and composed with the generator and `length`. Another `map` body is checked
for arbitrary rigid element types `A` and `B`, with type `(A -> B) -> ListA -> ListB`. This is
a schema-level generic check: those rigid types are declared in the test environment. It is not
yet a single exported polymorphic function using parameterized `List[A]` aliases. Such aliases
and explicit type parameters on function implementations remain separate frontend work.

The compact `fun inferredLength(xs: IntList): Int = ...` remains a `:fixme` on `ctml`.
The same worksheet contains supplied-contract controls for `append` and `scanl`. For implicit
producer uses, including Nofib examples, see the [producer report](../inference/nofib-producer-inference.md).

## Negative recursive occurrence

The monotonicity hypothesis matters. Consider

```text
N = ∀X. {¬X ≤ X} ⇒ X
N ≤ ¬N
```

In the Boolean interpretation, `¬X ≤ X` forces `X = ⊤`, so the displayed judgment
would require `⊤ ≤ ⊥`. The original experiment accepted it with residual flexible bounds.
MLScript `ctml` rejects it. The regression is an expected type error in
[ctmlTargetInstantiation.mls](../../../../../../test/mlscript/ctml/ctmlTargetInstantiation.mls).
Other negative occurrences require their own derivations.

## Proofs and executable examples

- Lean's [encoding module][lean-mu] proves carrier elimination, fold, unfold and equivalence
  with the equality-bounded variant under their respective hypotheses. It includes the open
  list instance. [ExplicitInstantiation.lean][lean-app] handles erased type application and
  composes obligations from the operand and the guards.
- [ctmlRecursiveEncoding.mls](../../../../../../test/mlscript/ctml/ctmlRecursiveEncoding.mls)
  checks abstract and concrete fold/unfold, equality of the encodings and element covariance.
- [ctmlRecursiveLists.mls](../../../../../../test/mlscript/ctml/ctmlRecursiveLists.mls)
  exercises recursive producers and consumers with supplied contracts and records the compact
  inference failures. The [roadmap][roadmap] compares work on implicit inference.

[lean-app]: https://github.com/maximemulder/ctml/blob/c451114/lean/CTMLCore/CTMLCore/Algorithmic/ExplicitInstantiation.lean
