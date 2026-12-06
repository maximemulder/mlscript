# Recursive summaries with local branch refinement

For the agreed general solver direction, see the
[provenance investigation and handoff](../subtyping/provenance-design.md). The original proposal and its controls
are recorded below and on `backup/fix-recursion-1`. The
[implemented checker](#checking-a-recursive-consumer-against-a-contract) and
[domain inference](#discovering-the-contract) describe the current behavior.

## Recommendation

Prototype candidate synthesis followed by checking the original recursive body against the
candidate. Keep constructor alternatives and local branch refinement; summarize recursive calls
with one shared contract. This is a restricted inference strategy, not a change to what programs
mean or permission to discard typing obligations.

Start with regular structural recursion over immutable tagged records. Generate candidates using
finite structural templates, encode positive recursive data shapes with the existing constrained
encoding, and check candidates before accepting them. Do not initially replace general subtyping
with an abstract interpreter or globally approximate context joins.

## Evidence and comparison with FCCTI+

The [performance investigation](recursive-consumer-performance.md) isolates the expensive step:
closing recursion through `fix` feeds the inferred function back into its guarded bounds. The
body with a supplied recursive parameter infers quickly. Ordinary field recursion without a
branch also infers quickly. These observations support targeting recursive summaries, but do not
establish that fresh instantiation is the dominant cost or that every branch history is enumerated.

FCCTI+'s `sections/terminating-inference.tex`, especially its Approximation and Termination
paragraphs, supplies two distinct ideas:

- `cond` joins possible results without tracking correlation with the Boolean condition.
- `Forall1`/`Forall2` share instantiations by an abstract call context. The chosen abstraction is
  the set of program-location marks; its finite range bounds instantiation diversity. `Var1`,
  `Var2`, and `Skip` propagate new bounds and avoid reprocessing recorded ones.

Local source reference:
`/media/Data/HKUST/Research/first-class-polym/constrained-types-paper-new/`.
The constraint rules are in `figures/small-steps-constraint-solving-rules.tex`.

CTML has guarded context disjunction, negation, and rigid assumptions beyond that constraint
language. Finite instantiations alone do not establish finite CTML bounds or a useful runtime
bound. Call-site sets can also have exponentially many values. Copying the instantiation cache
without abstracting guarded bounds is therefore not yet a justified fix.

The CTML paper's `sections/E-lean-status-report.tex`, subsection on join performance, independently
records duplication of nested guards and expensive failed searches. Its terminating solver variant
does not guarantee practical runtime. This supports separating termination, representation size,
and search cost rather than expecting a revisit cut alone to solve this problem.

## New checking experiments

[ctmlRecursiveSummaryChecking.mls](../../../../../../test/mlscript/ctml/ctmlRecursiveSummaryChecking.mls)
uses the existing checker without modifying its rules.

For unary traversal, define:

```text
F(X) = Stop | (Next & {tail: X})
Nodes = forall X. {F(X) <= X} => X
H = Nodes -> Int
```

The following comparisons matter:

1. Infer `step(self, xs)`, whose body returns `0` or `self(tail)`. Inference finishes, as in the
   earlier investigation. Checking that inferred scheme at `H -> H` fails quickly: the curried
   scheme's inner domain is not split into its constructor cases. This is an incompleteness
   result, not another timeout. It is retained as `:fixme`.
2. Supply `H` at `fix`, expose one layer of `Nodes`, and ascribe the recursive reference to `H`
   inside the body. This checks. A concrete two-cell call checks; both a malformed input tail and
   a recursive call on `false` are rejected.
3. For heterogeneous lists, a nested match on a head exposed as `Top` fails with `Top <= ~Int`.
   It is retained as a second `:fixme`. The current infer-then-constrain path tries to constrain
   the concrete scrutinee type rather than give the branch a locally refinable binding.
4. Inferring the same head refinement independently as `intOrZero(h)` succeeds, but composing
   its guarded scheme inside the supplied-invariant traversal is also rejected (`:fixme`). A
   separate control checks a `Top -> Int` summary of that helper before composition; that
   traversal and a mixed-element call both pass. Adding an
   arbitrary unrefined head to an integer is rejected. These helpers are diagnostic, not proposed
   rewrites of Nofib programs.

Consequently, candidate validation should be a checking judgment with an expected type and
branch-local refinements. Merely emitting a type ascription around the already inferred scheme
is insufficient with the current checker. Even the successful explicit-invariant idiom needs
additional checking support to preserve arbitrary nested refinement in the original body.

## Proposed algorithm and its proof boundary

### Candidate construction

Preserve recursive-binding identity in the CTML expression representation. `parseBinding` currently
lowers it immediately to an ordinary `fix` application, losing a convenient boundary at which to
select a summary. An internal recursive-binding node can retain that boundary without adding
surface syntax; its checking rule must remain derivable using the existing `fix` contract. Do not
recognize arbitrary user variables merely because their spelling is `fix`.

For the initial structural fragment, collect constructor alternatives, field requirements,
recursive argument flows, and result constructors from the body before serializing branch joins
into mutually guarded types. Use slots associated with source parameters/results/field positions.
When a recursive argument flows back to a parameter, connect the slots rather than adding another
copy of the body or its branch guards. Retain payload variables shared with callbacks.

These are candidate equations, not asserted facts. For example:

```text
walk:    D = Stop | (Next & {tail: D}); result = Int
length:  D = LNil | (LCons & {head: Top} & {tail: D}); result = Int
copy:    D = LNil | (LCons & {head: A} & {tail: D}); result = D
map:     D = LNil | (LCons & {head: A} & {tail: D})
         E = LNil | (LCons & {head: B} & {tail: E})
         contract = (A -> B) -> D -> E
```

`map` must retain the same `A` and `B` throughout the body; merging all payloads to `Top` would
lose the contract needed by callers. Generalize these variables outside the recursive binding,
with ordinary escape/level restrictions, and use one instance throughout its recursive calls.

For a single positive structural equation, select the existing least-fixed-point encoding
`mu F = forall X. {F(X) <= X} => X`. This is a deliberate domain restriction to a usable recursive
shape, not an equivalence between arbitrary `X <= F(X)` constraints and that encoding. Check
positivity/monotonicity syntactically for the initial fragment. Reject unsupported negative cycles
as candidates; do not extend the recursive encoding theorem to them. Multiple mutually recursive
shape equations need a separate encoding/design and are outside the first prototype.

A finite slot set alone does not bound expressions stored in slots. The prototype must also bound
its template grammar: source constructor alternatives and field slots, scalar/payload variables,
and references to existing slots, with canonical unions/intersections. Unsupported higher-order
recursive shapes should yield no candidate, not initiate unbounded template unfolding.

### Validation of the original proposal

Given a candidate `H`, check the original body with `self : H`, proving the generator has type
`H -> H`. Then instantiate the existing `fix` at `H`. This provides a small proof boundary:
candidate generation may be incomplete or heuristic, but cannot make a program acceptable without
a derivation checking its original body. An inferred contract is not a trusted declaration.
This is an intended soundness reduction to the checking rules, not a claim that the current checker
is proved sound: the known cyclic-constraint counterexamples remain relevant regression tests.

Checking must propagate expected arrow types into lambdas, check each reachable pattern branch,
and give pattern-bound values refinable local types. For a known input `D` and pattern `P`, the
branch reasoning concerns `D & P` and `D & ~P`; it must not assert `D <= P` globally. Exposing one
encoded layer uses the existing fold/unfold derivations, with their obligations retained.

At each recursive call, check all arguments against the shared contract and use its result type.
Do not export the caller's branch assumptions as assumptions of the callee. The callee can still
refine its own input when checking its body. For multiple parameters, check every parameter, even
if it is unchanged at the recursive call.

Every branch result must satisfy the candidate result; every operation and evaluated argument
must check even when its result is unused. Exhaustiveness remains required. A wrong candidate
may fail quickly or reach a resource limit; neither outcome is a proof of the candidate. A solver
budget is a useful operational backstop, but this proposal does not prove termination of CTML's
general validation judgment.

### Precision policy

Preserve ordinary context-disjunctive inference outside recursive boundaries. Inside a recursive
body, retain local refinements, but use the selected summary at recursive calls. Begin with one
summary per recursive binding; add a finite collection of constructor-indexed summaries only if
real examples need the extra precision. Multiple summaries introduce their own coverage and
cross-call obligations and are not part of the first prototype.

Some valid functions will require correlations across recursive calls that one summary loses.
Failing to infer them is an explicit precision tradeoff. Keep their original programs as inference
failures; support checked explicit contracts rather than weakening obligations or changing their
algorithms. A bounded fallback to the current inference path is an option for unsupported shapes,
but should not silently restore the same long timeout on every supported consumer.

## Alternatives considered

| Approach | Assessment |
| --- | --- |
| Simplify the completed guarded scheme into a summary | Attractive as a small change, but even supplying the right summary to existing subtyping fails on unary `step`. A sound type-directed abstraction still needs a proof and better validation. |
| Share polymorphic instantiations as in FCCTI+ | Useful for fresh-instantiation growth. Needs origin/context tracking and handling of rigid variables and guards; current evidence does not establish it as sufficient. |
| Finite abstract contexts plus worklist saturation throughout subtyping | General direction, but requires an abstract domain for CTML's guarded types, a simulation argument, and a finite bound vocabulary. Much larger than a first recursive-consumer prototype. |
| Cache completed subtyping judgments | Complementary optimization. Keys must account for assumptions, variable kinds, bounds and trail-dependent results; it does not select the desired recursive invariant. |
| Drop guards or combine all branch requirements indiscriminately | Unsuitable. Dropping a guard can admit an invalid recursive argument; requiring the scrutinee to satisfy both disjoint constructor patterns makes useful domains empty. |
| Accept a repeated subtyping cycle | Unsuitable. Recursive calls justified by `fix` differ from circular subtype proofs; existing cyclic-constraint counterexamples still apply. |

## Suggested implementation sequence

1. Add expected-type checking for recursive-body validation, including branch-local bindings.
   Exercise supplied candidates first: unary `walk`, nested head refinement, invalid recursive
   arguments, invalid head operations, missing branches, and branch-local assumptions that must
   not escape. Reuse the existing rigid-element `map` control for payload relationships.
2. Preserve the recursive binding boundary, synthesize the smallest positive structural template,
   and validate it. Acceptance requires unannotated `walk` and `length`, meaningful result types,
   valid concrete calls and rejection of malformed tails. An empty domain is not success.
3. Extend candidate collection to reconstruction and callbacks (`copy`, then `map`), checking
   mixed-element calls and wrong callback/result types. Test that unrelated flow-correlation
   examples keep their precision.
4. Reassess Nofib `take`, `filter`, `max_`, and `addj` individually. Do not claim that these more
   complex examples follow from success on unary traversal.

The first stage is a checker improvement with explicit candidates; the second and third deliver
inference. This staged approach separates the correctness of checking a summary from the quality
of selecting one. Substantial checker changes remain proposals for review, as required by the
porting roadmap.

## Validation of the original proposal

The baseline has 53 passing CTML files. With the new controls, all 54 files pass in 5.8 seconds;
the focused file processes in 1.5 seconds. Passing includes the three explicitly marked checking
limitations, not successful inference of those programs. Existing golden files are unchanged.
No Scala code is modified. Run `sbt --client "dtest ctml/ctmlRecursiveSummaryChecking"` for the
focused controls and `sbt --client "dtest ctml/"` for the suite.

## Checking a recursive consumer against a contract

For `fun finite(t: MandTree): Bool`, let `H = MandTree → Bool`. The translator applies the
declared `fix[H]` to the original step checked at `H → H`. Expected-type checking binds the two parameters at their domains.
A lambda ascribed at an arrow can use this checking judgment directly as well.

When a lambda or immutable let binds the scrutinee of an ordered match, its input domain
can be split. Checking the same abstraction at `P → R` and `Q → R` gives their intersection.
Arrow domain distribution then gives `(P ∨ Q) → R`. Both checks share the captured environment.
For each input alternative the checker follows the source tests in order. A proof of
`P ≤ Q` or `P ≤ ¬Q` selects the appropriate side. Otherwise both residuals must check.
A final test with no alternative requires coverage. The obligations from all checks are
retained together, which can cost precision for captured variables.

For a positive carrier `D = ∀X. {F(X) ≤ X} ⇒ X`, the simplifier and checker share a decoder.
Lower guards on the same owner can be joined. The fold gives `F(D) ≤ D`, so monotonicity gives
`F(F(D)) ≤ F(D)`. Instantiating the universal at that pre-fixed point gives `D ≤ F(D)`.
This exposes a union of input alternatives without sending the whole unfolding to proof search.
A rigid alias with equal bounds can use its definition. An extra upper guard or a negative
occurrence of the owner makes the shortcut inapplicable.

| Mandel2 definition | Solver calls |
| --- | ---: |
| Before contract checking, with parameter and result annotations | 20,001 (budget exhausted) |
| Supplied contract, solver proves the unfolding (campaign comparison) | 9,797 |
| Supplied contract, direct positive unfolding | 413 |
| Discover the contract and check it, solver proves the unfolding (campaign comparison) | 10,003 |
| Discover the contract and check it, direct positive unfolding | 992 |

## Discovering the contract

A closed chain of unary patterns at the synthetic fixed-point
application can propose its own domain. A nonrecursive arm supplies a candidate nominal result
`R`. Ordinary inference on each arm, with a fresh rigid `X` and `self : X → R`, gives one
layer of the input. For Mandel2 the arms give:

| Arm | Required input | Result |
| --- | --- | --- |
| `Leaf(c) then c == c` | `Leaf ∧ {colour: Top}` | `Bool` |
| `NS(l,r) then self(l) && self(r)` | `NS ∧ {l: X} ∧ {r: X}` | `Bool` |
| `EW(l,r) then self(l) && self(r)` | `EW ∧ {l: X} ∧ {r: X}` | `Bool` |

The equality only requires the colour field to exist. In the supplied-contract control the
leaf retains `colour: Int`. In `routed`, using the other field for addition recovers
`NS(X, Int) | EW(Int, X)`. The selector orders the tag and fields consistently, takes the
union of the domains and closes it at `X`. Checking the full original step validates the
proposal. A type error or local search cut falls back to ordinary inference. A global budget
exhaustion terminates the operation. Fallback also pays for the attempt to infer the arm types.
In the Sorting benchmark, `quickSort` retains its inferred type and takes 3,125 solver calls,
up from 1,615. In RSA, `and_` takes 394 calls and its inferred domain admits a proper singleton
Boolean list while rejecting a non-list tail.

Input-dependent results remain open. In `probe`, an `End` returns an integer and a
`Step` returns a Boolean. A recursive call on a known `End` must still support addition.
The two projections of `(End → Int) ∧ (Node → Bool)` validate the respective branches.
Widening all results to `Int | Bool` loses the necessary fact at that call. A next experiment
could propose one result per distinguishable input and validate each arrow with the same
overloaded self. The current selector promises a checked contract, with no principality result.

The focused tests are [supplied contracts](../../../../../../test/mlscript/ctml/ctmlRecursiveContract.mls),
[child inference](../../../../../../test/mlscript/ctml/ctmlChildLayer.mls) and
[dependent results](../../../../../../test/mlscript/ctml/ctmlChildResult.mls).
The [Mandel2 worksheet](../../../../../../test/mlscript/ctml/nofib/mandel2.mls) exercises the
implicit builder/consumer composition and positive and negative result checks on `main()`.
