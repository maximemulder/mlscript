# CTML Nofib with explicit fixed-point types

This suite mirrors the 38 benchmarks, shared prelude, and two prelude worksheets in
[Nofib](../nofib/README.md). Direct recursion uses the same `fix` combinator as the original
suite. The 374 converted bindings supply their recursion types as `fix[T](self => ...)` and
let CTML infer their function bodies. Selected bindings also annotate the recursive parameter
or the expression being matched. The two existing explicit controls retain their annotations.

The benchmark algorithms, existing call sites, inputs, and solver settings match the original
worksheets. Type aliases name the data shapes used by the supplied types. The `:fixme` directives
and golden output record the outcomes for this variant. A caller whose prerequisite has no type
supplies no evidence about the caller judgment.

```sh
sbt --client "dtest ctml/nofib-annotated/"
sbt --client "dtest ctml/nofib/"
sbt --client shutdown
```

## Additional annotations

Trials in 12 worksheets varied the recursive parameter, ordinary parameters, and result types.
For selected matches, a type ascription exposed the constructor fields and retained the
recursive types on the children or tail.

| Existing worksheet operations | Original | Explicit `fix[T]` | With additional annotations |
| --- | ---: | ---: | ---: |
| Successful operations | 1,232 | 1,190 | 1,205 |
| Budget exhaustions | 221 | 120 | 118 |
| Solver calls across all outcomes | 6,597,935 | 4,637,529 | 4,685,989 |

The additional annotations recover nine definitions and six existing caller checks at the
same budgets. The 1,190 operations that already checked with explicit `fix[T]` cost exactly the
same. Four new Power calls also check, and its wrong-result control and RSA's existing
malformed-list control both reach a subtype rejection.

| Definition | Original solver calls | Explicit `fix[T]` | With additional annotations |
| --- | ---: | ---: | ---: |
| [Mandel2 `build_tree`](mandel2.mls) | 7,580 | Budget exhausted | 16,940 |
| [CSE `ltGraph`](cse.mls) | 11,567 | Budget exhausted | 10,947 |
| [RSA `and_`](rsa.mls) | 60,312 | Type error | 3,637 |
| [Power `extract`](power.mls) | Budget exhausted | Type error | 13,740 |
| [Power `dotMult`](power.mls) | 10,401 | Type error | 13,249 |
| [Power `negatePs`](power.mls) | 6,508 | Type error | 10,009 |
| [Power `dotMultSndLz`](power.mls) | Budget exhausted | Blocked on `dotMult` | 10,739 |
| [Power `integral`](power.mls) | Budget exhausted | Type error | 13,039 |
| [Power `integralLz`](power.mls) | Budget exhausted | Type error | 13,011 |

Typing the recursive parameter of `build_tree` brings it under the 20,000-call ceiling, and both
existing calls check. With only `fix[T]`, it needs 25,891 calls in a 100,000-call probe.
[Mandel2](mandel2.mls)

The match ascription alone lets `ltGraph` check at 11,878 calls. Its existing caller requires
the result to be nonempty, so the supplied result type records the entry emitted for the root.
With only the original `fix[T]` annotation, the 100,000-call probe reaches a subtype rejection
after 24,340 calls. [CSE](cse.mls)

Mandel2's `finite` still fails. The one-layer match ascription reaches a subtype rejection in
3,838 calls, and original inference exhausts 100,000 calls. Power's `addPs` exhausts 100,000 calls
in the original, with `fix[T]` alone, and with one-layer match ascriptions.
[Mandel2](mandel2.mls) · [Power](power.mls)
