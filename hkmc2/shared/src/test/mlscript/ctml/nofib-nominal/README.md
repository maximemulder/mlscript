# Nominal Nofib

These worksheets pair with [the structural port](../nofib/README.md). They use its
benchmark terms, inputs, constructor names, helper implementations, and solver budgets.
Type declarations and ascriptions use nominal strict lists, lazy-list nodes, and delay
handles. Recursive benchmark data such as the Mandel tree, sorting trees, formulas, and
documents use typed nominal constructors.

The prelude preserves the structural port's distinction between inferred helpers and
trusted library signatures. Some benchmark adapters still infer structural records, and
tuples keep their original representation. A nominal constructor can generalize a field
to its declared type, so exact-shape assertions may lose information about the original
arguments. The worksheets retain those assertions and record the resulting type errors.

Run the nominal worksheets from the MLscript repository root.

```sh
CI=1 sbt --batch 'dtest ctml/nofib-nominal/'
```

The CI setting selects the runner's longer wall-clock limit. The worksheets retain the
same per-operation solver budgets as their structural counterparts.
