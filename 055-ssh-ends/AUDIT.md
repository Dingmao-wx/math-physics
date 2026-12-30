# Verification record

The single source Dimer.lean was checked from scratch with Lean 4.19.0, using the prebuilt mathlib environment at revision c44e0c8ee63ca166450922a373c7409c5d26b00b. No project modules are imported. The dependency lock and Lake file specify that revision. The local verification used the compiler directly with dependencies on the Lean search path. No networked package rebuild was performed.

```sh
lean -j1 Dimer.lean -o Dimer.olean
```

Exit status was zero. Each of the fifteen print commands at the end of the file reported exactly the following dependencies.

```text
[propext, Classical.choice, Quot.sound]
```

| Theorems in Chain | Scope |
| --- | --- |
| parameters, emptyUniform | Positive unequal hoppings give the parameter record. Equal hoppings give an empty interval. |
| site_iff, spectral, reflect, noBoth, siteCount | Nonzero site solutions, two branch equations, negative potentials, disjointness and cardinality for all positive cell counts. |
| modes, closedZ, closedUpper | Transfer eigenvectors and multipliers, exact branch formulas. |
| finiteLengths, bulkLength, window | Critical products in Eq. (5) and both limits in Theorem 3 in the equivalent normalization with n times the level. |
| tune, tuneD | Exact potential difference formula and nonzero derivative. |

The eigenvalue set is represented by the staggered site equations including both ghost boundary values. The paper explains the gauge change, simplicity and how to read the multiplier as a length. The formal limits use the open gap parameter approaching the edge from inside. The paper converts these to physical potential units and interprets the decaying slope on the half-line. See Section 6 for details.

The PDF was built twice from main.tex with pdfLaTeX. All five pages were rendered for inspection. The PDF has empty author and creator fields and no attachments.
