# Verification record

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source was checked in a fresh build directory with only the pinned dependency libraries and the new modules on the relevant import path. Each module was compiled in dependency order with the single-threaded Lean executable, using the equivalent of the following commands in the provisioned environment.

```sh
lean -j1 FiveFields/Base.lean -o FiveFields/Base.olean
lean -j1 FiveFields/Geometry.lean -o FiveFields/Geometry.olean
lean -j1 FiveFields/Nodes.lean -o FiveFields/Nodes.olean
lean -j1 FiveFields/Cusp.lean -o FiveFields/Cusp.olean
lean -j1 FiveFields/Bounds.lean -o FiveFields/Bounds.olean
lean -j1 FiveFields/Final.lean -o FiveFields/Final.olean
lean -j1 FiveFields.lean -o FiveFields.olean
```

All seven checks succeeded. The compiler reported one redundant tactic sequencing style warning and two unused parameters. No proof holes or additional axioms were used. Each of the following declarations printed exactly `[propext, Classical.choice, Quot.sound]`.

| Declaration | Content |
|---|---|
| `Five.unique_cusp` | Unique joint zero in the stated rational box. The function J is −S″/2. |
| `Five.folds` | Existence of four ordered critical points and the full sign pattern above the cusp. |
| `Five.Folds.order` | Strict height comparisons and a point to the left of the first minimum above the first maximum. |
| `Five.region` | Equivalence for the complete real solution set at positive β. Necessity includes the strict spacing threshold. |
| `Five.projection` | Exact open ray of admissible positive inverse temperatures. |

The witness arguments to the last three declarations are supplied by the first two. The criterion uses the existence theorem for the folds, so the universal quantifier over fold data cannot be vacuous in the admissible range. The Lean predicate Eleven states equality of the full solution set with zero and five ordered pairs of opposite roots.

The finite comparisons use integer powers and kernel reduction. The separate analytic discussion of nonpositive temperatures, the value at zero of the continuously extended ratio, and the implicit-function description of the individual field slices are supplementary to these declarations. The paper and code concern distinct fixed points and make no inference about equilibrium coexistence.

