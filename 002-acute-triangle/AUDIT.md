# Proof audit

## Environment

Lean 4.19.0 with mathlib pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The accompanying manifest fixes the transitive dependencies.

The three modules were rebuilt with no prior local object files in the module search path. The compiler ran serially with the pinned dependencies and the working directory on the Lean search path. The effective compiler commands were

```sh
lean -j1 Geometry.lean -o Geometry.olean
lean -j1 AnalysisCore.lean -o AnalysisCore.olean
lean -j1 Triangle.lean -o Triangle.olean
```

All three exited successfully. Each of the following declarations reported exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| Declaration | Checked statement |
|---|---|
| `Tri.side_test` | Four distinct equilibria iff the determinant and the polynomial filter accept |
| `Tri.nonzero_eliminant` | The eliminant evaluated at 2 is positive for every real parameter |
| `Tri.crit_unique` | The admissible critical pair is unique when it exists |
| `Tri.optimal_strict` | The strict minimum angle bound suffices |
| `Tri.optimal_closed` | The weak bound suffices outside the specified similarity class |
| `Tri.sharp_example` | The exceptional shape is acute, attains equality and has exactly three equilibria |

## Interpretation

The model uses affine barycentric coordinates. The three quadratic distance forms and the inverse-fourth-distance force balance define the equilibrium set in `Geometry.lean`. The count uses set cardinality, so a multiple equilibrium contributes once. Sorting the squared sides is a relabeling. The minimum angle is encoded by the law of cosines on acute triangles, where the squared cosine reverses order.

`AnalysisCore.lean` verifies the derivative identities, the full positive coefficient certificate, and the integrating factor. `Triangle.lean` handles the count, the determinant, and the sharp comparison. The real-algebraic criterion includes equality cases. Root isolation software, the historical discussion, and the typesetting are outside the formal statements.

