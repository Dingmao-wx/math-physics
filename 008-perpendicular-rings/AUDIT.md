# Verification record

The single source module was checked from a clean output directory on 2026-12-29. The compiler was Lean 4.19.0, using mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The supplied Lake manifest pins that revision and the transitive dependencies.

The local serial runner supplied the Lean library search path and executed the equivalent of the following command with an empty build directory.

```sh
lean -j1 Perpendicular.lean -o build/Perpendicular.olean
```

The compiler exited with code 0 and produced the object file with no diagnostics. This check used prebuilt mathlib libraries. Reproduction with Lake is described in the README.

## Statements checked

All names below belong to the namespace `Perpendicular`. For each row, `#print axioms` reported exactly `[propext, Classical.choice, Quot.sound]` for every listed declaration.

| Declaration | Content |
|---|---|
| `regular_iff` | Geometric exclusion of the two circles |
| `evaluation` | Both angular integrals evaluated on the regular set |
| `classification` | Equivalence between the derivative condition on the regular set and the full axial list |
| `no_mixed` | All pairwise coordinate products vanish |
| `number` | Cardinality three at the threshold and five otherwise |
| `unit_points` | Explicit five-element set for equal total charges |
| `unit_counts` | Total and three coordinate-plane cardinalities |
| `open_empty` | Every strict sign region is empty of critical points |
| `closed_three` | Every closed octant contains three critical points for unit total charges |

The space is a product of three real lines. Squared distances are coordinate sums of squares. Criticality uses `HasFDerivAt` with the zero continuous linear map, away from both sources. The proof evaluates the averages using a periodic correction to a linear primitive, transfers the derivative by local equality, then solves the scalar equations including the collision case. The general circular-average lemma is reused from a companion proof for coaxial rings and is included and rechecked here.

There are no proof placeholders, extra axioms or external computational certificates. The local Taylor analysis, the observation on restrictions to symmetry planes and the scaling remarks in the paper are outside the formal statements. No numerical experiment is required.

