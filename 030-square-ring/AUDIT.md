# Verification record

The checked source is a single Lean module. The compiler was Lean 4.19.0 (commit 6caaee842e94) with mathlib pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b. The clean check ran the equivalent of `lean -j1 SquareRing.lean -o SquareRing.olean` through a serial launcher, using prebuilt dependencies. There was no prior module output in the search path under this module name. The portable Lake commands are documented in the README.

All 17 printed declarations in namespace `Square` reported only `propext`, `Classical.choice` and `Quot.sound`. The clean check produced no diagnostics.

| Part | Audited declarations |
| --- | --- |
| Scalar differentiation and shape | `kd`, `ed`, `peak_exists`, `Peak.only` |
| Transition set | `foldCurve`, `Peak.stationary` |
| Full-plane counts | `classification`, `bound`, `sharp` |
| Truncated counts | `innerAnti`, `innerTwo`, `Turns.innerThree`, `liftInner`, `truncated`, `insideSquare` |
| Sharp inner maxima | `squareMax`, `diskMax` |

The starting predicate is the explicit pair of Cartesian force equations. A point is encoded by an element of `Fin 4` and Cartesian coordinates in a half-open quarter of the plane, with the sector and source restrictions enforced by `Balance`. The angular restriction, scalar reductions, turning points, endpoint comparisons and finite counts are proved in the module. The `Turns` and `Peak` structures package proved properties. No numerical approximations to the critical radii enter the checks.

The paper supplies the change of units, differentiation of the original potential to obtain the force equations, and the geometric reading of the coordinate and cutoff conventions. It also gives the higher-order derivative, cusp and branch-slope arguments as supplementary analysis. The certificate establishes the locus of stationary roots, branch monotonicity and counts without requiring these supplementary claims.
