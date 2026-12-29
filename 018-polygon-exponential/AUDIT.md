# Mathematical and build audit

## Environment

The toolchain is Lean 4.19.0. The pinned mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The local checkout used for elaboration had this same revision and toolchain pin. The Lake manifest records the transitive revisions. Dependencies and build products are excluded from the package.

## Interpretation of the theorems

The file `Polygon.lean` uses the namespace `Polygon`. The circumradius equals one, the variable k denotes κR, and the polar coordinate r is dimensionless. The theorem quantifies over representatives in the closed chamber from angle 0 to π/n. Here are the relevant declarations.

| Assertion | Declarations |
| --- | --- |
| Potential, exclusion of sources and vanishing of both polar derivatives | `potential`, `regular`, `stationary`, `deriv_force`, `deriv_torque` |
| Chamber localization and strict radial bound | `Jet.bound`, `Jet.weighted`, `torque_ne`, `localization`, `radial_interior` |
| Unique scale for each admissible radius | `tilt_order`, `threshold`, `compare_force` |
| Interval of vertex scales and inclusion of its endpoints | `spectrum_interval`, `threshold_test`, `vertex_bdd`, `classification` |
| Rational comparison at k = 1 and sharp edge threshold | `majorant`, `poisson_eq`, `poisson_der`, `edge_one`, `edge_exists` |
| Finite radius sets and exact comparisons on successive gaps | `ext_analytic`, `ext_nonzero`, `finite_radii`, `finite_blocks`, `gap_test`, `count_rule` |
| Square diagram | `square_classification`, `square_cut` |

The classification quantifies over n ≥ 3 and k > 0. No simplicity of the roots, localization, scale monotonicity, nonvanishing derivative orders or numerical inequalities about a polygon are supplied by the caller. The proof of the Poisson identity telescopes a finite trigonometric sum. The paper uses the equivalent geometric series.

The inverse scale is defined noncomputably. Its existence and uniqueness on the indicated open radial interval are proved separately. Each count is a mathematical real-comparison rule. The finite cover and the descending step are formalized. Exact real comparison, a numerical implementation of the search for intervals, and uniform complexity estimates are outside the claims.

Rotation into the chamber, recovery of physical units, and counting the n rotations of a boundary representative are geometric interpretations in the paper. Sections 6 and 7 supply further analytic conclusions about parameter branches, their endpoint limits and the local expansion. These additions are separate from the Lean classification at arbitrary fixed scale.

## Reproduction

Use the commands in [README.md](README.md). The project has one source module, which imports mathlib directly. A clean direct check uses `lean -j1 Polygon.lean -o build/clean/Polygon.olean` with the pinned libraries on the Lean path. The portable Lake commands select the same dependencies.

## Result of the clean build

The final source was compiled afresh to an empty output directory on 29 December 2026. The direct Lean check exited successfully. The only additional diagnostic was a non-failing tactic suggestion. Each of the six declarations below reported precisely `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

- `Polygon.classification`
- `Polygon.square_classification`
- `Polygon.square_cut`
- `Polygon.count_rule`
- `Polygon.finite_blocks`
- `Polygon.gap_test`

There are no local axioms, proof placeholders, or external computational certificates. The check used the existing pinned dependencies. The Lake instructions are for reproduction from the portable distribution.

