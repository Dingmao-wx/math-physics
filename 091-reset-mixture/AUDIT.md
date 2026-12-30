# Verification record

The checked target is the dimensionless mean given by the renewal formula in Eq. (2) of the paper. The proof includes the identity with the hyperbolic expression, the zero extension, sharp local bounds, existence of optima, the threshold and its sign test, the limits of every optimal selection and stability at unique optima. The stochastic derivation and conversion of physical units are given on paper. There is no formal construction of a Brownian process in this package.

## Build

The clean check used Lean 4.19.0 and mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both project object files were removed before checking. The following invocations ran serially with the project directory and prebuilt dependencies on the Lean search path. Each exited successfully.

```sh
lean -j1 Series.lean -o Series.olean
lean -j1 Reset.lean -o Reset.olean
```

The Lake files pin the same dependency for portable builds. The verification used the direct compiler with existing dependencies. No network build was performed.

## Kernel dependencies

The ten `#print axioms` checks in `Reset.lean` reported exactly `[propext, Classical.choice, Quot.sound]` for each declaration below.

| Declarations in Reset | Scope |
| --- | --- |
| formula, fzero, center | Hyperbolic identity, extension, midpoint |
| unique, count, sharp | Local minima and attained bounds |
| optExists, transition | Existence, optimal sets and one-sided limits |
| stable, far | Continuity at singleton optima and the case c ≥ 5 |

Both modules use only ordinary proofs over mathlib. No new axioms, proof placeholders or native proof oracles occur. The analytic theorem quantifies over all real c > 1 and all admissible weights. The center uses the normalized parameters c = 1 and q = 0.

## Relation to prior work

The mean and numerical observation of jumps in this geometry are credited to Julián-Salgado, Castro-Villarreal, Dagdug and Boyer, [arXiv:2605.08414](https://arxiv.org/abs/2605.08414), especially Eq. (31) and Figures 5–7. The results here concern global analytic bounds and a necessary and sufficient test.
