# Verification record

## Model and conventions

The sole project module is `SpinCenter.lean`. The namespace is `Spin`. The parameter r is 1/Q. The variable D is the scaled detuning (δ + r)/rⁿ. Site indices run from 0 to 2n + 2, with the middle at n + 1. The theorems use physical time t.

The real symmetric array `path` represents H − (Q + r)I. Its diagonal entries at the endpoints, centre and ordinary sites are −r, D rⁿ − 2r and −(1/r + r), respectively. The two nearest-neighbour diagonals have entries one. The finite real-linear map `gen` multiplies this array by −i. The evolution `walk` is defined by the exponential of t times that generator, acting on complex coordinates. The initial column `start` has a single unit entry at zero. The quantity `R` is the last coordinate of this evolution.

## Proof dependencies

The proof differentiates the exponential and uses skew symmetry to prove mass conservation. Applying the same identity to the image of the initial data under the generator yields a time-independent bound on every ordinary coordinate in `small`. The recursive weighted sums in `Arm.dt` telescope. Both arm hypotheses are proved from the path rows. The estimates `nearL`, `nearR`, `nearC` lead to `mode_bound`. The two roots and their weights are computed in the file, and `combine` uses their second moment to cancel detuning dependence. No effective evolution hypothesis or spectral gap assumption is needed.

## Kernel check

The assembled single source was compiled afresh with Lean 4.19.0 and prebuilt mathlib v4.19.0. The portable manifest pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With the library search path already set by the serial build wrapper, the compiler invocation was

```sh
lean -j1 SpinCenter.lean -o SpinCenter.olean
```

It exited successfully. The check used no prior project object as an import. No fresh dependency download or separate Lake build was performed. The source includes seven explicit `#print axioms` commands. Each printed precisely `[propext, Classical.choice, Quot.sound]`.

| Theorem | Verified statement |
| --- | --- |
| `Spin.transfer` | Uniform complex amplitude estimate for the actual shifted path |
| `Spin.probability` | Uniform probability error, with constant 96 |
| `Spin.limit` | Probability convergence at fixed n, D and scaled time |
| `Spin.readout` | Finite-r loss bound at the resonant readout |
| `Spin.detuning` | Positive gap in modulus up to the explicit error whenever the absolute scaled detuning is bounded below at the peak |
| `Spin.early` | Uniform positive modulus gap for the limiting profile up to any earlier scaled time |
| `Spin.calibration` | Peak probability tends to one as r and D tend to zero, allowing n to vary |

The necessity statement follows from the quantified detuning gap. The pre-peak probability claim combines the early gap with the amplitude error. These implications are explained in the paper. The extra resolvent calculation, spectral interpretation, three-site boundary case and later-readout classification are analytic arguments outside the formal statements. No assertion of optimal finite-Q tuning or optimal error constants is made.

