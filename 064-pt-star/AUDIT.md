# Verification record

## Scope

The formal starting point is the explicit four-by-four pencil in the common-amplitude basis. The paper proves the reduction from the full graph. The Lean parameter n is real and positive. The physical case uses a positive integer on each side.

- `formula` expands the matrix determinant. `threshold` characterizes the reality of all its zeros.
- `constant_threshold`, `all_optimal` and `asymptotic` treat the infimum, all detunings and the limit for arbitrary detuning sequences.
- `spectral_gap` supplies four linear factors of the determinant for every complex argument and identifies the six-distance minimum with `gapSq`. The metric is squared Euclidean distance. Multiplicities are retained.
- `low`, `middle` and `high` give the sharp fixed-gain bounds and all optimizers. `Peak` states attainment and the equality criterion for every competing potential.
- `joint`, `attained`, `square` and `physical_joint` verify the global bound, attainment, square geometry and equality condition in the physical gain variable.

The explanatory graph decomposition, worked example and elementary scaling deductions are in the paper. No perturbation bound or claim of priority is made.

## Clean source check

Lean 4.19.0, mathlib4 revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The delivered file imports only Mathlib modules. The clean check ran `lean -j1 Star.lean` via a serial launcher with prebuilt dependencies on the Lean search path. It exited with status 0. The Lake files give the portable build configuration. Dependency retrieval and a fresh Lake build were not run during this check.

The file ends with eleven `#print axioms` commands covering `constant_threshold`, `all_optimal`, `asymptotic`, `spectral_gap`, `low`, `middle`, `high`, `joint`, `attained`, `square` and `physical_joint`. Each reported exactly `propext`, `Classical.choice` and `Quot.sound`. There are no local axioms, unfinished proofs or native proof shortcuts.
