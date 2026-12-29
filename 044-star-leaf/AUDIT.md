# Verification record

## Environment and build

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source imports only mathlib modules. The final single-module check used the prebuilt dependencies at the locked revision. The serialized runner invoked the equivalent of the following command with a fresh output path and a configured Lean search path.

```sh
lean -j1 StarLeaf.lean -o build/StarLeaf.olean
```

The final check exited successfully without warnings. The portable Lake configuration pins the same dependencies. The local check used the existing installation, without fetching packages or running a full Lake rebuild.

## Scope

* `step` averages neighbours across the two parts. `powers` starts from a single leaf and takes pairs of steps. `amp` is the real even-power series for the leaf entry after removal of the scalar phase.
* `formula` evaluates the infinite series from these definitions. `no_strict` excludes unit mass on two distinct leaves with both entries nonzero.
* `arithmetic` proves the parity restrictions and the two branches from the integer frequency equation. `align` constructs odd positive indices for the upper bound.
* `resonant` takes positive natural parameters, coprimality, the rational frequency identity and distinct leaf indices. It derives the two branches, a bound for every real time, and the existence of a positive time with the stated deficit. The proof includes the phase constraint, the trigonometric estimate and the weighted inequality.

The paper explains the change of coordinates from the normalized Laplacian, why pair mass characterizes pair support, and the consequences for limits, infinite families and irrational rotations. These interpretations and corollaries are outside the Lean statements. No claim is made that the finite upper bound is the exact minimum.

## Kernel dependencies

Each of the five `#print axioms` reports for `StarLeaf.formula`, `StarLeaf.no_strict`, `StarLeaf.arithmetic`, `StarLeaf.align` and `StarLeaf.resonant` lists exactly `[propext, Classical.choice, Quot.sound]`. The source contains no placeholders, new axioms or external proof oracles.
