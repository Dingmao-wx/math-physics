# Verification record

## Kernel verification

One source module, Harmonics.lean, was rebuilt without a local compiled module. The verification command was `lean -j1 Harmonics.lean -o Harmonics.olean` under a shared low-priority launcher with the matching mathlib library path. The compiler exited successfully. Lean 4.19.0 and mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b are pinned for reproduction. The standalone Lake commands are provided in README.md. The release was checked against the existing local libraries without downloading a second copy.

Each of the sixteen axiom reports in the file returned exactly `propext`, `Classical.choice` and `Quot.sound`. There are no project axioms, proof placeholders, external solvers or numerical oracles.

## Statements

The namespace is `RingLock`. The natural number in `Physical` counts ordinary edges, so it is one less than the total cycle size in the paper. The real parameter r in `classification` is fixed uniquely by the stated size relation. The use of r as a signed slope in the generic window lemmas allows both rows of the table to share a proof.

* `flowD`, `modes`, `canonical`, `closure` and `conversion` connect the trigonometric current and derivative, the constrained quadratic form on all ordinary-edge variations and the angle chart.
* `classification` gives an equivalence for every ordinary angle in (0, pi). `uniqueCell` separates the indices. `binaryPhysical` treats pi, including parity.
* `Grid.half`, `lowWindow`, `highWindow` and `threshold` give the unique threshold, uniqueness above it and nonexistence at or below it. The reciprocal coordinate is 1/(2a).
* `fold` proves the simple critical-point test in that coordinate. `split` and `transverseFactor` give the regular longitudinal derivative, zero transverse weight, exact positive multiplier and nonzero crossing derivative.
* `twoGroups`, `groupJets`, `bendD` and `transverseJets` prove the current identities and the nonzero linear and negative quadratic coefficient tests. `binaryJets` proves the binary crossing and exact critical potential difference.

## Interpretation

The formal theorem is a classification by equal currents, strict Hessian positivity and bifurcation tests. Vertex reconstruction, symmetry multiplicities, the implicit-function interpretation of the tests, the nonlinear gradient stability arguments and the additional statements about split equilibria are proved in the paper. These dynamical consequences are outside the Lean statements. No general classification of equilibria with arbitrary edge multiplicities is asserted.
