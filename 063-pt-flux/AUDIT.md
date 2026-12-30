# Verification scope

The source was checked as one fresh module with Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`, using existing compiled dependencies. The compiler command within the prepared search path was `lean -j1 FourCycle.lean -o FourCycle.olean`. No earlier project modules occur in its import list. The portable Lake configuration pins the same revision. The audit used the compiler directly and did not fetch or rebuild dependencies.

All 20 final `#print axioms` queries returned only `propext`, `Classical.choice`, and `Quot.sound`. There were no errors or warnings in the successful run.

## Reading the certificates

All names are in namespace `Flux`.

- `physical` realizes the unit phase and checks its real parameter range. `determinant` verifies the spectral pencil by a row expansion. The parameter v in the pencil is signed. Only the scalar threshold uses its absolute value.
- `RealSplit` means that the quartic factors into four real monic linear factors, with equality tested for every real input. `spectrum` and `classification` express this identity directly on the determinant. `boundExists`, `boundUnique`, `strictFlux` and `half` calculate and order the squared thresholds.
- `expand` gives the exact Taylor identity. `Multiple` uses its constant and linear coefficients. `realPeak`, `flip`, `Peak.unique`, `branches`, `noPositive`, `symmetric`, `atZero` and `offAxis` cover sign, endpoint and nonreal cases.
- `nonzeroEP` proves a nonzero order-three minor via the adjugate and a double zero via the shifted determinant. `halfOrder` proves the squared polynomial and a square-free quadratic matrix annihilator. `originOrder` proves the determinant, cubic annihilator and a nonzero entry of the matrix square. These exact matrix statements encode the orders without a Jordan-form algorithm.

The paper supplies the standard interpretation of these certificates in terms of Jordan partitions. Gauge reduction, changes of units, the trigonometric description of the flux arc, continuity and the disconnected zero-hopping observation are explained in the text. No numerical spectral approximation enters the argument.

