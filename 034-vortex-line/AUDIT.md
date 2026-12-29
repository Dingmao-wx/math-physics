# Verification record

## Environment

The source was checked from scratch by Lean 4.19.0, commit `6caaee842e94`, using one worker and the existing mathlib build at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The scheduler invoked the equivalent of `lean -j1 Vortex.lean` with the library search path set to the prebuilt dependencies. The only project source required is this file. The final run exited with code 0 and no warnings. No new package download or separate fresh Lake build was used.

## Scope

| Declarations in LineVortex | Content |
| --- | --- |
| force_iff, unique_balance, X_zero, X_top | Balance in outer-radius units, unique shape and scale, both parameter limits |
| distances, coordinates, parity | Pairwise weights and invertible change from the four physical rows to even and odd coordinates |
| kernel, onto, diagonal | The quotient removes the two trivial directions in each displacement component and diagonalizes the weighted operator |
| growth_iff, physical_rates, classification | Both directions of the positive growth-rate characterization, existence and strict ordering |
| extrema, ends | Strict decrease, exact open images and one-sided limits for both rates and their difference |
| coalescence | Limit of q times the rate difference |
| endpoint_square | The limiting reduced matrix squares to five fourths times the identity |

All 17 declarations above were checked with `#print axioms`. Every report listed exactly `propext`, `Classical.choice` and `Quot.sound`. There are no additional axioms, proof placeholders or native evaluation steps.

## Interpretation

The formal problem starts from the two scalar force equations and the four-row weighted difference operator of the linearization. The physical ordering inside the file is positive outer, positive inner, negative outer, negative inner. The predicate `RawGrowth` imposes the eigenvalue equations after projection off the trivial directions, with a nonzero projected displacement. No spectral formula or monotonicity assertion is supplied as an input. The paper derives the operator from the nonlinear equations, identifies the trivial spectrum, explains the limiting geometry and applies the square identity to semisimplicity. These interpretive steps are analytic arguments in the paper.
