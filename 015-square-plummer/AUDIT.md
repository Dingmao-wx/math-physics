# Verification record

## Build and dependencies

The delivered source was assembled into one fresh module with no pre-existing object for that module. It imports only mathlib. A local low-priority single-slot launcher set the library search path to the existing pinned package builds and invoked the equivalent of

```sh
lean -j1 SquarePlummer.lean -o SquarePlummer.olean
```

The process exited successfully. The version command printed 4.19.0. The lock file pins mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. No new dependency installation was used. The portable Lake configuration is supplied for reproduction. The check used the existing library build directly.

The source ends with sixteen axiom reports. Every report listed exactly `propext`, `Classical.choice` and `Quot.sound`. There are no admitted proofs, additional axioms or native decision procedures. The build produced tactic sequencing warnings and suggestions to use ring_nf. These do not add logical assumptions.

## Statements checked

All names below are in namespace `Square`.

| Result | Meaning |
| --- | --- |
| `squareDiagram` | Unique fold parameter, exact outer mode interval and radius uniqueness, all plane local maxima, axial restriction and fold order |
| `classification`, `diagram` | Existence and uniqueness on the three open parameter branches, endpoint exclusions and central signs |
| `axes`, `vertex`, `edge` | Derivative zeros for the original potential and reduction on the two types of ray |
| `toRay`, `fromRay` | Both directions of the rational parametrization, including recovery of the parameter |
| `regular`, `normal` | Positive local coordinate derivative and exact radial factorization |
| `orderA`, `transverse` | Strict partial derivative ordering and simple transverse zero on a side ray |
| `central`, `cubic` | Linear term of the squared-coordinate partial along every line at central degeneracy and nonvanishing of the resulting cubic vector away from zero |
| `foldOrder` | Radial partial expressed near the fold as a positive continuous multiple of a function with zero first derivative and negative second derivative in a regular increasing coordinate |
| `exchange` | Unique sign change of the outer-to-center squared height difference, strictly between the local transitions |

## Reading the scope

The formal plane is a pair of real coordinates. A point is in the smooth domain when `Good D (x^2) (y^2)` holds. For D greater than one this is automatic by `good_soft`. For D equal to one the condition removes exactly the sources, as shown in Section 2. The statement uses the ordinary `IsLocalMax` predicate. The bridge `local_iff` uses signed square roots and works at zero coordinates.

The analytic field orders use the factorization of the Cartesian derivative in `dx`. On a vertex ray the coordinate s = x² is regular at every positive x. At the center, substitution of t = r² in `central` and multiplication by the linear coordinate factors gives the cubic field. The exchange result compares the squared positive heights using D times the outer height squared minus 16.

The geometric scaling, radius-to-orbit counting, interpretation of signs as Hessian types, compactness for attainment, explicit potential Taylor coefficients and decimal enclosures are explained in the manuscript. These are not separate kernel-checked statements. The manuscript supplies a rational check for the brackets. No floating-point estimate is a premise of the proofs.

