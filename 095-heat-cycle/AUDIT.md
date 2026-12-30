# Verification record

## Build

The sole project module, `Antipodal.lean`, was compiled from source with Lean 4.19.0 and mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b). A single-threaded Lean invocation used the prebuilt dependency search path and the arguments `lean -j1 Antipodal.lean -o Antipodal.olean`. The clean compilation exited successfully. The Lake files specify the portable environment. No fresh dependency fetch or full Lake rebuild was performed.

## Statements and dependencies

Each declaration below is in the namespace `Cycle`. Every included `#print axioms` command reported precisely `propext`, `Classical.choice` and `Quot.sound`.

| Declarations | Content |
| --- | --- |
| `initial`, `heatODE`, `evenHeat`, `reflectEnd` | Spectral solution on the folded cycle, initial data, differential equation in scaled time and both reflection conditions |
| `weakGap`, `finiteRoot`, `disappearance` | Exact neighbour gap, unique positive crossing, strict signs on either side |
| `Ldiff`, `limitRoot` | Termwise derivative and unique positive continuum zero |
| `corrected`, `expansion`, `firstCorrection` | Moving-time limit of the finite gap, displacement of the zero, existence and uniqueness with strictly negative derivative |

The weak point is indexed by zero. The folded coordinates run from 0 to n, with matching ghost values at the endpoints. The file constructs the heat solution explicitly and verifies its defining equations. It uses no hypothesis on a supplied heat kernel. The definitions at natural indices below 2 play no role in the limiting statement.

The formal coefficient is the negative quotient of the series `R q s 0` and `D q s`. The paper also writes this using the second derivative of the limiting gap. The formal asymptotic result is convergence of the rescaled difference, equivalent to a little-o remainder at order n⁻². The sharper order n⁻⁴ bound, the full profile argument and the change of physical rate are proved or explained in the paper only.

## Scope of the literature comparison

The references in the paper give the closest background identified in a targeted search of cycle kernels, passage times, circular scale space and lattice kernel expansions. No equivalent formula for this finite crossing and its displacement was located. This is a limited search and makes no priority claim.
