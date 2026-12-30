# Verification record

## Mathematical specification

The namespace is `Springs`. The lattice is the centre and two full rays of natural-number indices with alternating displacement signs. `Free` and `Joint` are the actual free and three exceptional rows. `Mode Sq` uses infinite summability of squared real amplitudes. `Mode Bdd` uses uniform bounds on the rays.

`Spec` uses the real Weyl criterion. Its alternatives are a nonzero square-summable eigenmode or a sequence of finite-support unit vectors with squared residual tending to zero. `UnitCut` and `defect` include the centre, both neighboring sites and every relevant free row, including the first zero site after a cutoff. Section 5 explains equivalence to complex operator spectrum for this bounded self-adjoint problem. That general equivalence is background in the paper.

The formal proof derives the following facts from these definitions.

- `tailEq`, `reduce`, `construct` and `noEdge` establish the decay law, both directions of the determinant criterion and edge exclusion.
- `exactOfApprox`, `exterior`, `below` and `inBandEdge` treat possible approximate spectral points, including a direct unit sequence at 4.
- `spectralPartition` gives a complete exterior test. Each branch has a unique exterior root precisely when its edge test exceeds one. Both the ordering and exact resonance criterion are included.
- `topExists`, `spectralBudget`, `sharpEnds` and `sharpEquality` use the greatest element of the spectral set. The variables s and r denote the sum and squared difference of the stiffnesses. The upper endpoint uses the continuous extension in the parameter r only.
- `comparePeak`, `highTest` and `plateau` give strict comparison above the band and the exact thresholds.

The paper also discusses the interior of the band, simplicity by reconstruction, limits of maximizing allocations and a threshold expansion. These are analytic consequences presented on paper, outside the list of machine-checked statements.

## Build and trust

Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The only project source module is `Adjacent`. Direct compilation with the prebuilt pinned libraries used `lean -j1 Adjacent.lean -o Adjacent.olean`. No other project module or precomputed result is imported. The portable Lake configuration and lockfile describe the same dependencies.

A second build from a fresh source copy with an empty output directory gave the same result. The eight axiom queries at the end of the file returned exactly `propext`, `Classical.choice` and `Quot.sound` for every queried result. The file uses no proof placeholders, project axioms or external decision procedures. The release excludes compiled objects and dependency caches.

