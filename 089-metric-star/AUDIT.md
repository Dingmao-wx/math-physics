# Verification report

## Statement

In namespace `StarGap`, `Arm` uses an edge function and its derivative on the closed interval, the second order differential equation, junction data and the Dirichlet condition at the other end. `Mode` matches the three arms. `Eigen` requires nonzero junction Cauchy data. The coordinate starts at the junction. The real classical solution formulation agrees with the usual operator formulation by elementary interval regularity, uniqueness of initial data and passage to real and imaginary parts.

`OrderedPair` requires two eigenvalues, strict order, no other eigenvalue below the second, and uniqueness of the ground-state derivative data once the common junction value is fixed. `star_gap` constructs such a pair and identifies the difference for every such pair. Its hypotheses on the physical parameters are nonnegative finite coupling and the open length range. It assumes no equation roots, derivative signs, separation estimates or extremal assertions.

`Shape` includes the strict derivative signs on all four open pieces, the two stationary equations, their second derivative signs, and strict monotonicity up to the turning points. `MaxAt` compares against all admissible lengths. `star_gap` also states both endpoint limits, positivity, arbitrarily small values, uniqueness of the positive exchange parameter and the complete optimizer rule. `corner` proves failure of differentiability at the equal star. The paper additionally computes the left slope and describes analyticity and the operator interpretation.

## Build and trust

The clean check used Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Each file was copied into a fresh build directory. The single-process checker ran the following commands in order with the directory first on the Lean search path, followed by the preinstalled library paths. Every invocation returned zero.

```sh
lean -j1 Star.lean -o Star.olean
lean -j1 Branches.lean -o Branches.olean
lean -j1 Theorems.lean -o Theorems.olean
lean -j1 MetricStar.lean -o MetricStar.olean
```

The final source prints the following kernel dependencies.

```text
'StarGap.star_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'StarGap.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No extra axioms or unchecked numerical decisions are used. The decimal inequalities in the proofs are rational inequalities. The distributed Lake configuration is a portable entry point for the same sources. Verification used the direct Lean commands above and existing dependencies, without a fresh download or a separate Lake bootstrap.

## Literature comparison

Band and Lévy optimize the Neumann spectral gap under length changes. Ahrami, El Allali, Harrell and Kennedy optimize the potential. Cao studies eigenvalue estimates for delta couplings. Kennedy and Lang treat large complex couplings. The comparison in the article concerns two moving energies with Dirichlet leaves. The literature and public formalization search found no matching classification. This is a limited search and establishes no priority claim.
