# Proof audit

## Statement and coordinates

In namespace Theta, n is the path length minus one. Locked is the equilibrium and strict stability predicate on three arrays of n+1 principal edge differences. It requires path-sum congruences, sine balance and positivity of the cosine-weighted quadratic form on every nonzero real edge perturbation with equal path sums. These coordinates already quotient out uniform rotation. Section 2 of the paper derives the coordinate representation from vertex phases and the linearized equations. The formal proof starts with this edge definition and does not formalize differentiation of the ODE.

The reduction equivalence proves the principal-branch restriction, including the length-one case. The sectors equivalence handles all orderings and ties. The equivalence assemble proves existence and uniqueness for the explicit finite rows. The composed equivalence classify and theorem exact_count give the classification, finiteness and cardinality for every n. The formula uses natural subtraction, an empty row at zero and the ceiling of the arccosine threshold.

## Verification

The final file was elaborated from source with Lean 4.19.0 and mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b using the equivalent of `lean -j1 Theta.lean` with the library search path set to prebuilt dependencies. It imports no local modules. The source check exited successfully. The Lake commands in the README describe independent reproduction with the pinned packages.

```
'Theta.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theta.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No extra axioms, placeholders, native decision procedures or numerical inputs occur in the proof. The examples and historical comparisons are expository. The prior work discussion distinguishes the finite row formula from general winding correspondences and volume estimates.
