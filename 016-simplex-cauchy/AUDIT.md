# Verification notes

## Model and statements

The file uses a finite index type I with n elements. The simplex vertices are
the standard coordinate vectors in the affine plane of mass one. The squared
distance in this Euclidean model is 1 + sum of coordinate squares − 2xᵢ.
The function F sums the reciprocals after adding h. The positivity lemma
`regular_pos` establishes that every denominator is positive when h > 0.

- `first` and `second` compute the derivatives of F along every affine line.
  `Stationary` requires zero first derivative along all tangent directions.
  `Peak` uses the relative local maximum of F on the plane.
- `classification` characterizes all stationary points. Its proof uses
  `two_only`, an algebraic argument for the two possible denominators.
  `unique_parameters` recovers the noncentral subset and root.
- `cut_exists`, `Cut.outer`, `Cut.inner` and the defining inequalities of
  `Cut` give the root tests and signs. The end value at u = 1 is the center
  threshold. The u = 0 limit is excluded from both open branches.
- `center_form`, `normal_form`, `signs`, `free_form`, `metric_pos` and
  `restore` express the Hessian inertia by an explicit decomposition.
  One coordinate per group is dependent. The remaining squared norms
  are positive definite on the two sets of free coordinates, of sizes
  k − 1 and l − 1. The scalar coefficient has sign opposite to P.
  The paper displays the equivalent inertia triples.
- `strong_max` proves strict local maximality from negative definiteness
  using a uniform remainder bound. `fold_exclusion` and `center_exclusion`
  exclude local maxima at the degeneracies by monotonicity on an axis.
  `maximum_law`, `bandwidth` and `count_peaks` prove the mode set, the
  nonempty interval and the finite cardinality formula for every n > 2
  and every positive h.

- The results `center_min`, `point_not_min` and `minimum_law` establish
  that a local minimum exists precisely for h below the center threshold.
  It is strict and unique, at the center.

The similarity reduction from an arbitrary edge length is in the paper.

The dimension corollary and its asymptotic estimate are paper deductions.

## Build and trust audit

The complete project proof is in one source file. A clean compilation
with Lean 4.19.0, mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and the prebuilt dependency
libraries exited successfully. The project had no compiled module on
the active search path before this check. The underlying command was

```sh
lean -j1 SimplexModes.lean -o SimplexModes.olean
```

All 22 `#print axioms` reports in the file gave exactly
`[propext, Classical.choice, Quot.sound]`. These include both derivative
formulas, classification, the inertia formulas, free coordinates and their
reconstruction, and the maximum, minimum and counting theorems.
No proof placeholders, added axioms or native decision procedures occur.
The remaining linter messages concern section parameters and tactic style.

The manifest pins the dependencies for independent verification.
The audit reused the pinned libraries and did not fetch a new copy.
The README gives the commands for a fresh build.

