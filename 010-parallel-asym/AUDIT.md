# Verification record

## Build

The audited file is `SignedRings.lean`. The check used Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` with prebuilt dependency libraries on the search path. There were no project object files at the start. The single project module imports only mathlib modules.

```sh
lean -j1 SignedRings.lean -o SignedRings.olean
```

The check exited with status 0 and no warnings. No project build products are needed in the distribution. The README gives the Lake equivalent. The Lake manifest and toolchain pin the dependencies.

## Statement audit

* In namespace `Twin`, `distSq` is the squared Euclidean distance to a parametrized unit circle. `average` integrates its reciprocal over a full turn with the factor $1/(2\pi)$. The potential `integralPotential` uses the real weight $q$ for the upper ring.
* `Circles` takes the image of the regular off-axis critical set under squared radius and height. The derivative condition is a zero Fréchet derivative on the Cartesian product of three real lines. Each label determines a rotation orbit. The proof of `mem_circles` realizes the label with a nonnegative first coordinate and zero second coordinate.
* `average_eq` verifies a periodic antiderivative using a linear term plus an arctangent correction. Single-ring calculations are adapted from the unpublished equal-weight source Coaxial.lean. The formal integral calculation and the half-angle argument in the article evaluate the same normalized integral.
* `parametrize` eliminates the weight. `chart_test` recovers both equations, including the sign condition that makes squaring reversible. `domain` proves the explicit parameter interval. Lean's real square root is zero for negative inputs, exactly as in the formula for the lower endpoint.
* `range_test` computes the image of both branches by strict monotonicity and continuity. `light` excludes solutions on the stronger side. `Allows h q` uses the upper test for $q$ and the lower test is `Allows h q⁻¹` by reflection. With Lean's convention for the inverse of zero, both tests are false at zero.
* `unique_circle` gives a subsingleton independently of cardinal arithmetic. `count` proves the exact natural cardinal for $h>0$ and $q\ne1$. `attained` proves that the bound is sharp.
* The comparison at $q=1$, the dependence of the threshold on separation and the asymptotic rates have ordinary proofs in the article. They are outside the formal count. Axial critical points are excluded by definition.

## Dependencies on axioms

Every declaration listed below reported exactly `[propext, Classical.choice, Quot.sound]` in the clean check.

```
average_eq         chart_test       parametrize     decreasing
increasing         integral_test    mem_circles     upper_iff
range_test         unique_circle    exists_circle   count
attained
```

The proof contains no holes, added axioms or external decision certificates.
