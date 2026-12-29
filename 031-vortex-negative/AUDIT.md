# Verification report

## Clean check

Lean 4.19.0. The local mathlib checkout and the portable manifest agree
on revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0).

A single source module contains the proofs and axiom queries. There
was no precompiled project module when the successful check began.
The serial runner supplied the search path for precompiled dependencies
and executed the equivalent of

```sh
lean -j1 Vortex.lean -o Vortex.olean
```

Exit status was zero with no warnings or errors. A fresh network
installation was outside the check. The portable build files pin the
toolchain and dependencies for independent reproduction.

Each declaration below reported exactly
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

- `RingFlow.angular_speed`
- `RingFlow.reduction`
- `RingFlow.axis_derivatives`
- `RingFlow.linearization`
- `RingFlow.positive`
- `RingFlow.nonpositive`
- `RingFlow.classification`
- `RingFlow.escape`
- `RingFlow.offset`

## Scope of verification

The input is the explicit velocity field in orthonormal polar components
`RingFlow.U` and `RingFlow.V`. It uses the signed angular speed `A` and
sector coordinate `t` in the half-open interval from minus pi (excluded)
to pi (included). The geometry of the sector chart, the logarithmic
product identity and the conversion from point vortices to this field
are derived in the article. The tangential speed sum is verified by
`angular_speed` for points on the unit circle distinct from the evaluation
point. The radial cancellation by symmetry is explained in the article.

The predicate `Stop` requires a positive radius, a regular denominator,
and zero values of both velocity components. The proof checks that all
zeros are axial, differentiates both components at those zeros, and
computes the trace and negative determinant in the polar frame.
`positive` and `nonpositive` give exhaustive lists and strict signs.
The theorem `classification` constructs disjoint finite sets of sector
points of each linear type and proves their cardinalities. There are no
assumed root counts or assumptions on the sign of the total circulation.
The Hamiltonian interpretation of the elliptic type and the limit
deduced from the verified finite-radius estimates are given in the paper.
