# Formal audit

The single local module is Saturable.lean. The only imports are mathlib modules. The toolchain is leanprover/lean4:v4.19.0 and mathlib is pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b.

A clean direct compilation used the supplied single-threaded Lean compiler, the prebuilt pinned dependencies and a fresh directory containing only the source. The equivalent direct command with the dependencies on LEAN_PATH is

```
lean -j1 Saturable.lean -o Saturable.olean
```

The compiler accepted the file. Each of the following declarations reported only propext, Classical.choice and Quot.sound via #print axioms.

- Dimer.physical and Dimer.diagram give the change of coordinates and cardinality formula for the physical modes, including all boundary cases.
- Dimer.bounded proves the range of the formula for m ≤ M, a consequence of the decreasing middle interval.
- Dimer.discriminant and Dimer.multiplicity give all critical levels and certify the exact vanishing factor of the second derivative with a continuous nonzero residual at the point.
- Dimer.five_modes gives the threshold for existence in the original saturation variable.
- Dimer.reach and Dimer.nesting eliminate strength for fixed scaled level and compare saturations.
- Dimer.physical_bound and Dimer.sharpness give the strict bound and eventual attainability in the physical model.

The terms fold, ordinary cusp and quintuple root are interpreted from the contact and transversality tests in the paper. No formal classification of singularities up to smooth equivalence is asserted. The unbiased interval, the asymptotic corollary and the literature discussion are text deductions or context. No numerical solver or external algebra system enters the proofs.

The direct compiler check used existing dependencies. No dependency downloads or fresh networked Lake build were performed during verification. Reproduction commands and the locked package metadata are provided in the same directory.
