# Verification record

## Environment and build

- Lean 4.19.0, release toolchain, x86_64 Windows. The version was checked against the toolchain version header.
- mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`, checked against the installed checkout and locked in the package files.
- One local module. The clean build used an empty output directory with a copy of the source, prebuilt pinned mathlib dependencies on the Lean search path, and the following compiler invocation through a serial resource scheduler.

```sh
lean -j1 MieProof.lean -o MieProof.olean
```

The compiler exited with status 0 and no warnings. The reproduction commands in the README use Lake to supply the search path. No fresh dependency installation or full mathlib rebuild was performed.

## Kernel dependencies

The source ends its two main proof sections with axiom reports. The clean build printed

```text
'Mie.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mie.mode_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Mie.soft_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No custom axioms, proof placeholders or native decision procedures are used.

## Meaning of the certificate

The only exponent hypotheses are Q > 0 and Q < P. The energy is defined on five complex points by the cyclic steps 1 and 2. Each unordered pair occurs once. At the optimal side the two chord lengths are positive. The proof computes the second derivative of the energy on every straight line, which gives the Hessian form at this smooth configuration.

- `scale_spec` and `radial_eq` prove strict minimization over positive side lengths.
- `pairJet`, `shellJet` and `energyJet` derive the first and second variations.
- `frame` is a real linear equivalence. It combines a shear, a Fourier transform and multiplication by the complex scale factor. The ten independent real components are the real and imaginary parts of the five complex coordinates.
- `classification` supplies an explicit diagonal congruence, proves positivity of its overall multiplier, and counts signs of the ten entries in the order positive, negative, zero. The inertia certificate uses a diagonal form, with no numerical eigensolver. The code uses `disc = 5F` and defines the golden ratio through the first fifth root of unity. The lemmas `t_gt` and `shapes` identify the root of the quadratic.
- `mode_formula` identifies the co-rotating second harmonic. At equality, adding this displacement to any direction preserves the quadratic form. On the negative side every nonzero vector in the displayed plane has negative curvature, as proved by `soft_mode`.

Theorem 1 is the formalized pointwise classification. The spectral formula in Section 3, the shape of the transition curve in Theorem 2 and the examples and rescaling discussion in Section 5 are proved analytically in the paper. They are outside the claimed kernel verification.

