# Verification record

## Statement

The model in `Modes.gaussian` uses positive q and σ and the unit
circumradius convention. The special vertex has label `none`. The
ordinary vertices have labels `some i` for i in Fin d. Input x ranges
over the full affine plane with sum B = (d+1)/(dσ²). Its physical
barycentric coordinates are x/B, which may include negative entries.
The metric in `distSq` is the one induced by the unit regular simplex.
The density omits a common positive normalization factor.

`gaussianPeaks` uses IsLocalMaxOn. There is no nondegeneracy hypothesis.
`simplex_modes` proves finiteness, the upper bound and the exact equality
criterion in `strip`. `simplex_boundary` identifies membership in the
frontier of `physical d` at positive parameters with `graph`.
Both theorems assume only d ≥ 3, q > 0 and σ > 0.

The proof covers the energy envelope, the possible coordinate patterns,
the scalar turning points, the number of modes on each branch, and the
passage to the topological boundary. Section 8 of the paper distinguishes
the formal statements from the paper-only corollary and geometric
coordinate identification.

## Kernel check

Lean 4.19.0, mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The source was checked as a single module in a clean directory using
the installed toolchain and already built mathlib dependencies. No local
proof modules are imported. The compiler invocation, with the search
path supplied by the environment, was

```sh
lean -j1 SimplexModes.lean -o SimplexModes.olean
```

It exited successfully with the following reports from the two
`#print axioms` commands.

```text
'Modes.simplex_modes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Modes.simplex_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The portable Lake files pin the matching dependency versions. The
verification used the local installation directly. It did not require a
fresh download or a full build of mathlib.
