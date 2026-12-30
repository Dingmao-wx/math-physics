# Verification record

## Environment

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The compiler version header and the installed mathlib revision were checked against the toolchain and lock file.

## Clean check

The final file was compiled in a single fresh module using `lean -j1 Lasso.lean -o Lasso.olean` with the pinned mathlib dependencies on the module search path. It does not import any preliminary project module. The compiler returned the following declarations with no warnings or errors.

```text
'Loop.degeneracy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Loop.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Neither theorem uses an extra axiom or a proof placeholder. The Lake commands in the README are portable reproduction instructions. The check above used the installed toolchain directly.

## Scope

The model starts with the exact complex coefficients of the positive-frequency solutions on the two edges. Section 2 of the paper derives the amplitude equations from the differential operator and excludes zero and negative energy. This operator-theoretic reduction is on paper.

- `Wave`, `Mode` and `FirstTwo` specify the complex equations, the existence of a nonzero solution, and ordering with multiplicity. The proof of `degeneracy` includes the undivided determinant test and the criterion for a two-dimensional solution space.
- `paths` constructs both ordered frequencies and proves convergence to the half-flux pair. No input eigenvalue branches are assumed.
- `main` includes `Law`. For each positive length it proves the limiting gap, the normalized absolute-value limits at 1/2 and 3/2, and the quadratic quotient limit at every other length. The formal coefficient is given by the derivative of the undivided secular function. The code uses twice the paper's local parameter u.
- The analytic root labels, simplification of the derivative formula, higher-order remainder estimates and the separate fourth-order refinement in Proposition 2 are proved in the paper. These are outside the two kernel statements.

The ring–stub dispersion relation appears in earlier work cited in the paper. No priority claim is made.
