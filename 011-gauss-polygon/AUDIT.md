# Formal verification record

## Environment and procedure

Lean 4.19.0, commit `6caaee842e94`, with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The toolchain and Lake lock are included.

The verification used a single CPU worker with the prebuilt pinned dependencies on the Lean search path. After an initial successful build, the local output was removed and the only module was compiled again from source. The underlying commands were

```sh
lean -j1 --version
lean -j1 Polygon.lean -o Polygon.olean
```

The clean check exited successfully without warnings. The project has no local imports. No dependency rebuild was performed. The Lake commands in the README provide the portable equivalent.

## Axiom output

```text
'Polygon.characterize' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polygon.warm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polygon.cold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Polygon.radius_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

The function `density` is the sum of exponentials of (1 minus squared Euclidean distance) divided inside each exponential by 2v. Multiplication by exp(−1/(2v))/(2πnv) gives the normalized mixture. The clockwise indexing of centers and counterclockwise indexing of modes describe the same polygon. The point `pt v t a` has polar coordinates (vt, a) for v,t ≥ 0.

- `characterize` gives an equivalence at every planar point for n ≥ 4 and v > 0. Its proof compares against all points in the sufficiency direction.
- `warm` gives the singleton mode set for v ≥ 1/2, including equality.
- `cold` constructs a positive solution of the radial equation, proves injectivity on the finite index type, excludes the origin, and characterizes all local maxima for 0 < v < 1/2. Strict decrease of the ratio gives uniqueness.
- `radius_strict` compares physical radii for any two ordered variances with positive solutions and gives the bound below one. Existence on the stated interval comes from `root`.

Isolation of the finite global maximizing set implies strict locality. This implication and the further Hessian, analyticity and asymptotic results in Section 4 are mathematical deductions in the paper. They are not separate formal claims.

The source uses no proof placeholders, added axioms, native evaluation or external proof oracles.
