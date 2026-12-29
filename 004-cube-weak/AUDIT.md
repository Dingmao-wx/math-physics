# Verification record

The checked file is `WeakCube.lean`. All imports are mathlib modules. No local compiled modules or additional proof files are needed.

- Lean 4.19.0
- mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- The clean check used the pinned local libraries and a serial runner invoking `lean -j1 WeakCube.lean -o WeakCube.olean` with no prior project object. The compiler returned 0. The Lake files package the same source and dependency versions for independent use. The local check used the direct compiler.
- The source includes `#print axioms classification` in namespace `Cube`. The reported output was

```text
'Cube.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

`Stationary` excludes all eight singularities and requires the three partial derivatives of `V` to vanish. `partialV` and `equilibrium` derive the field equation. `equal_coords` and `shapes` reduce all solutions to rays, accounting for sign and permutation symmetry. `body_exists` proves the unique simple body root with positive radial derivative. `face_negative` excludes face points. The proof uses the radial quotient identity and `polynomial_certificate`, proved by differentiation and polynomial arithmetic.

`transition` proves existence of a parameter where the edge equation attains zero from below. `before`, `at_touch` and `after` distinguish the three regimes. `all_points` and `phase` give both inclusions for the critical sets and their exact cardinalities. `classification` proves existence and uniqueness of the exponent with the complete phase diagram. The vanishing radial derivative at the threshold is included.

The paper separately proves nonzero fold curvature and Hessian signatures. These additional analytic results are outside the formal statement and are not inputs to its proof. No numerical root estimates or external line-counting results enter the formal argument.
