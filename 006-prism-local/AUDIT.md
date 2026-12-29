# Verification record

## Versions and checks

The single module `Prism.lean` was compiled with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source imports only mathlib modules. With the locked libraries on the Lean search path, the direct check and a fresh build to a separate empty output directory used the equivalent commands below.

```sh
lean -j1 Prism.lean -o Prism.olean
mkdir -p build
lean -j1 Prism.lean -o build/Prism.olean
```

Both runs returned success. The five printed reports agreed.

| Theorem | Axioms |
| --- | --- |
| Tri.centerValues | propext, Classical.choice, Quot.sound |
| Tri.prism | propext, Classical.choice, Quot.sound |
| Tri.member | propext, Classical.choice, Quot.sound |
| Tri.heights | propext, Classical.choice, Quot.sound |
| Tri.orbit_unique | propext, Classical.choice, Quot.sound |

No project axiom, proof placeholder or native evaluation is used. The direct checks reuse prebuilt dependencies. The Lake configuration is included for portable reproduction.

## Mathematical interpretation

The theorem starts from the explicit Coulomb field and Hessian formulas. For a horizontal point (u,v) the projection coordinates are (2u, −u+√3v, −u−√3v). Their sum is zero. The inverse map takes (a,b,c) to (a/2,(b−c)/(2√3)). Each squared distance is divided by 3/2. The normalized gradient is the sum of source-minus-point vectors times the inverse cubes of the normalized distances, divided by two. Projecting it onto the three vertex directions gives the three equations in `matchW`, together with the vertical equation in `balance`.

1. `collision` and `meridian` force two projections to agree and reduce the field to the three cyclic images of (2x,−x,−x).
2. `pair`, `factor`, and `reduction` give an exact extension in (d,x,t). The functions A and B have the linearizations in `jA`, `jB`. The inverse function theorem in `graph` gives existence, derivatives, and local uniqueness.
3. `Family.list` and `allOrbits` prove both implications of the classification, including d = 0. The common neighborhood contains every graph for sufficiently small parameters. `member`, `heights`, and `orbit_unique` spell out the coordinate interpretation.
4. `entries` computes the normalized radial, transverse, vertical and mixed entries. Reflection decouples the transverse direction. The inertia tests `One` and `Two` are stated in terms of its sign and the radial-vertical block. A negative block determinant gives one negative eigenvalue. A positive one gives zero or two according to the radial sign. `Path.det` controls the mixed term in the determinant.
5. `Tri.prism` combines the graphs, signs, field equivalence, Hessian identities, and unique center degeneracy. The formalization uses explicit force and Hessian coordinates and algebraic inertia tests. The identification of these formulas by differentiation, analytic regularity, higher-order remainder estimates and the additional height comparison are part of the written argument.
