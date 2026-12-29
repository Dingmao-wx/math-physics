# Verification notes

## Environment and check

- Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- The final single source file was checked in a clean build directory with
  the matching prebuilt dependencies on the Lean search path. The compiler
  invocation was `lean -j1 Yukawa.lean -o Yukawa.olean`. It returned exit
  status zero. The Lake commands in the README describe portable reproduction.
- No external proof objects, postulates, proof placeholders or native
  decision procedures are required. Small finite cardinality checks use
  kernel reduction through `decide`.

The final `#print axioms yukawa_tetrahedron` produced

```text
'Yukawa.yukawa_tetrahedron' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mathematical scope

The only parameter of the main theorem is a real screening parameter
`p` with the assumption `0 < p`. Coordinates range over four reals of
sum one. The metric is twice the Euclidean distance in the affine
hyperplane. The four coordinate vectors give a regular tetrahedron of
edge length √8. Thus `D x i` is the squared distance to vertex i.
The paper gives the isometry, rescaling to arbitrary size and the
identification of rotation orbits. The formal symmetry group is the
full group of permutations of the four coordinates.

| Source declarations | Verified content |
| --- | --- |
| `K`, `W`, `L`, `dK`, `dW`, `dL`, `squeezeQ` | Screened potential and weight derivatives, strict secant bounds |
| `dF`, `dG`, `negH`, `vertex`, `atRoot`, `existsRoot` | Log balance, strict concavity, vertex exclusion, existence, uniqueness and negative slope |
| `Critical`, `firstDer`, `criterion`, `two` | Vanishing of all tangent derivatives, the force equations and the two-level reduction |
| `classify`, `uniqueTag`, `covers`, `orbit` | Exact locations, one point per legal label, equality of orbit keys precisely for equivalent points |
| `count`, `orbitKeys`, `stratumCard` | Cardinalities of the critical set, orbit keys and each stratum |
| `secondDer`, `Frame`, `Index`, `indexAll` | Second derivative of the actual potential along lines, invertible tangent coordinates, nonzero diagonal entries and their signs |

The label `top` records coordinates larger than one quarter.
The orbit key is its cardinality, with values 0, 2 and 3 for the center,
edges and faces. The function `number` gives their respective indices
0, 2 and 1. For each point, `Index` certifies an explicit diagonal
quadratic form in three independent coordinates spanning the tangent
space. This is a certificate of inertia by congruence. It does not
require choosing unit eigenvectors. The source points are excluded by
strict positivity of every squared distance.

The article cites the mathematical background. The proof code needs
only Lean and mathlib. No third-party library source or binary is bundled.
