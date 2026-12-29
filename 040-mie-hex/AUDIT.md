# Verification record

## Checked source

Lean 4.19.0, mathlib revision
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The source is a single module importing only mathlib modules. The audit
used precompiled dependencies on the Lean search path. The module was
compiled from source in a new directory initially containing only
`MieHex.lean`, with the compiler invocation

```sh
lean -j1 MieHex.lean -o MieHex.olean
```

The clean compile exited successfully with no warnings. No dependency
rebuild or network installation was part of the check. The Lake files
specify the matching portable build. A fresh network installation of the
project was not tested.

Each of these six declarations in namespace `MieHex` printed exactly
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| Declaration | What was checked |
| --- | --- |
| `chords` | The two normalized internal squared lengths and the cosine-rule identity for a cross pair |
| `ratio_strict` | Strict decrease of H over the entire positive real axis |
| `free_hexagon` | The unique stationary scale and the local alternating derivative theorem for one third of the energy |
| `mie` | The preceding theorem at exponents 2p and p with coefficient 2 |
| `pair_sum` | Equality of the fifteen-term inverse-power sum and three times the normalized energy whenever the squared lengths are positive |
| `physical` | The unique scale, zero first derivative, strictly negative second derivative and joint local sign for the fifteen-term sum |

## Interpretation

The input uses the chord coordinates of Section 2. The cyclic cross
distances are enumerated directly. The three cross parameters vary
independently in an open neighborhood, which covers small changes in
the relative angle. The derivative used in the local sign test is taken
with all parameters except the signed radius difference ratio held fixed.

The assignment of chord coordinates to the planar vertices, the symmetry
arguments identifying the full gradient and Hessian mode, and the extension
to independently displaced centers are supplied by the paper. The formal
proof concerns the actual energy along the specified concentric family.
It does not compute the full Cartesian Hessian. No eigenvalue sign,
stationarity equation or nondegeneracy condition is supplied as a hypothesis.
