# Verification record

## Scope

The formal proof begins with a set of complex solutions to the conjugated
three-term lens equation. Each of the three denominators must be nonzero.
The real vertex is at the positive radius. The other vertices have real
part minus half the radius and imaginary parts of opposite signs.
The mass factor is one third. The proof includes the following steps.

| Mathematical step | Lean declarations in namespace `Triangle` |
|---|---|
| Pole exclusions and real coordinates | `images`, `cleared`, `components`, `axial` |
| Reversible angular reduction | `off_to_root`, `root_form`, `pair_spec` |
| Bounds for the two finite root sets | `axis_roots`, `angular_roots` |
| Disjoint union and exact cardinality | `count` |
| Uniform bound | `upper` |
| Explicit strict signs and open set | `region`, `region_open`, `witness`, `attained` |
| Combined theorem | `sharp` |

The combined theorem quantifies over all positive radii and real shears
strictly between zero and one. It asserts finiteness along with the bound
on set cardinality. It also proves the stated open set contains the rational
witness and that every parameter pair there gives exactly twelve images.
No regularity assumption on the images is needed.

## Kernel check

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The release module imports only mathlib modules. A clean, single-thread
compilation using the prebuilt pinned dependencies ran the equivalent of

```sh
lean -j1 TriangleShear.lean -o TriangleShear.olean
```

The process exited successfully. The final source includes both axiom
reports. The direct compiler check used the installed library search path.
The Lake files provide a portable project for rebuilding the same source.

```text
'Triangle.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Triangle.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no local axioms, proof placeholders, native decision procedures
or external numerical certificates. The witness uses rational arithmetic.
The publication search and the physical interpretation of the sign convention
are outside the formal theorem.

