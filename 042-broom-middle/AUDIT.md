# Formal verification and scope

## Environment

Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project has one source module. The Lake manifest fixes transitive dependencies.

## Model

`Vertex m k` is the disjoint union of a five-element spine and three leaf sets of cardinalities m, k, m. Spine indices 0 and 4 are the transfer sites. Index 2 carries the central leaf set. The definitions `deg` and `avg` list the degrees and neighbor averages at all vertices. Writing W for the diagonal of square roots of the degrees, `N` is W times neighbor averaging times the inverse of W. This gives weight 1/√(dᵢdⱼ) on each edge. The operator `lap` is I − N. The definition `flow` uses the complex operator exponential with exponent it times this Laplacian. The amplitude is the coordinate at index 4 of the evolution of a unit pulse at index 0.

## Coverage

| Declaration | Result |
| --- | --- |
| `noOddRatio` | The integer equation for an odd frequency ratio is impossible. |
| `orbit` | The character condition suffices for arbitrarily late visits to each neighborhood on the finite torus. |
| `phases` | The specified square roots give the required cluster point. |
| `action`, `twice`, `hubTransfer`, `formula` | Full vertex action, two-step reduction and amplitude at integer multiples of π. |
| `transfer` | The complex amplitude has cluster point 1 along these times. |
| `all_pairs` | For every ε > 0 and every real T, a time t > T has amplitude modulus above 1 − ε. |
| `unbounded` | For each natural B a pair m, k both greater than B has this transfer property. |

The final transfer theorems assume only positive integer parameters. The comparison with exact transfer for arbitrary real times and the literature discussion are outside the formal claims.

## Clean check

A copy of the single source was compiled in an empty build directory with the existing compiled mathlib dependencies accessible to Lean. The serialized low-priority runner invoked the equivalent of

```sh
lean -j1 Broom.lean -o Broom.olean
```

Exit status was zero. The checked source is included here. The following is the complete output of the three axiom queries.

```text
'Broom.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Broom.all_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Broom.unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source uses no custom axioms, proof placeholders or native evaluation shortcuts. The dependency list contains only propositional extensionality, classical choice and quotient soundness.
