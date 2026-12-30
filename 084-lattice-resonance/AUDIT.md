# Verification record

## Environment

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A low-priority serial wrapper selected the pinned Lean executable and prebuilt dependencies. The clean run checked the entire single source module with an empty output directory. Its equivalent compiler command was

```sh
lean -j1 Lattice.lean -o build/Lattice.olean
```

The compiler exited with code 0. The portable Lake files point to the same library revision. No dependency rebuild or separate networked Lake build was performed.

## Theorem map

All declarations below are in namespace `Lattice`.

- `Wave` stores the center and the two rays at sites −(n+1) and n+1. Its second argument is 2 minus the energy. `Sq` means summability of squared real values. Boundedness is explicit on both rays and follows for square summable rays by `sqBounded`.
- `parametrize` covers each unsigned exterior spectral parameter uniquely. `physical` converts the upper wave by alternating signs. `matching` proves both directions of the three-site equation using the infinite recurrence.
- `inverse`, `classify` and `size` provide elimination, admissible real roots and the finite count. `enumeration` and `physicalCounting` give a finite set of means with the specified cardinality and a unique center for each. The solutions are a graph over that set.
- `simultaneous` and `physicalThreshold` give the symmetric classification. `energy`, `symmetricState` and `branch` identify the gap and translated equation. `oddLocal`, `oddBirth`, `oddLimit`, `evenBirth`, `evenLaw` and `evenLimit` cover existence, local selection, exact identities and limits. The sequence statements are along the bound-state side.

Each of these 20 printed the same dependency set

```
[propext, Classical.choice, Quot.sound]
```

The source uses kernel-checked proofs without new axioms or unfinished declarations. The manuscript explains the free essential spectrum, the reduction to real solutions and the illustrative path substitutions separately. The formalization addresses pointwise lattice equations and their summability, without an abstract operator-spectrum development.

The inverse theorem uses only two specified states and the outer contrast. The forward channel equations have precedents cited in the paper. No priority claim is made.
