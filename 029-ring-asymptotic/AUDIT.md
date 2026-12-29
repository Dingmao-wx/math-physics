# Verification record

The formalization is a single source module, RingMass. It imports selected mathlib modules and no other project code. No numerical computation supplies a hypothesis.

## Environment

* Lean 4.19.0, release commit 6caaee842e94
* mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b
* The manifest records the transitive dependencies.

## Source check

The clean single-threaded build used the existing compiled library for the pinned mathlib revision. The local module had no prior successful object file. Its compiler invocation was equivalent to the following command with the library search path configured.

```sh
lean -j1 RingMass.lean -o RingMass.olean
```

The command succeeded with no warnings. These are the complete results of the three axiom queries in the source.

```text
'RingLimit.asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RingLimit.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'RingLimit.unique_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No placeholder proofs, extra axioms or external proof oracles are used. The formalization defines the threshold from the supremum of the scaled inverse-mass profile and proves that the supremum is attained. It relates the threshold to the exact radial equation. The proof covers all sufficiently large natural numbers n. Neither a unique interior maximizer nor an asymptotic expansion is assumed.

## Boundaries

The planar symmetry reduction, the optional zeta notation, the refined location estimate in equation (2), and the explanation of how two simple roots separate above the threshold are in the paper. The machine-checked results begin with the one-dimensional Newtonian force and use convergent series for the constants. They make no assertions about other rays or global counts of planar critical points.

The project files support a Lake build from the pinned revisions. The verification here reused the library installation and did not fetch or rebuild its dependency tree.
