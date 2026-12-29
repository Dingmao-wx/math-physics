# Verification record

## Build and dependencies

Lean 4.19.0 checked the single source module with one thread and a fresh output directory. The command after setting the search path to the local project and precompiled dependencies was

```sh
lean -j1 HexCrowns.lean -o clean/HexCrowns.olean
```

The check exited with status 0 and produced no warnings. The source imports only Mathlib modules. All nine local package revisions were checked against the manifest. Mathlib is pinned to `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). The build used an existing local installation. A fresh network installation was not tested.

## Scope

The input `Central` lists the five interactions on the same ring and six across the rings in a vertex frame. This includes the antipodal term and the three pairs of cross-ring angles. The paper derives the frame from the planar geometry and explains why the equivalence on radius ratios realizes similarity. The proof formalizes the local force equations, their reduction, the interval estimates, sign and monotonicity arguments, admissibility, root multiplicities and representative counts. The slope claim is restricted to positive arguments with nonzero denominator.

The arithmetic and parts of the counting argument adapt an existing pentagonal-crown proof framework. The module is self-contained apart from Mathlib. It checks the hexagonal coefficients and all eleven enclosures directly. Closed inequalities use kernel reduction. In particular, every proposed inverse square-root weight is checked by squaring and cross multiplication.

## Axiom reports

The following is the complete output of the clean check.

```text
'HexCrowns.central_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.W_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.positiveSlope' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.inverseProblem' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.threeRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.unitRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.representative' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.determinant' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.simplePole' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.simpleF' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.simpleRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.orderedRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
'HexCrowns.allMasses' depends on axioms: [propext, Classical.choice, Quot.sound]
```
