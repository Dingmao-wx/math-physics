# Proof audit

## Statement

The coordinate chart consists of real quadruples with sum one, with Euclidean squared distances to the four unit vectors. The function `energy` is the weighted sum of reciprocal squared distances. The predicate `Critical` checks the chart, excludes all sources and requires the derivative to vanish on each tangent line. On this domain the potential is smooth.

* `Tetra.reduction` proves both directions of the stationarity equations.
* `Tetra.repeated` excludes three distinct base coordinates. The shape lemmas recover the parameters and characterize the admissible ratios.
* `Tetra.marks` proves existence of the four polynomial roots in their isolating intervals. The derivative and strict monotonicity lemmas prove the branch structure. The axial maximum exceeds 1 by `Marks.fb`, `Marks.ah` and evaluation at 1.
* `Tetra.Marks.exhaust` identifies the entire set. `Tetra.Marks.number` proves finiteness and the exact sum of the branch counts.
* `Tetra.classification` supplies the parameters and ordered thresholds, identifies the shared level, gives the monotone pieces, and proves exhaustion and all nine point counts for every positive weight. `Diagram` spells out each open interval and each exceptional value.

The chart is fixed in Lean. The paper explains the similarity to any regular tetrahedron and interprets the curves locally at their turning points and intersection. No Morse index classification is claimed.

## Reference run

The proof was checked in one clean, single-threaded compilation from source using Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Only mathlib modules are imported. The compiler command with the dependency search path configured was

```sh
lean -j1 Tetra.lean -o Tetra.olean
```

The exit status was 0. The complete axiom report follows.

```text
'Tetra.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetra.Marks.number' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tetra.Marks.exhaust' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The repository contains source and dependency locks only for the proof. No local compiled objects are needed. The paper lists the mathematical references and the scope of the formalization.
