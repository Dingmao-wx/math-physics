# Verification record

## Scope

`Oblique.Images` explicitly excludes the four poles and uses the four reciprocal terms, each with weight 1/4. The complex phase is represented by two copies of the positive square root of 1/2. `Oblique.maximum` proves finiteness and the uniform bound on the set cardinality, together with existence of a positive radius whose fourth power is 1/10 giving exactly thirteen images at shear 1/20.

The proof includes the following steps.

| Statement | Responsibility |
| --- | --- |
| `clear_iff`, `normalize`, `normal_iff` | Clear the original equation and recover both real constraints. |
| `reduce`, `recover`, `classify` | Prove both directions, including admissibility, opposite square roots and the origin. |
| `weighted`, `cut` | Establish the positive-root bound after a weighted derivative using Rolle's theorem. |
| `plusSmall`, `minusSmall`, `plusLarge`, `minusLarge` | Check coefficient inequalities for the two parameter ranges. |
| `critical`, `stationary`, `rootBound` | Bound the number of projected solutions using at most three critical points and two excluded points. |
| `witness`, `count`, `maximum` | Certify six intervals, disjointness of the image pairs and the sharp bound. |

## Clean compilation

Lean 4.19.0 with mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The single source imports only mathlib. It was checked directly using the existing compiled dependencies, with a fresh output path, by a low-priority single-job wrapper. The corresponding Lean command was

```sh
lean -j1 SquareOblique.lean -o build/SquareOblique.olean
```

Exit status was zero with no warnings. The output from the axiom inspection was

```text
'Oblique.maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no proof placeholders, locally postulated axioms or native decision procedures. The calculation of the attaining example uses exact real arithmetic. The bibliography, historical discussion and change of shear convention are expository. The formal theorem is stated in the convention of equation (1). The release includes the source and pinned manifest. The verification used installed dependencies without fetching a fresh copy.
