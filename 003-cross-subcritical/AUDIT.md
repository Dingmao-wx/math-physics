# Verification record

## Environment

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The checked toolchain and local dependency revisions agree with the included toolchain and manifest. Verification reused compiled mathlib dependencies. It did not perform a network installation or a separate Lake build.

## Check

The entire proof is in one module. A clean working directory contained no compiled project modules. Only mathlib imports occur in the source. The low-priority serial runner executed the equivalent of

```sh
lean -j1 Transitions.lean -o Transitions.olean
```

The compiler returned status 0. Each of the following six declarations reported exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| Declaration in Cross | Scope |
| --- | --- |
| `classification` | All nonsource equilibria, signed rays, layer counts and all exponent regimes |
| `diagram` | Axis, empty layers, existence, sharp bounds, root counts and ordering |
| `allPoints` | Both directions of the reduction for the actual potential |
| `ordered` | Comparison at fixed coordinate amplitude |
| `collision_iff` | Equivalence between the certificate condition and the simultaneous force and derivative equations |
| `strictTurn` | Strict positivity of the ratio derivative at a return to one |

The source uses no proof placeholders or added axioms. The gradient definition uses a zero Fréchet derivative on the complement of the signed coordinate vectors. Squared distances are finite sums of coordinate squares. The model uses the normalized variable y = ku, where u is the common nonzero coordinate amplitude. The predicate `Double` means two distinct solutions, with an exhaustive disjunction. At the transition itself `Single` applies. The analytic multiplicity observation in the paper follows by differentiating (5) at a return to one. The formal statements certify the simultaneous equations, strict return sign and exact counts without a separate second-derivative theorem.

## Provenance

Parts of the calculus, field reduction and combinatorial encoding were adapted from the earlier project *Riesz equilibria of the regular cross-polytope*, revision `47ba5bb50f0967b464c0f772e2e0fbd1ca0b8b44`. No external project code is imported at build time. The comparison of earlier results is limited to the sources identified in the paper.
