# Verification record

The formalization uses a single Lean 4.19.0 module and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A clean compilation of the entire source with the pinned mathlib libraries already built, no local module imports and no pre-existing project object file completed with exit status 0. The compiler invocation within the serial build environment was

```sh
lean -j1 DamperLink.lean -o DamperLink.olean
```

The pinned Lake project is provided for portability. The check above used existing compiled dependencies directly. No new dependency checkout or rebuild was performed.

## Statements in namespace Link

| Declaration | Checked conclusion |
|---|---|
| region | Equivalence between a closed half-plane bound on every complex root and the three real tests, including exclusion of c = 0 for a positive rate |
| corners | Equivalence of a positive guarantee throughout the box and the two lower-stiffness endpoint guarantees |
| Rule.best | Every solution of the design conditions attains its rate and excludes any distinct design or greater rate at least as good |
| optimal | Existence of a solution with the explicit positive quadratic root and a coordinate strictly between 0 and 2, together with Best |
| Rule.collision, Rule.right_collision | Exact multiple-root criteria at both optimizing corners |
| solve | Optimal nominal design and equivalence of a repeated root with Critical h |
| one_critical | Existence of exactly one positive h satisfying the polynomial criterion |
| subordinate | Every common zero of P and DP is real and has smaller real part than another pole |

All nine reports from `#print axioms` contained exactly `propext`, `Classical.choice`, and `Quot.sound`. No local axioms, incomplete proof terms or external numerical certificates are required.

The formal input is the displayed quartic, with its derivative written explicitly. The formal objective uses root half-planes, so it requires neither a root-ordering algorithm nor a numerical bound on the optimal rate. The determinant derivation, Jordan-form interpretation, strict stiffness improvement via continuity, and conversion of the polynomial critical condition to a radical expression appear in the paper. The code proves the weak stiffness comparison needed for the box theorem.
