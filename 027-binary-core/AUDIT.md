# Verification record

## Mathematical scope

The file BinaryCore.lean works over the real numbers. All declarations below are in the BinaryCore namespace. The hypotheses of the main count and bound are exactly a > 0, b > 0 and s > 0.

| Declaration | Role |
| --- | --- |
| ImageAt | Both rational lens equations in (1) |
| cleared, on_axis, off_axis | Equivalences from the rational equations to the two branches |
| axis_set | A finite set containing precisely the axial solutions, with its cardinality |
| pairs_set | All admissible reflected pairs, including the discriminant-zero rule |
| exact_count | A finite set whose membership is equivalent to ImageAt, with the total cardinality in (2) |
| sharp | At most seven distinct images, with equality equivalent to region in (3) |
| attained | Existence of positive parameters with seven images, witnessed in the proof by the triple in Section 3 |

The code uses natural-number cases for the axial count. For a double quadratic root only the lower-root term is evaluated. Each term contributes two exactly when X is strictly positive. These conventions match distinct-point counting. The openness observation and the interval corollary in Section 4 are analytic deductions in the paper. The formal statements cover the count, the equality criterion and attainment.

## Build and trust

The full local module was checked directly from source with Lean 4.19.0, a single worker and prebuilt mathlib v4.19.0. The pinned mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean check used an empty local output directory and the equivalent of the following command with the dependency search path set.

```sh
lean -j1 BinaryCore.lean -o BinaryCore.olean
```

It exited successfully. The final commands in the source print the following dependencies.

```text
'BinaryCore.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'BinaryCore.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'BinaryCore.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The module imports only mathlib modules. It introduces no axioms and uses no proof placeholders or external certificates. See the README for portable Lake instructions. The direct check reused installed dependencies. A fresh network installation was outside the verification procedure.
