# Verification record

## Mathematical interface

All names below are in namespace `Damping`. The parameter `t` is one fourth of the budget. Both `t` and the imbalance `d` are real. Roots are complex. The polynomial is evaluated directly by the two-by-two determinant formula.

| Declaration | Result |
| --- | --- |
| `coordinates` | Converts the physical damping pair to the parameters, preserving feasibility and the determinant. |
| `allocation` | For every nonnegative budget and every imbalance, optimality is equivalent to membership in the stated branches. It gives attainment on the optimal line and a root strictly to the right for every other feasible pair. |
| `best` | An optimum exists. Among feasible pairs the stated rate is attained exactly by the selected pairs. |
| `double_iff` | Joint vanishing of the polynomial and its displayed derivative is equivalent to divisibility by the squared linear factor, expressed in translated coordinates. |
| `split_spectrum` | At a selected pair, distinguishes a repeated leading root from an arbitrary repeated root. |
| `failure` | Gives both tests after existential quantification over all optimizers. |
| `exceptional` | Exactly one nonnegative t above the transition satisfies the additional discriminant test. |
| `no_four` | The shifted determinant cannot be the fourth power of the shifted variable, even without the feasibility constraints. |

`Optimal` compares roots directly. For every root of the proposed pair and every feasible competitor it requests a competitor root with at least as large a real part. This is the maximum-real-part comparison for finite nonempty spectra. `AtRate` includes both a universal bound and an actual root attaining it. `Damping/Base.lean` constructs strict witnesses via a real resolvent and proves the two small-budget branches. `Damping.lean` proves the large-budget branch and combines the results. The extra budget is specified by the test on the smaller root and a uniqueness theorem. The explicit inverse parametrization, the descriptions of individual colliding roots, and the discussion of prior work are explained in the paper.

## Kernel checks

Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. With the corresponding prebuilt dependencies on the Lean search path, both project modules were checked from source after removing the project's initial compiled files from the search path. The effective compiler commands were

```sh
lean -j1 Damping/Base.lean -o Damping/Base.olean
lean -j1 Damping.lean -o Damping.olean
```

The axiom reports for all eight declarations above list only `propext`, `Classical.choice`, and `Quot.sound`. There are no project axioms, admitted steps, external data inputs, or numerical root searches. The portable Lake files describe the same project for reproduction. The local check reused installed mathlib artifacts and did not fetch a new dependency tree.
