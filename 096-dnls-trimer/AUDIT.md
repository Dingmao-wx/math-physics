# Verification notes

## Build

Verified with Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A single application module imports only mathlib. Its old compiled output was removed from the search path before the clean check. The verifier used prebuilt dependencies and invoked `lean -j1 Trimer.lean -o Trimer.olean`. Exit status was zero. The portable Lake files pin the same mathlib revision. A fresh network installation was not performed.

Each of the 33 axiom reports at the end of the source lists only `propext`, `Classical.choice` and `Quot.sound`. The final evaluation prints the Lean version and contributes no proof term.

## Correspondence

| Mathematical item | Declarations in namespace Trimer |
|---|---|
| Unit constraint, equations and energy | State, E, dark, flip, energy_flip |
| Linearization and restricted kernel | first_variation, constrained, degeneracy |
| Elimination and reconstruction | reduce, build, chart, realize, rigid |
| Energy identity and both equality thresholds | gap, equal_iff, levels |
| Two signed sums for exactly one pair | pair_iff, pair_window |
| Derivative, monotonicity and root existence | dV, incK, leftMono, rightMono, leftCount, rightCount |
| Counts and the separate fold value | small_count, large_count |
| Local attachment and exceptional contact | attachment, localization, quartic |

OneOrNone gives an existence equivalence and unconditional uniqueness on the specified interval. PairAt specifies the two possible signed sums, each realized by a stationary state. The rigid theorem proves uniqueness for each sum in the oriented fibre. In large_count the two open intervals and the singleton at the fold are disjoint. Their counts add to the table in the paper.

The kernel statements use exact first-order polynomial coefficients. The contact identity and localization estimate are exact. The paper supplies the Taylor notation, the translation to earlier conventions and the discussion of prior work. No claim is made about dynamical stability, complex states or priority.
