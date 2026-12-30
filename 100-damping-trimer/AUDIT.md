# Verification record

The single local Lean module was checked from source in a clean directory with Lean 4.19.0 and prebuilt mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The direct compiler invocation was `lean -j1 Damping.lean` with the pinned dependency paths configured. The Lake files reproduce this dependency selection. A fresh dependency build was not performed.

## Scope

All declarations below are in namespace `Trimer`.

| Statements | Content |
| --- | --- |
| `pencil`, `rightmost`, `alpha_cont` | Determinant expansion as a scalar expression, attainment and continuity of the maximum real part |
| `elim`, `common_worse` | Quartic elimination identity and the persistent-root exception |
| `cuts_iff`, `four` | Exact set of positive parameters with a boundary root, and its cardinality bound outside the exception |
| `window_bounds`, `interval`, `classify` | Positive test interval, propagation of comparison on cut-free intervals and strict sign dichotomy |
| `direction`, `main` | Feasibility, reflection and direction of the strict change, and the local equivalence including a zero budget |

The polynomial determinant is entered in its first-row expansion. The definition of optimality quantifies over all sufficiently small feasible contrasts. The real test parameter is the square of the contrast. The code may lift extra quartic roots via the real part and a real square root. The direct root test filters all candidates, and `cuts_iff` proves equality with the boundary set.

The final eleven axiom queries each return only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or added axioms. The mechanical interpretation, hand calculations in the last section and literature discussion lie outside the Lean statements.
