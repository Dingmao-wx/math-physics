# Proof audit

## Environment

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The verification used a single fresh source module, no precompiled local module and a prebuilt copy of the pinned libraries. The equivalent compiler invocation with dependencies on the search path was `lean -j1 PtInner.lean -o PtInner.olean`. The local dispatcher supplied the compiler and library paths. No network build was run.

## What was checked

- `Inner.residual_eq` identifies the ghost amplitude from the complex recurrence with evaluation of the real polynomial pencil.
- `Inner.threshold` identifies the infimum over positive squared gains producing a nonreal solution of the recurrence. It proves positivity, reality through the endpoint, finiteness of the candidate set, attainment of the least stationary height after gcd cancellation, and the equivalence of minimizing locations and moving contacts.
- `Inner.full_contacts` characterizes all full-polynomial multiple roots by moving contacts or coincidences with fixed roots.
- `Inner.seven_pos` and `Inner.seven_neg` prove the strict global outer maximum, a multiple root there, and simplicity below the threshold. `Inner.five` gives the other five distinct roots in the positive case. Reflection gives the ordering in the negative case.
- `Inner.zero_factor`, `Inner.quart_meet` and `Inner.zero_result` give the fixed factor, moving contacts and first breaking threshold at zero end potential, including the earlier real contacts at unit squared gain.

The model is encoded directly by the normalized amplitude recursion. The matrix interpretation, the trigonometric list of common factors, exact multiplicities by degree and local root counting, elimination in the parameter, monotonicity, asymptotic statements and directional limits are explained or proved on paper. No assertion of mechanized priority or literature coverage is made.

## Kernel dependencies

All twelve `#print axioms` commands reported exactly `propext`, `Classical.choice` and `Quot.sound`. In addition to the results listed above, these reports cover `Inner.critical`, `Inner.boundary` and `Inner.formula`. The proof source contains no placeholders, extra axioms, external certificates or native evaluation shortcuts.
