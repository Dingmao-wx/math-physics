# Verification record

The single source module was checked from a clean directory using Lean 4.19.0, one thread, and an existing mathlib installation pinned to c44e0c8ee63ca166450922a373c7409c5d26b00b. The effective command was `lean -j1 verify/Shared.lean` with the dependency search path set by a serial launcher. There was no local compiled module in the verification directory. The distributable source is identical. The equivalent Lake commands are in the README. The check used the installed dependency tree and did not fetch or rebuild it.

## Statements

- `Shared.Locked` is defined on two full edge arrays with closure modulo a whole turn, constant currents on each path, endpoint balance and strict positivity for all nonzero real perturbation differences with equal path sums. The paper derives these coordinates from vertex phases.
- `Shared.reduction` proves the acute flat-path reduction in both directions. `Shared.threshold` starts from the unreduced existence predicate and quantifies over all natural cycle lengths at least three and all nonnegative real strengths.
- `Shared.coordinates`, `sector`, `centre` and `reflect` give the winding description, the central inequality and the symmetry in the mean. `covering` obtains an admissible integer index from each positive-mean lock. `numbered` constructs a full or truncated wave for every admissible pair of labels.
- `Shared.Wave.root` gives the unique zero of the derivative test. `Shared.branch` proves existence via strict reciprocal inequalities and uniqueness on each positive interval. `upper` and `clipped_value` evaluate the upper condition. The paper translates the inequalities into direct endpoints and explains the empty case, congruence corollary and example.

All twelve printed axiom lists contained only `propext`, `Classical.choice`, and `Quot.sound`. The check returned exit code zero. No placeholders, added axioms, numerical experiments, or external proof oracles were used. This verifies the mathematical edge formulation. The derivation of that formulation from the differential equation and the literature comparison are textual arguments.
