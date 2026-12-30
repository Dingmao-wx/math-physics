# Verification record

## Environment and check

The clean check used Lean 4.19.0 with Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The single source file imports only the listed Mathlib modules. The compiler ran as `lean -j1 Triple.lean` against existing dependency objects. It returned exit status 0. No local project objects were imported. The Lake metadata is provided for portability. The local check used the direct compiler invocation.

The four dependency reports were identical.

| Declaration | Axioms |
| --- | --- |
| Triple.modes | propext, Classical.choice, Quot.sound |
| Triple.splitting | propext, Classical.choice, Quot.sound |
| Triple.classify | propext, Classical.choice, Quot.sound |
| Triple.spec | propext, Classical.choice, Quot.sound |

There are no local axioms or unfinished proof terms. Root selection uses classical choice. The eventual root predicates are proved before the limits are used.

## Scope

- `Sq`, `Sol` and `Level` express a nonzero real square-summable solution on the full integer line. `green`, `rep`, `construct`, `classify` and `spec` establish the exact scalar reduction and its converse.
- `param` and `below` handle the two out-of-band regions. `ou`, `bu`, `bounds`, `limits`, `ordered` and `count` prove existence, uniqueness, order and completeness of the three levels for the joint limit.
- `modes` gives every nonzero eigenfunction at each positive root as a scalar multiple of the indicated profile and proves the exact squared coefficient fractions. `distinct` excludes a common root.
- `slopeZero`, `msl`, `approxF`, `both` and `oddShift` establish relative asymptotics in the spectral parameter. `small`, `gap`, `energy`, `oddsLaw` and `wt` give the energy and weight formulas. `splitting` assembles the out-of-band count and joint limits along arbitrary filters.

The theorem divides energy differences by the corresponding parameter shifts, giving the positive limit a/E(a). The ratios of nonzero weights tend to one. The paper separately explains complexification, in-band exclusion, explicit derivative bounds, overlaps, site probabilities and two examples. These supplementary statements are analytical arguments outside the checked declarations.
