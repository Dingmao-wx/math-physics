# Verification record

The single source module was recompiled from scratch with Lean 4.19.0, one thread, and the installed mathlib v4.19.0 libraries. The manifest pins mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. The compiler invocation inside the serial runner was `lean -j1 Surface.lean -o Surface.olean`. The module imports only mathlib modules. The final compilation succeeded without diagnostics. Each of 28 axiom queries reported only `propext`, `Classical.choice` and `Quot.sound`. No new axioms or proof placeholders are used. A fresh network installation was not performed.

## Scope

All declarations below are in namespace `Surface`.

- `normalize` justifies choosing the first site equal to one. `Wave` encodes the two boundary equations and the entire real free recurrence. `DataAt` requires a convergent sum of squared tail coordinates with the stated value. `spectral_data` proves equivalence to the scalar equation and the sum formula in both directions. `spectral` forgets the sum.
- `threshold` tests bounded solutions. `no_edge` excludes point masses at the endpoints. `parameter` supplies a unique positive ray coordinate. `ray_count` gives the disjoint cover of the open states by two branches, uniqueness within each branch, the exact existence conditions and the edge test. Each true existence predicate contributes one. `no_three` also covers endpoint roots.
- `double_edge`, `chart`, `active`, `expansion` and `remainder_limit` give the common threshold, the algebraic inverse for positive chart coordinates, the active sign, exact identities with quartic remainder and pathwise convergence of the coefficients.
- `fiber`, `inverse_M`, `product_M` and `realize_M` include closed rays. `Kgt`, `odds`, `attainable` and `determine` prove the strict constant bound, ratio law, sufficiency and unique recovery for exterior eigenvalues. `mass X` is the first-site fraction 1/(1+X). `sharp` checks the exact deficit and inequalities. `optimal` constructs the equal-ratio optimizer.

The formal statements use normalized real solutions. The paper explains complexification, the background essential spectrum, examples, the passage from exact rational remainders to asymptotic notation and the elementary limiting comparisons. These expository steps are outside the formal statements.

The finite-matrix counting principle and canonical spectral weights have precedents cited in the paper. The specific inverse result eliminates the free coefficient while fixing just two exterior energies. No priority claim is made.
