# Verification record

## Scope

The formal model is the circular heat kernel in normalized Jacobi product form. The factor removed from the mass-one kernel is its positive value at the antipode, common to the two sources. The equality of the product and the normalized theta Fourier series is the classical Jacobi formula, cited and applied in Section 2 of the paper. Lean starts with this explicit product representation. It proves convergence to the log-series implementation in `Heat.jacobi`. The formalization does not reconstruct the theta identity or heat equation from scratch.

`Heat.U` is the sum at opposite offsets from the midpoint, with weights `p` and `1`. In the statements `a` is the full shorter distance in radians and `p` lies in `(0,1]`. Exchanging and rescaling the sources sends a raw ratio `q` to `min(q,1/q)`.

`Heat.Peak` uses strict local maximality on a punctured neighborhood. `Heat.circlePeaks` uses a half-open full period. `Heat.Chart` specifies equality to a two-element set of distinct points or a singleton. `Heat.critical` uses the supremum of the positive times meeting the derivative-ratio criterion and the extended value at the equal antipodal pair. The phase theorem proves that this definition classifies the actual peak set.

## Kernel check

The source was checked in one clean compilation with Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Only mathlib modules are imported. The single-thread command with dependencies already on the Lean search path was

```sh
lean -j1 Heat.lean -o Heat.olean
```

The process returned status zero with no warnings. A fresh build using the pinned Lake configuration can be run as described in the README. The check used the existing compiled dependencies and did not fetch a new dependency tree.

Each of the following printed exactly the dependencies `[propext, Classical.choice, Quot.sound]`.

```lean
#print axioms Heat.phase
#print axioms Heat.separation
#print axioms Heat.balance
#print axioms Heat.expansion
#print axioms Heat.finite_positive
#print axioms Heat.jacobi
```

The verified expansion has uniform relative error at most `2a²` when `0 < a ≤ 1/4`. The proof of the stronger exponential estimate by periodic images appears in Section 6 of the paper and lies outside this kernel check.

