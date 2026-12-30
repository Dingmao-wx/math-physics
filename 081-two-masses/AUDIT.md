# Verification record

## Scope

`PairChain.Mode` quantifies over a nonzero real sequence on all integers. It requires summability of the squared amplitudes, the original nearest-neighbour equation at every site, and squared frequency strictly above four. `PairChain.Second` additionally requires a higher mode.

- `count` supplies a greatest mode, classifies all other modes, proves uniqueness of any lower mode, and proves the strict mass criterion in both directions.
- `simple` represents every square-summable solution by one common profile times a scalar. The parameterization of every squared frequency above four is proved in `param`.
- `edge` bounds the decay parameter on the lower branch. The reduction to this branch is proved in `spectral_iff` and `count`.
- `sharp` gives the uniform squared-frequency inequality. `frequency` proves the uniform angular-frequency inequality for the positive frequency. Both clear positive denominators and include explicit constants.

The endpoint resonance, complexification, example families attaining the relative order, and the limiting interpretation of the quantitative inequalities are explained in the paper. They are outside the formal statements.

## Kernel check

Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The single source module was compiled cleanly using the existing pinned library artifacts and one worker. The local check was equivalent to the following invocation with those libraries on the search path.

```sh
lean -j1 TwoMasses.lean -o TwoMasses.olean
```

The compiler exited successfully. Each of the five declarations listed above printed exactly `[propext, Classical.choice, Quot.sound]` via `#print axioms`. The source contains no proof placeholders, extra axioms or external decision procedures. The released Lake files pin the same dependencies for reproduction. No separate network build was used.

## Literature boundary

The identical-mass threshold appears in reference [2] of the paper. The quantitative argument gives a remainder controlled by the detuning divided by the separation for arbitrary unequal masses as well. No priority claim is made for the Green function method or the quadratic exponent.
