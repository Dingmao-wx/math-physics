# Verification notes

## Scope and normalization

The spin values on each page are encoded by the two Boolean values. `pages` sums a product over all functions from `Fin m` to `Bool`. The spine sum in `partition` is written out with multiplicity two for the opposite assignments. The common spine bond is counted once. The lemma `physical` removes the positive factor exp(K). The definition `First` and the theorem `firstPhysical` check the zero and exclude all earlier positive zeros. No general Lee–Yang theorem is assumed.

The real variables q and h stand for exp(−2K) and 2J. The interval for q includes zero as an algebraic extension. For h = 0 or m = 0 the proof includes the possible endpoint π/2, where the interior polar representation cannot be used. In `Target` the coefficient c must vanish at that endpoint. The limit d in `secondWindow` is the limit of 4mJ². The stronger `moving` conclusion needs no limit of that quantity.

## Build and kernel audit

Lean 4.19.0, mathlib v4.19.0 at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The release consists of one project module, importing only mathlib modules. It was compiled from source to a fresh output with the pinned dependencies on the Lean search path. The serial compiler command was

```sh
lean -j1 BookZeros.lean -o build/BookZeros.olean
```

The output directory existed and the target was absent. The compiler exited with code 0. The portable Lake project uses the same source. The local check used the compiler directly with existing dependency artifacts. The commands in the README reproduce the proof with Lake.

Every `#print axioms` query below returned exactly `[propext, Classical.choice, Quot.sound]`.

| Declaration in Book | Meaning |
|---|---|
| firstPhysical | Least positive field zero of the unnormalized spin sum |
| Tflat | Zero pages or zero page coupling |
| decreasing | Strict decrease for every successive page |
| expansion | Two coefficients and eventual cubic inverse-power error bound |
| finiteWindow | Limiting equation and convergence at finite total coupling |
| moving | Approximation for arbitrary diverging total coupling as h tends to zero |
| secondWindow | Finite quadratic scale |
| beyond | Divergent quadratic scale |

There are no project axioms, admitted proofs, native decision procedures or external computation certificates. The source and paper state the same normalization and limiting regimes. The bibliography and discussion of earlier work are outside the kernel proof.
