# Verification record

## Scope

The formal input is the fixed-wall shooting recurrence. A chain has k + 2 moving sites, k a natural number. The added masses u and v are nonnegative reals with a fixed sum. The sign tests use the first two positive frequency roots. The optimization relation ranges over both order directions. All ties are retained.

- `decision` proves finiteness of the polynomial table and equivalence of the three allocation tests with the original optimization problems. `allocation` connects the two ordered positive roots to the shooting recurrence and recovers feasible mass pairs.
- `heavy_opt`, `poleEx`, `short`, `eventualHeavy` and `small` prove the short-chain law and the two load regimes. The formal threshold uses the first positive zero of the interior continuant. The paper writes the same root in trigonometric form.
- `interior_phase` and `open_phase` prove the positive tie load and the existence of an open interval on which one fixed direction requires unequal, strictly positive loads. For either direction at a specified load, use `decision`.

The source does not assume a root count for the stationarity equation. No general-purpose algebraic solver, numerical approximation, or complexity bound is part of the formal claim.

## Kernel check

Lean 4.19.0, release commit 6caaee842e94. Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. A clean single-file compilation used the prebuilt pinned mathlib libraries on the Lean search path and the equivalent of the following command.

```sh
lean -j1 EndMass.lean -o EndMass.olean
```

The file imports only Mathlib modules. The clean directory contained no local compiled module before the check. The portable Lake configuration is provided for reproduction. The audit used the compiler directly with the existing dependencies.

All eleven axiom queries in the source returned exactly `propext`, `Classical.choice` and `Quot.sound`. These queries cover `allocation`, `phase`, `heavy_opt`, `same_product`, `poleEx`, `short`, `small`, `interior_phase`, `eventualHeavy`, `decision` and `open_phase`. The delivery contains no dependencies, caches, local logs or compiled Lean objects.
