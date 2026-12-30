# Verification record

## Claim and scope

The domain in `Reset.optimal` is D > 0, 0 ≤ r < 1, τ ≥ 0. The predicate `Reset.Best` quantifies over all real rates ≥ 0. The conclusion gives existence of a minimizer, equality of every other minimizer to it, and the equivalence between its positivity and 1 + 16Dτ < 3r². The nonnegative domain forces a zero optimum in the complementary region. `Reset.boundary` gives zero time at r = 1 for all nonnegative rates.

The input `Reset.duration` is the explicit sum in equation (1) of the article and the zero-rate exit mean. The Brownian exit transform and interpretation of single-round costs are derived in Section 2 by standard stochastic calculus. The stochastic process and stopping theorems themselves are outside Lean. All optimization steps and the reduction from the explicit round sum are proved in Lean. No numerical computation enters the proof.

## Build and kernel dependencies

Lean 4.19.0 and mathlib v4.19.0 at `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The single local module was rebuilt from source into a fresh output using the existing mathlib installation. The compiler invocation after environment setup was

```sh
lean -j1 DiskReset.lean -o build/DiskReset.olean
```

The compiler exited successfully. The final four axiom reports were

```text
'Reset.duration_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.disk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No local axioms, proof placeholders or native proof shortcuts are used. For a separate Lake build use the commands in the README. The local verification used installed dependencies without fetching packages or running an update.

## Relation to earlier work

The zero-delay radius and the general refractory renewal formula have precedents cited in the article. The contribution here is the global classification for arbitrary nonnegative delay, including exclusion of ties at the threshold and uniqueness at positive rates. The literature search located related local criteria and general results on ratios of series. It did not identify a proof of the same combined disk result. This is a limited search finding.

