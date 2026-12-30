# Verification record

## Build

Lean 4.19.0 and mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. The lockfile fixes the transitive revisions. The single source module imports only mathlib modules.

On 2026-12-30 the source compiled twice with exit status zero, each time with no pre-existing local module object. The serial runner supplied the already built library search path. The effective command was

```sh
lean -j1 Cactus.lean -o Cactus.olean
```

The artifact includes the portable Lake configuration. A fresh network installation was not part of this audit.

## Kernel checks

Each of the following declarations returned exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms` in both builds.

| Declaration in namespace Cactus | Content |
| --- | --- |
| `formula` | The normalized complex sum is twice the real expression F. |
| `exists_first` | A least positive zero exists for positive lengths and 0 ≤ q < 1. |
| `ordering` | For 0 < q < 1, at fixed total length, an increase of the shorter length strictly decreases the first zero. |
| `balanced` | For N ≥ 6, the balanced simple pair minimizes, with equality exactly at the balanced shorter length. |
| `thermal` | The same minimum for q = exp(−2K) at every K > 0. |
| `free_first` | At q = 1 the first zero is π/2. |
| `frozen_tie` | At q = 0 the first-zero predicates agree at equal total length. |

## Scope

The model is encoded directly by the two-spin recursion `walk`. The terminal Kronecker delta fixes the return spin. Each step sums both destination spins with edge and destination field weights. The two products in `Z` sum over the common spin and cancel one duplicate field. The formal statement uses `IsLeast` for real positive zeros of this complex function. No hypothesis supplies the transfer identity, the sign interval or a comparison of zeros.

The geometric description of this recursion, the change of activity convention, the explicit frozen zero and the limits at the endpoints are explained in the paper. The formal file establishes the comparison for the normalized spin sum without invoking a general circle theorem.
