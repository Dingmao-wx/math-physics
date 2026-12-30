# Verification record

## Build

Lean 4.19.0, commit 6caaee842e94. Mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. The final single source was compiled from scratch with the existing dependency search path and one thread, equivalent to `lean -j1 Chain.lean -o Chain.olean`. The compiler returned zero. The supplied Lake configuration is for reproduction. A fresh dependency download and Lake rebuild were not performed.

The 26 explicit `#print axioms` queries at the end of the file each returned exactly `propext`, `Classical.choice` and `Quot.sound`. The source has no custom axioms, proof placeholders or native decision procedures.

## Scope

The mathematical model uses positive real mass and two positive compliances. The independent variable is squared frequency in the open interval (0,4). The imaginary part of the incoming multiplier is the positive square root dictated by dispersion.

* `dispersion`, `sites`, `transfer`, `numerator`, `norms`, `solve`, `powers` derive the unique amplitudes and flux identity from plane-wave boundary data and the three local force balances. No scattering formula is assumed.
* `matching`, `reflection`, `twoPoint`, `full`, `count`, `location`, `none`, `orderAtRoot` give the complete interior test and continuous nonzero factors for the first and second powers of displacement from a root.
* `lower`, `upper`, `branches`, `topClear`, `threshold`, `acoustic`, `optical` check the one-sided limits, cutoff test, alternating-tail matching and exact loss orders in squared frequency distance. These powers equal the amplitude orders in the corresponding square-root distance.
* `joint`, `jointPower`, `jointDesign`, `construct` characterize and realize simultaneous tuning.

The manuscript derives the plane-wave parametrization on the infinite leads, the current interpretation, analytic regularity, coordinate changes, and the classification of bounded versus square-summable tails. These interpretations are outside the Lean statements. The library uses the standard total division operation. The endpoint theorems take limits within the band and do not interpret division at a singular endpoint as a scattering experiment.
