# Verification record

## Build

Lean 4.19.0 and mathlib v4.19.0 were used. The pinned mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

The proof modules and audit were built in order without previously compiled project modules. The environment provided compiled dependencies and the working directory on `LEAN_PATH`. The single-worker invocations were equivalent to the following commands.

```sh
lean -j1 Basis.lean -o Basis.olean
lean -j1 Upper.lean -o Upper.olean
lean -j1 Audit.lean -o Audit.olean
```

All three completed without errors or warnings. These checks used the preinstalled toolchain. The Lake workflow in the README is provided for clean checkouts.

## Scope

`Bond.H` is the weighted path on `Fin (m+2)`. The exponential in `Bond.flow` uses the real normed algebra of complex matrices with generator $-iH$. The probability `Bond.P` uses the right endpoint as input. Symmetry allows either direction.

`calibrate` proves existence of a root for every $Q\ge4$. The finite estimates use the explicit calibration conditions, and the final theorems select a root internally. The choice of $Q<4$ values has no effect on the limits. `success` quantifies over time functions that are eventually nonnegative. `peakTime` uses the least maximizer in the first principal lobe, with existence proved in `earliest`.

`threshold` proves both directions for every fixed positive bond, every length function with at least three interior sites, and every real field offset function. `first_peak` proves the height and time limits for finite scaled mismatch. The corresponding varying-bond statements assume positivity and $b/Q\to0$.

The all-time bound and the principal peak limits are formalized. The paper also derives the supremum limit, the lower bound on the asymptotic time of any successful readout, and the example with limiting probability $4/5$. These corollaries have analytic proofs in the paper and no separate Lean declarations.

## Kernel dependencies

Every declaration below returned the same list, `[propext, Classical.choice, Quot.sound]`, under `#print axioms`. The sources contain no admitted proofs or added axioms.

| Area | Declarations in namespace `Bond` |
| --- | --- |
| Calibration and columns | `calibrate`, `eigL`, `eigY` |
| Commutation and all-time bound | `cross`, `cap` |
| Dynamics and first lobe | `curve_bound`, `lobe_error`, `earliest`, `peak_bound` |
| Scaling | `powerScale`, `shift`, `gain_one` |
| Varying bonds | `peak_law`, `exact_iff` |
| Fixed bonds | `fixed_calibration`, `threshold`, `first_peak` |
