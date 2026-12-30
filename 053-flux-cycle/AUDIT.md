# Formal verification record

## Checked inputs

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The two theorem files and the audit file were compiled from source in dependency order with a single Lean worker and a prebuilt mathlib. Neither theorem file imports any experimental module. The equivalent Lean commands with the dependency search path set are

```sh
lean -j1 FluxCore.lean -o FluxCore.olean
lean -j1 Flux.lean -o Flux.olean
lean -j1 Audit.lean -o Audit.olean
```

Each step succeeded. The direct commands above describe the audited build. The Lake configuration is supplied for reproduction with the pinned dependencies.

## Results

All ten declarations inspected by `#print axioms` have exactly the same dependencies, `[propext, Classical.choice, Quot.sound]`.

| Declaration | Content |
|---|---|
| `Flux.boundary` | Residual of the explicit geometric solution |
| `Flux.makeMode` | Existence of a high state in each sector |
| `Flux.Mode.only` | Uniqueness of the eigenvalue above two in a sector |
| `Flux.compare_power` | Length-uniform comparison of the decay factors raised to the half-length |
| `Flux.gap_bound` | Relative splitting estimate for the sector eigenvalues |
| `Flux.physical` | Equality of the full propagator entry and the half-difference of return amplitudes |
| `Flux.top_pair` | Classification of all real eigenvalues above two and their eigenspaces on the full cycle |
| `Flux.profile` | Transfer probability at every real time |
| `Flux.uniform` | Joint finite gap, probability and readout bounds for every flux |
| `Flux.exact_zero` | Necessary and sufficient condition for zero transfer on the nonnegative time axis, for any real potential |

The source check found no proof placeholders, extra axioms or native decision procedures.

## Interpretation

The two halves of the cycle are the summands in `RingSite n`, each of size $n+2$. The two copies of vertex zero carry the potential. The unit phase $\exp(i\phi/2)$ appears on both closing bonds in the forward row convention. The flow is the matrix exponential of $-itH$. The quantity `P` uses its actual cross-half entry.

`TopPair` gives normalized-at-zero eigenvectors lifted with opposite parities. Every eigenvector of real eigenvalue above two has each folded component either zero or on the corresponding eigenline with the indicated eigenvalue. The sum and difference recover both halves by division by two. This formulation also covers the two-dimensional eigenspace at zero splitting.

The formal statements use the two-bond gauge and the exact cosine. The reduction from arbitrary bond gauges, the equivalent modular description of zero cosine, the fixed-length and growing-length expansions, the four-site illustration and the first-crossing corollaries are analytic arguments in the paper. No claims about the location of a global maximum over unbounded times are needed.
