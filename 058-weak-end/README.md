# Opposite detuning at the weak ends of a path

The [paper](main.pdf) gives the detuning scales, probability profiles and first readout bounds for a path with terminal couplings ε and bε and potentials δ and −δ. Its [source](main.tex) uses pdfLaTeX.

Count sites, including the endpoints. For 2m+2 sites use g = ε². For 2m+1 sites use g = ε/√m. The dimensionless detuning is c = δ/g and time is τ = gt. With b in a positive compact interval, bounded c and bounded τ, the profile error is O(mε²). For odd paths, the leading peak time is 2π/(gΔ), where Δ is the spectral diameter of the effective three-site matrix. The paper defines the readout as the earliest maximizer on the first macroscopic lobe.

## Build

The project pins Lean 4.19.0 and mathlib in the supplied lockfile. From this directory, in a Lean environment with the locked dependencies available, run

```sh
lake build
lake env lean WeakEnds.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The only Lean module is [WeakEnds.lean](WeakEnds.lean). See the [audit](AUDIT.md) for the statements, assumptions, and verification boundary.

