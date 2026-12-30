# Resonant transfer between two leaves of a clique

[Paper (PDF)](main.pdf) · [TeX source](main.tex) · [Verification record](AUDIT.md)

Attach one leaf to each of two distinct vertices of a complete graph of order `m`. Give the leaves potentials `Q + δ` and `Q − δ`. Fidelity is the supremum over real times of the squared modulus of the transfer entry of the continuous-time walk.

With `R = Q + 1`, the window is governed by

```text
X = R δ² + R² (R − m)² δ².
```

Along sequences with Q tending to infinity, fidelity stays bounded away from zero exactly when X stays bounded. The paper gives the full leading value, including the correction for an exact gap ratio with odd reduced denominator. A limiting three-level Hamiltonian describes bounded rescaled times. Its spectrum alone need not determine the all-time supremum.

## Reproduce the proof

Use Lean 4.19.0. The manifest fixes mathlib and its dependencies. From this directory with the pinned dependencies available, run

```sh
lake build Walk
```

The build follows the imports from [Walk.lean](Walk.lean) to [Tunnel.lean](Tunnel.lean). The main graph theorem is `Tunnel.two_leaves`. The source includes kernel-dependency reports. A fresh checkout may need network access to populate the pinned toolchain and dependencies.

## Rebuild the paper

Use a standard TeX installation with pdfLaTeX, AMS packages, geometry, fancyhdr, microtype, xcolor and hyperref.

```sh
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The formal theorem uses a uniform error constant of 10. The paper obtains 6 by estimating the combined low spectral weight. The verification record specifies the scope of the formalization.
