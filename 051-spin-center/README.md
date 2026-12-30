# Resonant transfer on an odd path with a central defect

For a path on `2n + 3` sites with unit hopping and potential Q at each end, choose the middle potential

    Q − 1/Q + D Q^(−n).

At physical time t the scaled time is τ = t Q^(−n). Theorem 1 of [the paper](main.pdf) gives a three-site transfer profile with amplitude error at most 48(1 + τ)/Q², simultaneously for all n ≥ 1, Q ≥ 2, real D and t ≥ 0. The first possible limiting perfect readout is at τ = π/√2. It requires D → 0. In particular the seven-site chain uses n = 2.

* [SpinCenter.lean](SpinCenter.lean) contains the entire formal development, with no local module imports.
* [AUDIT.md](AUDIT.md) explains notation, scope, checking and axiom reports.
* [main.tex](main.tex) is the complete paper source, including references.

## Reproducing the checks

Use Lean 4.19.0 and the pinned dependencies in the Lake manifest. From this directory with dependencies provisioned, run

```sh
lake build SpinCenter
lake env lean -j1 SpinCenter.lean
```

The second command prints the axiom reports directly. To build the paper with a standard TeX Live distribution, run the following command twice for cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```
