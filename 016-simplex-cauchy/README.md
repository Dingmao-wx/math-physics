# Modes and critical points of equal Cauchy kernels on a regular simplex

For a regular simplex with edge length L in dimension d ≥ 2, place one kernel
1/(r² + b²) at each vertex. Write h = 2b²/L² and take b > 0.

The maximum number of local maxima is **d + 2**. The center is a mode
exactly when h > (4 − d)/(d + 1). Each of the d + 1 open vertex segments
has one mode exactly when h < M, where

- w is the unique root in (0, 1) of 1 + 2w = d²w³(w + 2).
- M = (2w + 2w² + 2dw³ − d(d − 1)w⁴)/(1 + dw²)².

Both conditions hold on a nonempty open interval. The [paper](simplex-modes.pdf)
and [LaTeX source](simplex-modes.tex) give all stationary points, including
saddles, and the Hessian inertia in each case. The [audit](AUDIT.md) describes
the scope of the [Lean proof](SimplexModes.lean).

## Reproduction

Use Lean 4.19.0 via elan and the committed Lake manifest. In a fresh checkout
with Git and network access for dependencies, work in this directory.

```sh
lake exe cache get
lake env lean -j1 SimplexModes.lean
```

The source prints the dependencies on foundational axioms for the main results.
The default library target is SimplexModes. To reproduce the article with
pdfLaTeX and a standard TeX Live distribution, run the following command twice.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode simplex-modes.tex
```
