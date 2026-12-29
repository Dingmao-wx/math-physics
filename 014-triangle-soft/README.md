# Critical points of three equal softened inverse powers

Three equal sources at the vertices of an equilateral triangle contribute
`(b² + distance²)^(-p/2)` each, with both parameters positive.
For circumradius R put k = p/2 and s = (b/R)².
The center and the three outer peaks are simultaneously strict local
maxima exactly when **k < s < upper(k)**. The upper boundary is the
unique maximum value of the scalar profile in equation (1) of the paper.

| Range of s | Center | Other stationary points | Modes |
| --- | --- | --- | --- |
| below k | minimum | three saddles and three maxima | 3 |
| equal to k | degenerate saddle | three maxima | 3 |
| between k and upper(k) | maximum | three saddles and three maxima | 4 |
| equal to upper(k) | maximum | three folds | 1 |
| above upper(k) | maximum | none | 1 |

The [paper](triangle.pdf) and its [source](triangle.tex) give the proofs,
including the distinction between local and global maxima and the dependence
of the width on the exponent. The [verification notes](AUDIT.md) describe
the precise scope of the [Lean development](SoftTriangle.lean).

## Reproduction

Use Lean 4.19.0 and the locked Lake dependencies. In a clean checkout
with elan and Git, run the following from this directory. The first command
is for a fresh environment needing the corresponding mathlib cache.

```sh
lake exe cache get
lake env lean -j1 SoftTriangle.lean
```

With the locked modules already built, only the second command is needed.
The default Lake target is `SoftTriangle`. The final audit commands in the
source report the axioms of eight declarations.

For the paper use pdfLaTeX with a standard TeX Live installation.

```sh
pdflatex -no-shell-escape -halt-on-error triangle.tex
pdflatex -no-shell-escape -halt-on-error triangle.tex
```
