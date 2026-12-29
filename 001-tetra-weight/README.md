# Four inverse-square sources on a regular tetrahedron

Three vertex weights are 1, and the fourth weight q is positive. For the sum of the four weighted inverse squared distances, the number of distinct critical points changes at four levels L < C < A < H.

| q | (0,L) | L | (L,C) | C | (C,A) | A | (A,H) | H | (H,∞) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Points | 5 | 8 | 11 | 8 | 11 | 10 | 9 | 6 | 3 |

At C three off-axis branches meet one axial point. The [paper](paper/tetra.pdf) gives exact formulas for the levels, the parametrization of every orbit, and the proof. The [source](paper/tetra.tex) uses pdfLaTeX.

## Verification

The source [Tetra.lean](Tetra.lean) is a single Lean 4.19.0 module. The project locks mathlib and its dependencies. From this directory with the selected toolchain and the locked dependencies available, run

```sh
lake env lean -j1 Tetra.lean
```

The file ends by printing the axioms for the classification, counting and exhaustion theorems. See [AUDIT.md](AUDIT.md) for the scope and the reference run. The default Lake library target is `Tetra`.

To reproduce the paper with a standard TeX Live distribution, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode tetra.tex
```
