# Strict locking on two cycles with a repulsive common edge

For equal-frequency undirected Kuramoto dynamics, two labelled cycles of length n share just one edge of weight −a. Every other edge has weight 1. Stability means linear strict stability modulo rotation.

For a ≥ 0, a nonconstant strictly stable lock exists exactly when n ≥ 4 or a > 1. There is no finite global upper threshold. Individual branches with nonzero mean increment can have a finite upper threshold when n is 2 modulo 4. The paper gives the labels and both endpoints.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Shared.lean) and [verification details](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the pinned mathlib checkout in the supplied Lake manifest. With those dependencies available, run from this directory

```sh
lake build Shared
lake env lean Shared.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The Lean file imports only mathlib modules. Its final commands print the axioms of the main results. The paper uses pdfLaTeX with Latin Modern and standard TeX Live packages. No generated dependency trees or binaries of the proof are bundled.
