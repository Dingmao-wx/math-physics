# State transfer between two leaves at a common vertex of a cycle

Attach two leaves to a single vertex of a simple cycle of length n ≥ 3. For the continuous-time normalized Laplacian walk, the leaves never exhibit perfect state transfer. Pretty good state transfer requires n divisible by four, so every odd prime length is excluded. The question of pretty good transfer at multiples of four is left open here.

The argument uses a reflection subspace. All eigenmodes of its tridiagonal matrix are visible from the leaves. Its trace gives the obstruction for approximate transfer. Its second moment excludes exact transfer in the remaining case.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](CycleLeaves.lean)
- [Verification scope](AUDIT.md)

## Reproducing the checks

Use Lean 4.19.0 and the locked mathlib revision in this directory. With those dependencies available, run the following commands from this directory.

```sh
lake build CycleLeaves
lake env lean CycleLeaves.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The Lean source prints the axiom dependencies of all three main results. No external data or numerical search is used.
