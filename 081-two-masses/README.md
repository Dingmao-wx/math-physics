# Two light masses in an infinite harmonic chain

[Paper](main.pdf) · [TeX source](main.tex) · [Lean proof](TwoMasses.lean) · [Verification notes](AUDIT.md)

The springs and background masses are one. The exceptional masses are `a,b` in the open unit interval at sites 0 and `n`, where `n` is a positive integer. With
`A = 1/(1-a)`, `B = 1/(1-b)`, there are two frequencies above 2 exactly when `A+B < 4n`. Otherwise there is one.

Set `D = 2n-(A+B)/2` and `K = n²+(A-B)²/16`. If `0 < D ≤ n/4`, the smaller frequency exceeds 2 by `D²/(4K²)` with relative error bounded by `52 D/n`. The bound is uniform in both masses and the separation.

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision. From this directory with the pinned dependencies available, run

```sh
lake build TwoMasses
lake env lean TwoMasses.lean
```

The second command prints the axiom lists. The file depends only on mathlib. No numerical inputs or auxiliary generated proofs are needed. To reproduce the paper with a current pdfTeX distribution, run

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The paper uses the distance symbol `l` where the proof uses `n`. See the last section for the correspondence between estimates and declarations.
