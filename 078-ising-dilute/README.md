# The five-root region of a diluted bimodal Ising equation

This note studies the distinct real solutions of

    m = q tanh(βm) + (1−q) tanh(β(m−h)).

The paper gives an exact low-temperature boundary criterion and a uniform parametric approximation with absolute field error at most 4096/[β(β−1)²]. The projection onto the weight axis begins at 1/2 + log(β−1)/(4β) + O(1/β) and ends at 1 − 1/β + O(1/β²). The fixed-weight analysis further resolves the upper-field switch and both cusp widths.

* [Paper](folds.pdf) and [TeX source](folds.tex)
* [Lean proofs](Dilute.lean) and [audit](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the exact dependencies recorded in the Lake manifest. With those dependencies available in Lake, run `lake build Dilute` in this directory. To see the axiom reports directly, run `lake env lean Dilute.lean`. Compile the paper with `pdflatex -halt-on-error folds.tex` using a TeX installation with Latin Modern, geometry, AMS packages, xcolor and fancyhdr.

## Scope

The main theorems are quantitative and concern positive field and interior weights. The paper explains reflection and the one-component cases. The code verifies the parametric two-boundary test, field error and leading endpoint scales. Sections 3–5 of the paper refine these results analytically. No claim about equilibrium phase selection is made.
