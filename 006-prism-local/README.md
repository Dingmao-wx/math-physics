# Local equilibria of six equal charges on a triangular prism

The charges occupy two aligned equilateral triangles of circumradius one at heights ±h. With d = h² − 1/2, a fixed small neighborhood of the center contains four equilibria for small negative d, one at d = 0, and twelve for small positive d. The count includes the center. The result is local.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean source](Prism.lean) with main theorem `Tri.prism`
- [Verification record and scope](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the locked mathlib dependencies. From this directory in a Lean installation with the dependencies available, run

```sh
lake build Prism
lake env lean Prism.lean
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
```

The source prints five axiom reports. Each should list only `propext`, `Classical.choice` and `Quot.sound`. The paper uses standard TeX Live packages, Latin Modern fonts and pdfLaTeX. It takes one pass.

## Reading the theorem

`Equil` is the projected force balance in three horizontal coordinates summing to zero and one vertical coordinate. The triple in the reduced system is (d, x, t), where x is signed distance on a vertex diameter and t = z². The three tangent vectors `vp`, `va`, `vm` specify all first-order coefficients. `Listed` and `orbit` give the actual branches, with the signs and indices in `Data`. The paper explains the positive scaling of the field and Hessian and the relation to prior work on rotated prisms.
