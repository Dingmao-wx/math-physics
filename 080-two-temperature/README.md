# Seven real roots for a two-temperature magnetic response

The equation is

$$m=q\tanh(\beta m)+\frac{1-q}{2}\left[\tanh(2\beta(m+h))+\tanh(2\beta(m-h))\right].$$

For real $q,\beta,h$ the set of real solutions has at most seven elements. Equality holds for $q=1/3$, $h=2/3$ and every $\beta\ge48$. These are distinct solutions. The result concerns the slope ratio in the displayed equation and makes no assertion about arbitrary independent temperatures.

[Paper](main.pdf) · [TeX source](main.tex) · [Verification report](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the mathlib revision in the manifest. With these dependencies available, run the following from this directory.

```sh
lake build Seven
lake env lean Seven.lean
```

The second command displays the axiom dependencies of both main theorems. The project uses three modules in dependency order, [Curvature](Curvature.lean), [Response](Response.lean) and [Seven](Seven.lean). All declarations belong to the namespace `TwoTemp`.

To reproduce the paper with pdfLaTeX, run the following twice for the bibliography.

```sh
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The references in the paper identify related models. No priority claim is intended.
