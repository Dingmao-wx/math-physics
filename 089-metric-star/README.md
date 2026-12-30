# Two competing maxima of the fundamental gap on a three-arm metric star

The star has lengths `x,x,1-2x`, Dirichlet leaves and a central delta interaction of finite strength `a ≥ 0`. The sum of derivatives pointing from the junction into the edges equals the strength times the common value.

The gap has two smooth stationary points before the equilateral shape. In increasing order the turns are a smooth maximum, a smooth minimum and a corner maximum at `x = 1/3`. As the coupling grows, global optimality passes exactly once from the equilateral shape to the smooth maximum. The infimum is zero and is never attained.

## Contents

* [Paper](star.pdf) and [LaTeX source](star.tex)
* [Formal verification report](AUDIT.md)
* [Root selection and calculus](Star.lean)
* [Branch and crossing arguments](Branches.lean)
* [Curvature estimates, peak comparison and differential equations](Theorems.lean)
* [Final classification](MetricStar.lean)

## Reproduction

Use Lean 4.19.0 with Lake and the mathlib revision pinned in the manifest. A local copy of the pinned dependencies suffices. From this directory, run

```sh
lake build MetricStar
lake env lean MetricStar.lean
```

The second command prints the dependencies of the two final results. The names are `StarGap.star_gap` and `StarGap.corner`. See the audit for the compilation route used for this copy.

To typeset the article with a standard TeX Live distribution, run the following twice in a working copy.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error star.tex
```

The theorem concerns changes of monotonicity and maximizing shape in the indicated family. It does not classify changes of concavity or optimize over all triples of lengths.
