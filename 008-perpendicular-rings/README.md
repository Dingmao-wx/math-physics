# Critical points of the inverse-square potential of two perpendicular rings

[Paper](paper.pdf) · [TeX source](paper.tex) · [Lean proof](Perpendicular.lean) · [Verification record](AUDIT.md)

A unit circle in the $xy$-plane and a circle of radius $a>1$ in the $yz$-plane share the origin as their center. Each carries a uniform charge of total mass one. The potential integrates the reciprocal of squared distance against these two measures.

The five critical points are the origin and the two pairs
$$
(0,\pm\sqrt{(a^2+1)/2},0),\qquad(0,0,\pm\sqrt{(a^2-1)/2}).
$$
Every open octant has zero critical points and every closed octant has three. The $xy$, $yz$ and $xz$ planes contain three, five and three respectively, with the axes included.

If the outer total charge is $q^2>0$ with $q>0$, the pair on the $y$-axis persists. The second pair meets the origin at $q=a^2$ and emerges on the $x$-axis. Only three points remain at equality.

## Reproduction

Use Lean 4.19.0 with Elan and the dependencies pinned by the Lake manifest. With those dependencies and their compiled libraries available, run the following from this directory.

```sh
lake env lean -j1 Perpendicular.lean
```

The source prints the angular integral, the criticality predicate and the axiom reports. The package also defines the default library target `Perpendicular`. The proof has no local module dependencies.

To typeset the paper, use pdfLaTeX with the New TX fonts and standard TeX Live packages.

```sh
pdflatex -halt-on-error -interaction=nonstopmode -no-shell-escape paper.tex
```

