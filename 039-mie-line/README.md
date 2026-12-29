# Collinear equilibria of four Mie particles

For the free planar energy summed over all six pairs with potential
`r^(-2p) - 2 r^(-p)`, every positive real exponent gives exactly one
ordered collinear equilibrium up to translation. Its gaps are `x, y, x`
with `0 < y < x < 1`. Centering gives the unique pair
`a = y/2`, `b = x+y/2`. The transverse Hessian has two negative
directions and two rigid zero modes. All transverse displacements are allowed.

The argument extends to independent positive real exponents `q, k` in
`r^(-(q+k))/(q+k) - r^(-q)/q`. It uses the force across each of the
three cuts and a convex comparison between two triples of gaps.

* [Paper](main.pdf) and [LaTeX source](main.tex)
* [Lean proof](MieLine.lean) and [verification record](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the mathlib revision pinned in the Lake files.
From this directory in an environment with the locked dependencies and
their build products available, run

```sh
lake build MieLine
lake env lean MieLine.lean
```

The second command displays the axiom reports. The file has no project-local
imports. For a standalone check, the Lean compiler can also check the file
directly in a matching mathlib environment.

Build the paper with pdfLaTeX twice for the cross-references.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

