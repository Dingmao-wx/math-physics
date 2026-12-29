# The alternating radial mode of a free Mie hexagon

For six planar particles with pair potential `r^(-P) - c r^(-Q)`, where
`P > Q > 0` and `c > 0`, the regular equilibrium has a strictly negative
alternating radial mode. No branch of nearby equilibria splits its
vertices into equilateral triangles of unequal radii. This includes
`P = 2p, Q = p, c = 2` for every positive real p.

[Read the paper](main.pdf) or inspect [the proof](MieHex.lean).
[The audit](AUDIT.md) lists the precise scope of the formal statements.

## Reproduction

The project pins Lean 4.19.0 and a mathlib revision in the Lake configuration
and lock file. With the locked dependencies and their built libraries
available, run the following commands in this directory.

```sh
lake build MieHex
lake env lean -j1 MieHex.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The second command prints the axiom reports even when the build is current.
The paper uses standard TeX Live packages including Latin Modern, AMS,
TikZ, microtype, booktabs, fancyhdr and geometry. All figures are in the
TeX source. No numerical data or external figure files are required.

## Reading the result

In the namespace `MieHex`, start with `physical` for the sum over all
fifteen pairs. The variables are the two exponents, the attraction
coefficient, the logarithm of the mean radius, the three normalized chord
parameters and the signed ratio of the radius difference to the sum.
The theorem compares derivatives as these parameters vary near each
fixed regular equilibrium. The neighborhood may depend on the equilibrium.
There is no claim about the global classification of six-point equilibria.
