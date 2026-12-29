# Uniform stability of the Mie octahedron

Six unit masses occupy the vertices of a regular octahedron in three dimensions. Each unordered pair contributes `r^(-P) - r^(-Q)`, with real exponents `P > Q > 0`.

At the unique equilibrium edge length, the only zero modes are the three translations and three rotations. All twelve internal frequencies exceed one quarter of the breathing frequency. The two lowest branches can coincide along one strictly decreasing curve, where the lowest eigenvalue has multiplicity five.

- [Paper](octahedron.pdf) and [LaTeX source](octahedron.tex)
- [Lean source](Octa.lean)
- [Verification record](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with the Mathlib revision fixed by `lakefile.toml` and `lake-manifest.json`. In this directory with the pinned dependencies available, run

```sh
lake build Octa
lake env lean Octa.lean
```

The second command displays the axiom dependencies. The file imports individual Mathlib modules and contains the entire development under namespace `Octa`.

To typeset the paper, use a TeX distribution with pdfLaTeX, Latin Modern and the packages in the preamble.

```sh
pdflatex -no-shell-escape -halt-on-error octahedron.tex
```

## Reading the certificate

The modal coordinates are explicit. The metric and energy second derivative are both diagonal in these coordinates. Reading the coefficient ratios gives the spectrum even when different blocks have the same eigenvalue. The paper treats the geometric consequence for strict local minimality separately. No claim of global optimality is required.
