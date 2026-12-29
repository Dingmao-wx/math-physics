# Four equal Yukawa sources on a regular tetrahedron

For every positive screening parameter, the sum of the four kernels
`exp(-κr)/r` has exactly eleven critical points off the sources.
Each open segment from the center to an edge midpoint or face center
contains exactly one. All are nondegenerate.

| Orbit | Points | Morse index |
| --- | ---: | ---: |
| Center | 1 | 0 |
| Edge directions | 6 | 2 |
| Face directions | 4 | 1 |

The proof compares the two forces on each candidate axis. Their log ratio
is strictly concave on the open edge and face segments. A strict secant
inequality determines both transverse signs.

- [Paper](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Lean proof](Yukawa.lean), theorem `Yukawa.yukawa_tetrahedron`
- [Formalization and verification notes](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the mathlib revision in the included Lake manifest.
From this directory in a provisioned environment, run

```sh
lake build Yukawa
lake env lean Yukawa.lean
```

The source ends with a dependency check for the main theorem. Its expected
output lists only `propext`, `Classical.choice` and `Quot.sound`.

To build the paper with a standard TeX Live installation, run

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The result assumes equal positive sources, positive screening and a regular
tetrahedron in three dimensions. The case of zero screening has a degenerate
center. No assertion is made for general source positions.
