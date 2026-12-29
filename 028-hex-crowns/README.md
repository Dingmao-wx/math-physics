# Two twisted regular hexagons

Fix the angle at π/6. The first ring has unit radius and unit mass per vertex. The second has radius a and mass m per vertex. For every m > 0 exactly three distinct positive values of a give a Newtonian central configuration. All three roots are simple. Equal masses identify the two non-unit roots by similarity, leaving two classes at m = 1 and three otherwise.

The result establishes [Barrabés and Cors, Conjecture 1](https://doi.org/10.1016/j.jmaa.2019.04.010) for n = 6. The mass ratio has positive derivative at every positive radius off its poles, including where the ratio is negative. The proof concerns only the prescribed planar family.

- [Paper](hexagons.pdf) and [source](hexagons.tex)
- [Lean source](HexCrowns.lean) and [verification record](AUDIT.md)

## Reproduction

Run the following from this directory with the pinned Lean 4.19.0 toolchain and the dependencies in the lockfile available to Lake.

```sh
lake build HexCrowns
lake env lean -j1 HexCrowns.lean
```

The second command prints the axiom dependencies. The proof is a single module. It uses no input data, floating-point oracle or external certificate program. All interval bounds can also be reproduced with integer arithmetic as described in the paper.

Typeset with a standard TeX Live installation.

```sh
pdflatex -no-shell-escape -halt-on-error hexagons.tex
pdflatex -no-shell-escape -halt-on-error hexagons.tex
```

## Proof guide

In namespace `HexCrowns`, start at `Central` for the radial and tangential equations at a vertex of each ring. The reduction is `central_iff`. The sign certificate consists of `early`, `leftCert` and `rightCert`. See `determinant` for positivity on the entire positive axis and `inverseProblem` for the admissible set. Theorems `representative` and `allMasses` give the classification with the similarity convention stated in the paper.
