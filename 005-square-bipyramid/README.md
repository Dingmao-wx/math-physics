# Off-equatorial equilibria of six Coulomb charges on a square bipyramid

Six equal positive charges are fixed at the signed unit vectors on the horizontal axes and at height ±h on the vertical axis. The marked equator is z = 0. Reflections of the coordinates and interchange of the two horizontal coordinates generate the symmetry group used here.

| Height | Orbits off the equator | Points |
| --- | ---: | ---: |
| 0 < h ≤ $h_*$ | 0 | 0 |
| $h_*$ < h < 1 | 1 | 8 |
| h = 1 | 0 | 0 |
| h > 1 | 1 | 2 |

Every off-equatorial equilibrium is simple. The points meet the equator at two heights. Theorem 1 in [the paper](main.pdf) specifies the unique threshold $h_*$ by a scalar equation.

## Files and reproduction

* [Meridian.lean](Meridian.lean) contains the entire formal proof. Start with `Bip.bipyramid`, `Bip.boundary`, and `Bip.center`.
* [AUDIT.md](AUDIT.md) records the statement correspondence and kernel checks.
* [main.tex](main.tex) is the standalone source for the paper.

In this directory use the pinned Lean 4.19.0 toolchain and mathlib revision in the included Lake files. With the locked dependencies and their compiled artifacts available, run

```sh
lake build Meridian
lake env lean Meridian.lean
```

The second command displays all three axiom lists. For the paper, run the following with a standard TeX Live installation.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

