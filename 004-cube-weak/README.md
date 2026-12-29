# Critical points of weak Riesz potentials on the cube

Eight unit sources occupy the vertices of the cube with coordinates ±1. The potential sums the inverse p-th powers of Euclidean distance, with 0 < p < 1. The source locations are excluded.

There is a unique exponent c in (0,1) at which the number of critical points changes. The center and eight points on the body diagonals persist throughout. No face axis contains a noncentral critical point.

| Range | Edge orbits | Total |
| --- | ---: | ---: |
| p < c | 0 | 9 |
| p = c | 1 | 21 |
| p > c | 2 | 33 |

[Read the paper](paper/cube.pdf) or inspect the [TeX source](paper/cube.tex). The threshold is characterized by the simultaneous vanishing of the edge equation and its radial derivative. The paper includes an elementary proof, local signatures and a comparison with existing bounds for line restrictions.

## Reproduction

The [single Lean module](WeakCube.lean) proves `Cube.classification`. Inspect `Cube.Phase` for the exact critical sets and cardinalities. The [audit](AUDIT.md) records the scope and dependency check. The project pins Lean 4.19.0 and mathlib through its toolchain and manifest. From this directory with the specified toolchain and dependencies available, run

```sh
lake build WeakCube
lake env lean WeakCube.lean
```

The second command prints the axiom dependencies. The paper builds with pdfLaTeX and standard TeX Live packages.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error cube.tex
pdflatex -interaction=nonstopmode -halt-on-error cube.tex
```
