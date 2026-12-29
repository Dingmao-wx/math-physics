# The first axial change in image count for a square point lens

Four equal masses of total mass one occupy the points ±a and ±ia. The source travels along the positive real axis, with no shear. For every a > 0 a crossing exists. The first distance is given by an ordered-root formula involving a single degree-24 polynomial.

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Lean proof](Square.lean) · [Verification record](AUDIT.md)

## Using the formula

Page 2 of the paper gives the entire prescription. Set A = a⁴. The real roots of Q determine the radial cuts. Each admissible arc gives an open interval of source levels and each admissible cut gives a singleton. Retain multiplicities. At level h = s²/(1+s²), the number of distinct images is three plus twice the number of entries containing h.

For a crossing, take the first interior level b where the counts on opposite sides differ. For any failure of local constancy, also compare the count at b itself. In both cases the distance is √(b/(1−b)). Sorting uses exact comparisons, so coincident levels are tested together.

## Formal statements

* `Axial.count` gives finiteness and the exact image count for every positive radius and source distance.
* `Axial.first` states that `Axial.answer a touch` is the least positive distance satisfying the intrinsic change criterion. Set `touch` to `false` for a crossing or `true` to include isolated changes.
* `Axial.physical` specifies all four deflections with their squared distances. The Lean definitions use real sets and are noncomputable. They specify the formula and its proof.

## Reproduction

Use Lean 4.19.0 via elan and the included Lake manifest. With the pinned packages and their compiled dependencies available, run these commands from this directory.

```sh
lake build Square
lake env lean -j1 Square.lean
```

The second command displays the two axiom reports. To rebuild the paper with a current TeX Live installation, run the following command twice.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
```
