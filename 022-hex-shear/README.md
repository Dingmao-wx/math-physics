# Nineteen images for a regular hexagonal point lens under axial shear

Six equal masses of total mass one lie at the roots of `z^6 = a^6`, with the source at the centre. We use the conjugated equation

```
conj(z) = g z + z^5 / (z^6 - a^6),    a > 0,    0 < g < 1.
```

The shear is aligned with a diameter through two vertices. Count distinct finite solutions, excluding poles. The maximum is **19**. One attaining pair is `a = 1/2`, `g = 1/100`.

* [Paper](paper.pdf) and [LaTeX source](paper.tex) give the proof and the intervals of all attaining radii. For fixed shear the maximum over radii can be 15 or 19.
* [Lean source](HexLens.lean) verifies the exact count and the sharp bound with a necessary and sufficient polynomial root test. The interval description is a further hand-proved corollary.
* [Verification record](AUDIT.md) describes the scope and dependency checks.

## Using the root test

For the real variable h set T = h² − 1, R = T − gh, B = 1 + g² − gh and P = a⁶(TB)³ − gR². Let m count the distinct roots of P in (−2,−1) and p those in (1,2) satisfying R > 0. Let L = 27a⁶(1+g)³. The maximum occurs exactly when m = 1 and either L < 4 with p = 2 or L > 4 with p = 3.

## Reproduction

Use Lean through elan and a shell with Git. Run the commands in this directory. The first build needs access to the pinned packages unless they are already present.

```sh
lake exe cache get
lake build
lake env lean -j1 HexLens.lean
```

To regenerate the paper with TeX Live, run

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The paper has no external figure or bibliography files.
