# Stagnation points of a rotating four-vortex rhombus

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proof](Vortex.lean) · [Verification report](AUDIT.md)

Consider positive circulations 1, q, 1, q in cyclic order. Choose the stronger pair as horizontal and normalize the squared half-diagonals to 1 − h and 1 + h. The unique h in [0, 1/2) satisfies

    min(q, 1/q) = (1 − h − 2h²) / (1 + h − 2h²).

Let α and β be the roots in that interval of h² + 4h − 3/4 and 9 − 6h − 36h² − 40h³, respectively. Counts refer to distinct finite fluid zeros in the rotating frame, excluding the vortex positions.

| Shape | Points | Change as h increases |
| --- | ---: | --- |
| 0 ≤ h ≤ α | 13 | At α the origin is degenerate. |
| α < h < β | 15 | Two new points lie on the longer diagonal. |
| β ≤ h < 1/2 | 11 | At β two off-axis pairs have merged with the two inner axial points. |

The count includes both threshold cases. The paper also classifies the local types and gives the relation to centered gravitational lenses.

## Reproduction

Use the pinned Lean 4.19.0 toolchain and the dependency revisions in the Lake manifest. With dependencies available, run the following from this directory.

```sh
lake build Vortex
lake env lean -j1 Vortex.lean
```

The second command displays the axiom reports. To rebuild the PDF, use a TeX distribution with pdfLaTeX, AMS packages, geometry, booktabs and hyperref.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
