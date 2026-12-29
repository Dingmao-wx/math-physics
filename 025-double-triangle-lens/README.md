# Two ways to obtain 25 images with two equilateral triangles

The lens consists of three equal masses on each of two concentric equilateral triangles. The inner radius is 1 and the outer radius is R > 1. The relative rotation is π/3. The source is central and there is no external shear.

The maximum number of distinct finite images is **25**. Besides the central image there are either 12 axial and 12 off-axis images or 18 axial and 6 off-axis images at equality. The paper gives an explicit open set for each case and a test that applies to every allowed parameter triple.

- [Paper](triangles.pdf) and [LaTeX source](triangles.tex)
- [Formal proof](Triangles.lean) and [verification record](AUDIT.md)

## Reproduce

Use Lean 4.19.0 with the mathlib revision in the supplied Lake manifest. From this directory with the pinned dependencies available, run

```sh
lake build Triangles
lake env lean Triangles.lean
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error triangles.tex
```

The second command prints the axioms for the three principal theorems. The PDF needs a standard TeX installation with Latin Modern fonts. No numerical data or generated proof inputs are required.

## Proof map

| Paper | Lean declarations in namespace Lens |
|---|---|
| Equation (1) | `rot`, `triangle`, `Image`, `solutions` |
| Reduction to the cube | `triangle_id`, `image_iff`, `Fits` |
| Equations (3) and (4) | `P`, `G`, `Good`, `axis`, `layers` |
| Orbit count | `mem_orbits`, `orbit_card`, `mem_images`, `formula` |
| Upper bound and equality | `axis_four`, `real_bound`, `maximum_and_types` |
| Open parameter sets | `windowI_counts`, `windowII_counts`, `double_triangle` |

The examples are sufficient regions. No claim is made about the number of connected components of the full maximizing set.
