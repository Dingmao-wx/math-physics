# Thirteen images for a square lens with oblique shear

The sharp maximum is **13 distinct images**. Four equal point masses of total mass one lie at ±a and ±ia. The source is centered. The coefficient multiplying z in the equation for its conjugate is g(1+i)/√2, with a > 0 and 0 < g < 1. The bound is attained at a⁴ = 1/10 and g = 1/20.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](SquareOblique.lean), with main theorem `Oblique.maximum`
- [Verification record](AUDIT.md)

## Reproduction

Use the pinned Lean toolchain and the package revisions in the Lake manifest. In an environment with these dependencies available, the commands from this directory are

```sh
lake build SquareOblique
lake env lean -j1 SquareOblique.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The explicit Lean invocation prints the axioms of the main theorem. The paper uses standard LaTeX packages including Latin Modern, amsmath, amsthm, booktabs and hyperref.

## Proof map

The rotated double angle gives one real coordinate for each antipodal pair. The sign of the other coordinate is forced by a real equation. The level curve has three branches. Its stationary points are bounded by studying two sextics on the positive ray. At shear at most 2/3 their respective root bounds are one and two. For shear at least 2/3 the bounds are three and zero. Rolle's theorem gives at most six level crossings. Six disjoint intervals with rational endpoints certify sharpness.

Only the specified relative phase and the centered source are treated. The estimates need no genericity hypothesis on the images.
