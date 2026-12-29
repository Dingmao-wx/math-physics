# Twelve images for an equilateral triple lens with aligned external shear

Three equal point masses of total mass one lie at the roots of `z³ = a³`.
The source is at the origin. In the conjugated equation the shear contributes
`+g z` on the right, with `a > 0` and `0 < g < 1`.

**The sharp maximum is 12 distinct finite images.** It holds throughout
the open set in Section 4 of [the paper](main.pdf), including
`(a,g) = (3/5,1/5)`. The inequalities define a sufficient region of equality.
The result concerns equal masses and this specified orientation.

## Files and proof

- [TriangleShear.lean](TriangleShear.lean) contains the full proof, from three separate poles to `Triangle.sharp`.
- [AUDIT.md](AUDIT.md) records the verification and the theorem correspondence.
- [main.tex](main.tex) is the standalone paper source with an embedded bibliography.
- The toolchain, Lake project and manifest fix Lean and the mathlib dependency graph.

## Reproduction

Use Lean 4.19.0 and the dependency revisions in the manifest. In this directory,
with the pinned dependencies available, run

```sh
lake build TriangleShear
lake env lean TriangleShear.lean
```

The last two commands in the Lean source report the dependencies of
`Triangle.count` and `Triangle.sharp`. Build the paper with a standard
pdfLaTeX installation including Latin Modern.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

