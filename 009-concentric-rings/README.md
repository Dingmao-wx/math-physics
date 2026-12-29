# Critical circles of two concentric rings

The paper [main.pdf](main.pdf) studies uniform planar rings of radii 1 and R > 1 with masses 1 and q > 0 and the kernel 1/(distance² + b²). For any fixed R and q, sufficiently small positive b gives three distinct critical circles. A quartic criterion detects all cases of three circles. For R = 2 and 16 < q² < 401/25 the counts at b² = 1/4, 1/2, 27/50 are respectively 3, 1, 3.

## Contents

- [Rings.lean](Rings.lean) proves the integral formula, change of variables, upper bound, attainment criterion, small smoothing result and reentry example.
- [main.tex](main.tex) is the source of the manuscript.
- [AUDIT.md](AUDIT.md) records the scope and results of the Lean check.

## Reproduction

Use Lean 4.19.0 with the provided toolchain and locked Lake manifest. From this directory with the pinned dependencies available, run

```sh
lake build Rings
lake env lean -j1 Rings.lean
```

The second command prints the axiom dependencies even if Lake has cached the build. The project uses only Mathlib imports. Building the manuscript requires pdfLaTeX with the AMS packages. Run the following twice to resolve the bibliography.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

