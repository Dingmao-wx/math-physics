# Modes of Gaussian mixtures on a regular polygon

For equally weighted planar Gaussians with covariance vI at the vertices of a unit regular n-gon (n ≥ 4), the only mode is the origin for v ≥ 1/2. For 0 < v < 1/2 there is exactly one orbit of n modes, one on each vertex ray. The center and that orbit never coexist as modes.

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean proof](Polygon.lean) · [Audit](AUDIT.md)

## Reproduce the formal check

Use Lean and Lake from the pinned toolchain. The manifest fixes mathlib and its transitive dependencies. In an environment with the pinned dependencies available, run the following in this directory.

```sh
lake build Polygon
lake env lean Polygon.lean
```

The second command prints the axiom dependencies of the four audited declarations. The single module imports only mathlib modules. There are no generated inputs or external data files.

## Reproduce the paper

With a standard TeX Live installation including Latin Modern and microtype, run the following twice for cross-references and citations.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

## Reading the proof

The angular estimate uses signed moments of a finite exponential sum. The radial argument compares the tilted longitudinal and transverse variances. The angular curvature supplies strictness even for the square. Section 1 of the paper explains how the result relates to earlier work on Gaussian mixture modes and the mean-field clock model.
