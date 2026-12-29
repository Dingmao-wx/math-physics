# Four, five, and one mode for a softened Coulomb square

[Read the paper](main.pdf) · [TeX source](main.tex) · [Lean proof](SquarePlummer.lean) · [Verification record](AUDIT.md)

Four identical inverse multiquadrics sit at the vertices of a square. As the softening length increases, the center becomes a fifth mode while the four vertex modes persist. Each outer mode eventually collides with a saddle.

Let β be the absolute softening length divided by the circumradius. The first transition is at 1/√2. The equal-height threshold is between 0.7193891 and 0.7193892. The outer folds occur between 0.7226989 and 0.7226990. Sections 3 and 4 give the algebraic definitions. At zero softening the four singularities are outside the domain.

## Reproduction

Use Lean 4.19.0 and the mathlib revision in the lock file. With the locked dependencies available, run these commands from this directory.

```sh
lake build SquarePlummer
lake env lean -j1 SquarePlummer.lean
```

The single module imports mathlib directly. Its final commands display the Lean version and axiom dependencies. The main statements are `Square.squareDiagram`, `Square.classification` and `Square.exchange`.

To rebuild the manuscript with pdfLaTeX, run the following twice to resolve references.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The formalization uses the unit circumradius and the parameter D = 1 + β². All mathematical definitions and arguments needed to read the results are included in the paper.
