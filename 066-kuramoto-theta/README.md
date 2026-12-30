# Counting strictly stable states on an equilateral theta graph

The three labelled paths have a common positive length m, identical oscillator frequencies and unit edge couplings. Only common phase rotations are factored out. Strict stability means negative definiteness of the Jacobian transverse to rotations.

[The paper](main.pdf) gives a finite sum with one term per maximum absolute winding. The proof treats arbitrary principal increments and excludes nonpositive effective weights. For m = 3, 4 and 6 the counts are 1, 7 and 13.

## Reproduction

The single source [Theta.lean](Theta.lean) imports mathlib. Use Lean 4.19.0 and the dependencies fixed in the Lake manifest. From the project directory with the pinned packages available, run

```
lake build Theta
lake env lean Theta.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The Lean command prints the axioms of both main declarations. The PDF uses standard LaTeX packages and an inline bibliography. See [AUDIT.md](AUDIT.md) for the precise scope of verification.
