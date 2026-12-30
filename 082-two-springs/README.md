# Two adjacent springs in an infinite chain

The two exceptional bonds have stiffnesses a and b. All other bonds and all masses have value one. The spectral variable is squared angular frequency.

[The paper](main.pdf) gives the complete phase diagram, including both resonance branches. At fixed total stiffness s the top frequency is always 2 for s at most 4/3. For larger budgets its range is a half-open interval. The lower endpoint belongs to the equal split and can have additional minimizers for s at most 2. Only a limiting zero stiffness gives the upper endpoint. Theorem 2 gives explicit formulas.

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision. From this directory with the pinned dependencies available, run

```sh
lake build Adjacent
lake env lean Adjacent.lean
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The file [Adjacent.lean](Adjacent.lean) is self-contained apart from mathlib. It ends with eight axiom checks. The paper uses standard LaTeX packages including Latin Modern, geometry, booktabs and hyperref. It requires one pass with pdfLaTeX.

See [AUDIT.md](AUDIT.md) for definitions, proof boundaries and build details. The paper includes references to earlier symmetric and single-impurity results. No priority claim is made.
