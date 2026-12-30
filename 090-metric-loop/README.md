# The first magnetic gap of a ring with a Dirichlet stub

The ring has circumference one, the stub has length L > 0, and the total phase is measured in radians. The spectrum is counted with multiplicity. The only double ground state is at L = 1/2 and half flux. The second level also develops a cusp at L = 3/2 because it meets the third level.

- [Paper](gap.pdf) and [LaTeX source](gap.tex)
- [Lean source](Lasso.lean)
- [Verification record and scope](AUDIT.md)

The first page gives a table of the ordered frequencies and the gap law. Section 4 treats an additional cancellation of the quadratic response by a separate analytic proof.

## Reproduction

Use the included Lean toolchain and Lake manifest. With the pinned dependencies available, run these commands from this directory.

```sh
lake build Lasso
lake env lean Lasso.lean
pdflatex -interaction=nonstopmode -halt-on-error gap.tex
```

The Lean file imports only mathlib modules. Its final two commands display the axiom dependencies. The source uses no other project files. The PDF uses standard LaTeX packages and pdfTeX primitives.
