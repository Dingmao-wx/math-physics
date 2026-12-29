# Four equilibria of three equal inverse-square sources

Given a noncollinear triangle, the paper gives a finite algebraic test for whether the potential $\sum_i |X-V_i|^{-2}$ has four distinct equilibria. It also determines the optimal uniform minimum angle for acute triangles.

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification record](AUDIT.md)

## Input and output

Order the **squared** side lengths as $A\ge B\ge C$. Form $D=(B-C)/(2A)$ and $R=(B+C)/(2A)$. Section 2 gives the order-three determinant and the exact root filter. There is at most one surviving pair. Equality in the last comparison fails the four-point test.

Let $S>1$ be the root of $2S^3-3S-2=0$ and put $r=(S^2+S^3+S^4)/(4S^3-1)$. Every acute triangle whose least angle exceeds $\arccos(1/(2\sqrt r))$ has four equilibria. At equality the only exception has squared sides proportional to $(1,r,r)$ and has exactly three equilibria.

## Reproduce the proofs

Use Lean 4.19.0 and the mathlib revision pinned in the manifest. With the pinned dependencies available, run these commands from this directory.

```sh
lake build Triangle
lake env lean Triangle.lean
```

The final six lines of the Lean source request axiom reports. The modules use the namespace `Tri`. Proofs and applications of the criterion are over the real numbers. This package does not implement floating-point root finding.

To rebuild the paper, enter `paper` and run `pdflatex -interaction=nonstopmode -halt-on-error main.tex`. Bibliographic entries are included in the source.

