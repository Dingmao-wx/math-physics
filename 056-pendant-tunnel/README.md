# Uniform endpoint transfer on a path with one pendant vertex

[Paper](main.pdf) · [Source](main.tex) · [Lean proof](Pendant.lean) · [Audit](AUDIT.md)

Take a path on n vertices with equal endpoint loops of weight Q. Add one leaf at distance j from the left endpoint. The observable is the squared modulus of the endpoint entry of the adjacency propagator, maximized by taking the supremum over all nonnegative times.

Write d = n − 1 and k = |2j − d|. For Q ≥ 100, the supremum differs by at most 220/Q² from the following values.

| Difference k between the arm lengths | Limiting probability |
| --- | --- |
| 0 or 1 | 1 |
| 2 | 4/5 |
| 3 or more | 0 |

The same error bound holds for the whole probability curve after multiplying the listed level by the squared sine of half the actual high-mode gap times time. No bound on path length is needed. For paths varying with Q, convergence occurs exactly when the listed level is eventually constant.

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision in this directory. With the toolchain and dependencies available, run the following commands here.

```sh
lake build Pendant
lake env lean Pendant.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The second command displays the six axiom reports. The PDF uses pdfLaTeX with standard TeX Live packages. The mathematical proof is contained in one Lean module. No numerical input or external dataset is used.
