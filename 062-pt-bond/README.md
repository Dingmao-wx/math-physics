# Real-spectrum reentry in a six-site chain with a tunable central bond

The matrix has diagonal (iγ, 0, 0, 0, 0, −iγ) and symmetric bonds (1, 1, t, 1, 1), with t positive. Multiplicities are included when testing reality.

In the coordinates x = t² and y = γ², define d = x − y, A = 4 + d and B = 4 + 2d − xy. All energies are real exactly when d, B and

    A² B² − 4 B³ − 4 A³ d − 27 d² + 18 A B d

are nonnegative. Increasing |γ| at fixed t gives reentry over an interval precisely for 1 + 1/√2 < x < 2. At x = 2 the second component consists only of y = 2. This is the unique order-four case up to the sign of γ. There are no other higher-order blocks.

## Files

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Bond.lean) with ten axiom reports
- [Verification notes](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with the Lake configuration and dependency lock supplied here. With the pinned dependencies available, run the following commands from this directory.

```sh
lake build Bond
lake env lean Bond.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The second command displays the axiom reports even if the module was already built. The paper needs pdfLaTeX, Latin Modern, AMS packages, geometry, booktabs, xcolor, fancyhdr and hyperref. It has no external figure or bibliography files.
