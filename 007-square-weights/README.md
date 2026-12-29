# Coulomb equilibria on a square with alternating positive charges

The sources at (±1,0,0) carry unit charges. Those at (0,±1,0) have charge q > 0 each. The coordinates refer to the diagonals. We count distinct zeros of the three-dimensional electric field away from the sources.

Let b = 2√7 − 5 and Q = 2(1+b)^(3/2)/(1−b)².

| Range | Axial zeros including the origin | Off-axis zeros | Total |
| --- | ---: | ---: | ---: |
| 0 < q ≤ 1/Q or q ≥ Q | 3 | 0 | 3 |
| 1/Q < q < 1/2 or 2 < q < Q | 3 | 4 | 7 |
| 1/2 ≤ q ≤ 2 | 1 | 4 | 5 |

The four off-axis solutions are reflections of one continuous branch. At q = 1/Q they merge in pairs on the y-axis and at q = Q on the x-axis, at distance √b from the origin. The proof parameterizes this branch by a normalized pair of distance products.

- [Paper](square.pdf) and [TeX source](square.tex)
- [Lean proof](Weights.lean) with main theorem `Square.diagram`
- [Verification notes](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the dependencies pinned by the Lake manifest. With the pinned dependencies available, run the following in this directory.

```sh
lake build Weights
lake env lean Weights.lean
pdflatex -interaction=nonstopmode -halt-on-error square.tex
```

The Lean file contains the audit commands. No numerical search, external data or generated Lean input is required. The paper uses standard pdfLaTeX packages and has a self-contained bibliography.
