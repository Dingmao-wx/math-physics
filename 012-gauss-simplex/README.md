# The extra mode of a Gaussian simplex with one variable weight

For a regular simplex of circumradius one in dimension d ≥ 3, take Gaussian
components with covariance σ²I and relative weights q,1,…,1. The paper
determines exactly when the mixture has d+2 local maxima and gives both
boundary curves. It includes all q,σ > 0 and counts degenerate local maxima.

- [Read the paper](main.pdf) or inspect its [LaTeX source](main.tex).
- [Read the Lean proof](SimplexModes.lean). The main results are
  `Modes.simplex_modes` and `Modes.simplex_boundary`.
- [See the verification record](AUDIT.md).

## Using the criterion

Compute B = (d+1)/(dσ²). Page 1 gives the scalar functions defining
the lower and upper weights. The open interval between them yields d+2
modes when B lies strictly between B★ and d+1. At each endpoint the two
curves meet at q = 1. The inequalities are strict even when a stationary
point has a singular Hessian.

## Reproduction

Use the specified Lean 4.19.0 toolchain with Lake and the dependencies
pinned by `lake-manifest.json`. From this directory with the specified
dependencies available, run

```sh
lake build SimplexModes
lake env lean SimplexModes.lean
```

The second command displays the axiom reports at the end of the file.
An existing installation of the matching mathlib revision and its locked
dependencies can also be used via Lean's search path.

For the paper use pdfLaTeX with the standard AMS, Latin Modern, geometry,
microtype, booktabs, xcolor, fancyhdr and hyperref packages.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The formal file and the article are self-contained apart from the
listed mathematical and typesetting libraries. The references identify
prior contributions. No numerical data or simulation is required.
