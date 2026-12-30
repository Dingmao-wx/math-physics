# Optimal resetting with a refractory delay in a disk

A Brownian particle with generator DΔ starts at radius r in the unit disk. It is absorbed on the full circle. An independent Poisson clock runs during motion. Each reset returns the particle to its starting radius and costs time τ before the next round.

For D > 0, 0 ≤ r < 1 and τ ≥ 0 the mean absorption time has exactly one minimizing rate among all nonnegative rates. The minimizer is positive exactly when **3r² > 1 + 16Dτ**. At equality the unique choice is zero. For r = 1 all rates give zero time.

* [Article](paper/main.pdf) and [TeX source](paper/main.tex)
* [Lean proof](DiskReset.lean) with main results `Reset.optimal` and `Reset.boundary`
* [Verification scope](AUDIT.md)

The article derives the single-round probabilities and costs from Brownian motion. The Lean development begins with their explicit expressions in the sum over rounds. It verifies the sum, the optimization on the entire half-line and the conversion to physical units.

## Reproduction

Use Lean 4.19.0 with the committed Lake manifest. In this directory run

```sh
lake build DiskReset
lake env lean DiskReset.lean
```

The second command prints the axiom dependencies. Mathlib and its dependencies must be available at the locked revisions. To typeset the paper with a standard TeX Live distribution run

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

