# Equilibria of a square ring

Four unit point masses occupy the corners of a square. The central mass and the coefficient of the quadratic potential are independent and positive. We count distinct nonsingular planar equilibria.

[Read the paper](main.pdf) or inspect the [Lean proof](SquareRing.lean). The main result gives 12, 16 or 20 equilibria in the plane. The sharp maxima are 12 inside the open square and 16 inside the open circumdisk. The proof parametrizes the transition set and counts roots up to any positive cutoff on the midpoint rays.

For a square of side length one use `m = μ` and `k = κ/8`. In general multiply κ by the cube of the half-side. The force equations use vertex coordinates in which the circumradius is one, so their quadratic coefficient is `rate k = 2 √2 k`.

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision. From this directory, with the matching dependencies and mathlib build available, run

```sh
lake build SquareRing
lake env lean SquareRing.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The second command prints the kernel dependencies of the principal declarations. The TeX source includes its bibliography. See [AUDIT.md](AUDIT.md) for the verification boundary and checks.
