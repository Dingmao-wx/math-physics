# Endpoint damping on a fixed-end trimer

The note [When should endpoint damping be unequal?](main.pdf) gives an exact local comparison for the three-mass chain with stiffness diagonal 2, adjacent entries −1, and damping diagonal (a+d, b, a−d). The quantity minimized is the largest real part among the characteristic roots. Here b denotes the total coefficient at the middle site.

## Using the test

For a positive endpoint mean, compute the unperturbed spectral abscissa s. First check for a common root of the two pencil polynomials on the line of real part s. Such a root implies strict deterioration for every nonzero transfer. Otherwise the quartic on page 2 and the real candidate produce at most four positive boundary parameters. Halve the minimum of these and a². At that squared transfer, a larger spectral abscissa means strict local optimality of symmetry. A smaller one means all sufficiently small transfers improve the rate. The test specifies an interval for this conclusion.

## Reproduction

The project pins Lean 4.19.0 and mathlib v4.19.0. In an environment provisioned with the pinned dependencies, run the following from this directory.

```sh
lake build Damping
lake env lean Damping.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The Lean file includes the axiom queries. The definitions use classical finite sets, roots and exact comparisons over the reals. They specify a mathematical decision criterion. They do not implement a floating-point root solver. See [AUDIT.md](AUDIT.md) for coverage.
