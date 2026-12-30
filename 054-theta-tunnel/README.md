# Uniform tunnelling estimates for three parallel paths

This package contains the paper [Uniform tunnelling estimates for three parallel paths with equal endpoint potentials](main.pdf), its [source](main.tex), and a standalone [Lean proof](Tunnel.lean).

## Result

For the adjacency Hamiltonian with endpoint loops of common weight Q, write K for the shortest length minus one and z for the positive solution of Q = 1/z − 2z. After dividing the high gap by 2z^K, the constant and linear coefficients count paths with excess lengths zero and one. The quadratic coefficient counts paths with excess two and includes a correction from the junction. The error is bounded by a universal constant times z³, even for unbounded K. The reciprocal gives the first peak of the two high modes.

## Reproduction

Use Lean 4.19.0 and the supplied mathlib lock. In a Lake environment with the locked dependencies available, run

```
lake build Tunnel
lake env lean Tunnel.lean
```

The second command prints the axioms of the principal results. A fresh environment needs the pinned mathlib sources and corresponding build artifacts. No other project files are required.

To rebuild the paper with a standard TeX Live installation, run

```
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

See [AUDIT.md](AUDIT.md) for the precise formal scope and verification method.
