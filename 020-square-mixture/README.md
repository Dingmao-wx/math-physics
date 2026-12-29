# Radial multiplicity for two inverse powers on a square

Four identical sources occupy the vertices (±1, ±1). Their potential is the sum of the kernels r^(-p) + a r^(-q), with 0 < p < q and a ≥ 0. Each single power has exactly five stationary points. For every fixed p, all sufficiently large q admit a positive coefficient giving at least thirteen.

[Paper](main.pdf) · [TeX source](main.tex) · [Lean proof](Square.lean) · [Scope and audit](AUDIT.md)

## How to use the test

1. Find the two pure radii α < β using the scalar functions in Section 1.
2. List the interior critical points of H in increasing order of radius. Record their values in that order.
3. Each earlier value strictly above a later one contributes the closed interval between the two values. The union gives all positive coefficients with extra stationary points. Its smallest lower endpoint gives the first such coefficient. An empty union means uniqueness on every side ray for all positive coefficients.

The bounded curve G in the formal proof replaces H by H/(1+H). The paper also derives a threshold for varying the higher exponent.

## Reproduction

Use the specified Lean toolchain and the dependencies pinned in the Lake manifest. In a checkout with these dependencies available, run the following from this directory.

```sh
lake build Square
lake env lean -j1 Square.lean
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The Lean file is a single module. Its final commands print the axiom dependencies. The paper uses standard TeX Live packages and embeds the bibliography.
