# Bistability in a frustrated Kuramoto triangle with opposite detunings

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean proof](Triangle.lean) · [Audit](AUDIT.md)

The network has reciprocal weights `(-a, 1, 1)` with `a ≥ 0` and natural frequencies `(w, -w, 0)` in the unnormalized sine convention. Phases are labelled and counted modulo a common rotation.

For a repulsive strength above one half, define

```text
c = (1 + sqrt(1 + 32 a²)) / (8 a)
M = (2 a c - 1) sqrt(1 - c²)
```

The stable count is the number of open intervals among `(-1,M)` and `(-M,1)` containing the detuning, counting both branches even when the intervals coincide. Hence the sharp maximum is two. Below or at one half there is one stable state for `|w| < 1` and none otherwise. The state at `(1/2,0)` is a strict potential minimum with a zero linear mode.

## Reproduction

With Lean 4.19.0 and the locked mathlib dependencies available, run the following commands from this directory.

```sh
lake build Triangle
lake env lean Triangle.lean
```

The second command prints the axiom reports. The module has no local dependencies. To typeset the paper with a standard TeX Live installation, run the following twice.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The paper explains the scope of the machine verification, including the analytic bridge between stability and the minimum criterion. No claim of priority is made for the scalar harmonic threshold.
