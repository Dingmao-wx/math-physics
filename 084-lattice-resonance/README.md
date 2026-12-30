# Two prescribed states for a three-site discrete Schrödinger operator

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](Lattice.lean) · [Verification record](AUDIT.md)

For the operator with diagonal 2 + V and hopping −1 on the integer line, prescribe a state on each side of [0,4] and the signed difference between the outer site potentials. At a band edge a state means a bounded solution outside ℓ². Other eigenvalues are allowed.

Theorem 1 gives all compatible three-site potentials. Depending on the data there are exactly two, three or four. Theorem 2 classifies simultaneous resonances for equal outer values and gives local detachment laws, including tangential approaches.

## Reproduction

The project pins Lean 4.19.0 and mathlib at the revision recorded in the manifest. With the pinned toolchain and dependencies available, run from this directory

```sh
lake build Lattice
lake env lean Lattice.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The direct Lean invocation prints the axiom lists even when a cached build is present. The paper needs a standard pdfLaTeX distribution with Latin Modern and AMS packages. The Lean source has no local imports. No experimental data, external solver or generated proof file is needed.
