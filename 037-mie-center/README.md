# Local stability of a centered pentagon for Mie pair potentials

Six free particles in the plane interact by the sum of all fifteen pair potentials
`r^(-2p) - 2 r^(-p)`. The configuration consists of a regular pentagon at its
optimal radius and a particle at its center.

The strict local minimum range modulo rigid motions is `0 < p < α`.
There is one first threshold in `(4.552, 4.553)` and one second threshold
in `(4.788, 4.789)`. Each has two independent nonrigid zero modes.
At the first threshold a curved perturbation decreases energy at order four.
The configuration is a saddle throughout `p ≥ α`.

## Contents

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Pentagon.lean) and [verification record](AUDIT.md)
- Portable Lean toolchain, Lake configuration and dependency manifest

## Reproduction

Use Lean 4.19.0 with the pinned mathlib revision in the manifest.
In an environment with the pinned dependencies available, enter this directory
and run the following commands sequentially.

```sh
lake build Pentagon
lake env lean -j1 Pentagon.lean
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The second command prints the axiom checks even when Lake has already
built the module. The interval proofs run inside the Lean kernel.
There is no external numerical input. See Sections 2 and 6 of the paper
for the coordinate convention and the correspondence with the formal proof.
