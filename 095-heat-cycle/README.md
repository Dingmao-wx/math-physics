# Loss of a weak heat peak on an even cycle

On a cycle of length 2n, put mass q at vertex 0 and mass 1 at its antipode, with n at least 2 and 0 < q < 1. The generator has rate one along each edge. The weak source becomes level with its two neighbours exactly once. The paper gives a monotone scalar equation for this time and its first mesh correction.

- [Paper](antipodal.pdf) and [LaTeX source](antipodal.tex)
- [Lean proof](Antipodal.lean) and [scope of verification](AUDIT.md)

## Reproducing the proof

Use Lean 4.19.0 and the mathlib revision locked in the manifest. From this directory, in an environment with the pinned dependencies available, run

```sh
lake build Antipodal
lake env lean Antipodal.lean
```

Only mathlib modules are imported. The second command displays the axiom reports. No numerical data, external solver or generated proof terms are required. The PDF can be built with pdfLaTeX using `pdflatex -no-shell-escape -halt-on-error antipodal.tex`.

## Reading the theorem

The time argument in the file is physical time divided by n². The quantity `Cycle.root n q` is that scaled crossing time. Theorems `Cycle.disappearance` and `Cycle.firstCorrection` prove the direction of the transition and the limit of n² times the deviation from the continuum crossing. The function `Cycle.L` is the limiting gap series called F in the paper. The explicit coefficient is `Cycle.correction`. The parameter q stays fixed in the limit.
