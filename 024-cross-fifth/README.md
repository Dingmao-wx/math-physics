# Twenty-four images from a sheared square with a central point mass

Four unit masses lie at the vertices of a square on the coordinate axes.
A positive fifth mass and the source are centred. The shear is real and
strictly between zero and one.

The image set has size **8 + 4N**, where N counts distinct roots of a
sextic satisfying two strict inequalities. The maximum is **24**.
One example has square radius sqrt(7/3), central mass 1/5 and shear 1/4.
The general upper bound is known. The paper gives an explicit constrained
realization, an all-parameter count and a local analysis of repeated roots.

## Files

- [Paper](paper.pdf) and [LaTeX source](paper.tex)
- [Lean proof](CrossFifth.lean) with the original complex equation in `Cross.images`
- [Verification details and scope](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the pinned mathlib revision in the supplied Lake manifest.
With these dependencies available, run the following commands from this directory.

```sh
lake build CrossFifth
lake env lean CrossFifth.lean
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The second command displays the axiom reports. The paper uses standard
LaTeX packages and an internal reference list. No numerical solver or
generated input is needed. The associated formal results are
`Cross.formula`, `Cross.maximal` and `Cross.sharp`.

