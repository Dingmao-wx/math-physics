# Alternating column couplings on cyclic triple covers of K₃,₄

[Paper](checker.pdf) · [LaTeX source](checker.tex) · [Main theorem](Checker.lean) · [Audit](AUDIT.md)

For positive real J and K, give the first two rows the patterns KKJJ and JJKK, and give the third row JJJJ. In the uniform imaginary field every connected cyclic triple cover has its first positive zero strictly before that of the base.

The paper gives the reduction to 69 representatives and an exact coefficient algorithm. It identifies seven representatives sharing the first zero of the base. The sign of the derivative shows why that zero cannot be the first one on the cover.

## Reproduction

Use Lean 4.19.0 and the mathlib revision in the manifest. With dependencies available, run the following from the package root.

```sh
lake build
lake env lean Checker.lean
```

The file ends with the axiom report for `LY.checkerTriple`. For a serial build with an existing mathlib installation, the direct compiler sequence is in [AUDIT.md](AUDIT.md). The six certificate modules use large exact integers. No external solver, generated data file or native evaluation is required.

Build the article with two passes of `pdflatex -no-shell-escape checker.tex`. The article and formal development are self-contained apart from the standard toolchains and the locked Lean dependencies.

## Scope

The formal statement uses spanning-tree coordinates for a cyclic triple cover and a spin-reversal paired form of the partition function. The equivalence with the ordinary physical notation is explained in the paper and the audit. The conclusion concerns a uniform field. It leaves general edge assignments and noncyclic covers open here.
