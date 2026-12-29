# Seven images for two equal Plummer lenses

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Lean proof](BinaryCore.lean) · [Verification record](AUDIT.md)

For centres at (±a, 0), common core radius b and source (0, s), take a, b and s strictly positive. Each lens has unit deflection coefficient. Count distinct real positions, including any image on a critical curve.

The sharp bound is **seven**. Theorem 1 gives the count for every parameter triple. To test for equality, evaluate the two discriminants in Section 2. If both are positive, evaluate the squared horizontal coordinate X at both quadratic roots. Seven images occur precisely when both values are strictly positive. The example a = 1, b = √(12/65), s = 1/8 attains the bound.

Section 4 shows how varying the source height alone can split the seven-image range into two disjoint intervals. The paper proves this consequence separately.

## Reproduction

This directory is a self-contained Lake project with a single local module. It requires Lean 4.19.0 and the dependency revisions in the manifest. With the pinned dependencies available, run the following in this directory.

```sh
lake build BinaryCore
lake env lean BinaryCore.lean
```

The second command displays three axiom reports. See [AUDIT.md](AUDIT.md) for their expected output. The paper uses standard TeX Live packages and an inline bibliography.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
