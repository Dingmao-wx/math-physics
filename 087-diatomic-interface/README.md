# A sharp half-cell bound for interface modes in a diatomic chain

Two semi-infinite chains start with a mass of one and alternate with a mass m > 1. A spring of stiffness t joins the two light ends. The remaining springs have unit stiffness.

The internal gap in squared frequency contains one even mode for all t and one odd mode exactly when t < 1/2. The modes coincide in frequency at t = 0. For a = 1 − 2t in (0,1], the odd amplitude decay length in cells differs from (1 + ma²)/(2(m − 1)a) by strictly less than 1/2. Both signed limits are sharp.

- [Paper](paper/Diatomic.pdf) and [LaTeX source](paper/Diatomic.tex)
- [Lean proof](Diatomic.lean)
- [Verification record](AUDIT.md)

## Reproduction

Use the Lean toolchain in `lean-toolchain` and the mathlib revision pinned in `lake-manifest.json`. From this directory, with the locked dependencies available, run

```sh
lake build
lake env lean Diatomic.lean
```

The second command prints the Lean version and the axiom dependencies of the main theorems. The proof is self-contained apart from mathlib. To typeset the paper with a standard TeX Live installation, run

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error Diatomic.tex
pdflatex -no-shell-escape -halt-on-error Diatomic.tex
```

## Variables and conventions

The variable `w` is squared frequency. The four sequences in `physical` start at the interface and run outwards, using a light and heavy component on each side. The scalar `q` is positive and the signed cell multiplier is −q. A cell spans two nearest-neighbor spacings. The error bound concerns the amplitude length. The paper treats prior formulas for the free end and the candidate energies separately from the uniform estimate.
