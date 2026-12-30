# Balancing two cycles advances the first Lee–Yang zero

For two simple cycles meeting in one vertex and having a fixed total length N, the least positive imaginary field zero is strictly smaller when the shorter cycle is longer. Thus the minimizing lengths are floor(N/2) and ceil(N/2) for every finite positive ferromagnetic coupling. The order never reverses. At N = 10 the first zeros increase in the order (5,5), (4,6), (3,7).

[Read the paper](main.pdf) or inspect its [source](main.tex). [Cactus.lean](Cactus.lean) contains the proof and [AUDIT.md](AUDIT.md) describes its scope.

## Reproduction

Use Lean 4.19.0 with the included toolchain and Lake manifest. With the pinned dependencies and their compiled libraries available, run the following in this directory.

```sh
lake build Cactus
lake env lean Cactus.lean
```

The second command prints the axiom dependencies directly. A fresh environment needs the manifest dependencies available to Lake. No external numerical data or generated Lean sources are used.

To typeset the article, use a TeX distribution with pdfLaTeX and the packages named in the preamble.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Conventions

A disagreeing edge has weight q = exp(−2K). The common vertex receives one field factor. The first zero uses the field t in exp(i t σ), so the angle in exp(2i t) is twice this value. Cycle lengths are edge counts.
