# Energy crossings at the dark state of an open nonlinear trimer

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](Trimer.lean) · [Verification notes](AUDIT.md)

The model has real unit norm, unit hopping, a potential v at the middle site and a cubic coefficient g at each site. An asymmetric state has unequal endpoint intensities. A global sign is fixed by requiring a > c.

The variable t = −gac indexes pairs related by reflection followed by sign reversal. The energy gap from the dark state equals g(a+c)⁴(1−t²)(1+3t²)/4. For g > 0 an asymmetric pair shares the dark energy exactly at v = 2 with g > 2 or at v = −2 with g > 6. The constrained dark-state degeneracy is g(v−g/2) = 2. The paper distinguishes local counts from totals over the full opposite-sign sector.

## Reproduction

Use Lean 4.19.0 and the pinned mathlib dependency graph in this directory. With those dependencies available, run the following commands here.

```sh
lake build Trimer
lake env lean -j1 Trimer.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The direct Lean invocation displays the axiom lists and toolchain version. The PDF uses a standard TeX Live installation with Latin Modern fonts. No data sets or numerical experiments are needed.
