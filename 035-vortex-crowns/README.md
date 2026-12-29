# Spectral stability of two staggered vortex triangles

The inner triangle has radius x and circulation 1 per vortex. The outer one has radius 1 and circulation q per vortex. The offset is 60 degrees. The paper allows 0 < x ≤ 1 and q > 0.

Set D = 1 + x³, P = D − 3x and N = D − 3x². The angular velocity is q + 3/D on the curve q x² P = N. On this curve the reduced spectrum is imaginary exactly when x ≤ a or N < 0. The number a lies strictly between 0.16385 and 0.16386 and is the unique root in (0, 1/5) of

    x^7 + 4x^6 − 15x^5 + 11x^4 − 4x^3 + 12x^2 − 8x + 1.

At x = a the reduced linear flow is unbounded. Section 3 of the paper gives the Jordan calculation.

## Contents

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean file](Crowns.lean) and [verification record](AUDIT.md)

## Reproduction

Use the pinned Lean toolchain with Lake and the dependencies in the manifest. From this directory, with these dependencies available, run

```sh
lake build Crowns
lake env lean Crowns.lean
pdflatex -no-shell-escape -halt-on-error main.tex
```

The first command builds the library. The second shows the axiom listings. The last command uses pdfLaTeX with Latin Modern, amsmath, amssymb, booktabs, microtype, geometry, xcolor and fancyhdr. No bibliography processor or external graphics are needed.
