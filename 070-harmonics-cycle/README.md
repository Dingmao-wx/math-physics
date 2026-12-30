# One exceptional phase difference on a biharmonic cycle

[Paper](main.pdf) · [TeX source](main.tex) · [Lean development](Harmonics.lean) · [Verification scope](AUDIT.md)

Consider an undirected unit cycle of size n with common frequency, coupling sin(x) + a sin(2x), and a positive. Exactly one edge difference differs from the common value on the other edges. Angles are taken modulo a full turn and states modulo common rotation.

For each positive odd j below n with j/n in (0, 1/4) or (3/4, 1), the paper gives a strictly decreasing equation for one threshold. There is one strictly stable branch above that threshold per placement and reflection. Low-angle branches start at folds. High-angle branches meet transverse splittings. Odd cycles also have a binary state above a = 1/2. The paper treats stability at equality.

## Reproduce

Run from this directory with Lean 4.19.0, Lake and the pinned dependencies available. The manifest fixes mathlib and its transitive dependencies.

```sh
lake build Harmonics
lake env lean Harmonics.lean
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The second Lean command displays the axiom reports. The TeX source uses standard TeX Live packages including Latin Modern and microtype. No numerical input files are required.
