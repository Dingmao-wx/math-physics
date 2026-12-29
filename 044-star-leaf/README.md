# Transfer deficits for twin leaves of normalized double stars

[Paper](main.pdf) · [Source](main.tex) · [Lean proof](StarLeaf.lean) · [Audit](AUDIT.md)

The walk uses the normalized Laplacian on a double star. Strict fractional revival on two leaves at the same hub is impossible. Our quantitative question concerns the best transfer amplitude when this hub has two leaves and the other has n leaves.

For a rational reduced frequency p/q = sqrt(2n/(3(n+1))), set s = sin(pi/(2p)). At every time the amplitude deficit is at least 2n s²/(n+3)². Some positive time gives 2s²/(n+3). The ratio of these bounds is 1 + 3/n.

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision. From this directory with those dependencies available, run

```sh
lake build StarLeaf
lake env lean StarLeaf.lean
```

The second command also displays the axiom reports. No additional project modules or data files are required. To typeset the paper with a standard TeX Live installation, run the following commands in the same directory.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

All references are in the TeX source. The formalization uses the real even-power series for the phase-stripped leaf amplitude. See Section 2 of the paper for the reduction from the complex walk.
