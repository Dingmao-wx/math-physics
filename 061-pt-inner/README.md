# Real-spectrum thresholds with gain and loss one site in

The chain has unit hopping, equal real potentials at both ends and balanced imaginary potentials at the next two sites inward. The parameter used for the threshold is the squared gain.

[Paper](main.pdf) · [TeX source](main.tex) · [Lean development](PtInner.lean) · [Verification record](AUDIT.md)

For seven sites, every positive end potential selects the two highest levels. Negative potentials select the lowest pair. At zero potential the first contact preserves reality, and two pairs break simultaneously at a larger gain. For arbitrary length the threshold is the smallest positive stationary value of a reduced rational function. The reduction separates fixed crossings from moving contacts.

## Reproduction

Use Lean 4.19.0 with the pinned mathlib revision in the Lake manifest. With those dependencies available, run the following commands in this directory.

```sh
lake build PtInner
lake env lean PtInner.lean
```

The single source module contains twelve axiom reports. No data files or certificates are required. The source uses the free middle length k, so the chain has k + 4 sites. The odd chains in the paper correspond to positive odd k.

Build the article with two passes of pdfLaTeX.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```
