# First loss of spectral reality in a dimerized chain

The open chain has 2m sites, alternating bonds t and 1 starting with t, and gain and loss at the two ends. The threshold is the infimum of nonnegative strengths admitting a nonreal energy.

For t = 1 + a/m the limiting threshold is exp(min(a,0)). For a ≤ 0 and positive t the exact threshold is t^m. For a > 0 and m ≥ max(4,a,8/a) it lies between 1 and 1 + 1/(m−1−2/a). For a convention using n = 2m sites and t = 1 + c/n, set a = c/2.

The [paper](main.pdf) proves a finite-length upper bound using a quadratic and a logarithmic derivative. It distinguishes the first threshold from the zero-mode condition. [PtSSH.lean](PtSSH.lean) contains the checked proofs. See [AUDIT.md](AUDIT.md) for scope.

## Reproduction

Use Lean 4.19.0 with the pinned mathlib revision in the Lake manifest. From this directory in an environment with those dependencies available, run

```sh
lake build PtSSH
lake env lean PtSSH.lean
```

The second command displays the axiom reports even if the Lake target is up to date. The proof file is a single module.

For the paper use pdfLaTeX with Latin Modern, AMS math packages, geometry and hyperref. Run twice to resolve references.

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```
