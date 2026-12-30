# Optimal complex eigenvalue separation on a double star

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean proof](Star.lean) · [Verification record](AUDIT.md)

Each of two adjacent hubs has n leaves. The hubs have opposite imaginary potentials and every leaf has the same real potential u. All edges have weight one. The object of study is the four-dimensional restriction to amplitudes constant within each leaf bundle.

The real-spectrum threshold is 1 for every positive leaf count and every detuning. This follows from Barnett and Joglekar, [Theorem 1](https://arxiv.org/abs/2302.13204v2).

The optimization in this note concerns the minimum Euclidean distance between the four visible eigenvalues in the broken phase, with repeated roots counted. Write $b=\sqrt{\gamma^2-1}$. Only in the window $2n<b^2<16n/3$ does a nonzero detuning improve on zero. The paper gives the two optimizers, the sharp bound in each regime and the joint optimum $\sqrt{2n}$. The joint optimum occurs at $u=0$ and $\gamma^2=1+2n$.

## Reproduction

Use Lean 4.19.0 and the included Lake manifest. From this directory, with the locked dependencies available, run

```sh
lake build Star
lake env lean Star.lean
```

The second command prints the axiom reports. To typeset the paper with a TeX Live installation including TikZ, run

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The proof and paper require no numerical datasets.
