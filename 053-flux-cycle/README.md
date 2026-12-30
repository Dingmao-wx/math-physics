# Uniform tunnelling near half flux on an even cycle

[Paper](flux.pdf) · [LaTeX source](flux.tex) · [Verification record](AUDIT.md)

On a cycle of length $2m$ with unit hopping, place equal potentials $Q$ at opposite sites. Let $\phi$ be the total flux. The probability of transfer between those sites vanishes for all nonnegative times exactly at $\phi=\pi$ modulo $2\pi$.

For $Q\ge64$, define

$$
q=\frac{2}{Q+\sqrt{Q^2+4}},\qquad G=4Qq^m |\cos(\phi/2)|.
$$

The top two eigenvalues have gap $\Delta$ satisfying $|\Delta-G|\le 300G/Q^2$. At every time the transfer probability differs from $\sin^2(\Delta t/2)$ by at most $128/Q^2$. For $G>0$ the readout $T=\pi/\Delta$ satisfies $|GT-\pi|\le600\pi/Q^2$. These bounds hold for every $m\ge2$ and allow arbitrarily small nonzero flux offsets.

## Lean sources

- [FluxCore.lean](FluxCore.lean) develops twisted path matrices, the trial solution and uniform estimates.
- [Flux.lean](Flux.lean) constructs the full cycle, proves the all-time blocking criterion and spectral classification, and assembles the bounds.
- [Audit.lean](Audit.lean) prints the statements with their proof terms and checks the axiom dependencies of ten declarations.

The Lean index counts the half-length minus two. The main theorems are `Flux.uniform` and `Flux.exact_zero`.

## Reproduction

The toolchain and dependency revisions are pinned. With Lean's elan and the dependencies available, run the commands below from this directory. A fresh environment needs access to the pinned packages.

```sh
lake build Flux
lake env lean -j1 Audit.lean
```

To typeset the paper, run `pdflatex flux.tex` twice. The bibliography is embedded.
