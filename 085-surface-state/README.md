# Two bound states on a half-chain

The Jacobi matrix has diagonal (u,v,0,...) and off-diagonal (t,1,1,...) with t positive. At two prescribed exterior energies, a single measured first-site mass fixes the entire chain. The paper gives the attainable pair of masses, sharp bounds, and the continuation in scaled variables to either threshold. It also gives a count on each ray and a joint expansion near simultaneous resonances.

- [Paper](main.pdf) and [source](main.tex)
- [Lean development](Surface.lean)
- [Verification scope](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with the supplied Lake manifest. From this directory in an environment with the locked packages available, run

```sh
lake build Surface
lake env lean Surface.lean
```

The file includes the axiom queries. Build the manuscript twice for references with

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The toolchain and mathlib are external dependencies. No dependency sources or binaries are bundled. Their respective licenses apply.
