# Pretty good state transfer on symmetric brooms with central leaves

Give a path on five vertices three sets of pendant leaves. Attach m leaves to each endpoint and k to the middle vertex, where m and k are positive integers. The normalized Laplacian walk has pretty good state transfer between the **original path endpoints for every such pair**. The complex amplitude has 1 as a cluster point at times in πℕ. Both parameters may grow without bound.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Broom.lean)
- [Scope and audit](AUDIT.md)

## Reproduce

Use Lean 4.19.0 and the pinned mathlib revision in the supplied Lake manifest. From this directory, with the locked dependencies and their compiled libraries available, run

```sh
lake build Broom
lake env lean Broom.lean
```

The second command prints the axiom dependencies of the three final theorems. No external data files are used. For the paper, run the following in the same directory with a standard TeX Live installation.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## Reading the proof

The argument has two independent components. The graph calculation reduces the walk to a function on the two-dimensional torus. A Jacobi-symbol argument excludes a ratio of odd integers between the two frequencies. A Fourier approximation lemma then puts the required point in the cluster set of the sampled walk. The formal statements are in namespace `Broom`.
