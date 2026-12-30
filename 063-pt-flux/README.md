# No spectral re-entry in a detuned magnetic four-cycle

The passive sites have equal real potential and the opposite active sites carry balanced imaginary potentials. With unit hopping, write v = |u|, t = γ², and s = 2 − 2 cos φ. The real-spectrum interval is t ≤ B(v,s). For each v the threshold falls strictly from its zero-flux maximum to zero at half flux. The second real collision for positive detuning and interior flux occurs in the broken region. The paper gives the two scalar equations and the complete degeneracy table.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean source](FourCycle.lean) and [audit](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with Lake and the dependencies pinned in the manifest. From this directory with the pinned dependencies available, run

```sh
lake build FourCycle
lake env lean FourCycle.lean
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The last two commands require a TeX distribution with Latin Modern, AMS packages, geometry, microtype, booktabs and hyperref. The Lean file contains the axiom queries. It has no project-local imports. The notation in the paper uses one-based matrix indices, while Lean uses Fin 4 starting at zero.

