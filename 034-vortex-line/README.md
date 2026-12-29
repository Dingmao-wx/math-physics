# Growth rates for a symmetric line of four point vortices

For strengths (1, q, q, 1) in spatial order and angular speed one, the two positive growth rates decrease strictly as q runs from zero to infinity. Their difference also decreases strictly. It vanishes only in the limit at infinity, where its product with q tends to 18/(5√5). The slower rate stays above √5/2.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Vortex.lean) and [verification notes](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the dependencies pinned by the Lake manifest. From this directory, with the pinned packages available, run

```sh
lake build Vortex
lake env lean Vortex.lean
```

The second command checks the source directly and displays the axiom reports. The file imports only mathlib. The main declarations in namespace `LineVortex` are `classification`, `extrema`, `ends`, `coalescence` and `endpoint_square`.

For the paper, run the following with a standard TeX Live installation that includes Latin Modern, microtype and the AMS packages.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The paper gives the mathematical assumptions and references. The conclusions apply to linear perturbations on the reflection-symmetric collinear branch. The perturbations themselves may break reflection symmetry.
