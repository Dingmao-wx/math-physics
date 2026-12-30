# When two heat peaks merge on a circle

Let the circle have circumference `2π` and the diffusion generator be the second spatial derivative. Let `a` be the shorter angular distance between two positive point sources and `p` their smaller mass divided by their larger mass.

The time at which only one strict local maximum remains increases strictly with each of `a` and `p`. Equal antipodal sources retain two peaks at every positive time. At every finite transition time the profile already has one peak.

For `0 < a ≤ 1/4`, determine `0 ≤ r < 1` from

    log p = log(1+r) - log(1-r) - 2r/(1-r²).

The leading term is `a²(1-r²)/8`. The relative error is at most `2a²` for all `0 < p ≤ 1`.

## Contents

- [Paper](paper.pdf) and [LaTeX source](paper.tex)
- [Formal proof](Heat.lean) in Lean 4.19.0
- [Verification scope and audit](AUDIT.md)

## Reproduction

Use the supplied toolchain and pinned mathlib manifest. With those dependencies available, run the following commands from this directory.

```sh
lake build Heat
lake env lean Heat.lean
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The direct Lean invocation prints the axiom dependencies. The project has one source module. It imports only mathlib.

