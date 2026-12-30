# First Lee–Yang zeros of double stars

For a uniform field it on both hubs and all leaves, the first positive zero decreases strictly with absolute leaf imbalance. At fixed total n, two allocations tie exactly when their unordered pairs of leaf counts agree. For imbalances d < e the gap has scale (e² − d²)/n³. The paper gives the positive limiting coefficient even when the two proportions coalesce.

## Contents

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Bistar.lean) and [verification notes](AUDIT.md)
- A Lean 4.19.0 toolchain specification and pinned Lake files

## Reproduction

From this directory with the pinned dependencies available, run

```sh
lake build Bistar
lake env lean Bistar.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The second command displays the axiom reports. No project-specific generated module is imported. The paper uses standard pdfLaTeX packages.

## Reading the formal statement

Start with `Bistar.partition`, a real spin sum grouped by global reversal, and `Bistar.First`. Theorems `existence`, `ordering` and `same_split` give the finite result. Theorems `Model.limit_exists` and `Model.unique` specify the implicit constants used in `asymptotics`. The sequence index ranges over natural numbers. Positive totals are real casts of the integer leaf counts. Finite initial segments can be discarded for limits. The statement allows an empty side and therefore includes the restriction to two nonempty sides.
