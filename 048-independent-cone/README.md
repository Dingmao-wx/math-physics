# Normalized transfer between independent apices over unequal cliques

The graph is the join of two independent vertices with the disjoint union of complete graphs of orders r > s ≥ 1. The paper treats the continuous-time normalized Laplacian walk. The Lean code uses normalized adjacency, which gives identical entry moduli after removal of the global phase.

## Files

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean source](Cones.lean) and [verification notes](AUDIT.md)
- The toolchain, Lake configuration and manifest pin Lean 4.19.0 and mathlib.

## Arithmetic test

Set n = r+s, x = r+1, y = s+1, B = nxy, C = n(xy−2x−2y), E = 2(2rs−r−s), and Δ = C²+4BE. Reduce every fraction with a positive denominator.

- For nonsquare Δ, transfer is pretty good exactly when C/B has even numerator.
- For Δ = k² with k nonnegative, both (C+k)/(2B) and (C−k)/(2B) must have odd numerator and odd denominator. This condition is sufficient as well.

For each fixed ratio, every even multiple fails. Section 3 computes the natural density of successful scales for reduced ratios.

## Reproduction

From this directory use the pinned toolchain and mathlib dependencies. Run `lake build Cones` to build the library and `lake env lean Cones.lean` to display the axiom reports directly. To typeset the paper run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice with a standard TeX Live installation.
