# Stationary orbits of the exponential distance potential on a regular polygon

For equal sources at the vertices of a regular polygon, the potential is the sum of exp(−κd), with d the Euclidean distance. Vertices and the centre are excluded. Use the dimensionless scale k = κR, where R is the circumradius.

* Each orbit lies on vertex rays or on rays towards edge midpoints.
* The edge type occurs exactly for k > 1. The vertex type occurs on a bounded interval with an interior-attainment rule for its endpoints.
* For the square, let q be the positive root of √2 exp((√2−1)q) sinh(q) = 1. There is exactly one vertex orbit for q < k < 1 and exactly one edge orbit for k > 1. There are no other noncentral orbits.
* For arbitrary n, the counting rule at a prescribed scale uses a finite cover, comparisons of exact real numbers and inversion of strictly monotone functions. It includes multiple roots. No floating-point equality test is assumed.

## Files

[Article](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](Polygon.lean) · [Scope and audit](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with the pinned mathlib revision in the Lake manifest. In a project checkout with the dependencies available, run

```sh
lake build Polygon
lake env lean Polygon.lean
```

The second command displays the axiom lists. All mathematical proofs are in the single module. The article builds with two passes of pdfLaTeX.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The formal statement works in a closed fundamental chamber. The manuscript also explains geometric normalization, a shared table of transition levels, and the local expansion for n ≥ 5. See the audit for the precise boundary of formal verification.
