# Loss of stable windings in alternating Kuramoto rings

The paper is in [main.pdf](main.pdf) with [TeX source](main.tex).
The proof is in [Alternating.lean](Alternating.lean). See [AUDIT.md](AUDIT.md)
for the definitions, checks and scope.

For a ring of 2m sites with alternating frequencies and positive weights,
let a be the weaker weight divided by the stronger. For nonzero frequency
magnitude, scaling both weights up preserves every stable winding exactly when

    a + cos(2π floor((m-1)/2) / m) ≥ 0.

The same threshold governs the count with strict stability evaluated at every
coupling. For comparisons restricted to regular couplings, each exit must
coincide with an entry. The paper gives the individual branch intervals,
including the convention at endpoints.

## Reproduction

Use Lean 4.19.0 and the mathlib revision locked in the manifest.
With the pinned dependencies available, run from this directory

```sh
lake build Alternating
lake env lean -j1 Alternating.lean
```

The second command prints the axiom reports. No local library outside the
locked dependencies is imported. For the paper use a TeX distribution with
the standard AMS, geometry, color and hyperref packages.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The bibliography is embedded in the source. No numerical sampling is needed.
