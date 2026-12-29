# Stagnation points of a vortex polygon with a negative central vortex

The unit ring consists of `n` identical vortices. The centre has circulation
`g < 0`. The ring rotates at angular velocity `A/(2π)`, where `A = (n - 1)/2 + g`. The classification applies for
every integer `n ≥ 2`, including the diametric pair.

| Rotation | Saddles | Elliptic centres |
| --- | ---: | ---: |
| Positive | 2n | n |
| Zero | n | 0 |
| Negative | n | 0 |

Read [the paper](vortex.pdf) for the geometry and the behaviour at zero
rotation. The [source](vortex.tex) is self-contained. The formal proof is
in [Vortex.lean](Vortex.lean), with a [verification report](AUDIT.md).

## Reproduction

Use Lean 4.19.0 and the mathlib revision recorded in the Lake manifest.
From the directory containing this file, with the pinned dependencies
available, run

```sh
lake build Vortex
lake env lean -j1 Vortex.lean
pdflatex -interaction=nonstopmode -halt-on-error vortex.tex
pdflatex -interaction=nonstopmode -halt-on-error vortex.tex
```

The Lean source ends with the axiom reports. The main declarations are
`RingFlow.classification` for the two disjoint sets and their sizes,
`RingFlow.positive` and `RingFlow.nonpositive` for the locations and types,
and `RingFlow.escape` and `RingFlow.offset` for the outer branches.
