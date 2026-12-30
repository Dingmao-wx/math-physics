# Ordering the locking thresholds of a frequency dipole on a cycle

The [paper](main.pdf) gives exact frequency intervals for a pair of opposite injections on a unit Kuramoto cycle. [Dipole.lean](Dipole.lean) verifies the edge-coordinate theorem for arbitrary positive path lengths summing to at least three and arbitrary integer winding.

## Using the comparison

With paths of lengths a and b measured from source to sink, let k = 4q + b − a. If k is negative, swap the lengths and negate k. For admissible windings (4|q| ≤ a+b), smaller k/b gives a larger threshold. When the ratios agree, a = 1 and 0 < k < 2b gives a strict advantage over a case without that property. Otherwise the thresholds tie. This comparison applies at fixed cycle size.

The strict range excludes the threshold and the weak spectral range includes it. The PDF gives the scalar root needed to evaluate a corrected threshold. In particular, a = 1 alone does not imply a correction.

## Reproduction

Use Lean 4.19.0 and the pinned Mathlib dependencies. From this directory in a provisioned Lake environment run

```sh
lake build Dipole
lake env lean Dipole.lean
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The Lean source prints the axiom dependencies of ten declarations. See [AUDIT.md](AUDIT.md) for the checks and scope. The TeX file includes the references inline.
