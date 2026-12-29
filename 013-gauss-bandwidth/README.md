# A sharp four-mode bound for a rectangular Gaussian mixture

Four equally weighted planar normal densities have means at (±1, ±a). The top two have covariance I and the bottom two have covariance tI. For every a,t > 0 there are at most four local maxima, all isolated. At a = 2 and t = 1/2 there is one in each open quadrant.

Read the [paper](paper/main.pdf) or its [LaTeX source](paper/main.tex). The [audit](AUDIT.md) describes the proof boundary and verification.

## Reproduction

Use the pinned Lean 4.19.0 toolchain and the dependency revisions in the manifest. With these dependencies available, run the following from this directory.

```sh
lake build FourModes
lake env lean FourModes.lean
```

The finite proofs use kernel reduction. To limit concurrent jobs, set the environment variable `LEAN_NUM_THREADS=1` and use the serial module order in [AUDIT.md](AUDIT.md). Allow time for the kernel to evaluate the individual strips.

To typeset the article, run `pdflatex -halt-on-error main.tex` in `paper/` until cross-references stabilize.

## Entry points

- [Rectangular.lean](Rectangular.lean) defines `Rect.gauss` with the normalization of the four Gaussian densities and `Rect.Peak` with an explicit isolation condition.
- [FourModes.lean](FourModes.lean) proves `Rect.upperBound`, `Rect.isolated` and `Rect.sharpBound`. The last theorem specifies coordinate signs to ensure four distinct points.
- [Check.lean](Check.lean) defines the finite tests. [Link.lean](Link.lean) proves their soundness for the continuous domain.

The paper additionally treats unequal total row weights, fixed-variance attainability at large separation and an exact crossing criterion. The formalized theorem concerns the original equal-weight question.
