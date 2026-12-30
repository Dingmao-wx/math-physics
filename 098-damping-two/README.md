# Optimal diagonal damping for two coupled masses

The [paper](main.pdf) gives the optimal allocation for every nonnegative damping budget, including ties, for unit masses, stiffness matrix `[[2,-1],[-1,3]]` and diagonal damping. The objective is the largest real part of any root of the characteristic determinant. The analysis concerns asymptotic decay and does not estimate transients.

## Allocation

Put `t = c/4`, `a = 2t - d`, `b = 2t + d`. Use all applicable rows.

| Condition | Optimal d | Largest real part |
| --- | --- | --- |
| t² ≤ (5 − √5)/2 | 0 | −t |
| (5 + 2√5)/20 ≤ t² ≤ 3/2 | 1/(2t) | −t |
| t² > 3/2 | 1/(2r) | −r |

In the last row `r = t - sqrt(t² - 3/2)`. Only the three distinct finite positive endpoints in the table admit an optimum with a repeated rightmost root. Section 5 identifies the additional budget at which two roots farther left coincide.

## Reproduction

The two Lean modules use Lean 4.19.0 with the mathlib revision locked in the manifest. From this directory, with the specified toolchain and dependencies available, run

```sh
lake build Damping
lake env lean Damping.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The last command uses standard TeX Live packages. No bibliography processor is needed. The Lean entry point prints the axiom dependencies for the principal results. See [AUDIT.md](AUDIT.md) for the interfaces and the verification procedure.
