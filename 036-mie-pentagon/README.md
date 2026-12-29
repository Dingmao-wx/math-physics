# The stability boundary of the regular pentagon for Mie pair potentials

For the ten unordered pairs among five points in the plane, the interaction is the difference of two inverse powers with real exponents P > Q > 0. The paper gives a scalar test for the inertia at the regular pentagon of optimal side length.

| Sign of F in equation (1) | Positive | Negative | Zero |
| --- | ---: | ---: | ---: |
| Positive | 7 | 0 | 3 |
| Zero | 5 | 0 | 5 |
| Negative | 5 | 2 | 3 |

The second harmonic in the rotating frame supplies both critical directions. The paper also proves that the transition curve is strictly decreasing. The test concerns the Hessian. It leaves global shape minimization and higher variations at equality open.

## Files

- [Paper](pentagon.pdf) and [LaTeX source](pentagon.tex)
- [Formal proof](MieProof.lean) with the main theorem `Mie.classification` and the mode results `Mie.mode_formula` and `Mie.soft_mode`
- [Verification record and scope](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the locked dependencies. Run from this directory with Lake and the pinned packages available.

```sh
lake build MieProof
lake env lean -j1 MieProof.lean
```

The second command prints the axiom dependencies even if the Lake build is already current. The local module imports only mathlib. No numerical data or generated source is required.

To typeset the paper with a standard TeX Live installation, run the following twice for cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode pentagon.tex
```

