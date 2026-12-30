# Counting central-gap states in a finite dimer chain

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](Dimer.lean) · [Verification record](AUDIT.md)

Consider a real open chain of 2n sites with positive alternating hoppings a, b, starting and ending with a, and equal diagonal potential u at the endpoints. There are no other diagonal terms. Put D = |a − b|. The open central gap is empty if D = 0.

For D > 0 let L = nD/a and t = sign(a − b)(|u| − b)/(|u| + b). Each true condition contributes one state.

- 0 < t < L
- 1/L < t

The paper gives both critical amplitudes of the cell decay length, the half-line limit and the transition for fixed scaled inverse length. The count excludes band-edge contacts and states beyond the outer bands.

## Reproduce

Use Lean 4.19.0 and the pinned mathlib revision. In this directory with the locked dependencies available, run

```sh
lake build Dimer
lake env lean Dimer.lean
```

The second command prints the axiom lists. The mathematical source is a single file. The package contains no precompiled proof objects. For the paper use a standard TeX Live installation.

```sh
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The references and a comparison with prior work appear in the paper. The finite system is encoded by its site equations with real amplitudes.
