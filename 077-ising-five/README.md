# Eleven fixed points in a five-field Curie–Weiss equation

The field is uniform on the five values −2h, −h, 0, h, 2h. We count distinct real solutions, including unstable stationary points.

For positive inverse temperature β, set a = β|h|, S(x) = ∑ tanh(x+ja) over j from −2 to 2, R(x) = S(x)/x for x > 0 and K(x) = xS′(x) − S(x).

The equations K(x) = S″(x) = 0 have exactly one solution (a*, x*) with 1.72 < a* < 1.73 and 2a* − 0.2 < x* < 2a*. For a > a*, let i < j < k < l be the positive zeros of K. Their heights satisfy R(i) < R(k) < R(l) < R(j).

There are exactly eleven distinct real roots if and only if a > a* and R(k) < 5/β < R(l). The set of admissible inverse temperatures is the open ray above 5/R(x*) at a = a*.

## Files

- [Paper](paper.pdf) and [LaTeX source](paper.tex)
- [Lean entry point](FiveFields.lean) and [six proof modules](FiveFields)
- [Verification record](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the locked mathlib revision. In an environment provisioned with the pinned dependencies, run

```sh
lake build FiveFields
lake env lean FiveFields.lean
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Lean entry point prints the axiom dependencies of the five principal theorems. The mathematical certificates are contained in the Lean source. No external numerical data or generated proof files are needed.

