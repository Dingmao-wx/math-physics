# Subcritical equilibria of the regular cross-polytope

The [paper](transitions.pdf) classifies all critical points of the inverse-power potential of the unit charges at the signed coordinate vectors in dimension **d ≥ 3**, for **0 < p ≤ d − 2**. The [Lean proof](Transitions.lean) starts from the potential and excludes the sources.

Every nonzero equilibrium has equal absolute values on its support. Choose k coordinates and their signs. Each row below counts the positive amplitudes on that one ray.

| Support | Exponent | Count |
| --- | --- | --- |
| k = 1 | p < d − 2 | 1 |
| k = 1 | p = d − 2 | 0 |
| k ≥ 2 and 3k ≥ d + 2 | entire range | 0 |
| k ≥ 2 and 3k < d + 2 | p < pₖ | 0 |
| same | p = pₖ | 1 |
| same | pₖ < p < d − 2 | 2 |
| same | p = d − 2 | 1 |

Equation (2) gives an exact implicit characterization of pₖ. The system has a unique solution in the stated domain, with 3k − 4 < pₖ < d − 2. Thresholds increase strictly with k. For the number of points in a layer, multiply the count by 2ᵏ times the binomial coefficient (d choose k). The origin contributes one further point.

## Reproduction

With Lean 4.19.0 and the locked dependencies available, run these commands in this directory.

```sh
lake build
lake env lean Transitions.lean
pdflatex -halt-on-error transitions.tex
pdflatex -halt-on-error transitions.tex
```

The second command prints the axiom dependencies. The [audit](AUDIT.md) describes the direct compilation used for verification. The [article source](transitions.tex) includes the references and the mapping from the proof to the formal statements.

The reduction, calculus certificate and signed support encoding adapt earlier work in *Riesz equilibria of the regular cross-polytope*, revision `47ba5bb` of `octahedral-riesz-critical-points`. This proof treats the subcritical range and its endpoint.
