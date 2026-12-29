# Normalized-Laplacian transfer between two hubs

The two vertices in the designated part of size two have m common neighbors and k private leaves each. The transition uses the continuous-time normalized Laplacian. PGST includes perfect transfer.

For m positive, reduce k/(m+k). If at least one term is a nonsquare, there is PGST alone. If both are squares with roots p and q in numerator and denominator order, PST occurs exactly when the roots have different parity. In that case the positive times are all positive odd multiples of q times pi. Two odd roots exclude PGST. Zero common neighbors exclude both transfers.

- [The paper](paper.pdf) gives the proof and examples.
- [Lean source](Corona.lean) proves the classification directly from the full matrix exponential.
- [Audit](AUDIT.md) records verification scope, assumptions and versions.

## Reproduction

Use Lean 4.19.0 with the pinned dependencies in the manifest. From this directory, with the matching dependencies provisioned, run

```sh
lake build Corona
lake env lean Corona.lean
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Lean source prints the axioms of six theorems. The paper uses standard LaTeX packages including Latin Modern, microtype, booktabs and hyperref. No numerical data or external figure files are required.
