# Allocation of end masses and the first frequency gap of a fixed chain

The moving sites have unit nearest-neighbour springs, unit springs to both walls, and masses 1 except at the ends. Distribute a prescribed extra mass over the two ends. The objective is the difference of the two lowest positive angular frequencies.

[Paper](main.pdf) · [TeX source](main.tex) · [Lean proof](EndMass.lean) · [Audit](AUDIT.md)

## Using the result

Use k = n − 2 interior sites and total addition s ≥ 0. Section 2 of the paper gives a finite set of polynomial root tests for each k and s. Keep every winning row, including ties, and solve the quadratic with the specified sum and product to recover the two added masses. The two directions of optimization use the same table. Section 4 gives the small-load reversal for n ≥ 4, a sufficient large-load threshold and a proof that strictly interior allocations are necessary on an open interval for one of the objectives.

The main declarations are `EndMass.decision`, `EndMass.small`, `EndMass.heavy_opt` and `EndMass.open_phase`. The proof uses real numbers and classical choice. It certifies the mathematical decision rule. An implementation of real quantifier elimination is outside its scope.

## Reproduction

Use Lean 4.19.0 with the mathlib revision in the checked-in Lake manifest. With the locked dependencies and their compiled libraries available, run these commands in this directory.

```sh
lake build EndMass
lake env lean EndMass.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The final lines of the Lean source print the axiom dependencies. The paper uses standard TeX Live packages and an inline bibliography.
