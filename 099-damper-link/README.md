# Robust spectral decay with one viscous link

Two unit masses have grounding stiffnesses 1 and 1 + 2h and a single viscous connection. The design maximizes the worst spectral decay rate for h in [l,H] and damping c in [s,Rs], with l > 0 and R ≥ 1. Both parameters are constant during each realization.

Read [the paper](main.pdf) for the design equation, its continuous endpoint extension and a proof. See [the Lean source](DamperLink.lean) and [audit](AUDIT.md) for the formal statements.

## Using the result

1. Set h = l. In the nominal problem set h = (k − 1)/2 and R = 1.
2. Bisect the scaled maximum in Section 4 on [0,2]. Use the indicated limiting values at zero.
3. At its unique zero x, return the lower damping s = r(x + 2) and guaranteed rate r. The damping endpoints at the lowest stiffness give the worst-case test.
4. Use Section 5 to distinguish a repeated root from distinct roots with equal real parts.

The nominal S-TMD optimization has prior literature. The focus here is the two-corner reduction, exact robust design and uniqueness with simultaneous stiffness and damping uncertainty.

## Reproduction

Use Lean 4.19.0 with the package revisions in the manifest. From this directory, with pinned dependencies available, run

```sh
lake build DamperLink
lake env lean DamperLink.lean
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The Lean source is a single module with targeted mathlib imports. The final source commands report the axioms. The TeX file contains its bibliography.
