# Two-site resetting on an absorbing interval

The analytic mean escape time has at most one positive local minimum. The endpoint can supply a second minimum. We give a necessary and sufficient condition for the optimal rate to jump as the weight varies at a fixed location.

The same mean and numerical transition diagrams occur in [Julián-Salgado et al., Eq. (31)](https://arxiv.org/abs/2605.08414). Our results are global proofs of the count, threshold and jump test for the geometry with one site at the midpoint.

## Files and build

* `main.pdf` and `main.tex` contain the paper. Run `pdflatex main.tex` twice.
* `Series.lean` proves the series sign argument, the positive local bound and the contact test.
* `Reset.lean` proves the phase diagram, limits, sharpness, continuity at unique optima and the identity with the hyperbolic formula.
* `AUDIT.md` describes the verification boundary.

Use Lean 4.19.0 with the supplied Lake manifest and the pinned mathlib revision. With dependencies available, run `lake build Reset` from this directory. The following commands also check the modules in order and show the axiom reports.

```sh
lake env lean Series.lean -o Series.olean
LEAN_PATH=".:$LEAN_PATH" lake env lean Reset.lean
```

## Reading the result

For a Brownian generator D times the second derivative, set c = 1/(1−2x)² and t = r/(4Dc). The dimensionless mean is `Reset.f c q t`. Its positive argument formula appears in `Reset.formula`. The extension at zero appears in `Reset.fzero`. At the midpoint use c = 1 and q = 0 with t = r/(4D).

Read `Reset.transition` together with `Reset.Diagram`. Here a is the small root of F, Q is the transition weight and the last argument is the right-hand limiting rate in dimensionless units. `Reset.stable` rules out further jumps wherever the optimizer is unique. The case c ≥ 5 is `Reset.far`.
