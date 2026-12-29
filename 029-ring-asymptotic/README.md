# A two-term mass threshold for a Newtonian polygon

The mass is measured per vertex. The circumradius, the central mass and the coefficient of the quadratic term are fixed at one, with quadratic term r²/2.

For sufficiently large n, the first interior contact on a bisector is unique and quadratic. With s = (log(n)/n)^(1/3), the threshold satisfies

    | n³ m*(n) - 3/A₃ - V s² | ≤ Z s²/log(n).

Here Aₚ is twice the sum of ((2j+1)π)^(-p) over j ≥ 0. The positive coefficient V equals 3D/A₃², where U = (1/(6πA₅))^(1/3) and D = 9A₅U²/2. The Lean source defines a fixed positive Z. No explicit lower cutoff for n is claimed.

## Read and check

* [Paper](main.pdf) and [LaTeX source](main.tex)
* [Lean source](RingMass.lean) and [verification record](AUDIT.md)

Use Lean 4.19.0 via the included toolchain file. With the pinned dependencies available, run the following commands from this directory.

```sh
lake build RingMass
lake env lean RingMass.lean
```

Lake uses the included manifest for dependency revisions. A fresh environment needs access to those revisions. The second command prints the dependencies of the theorems on axioms. The paper can be regenerated with pdfLaTeX using `pdflatex -interaction=nonstopmode -halt-on-error main.tex`.

## Formal scope

The coordinate t is 1 minus the radius. The function `RingLimit.radial` is the radial derivative evaluated at radius 1 − t, with the exact polygonal chord lengths. The first-contact condition is `RingLimit.IsThreshold`. The statements `RingLimit.asymptotic`, `RingLimit.main` and `RingLimit.unique_contact` cover the two-term bound, double contact and uniqueness. Equation (2) of the paper gives an additional analytic estimate of the contact radius.

The derivation uses no fixed-n classification as an input. The literature discussion in the paper distinguishes this model from the mass-dependent angular speed in restricted ring dynamics.
