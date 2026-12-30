# Thirteen fixed points for the trimodal Blume–Capel equation

For a positive response parameter a and arbitrary real β and h, the equally weighted mean-field equation has at most thirteen distinct real solutions. At equality every solution is simple. The bound is attained throughout the following nonempty open set.

```
β > 144
15/48 < h < 17/48
exp(23β/48) < a < exp(25β/48)
```

The point (a, β, h) = (exp(75), 150, 1/3) lies in this set. The conditions suffice for attainment. The count includes unstable stationary points.

- [Paper](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Lean proof](BlumeCapel.lean) with main theorem `BC.sharp`
- [Verification record](AUDIT.md)

## Reproduction

Use Lean 4.19.0 and the mathlib revision locked in the manifest. With the pinned dependencies available, run from this directory.

```sh
lake build BlumeCapel
lake env lean BlumeCapel.lean
```

The second command prints the axiom dependencies even if Lake has already built the library. For the paper, use a TeX installation with the packages listed in the source.

```sh
cd paper
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The proof imports mathlib under its existing license. No dependency sources or build outputs are bundled.
