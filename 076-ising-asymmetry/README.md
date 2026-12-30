# The seven-root window for a trimodal random field

The mean-field equation has seven distinct real roots precisely when its bias-independent critical function has three positive zeros and the scaled bias lies strictly below the smallest of three signed critical values. In particular, varying the outer weights at fixed central weight cannot create a seven-root interval separated from zero bias.

- [The paper](main.pdf) gives the formula on page 1, the proof on page 2 and an evaluation procedure and example on page 3. [LaTeX source](main.tex)
- [Lean proof](Trimodal.lean) contains the complete criterion `Trimodal.seven_iff`. The weights `l, c, r` correspond to fields `-h, 0, h`.
- [Verification record](AUDIT.md) specifies the formal scope and environment.

## Reproduction

With Lean 4.19.0 and the locked dependencies available, run from this directory

```sh
lake build Trimodal
lake env lean -j1 Trimodal.lean
```

The second command checks the source and reports the axioms of both audited theorems. The paper is self-contained and needs two pdfLaTeX passes for citations.

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```
