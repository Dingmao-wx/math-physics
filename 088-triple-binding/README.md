# Relative splitting and mixing at three lattice defects near resonance

An infinite nearest-neighbor chain has on-site strengths a, b, a at sites −n, 0, n. Fix a positive a and let n tend to infinity while b tends to a at any rate. The two even states have different small displacements relative to the two isolated levels. Evaluating the coupling once at each strength gives relative estimates of the gaps and the three source weights, even for slowly varying detuning.

[Paper](main.pdf) · [TeX source](main.tex) · [Lean source](Triple.lean) · [Verification record](AUDIT.md)

## Reproduction

Use the toolchain in `lean-toolchain` and the dependency revisions in `lake-manifest.json`. With those dependencies available, run the following in this directory.

```sh
lake build Triple
lake env lean Triple.lean
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
```

The Lean source imports only Mathlib modules. The final commands in it print the dependencies of the principal theorems. The PDF uses standard TeX Live packages and an inline bibliography.

## Reading the result

Theorems `Triple.splitting` and `Triple.modes` contain the limit and profile statements. The Boolean branch is false for the lower even level and true for the upper even level. A normalized weight refers to an exponential source coefficient. Section 4 discusses the interpretation of these weights and the limitations of using one decay factor for both reference energies.
