# The first Lee–Yang zero of a triangular book

The book has two spine spins and m page spins. Every page spin interacts with both spine spins with coupling J. The spine coupling K occurs once. The field is i t at each vertex.

[Article](main.pdf) · [TeX](main.tex) · [Lean proof](BookZeros.lean) · [Verification notes](AUDIT.md)

## Reading the proof

All declarations are in namespace `Book`. The arguments of `T m q h` are the page count, q = exp(−2K), and h = 2J. The paper uses t for the imaginary field coordinate. In particular h in the code denotes twice the page coupling.

- `firstPhysical` identifies T as the least positive zero for the spin sum with those couplings.
- `decreasing` and `Tflat` separate positive J from the decoupled case.
- `expansion` bounds the error of `two` by an explicit constant times m⁻³ for sufficiently large m.
- `finiteWindow`, `moving`, `secondWindow`, and `beyond` treat sequences H m = 2Jₘ. The finite and quadratic scaling variables in the code are m H m and m (H m)².

## Reproduction

The project pins Lean 4.19.0 and mathlib in the supplied toolchain and Lake lock files. With the pinned dependencies available, run the following in this directory.

```sh
lake build BookZeros
lake env lean BookZeros.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The Lean file contains all project definitions and proofs. It needs no external data, numerical solvers or generated source files. The last commands in the file report dependencies on axioms.
