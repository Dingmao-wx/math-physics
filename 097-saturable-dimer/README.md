# Sharp detuning bounds for five in-phase modes in a saturable dimer

The paper [main.pdf](main.pdf) studies positive real modes of a normalized two-site stationary equation with coupling +1, diagonal biases ±δ and onsite response gI/(1+sI), s ≥ 0. The strength g is adjustable independently of s.

For some g and δ there are five modes exactly when s > 2 + 2√2. The sharp uniform supremum of 2√(1+s)|δ|/(2+s) over all five-mode configurations is √(q(1−q)²/(8(1+q))), with q=(√17−3)/4. Every smaller nonnegative scaled magnitude is attainable for all sufficiently large saturation. See Section 4 for a two-point test and Section 2 for counts at equality.

Chen (1991) reported five-mode coexistence in mismatched saturable couplers. The focus here is the strength-eliminated criterion and the optimal scaled mismatch. The model concerns stationary counts. The results do not predict dynamical self-trapping for a prescribed launch.

## Reproduction

Use Lean 4.19.0 with the exact mathlib revision in the Lake manifest. From this folder in an environment with the pinned dependencies available, run

```
lake build Saturable
lake env lean Saturable.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The Lean file is self-contained apart from mathlib. Its final commands display the axiom dependencies. See [AUDIT.md](AUDIT.md) for the checked statements and build scope. The paper uses standard LaTeX packages and an inline bibliography.
