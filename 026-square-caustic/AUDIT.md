# Verification record

## Build

The single local module `Square.lean` was copied into a clean output directory and compiled from source against the existing compiled dependencies. The driver invoked the equivalent of `lean -j1 Square.lean -o Square.olean` with an explicit dependency search path. The compiler exited successfully without diagnostics. The packaged Lake configuration is for reproduction. The audit used the single-module command.

* Toolchain pinned to `leanprover/lean4:v4.19.0`
* Mathlib checkout and manifest revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`
* No local imports or generated proof files are required.

## Kernel dependencies

The final clean run printed the following output.

```text
'Axial.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Axial.first' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

The hypotheses are positive real radius and, for counting, positive real source distance. The Boolean in the least-event theorem selects the convention. The proof clears all four physical denominators, counts the real images, pairs the off-axis images, proves finiteness and injectivity on open arcs, and treats cut points separately. It proves existence of a crossing by comparing an interval with at least two pairs to the far-source regime with at most one pair.

The formal grid includes all real cut roots and may contain redundant source levels. The theorem `Axial.criterion` verifies the comparison test against the physical image count. The proof of `Axial.first` uses finiteness and nonemptiness to show that the infimum defining the answer is attained. In the paper the degree and candidate bounds, semialgebraic interpretation and centered-source check are supplementary arguments outside the Lean claims.
