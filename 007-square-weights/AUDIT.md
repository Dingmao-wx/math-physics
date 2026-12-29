# Verification record

The single source module `Weights.lean` was compiled from source on 2026-12-29 using Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The installed toolchain version header and local mathlib checkout agree with the project pins. The check used prebuilt dependencies. It did not require a fresh dependency download.

The serial compiler invocation was equivalent to `lean -j1 -o Weights.olean Weights.lean` with the dependency search path configured. The file imports only mathlib modules, with no dependency on any other local proof or earlier output. The compiler exited successfully with no warnings.

## Scope

- `Square.Zero` excludes the four sources by positive distances and encodes all three equations of the Coulomb field. The short differentiation identifying this field with the negative gradient is in the paper.
- `Square.axis` and `Square.Broot` establish the nonzero x-axis equation and unique squared radius when q > 2. The reciprocal transformation `Square.swap` handles the other axis.
- `Square.off` identifies all off-axis zeros in both directions. Its proof constructs the continuous inverse of the weight ratio on the normalized curve and reconstructs regular points.
- `Square.XYcont`, `Square.ends` and `Square.merge` give continuity and endpoint values, including the exact radical threshold.
- `Square.classification` covers every real triple for each positive q. `Square.count` gives the extended natural cardinality of the actual zero set. `Square.diagram` combines these results.

## Kernel dependencies

The file runs `#print axioms` on `diagram`, `classification`, `count`, `off`, `axis`, `Broot`, `XYcont`, `ends` and `merge` in the namespace `Square`. All nine reports gave the same list.

```text
[propext, Classical.choice, Quot.sound]
```

The source contains no proof placeholders, custom axioms or external decision procedures. The diagram concerns positions, counts, branch continuity and limiting points. No general claim about four arbitrary charges is made.
