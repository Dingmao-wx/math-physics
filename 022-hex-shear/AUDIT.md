# Verification record

## Scope

`Hex.Images` uses the conjugated complex equation with the explicit exclusion of the six poles. The normalized rational deflection is the logarithmic derivative of the monic polynomial with the six prescribed roots, divided by six. This identity is explained in Section 1 of the paper.

The Lean proof begins with this rational equation. `Hex.clear`, `Hex.components`, `Hex.radial`, `Hex.off` and `Hex.axes` give the two-way reduction. `Hex.angles` bounds the two branch counts using Rolle's theorem, the secant comparison and the estimate in `Hex.jhigh`. The orbit argument includes axis pairs, off-axis quadruples, disjointness and the origin.

* `Hex.count` proves finiteness and the exact image count, including critical parameters.
* `Hex.sharp` proves the upper bound for every positive radius and every shear strictly between zero and one. It characterizes equality by the root counts in `Hex.Attains` and verifies the nineteen-image example with radius 1/2 and shear 1/100.

The interval corollary for a fixed shear is proved on paper. It is not an additional Lean theorem.

## Kernel check

Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` were used. The single source module imports only Mathlib modules. The final check was a clean direct compilation with the old project output removed from its target location. An existing matching dependency build supplied the import path. The compiler invocation was

```sh
lean -j1 HexLens.lean -o HexLens.olean
```

Exit code 0. The final log contained the version and axiom reports below.

```text
"4.19.0"
'Hex.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Hex.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The version display is informational. The proof uses no custom axioms, admitted steps or native decision procedures. The Lake files pin the dependencies for independent reproduction. No fresh dependency download or full Mathlib rebuild was performed during this check.
