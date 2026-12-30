# Verification record

Lean 4.19.0 (commit `6caaee842e94`), mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Scope

`Trimodal.seven_iff` starts with the original three shifted hyperbolic tangents and assumes only positive weights summing to one. It covers both equal and unequal outer weights and all real field and inverse-temperature parameters. Exactly seven distinct roots means seven strictly ordered witnesses and no eight. The right side is `Window`, an ordered positive triple of zeros of the explicitly defined function H and a strict comparison with the minimum of three signed F values.

`six_limit` excludes seven distinct H zeros when b < 1. Together with evenness, this gives at most three positive zeros. The proof of the criterion uses Rolle's theorem, the derivatives in the source, the intermediate value theorem and the exact residual identity. No root counts, sign patterns or numerical inputs are assumed.

The paper also explains simplicity, how to isolate the positive zeros, and a concrete nonempty range. These deductions are outside the Lean statement. The formal result uses real inequalities and does not implement floating-point decisions.

## Clean check

The single source imports only mathlib modules. After removing the previous module output from the search path, the source was compiled again with the pinned prebuilt dependencies on the Lean search path. The compiler invocation was equivalent to

```sh
lean -j1 Trimodal.lean -o Trimodal.olean
```

Exit status was zero. The two `#print axioms` reports were

```text
'Trimodal.seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Trimodal.six_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no local axioms, placeholders or external proof certificates. This check reused the existing mathlib build. A fresh dependency download and rebuild was not performed. The paper was compiled twice with pdfLaTeX and all three rendered pages were reviewed.
