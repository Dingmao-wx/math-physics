# Verification report

## Statements checked

`TwoTemp.roots q b h` is a set of real numbers defined directly by the fixed-point equation, with `b` denoting the inverse temperature. Each displaced term has coefficient $(1-q)/2$. The proofs use `Set.encard`, so an infinite set could not satisfy the bound.

```lean
theorem upper (q b h : ℝ) : (roots q b h).encard ≤ 7
theorem sharp (b : ℝ) (hb : 48 ≤ b) : (roots (1/3) b (2/3)).encard = 7
```

The upper bound includes zero and negative inverse temperatures, all real fields and unrestricted real weights. The equality result proves attainment inside the probability range. Both statements count distinct roots. The paper's contextual discussion and literature review are outside the formalization.

## Clean verification

The verification used Lean 4.19.0 (commit 6caaee842e94) and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Only prebuilt dependencies were reused. All local module objects were removed before the following single-threaded invocations. The search path included the working directory and the pinned dependency libraries.

```sh
lean -j1 Curvature.lean -o Curvature.olean
lean -j1 Response.lean -o Response.olean
lean -j1 Seven.lean -o Seven.olean
```

All three invocations exited successfully. The last module printed the following reports.

```text
'TwoTemp.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoTemp.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No new axioms, numerical oracles or unproved steps enter the proofs. The rational curvature certificate uses field identities, polynomial normalization and positivity. The analytic steps use derivative rules, Rolle's theorem and the intermediate value theorem. The cardinality argument extracts an ordered four-element subset from any putative larger positive root set.

The Lake files describe the same three modules for portable builds. The recorded check used the direct Lean invocations above.
