# Verification record

## Scope

The Lean entry point is [FourModes.lean](FourModes.lean). It discharges `Rect.Shape` by combining the nine interval theorems with the analytic estimate for d ≥ 2. No interval result is a hypothesis of the final statements. All modes are covered by four points. The additional isolation proof and four signed witnesses establish the sharp count requested in Theorem 1.

The checker uses natural-number bounds at scale 10^18, a pair of unsigned enclosures for signed expressions, twelve hyperbolic doublings, and a recursion depth limit of sixteen. The tail starts at 8. Each initial domain has a proof by `decide +kernel`. No floating-point result is imported.

## Toolchain and clean build

Lean 4.19.0, release commit 6caaee842e94. Mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. The lock file fixes the transitive dependencies. Lean and Mathlib remain subject to their upstream licenses.

All prior project objects were moved out of the search path. All fourteen source modules compiled successfully in the following order, with a single worker per invocation. The dependencies were already available. The compiler command for a module M was `lean -j1 M.lean -o M.olean` with the source directory and the pinned library directories on the Lean search path. The Lake configuration provides a portable alternative to this direct compiler setup.

```text
CoreRect
Bounds
Intervals
Check
Link
Rectangular
Band0
Band1
Band2
Band34
Band56
Band7
Band8
FourModes
```

The final compiler output included these four lines.

```text
'Rect.shapeProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rect.upperBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rect.sharpBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rect.isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The project contains no proof placeholders or added axioms. Some tactic-style linter warnings remain. The results do not rely on a general Gaussian-mixture finiteness theorem. For the off-axis argument, the proof uses x as the parameter and the logarithmic coordinate only for the derivative identities.
