# Verification record

Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
The one project module was checked from source with a fresh output target
and existing compiled dependencies. The serial wrapper ran the equivalent of

```sh
lean -j1 Alternating.lean -o build/Alternating.olean
```

The run exited successfully. The portable Lake files pin the same toolchain
and dependency revision. The local check used a preinstalled dependency path.
No fresh dependency build or network bootstrap was performed.

## Mathematical interface

All declarations below are in namespace `Alternating`.

* `Balanced` uses the two local equations with a modular successor.
  `Strict` quantifies over all nonzero, zero-sum real edge variations.
  `Locked` adds principal representatives and the full closure equation.
  No common angle, positive cosine or two-cell ansatz is assumed.
* `same_sine`, `probe`, `positive_pairs`, `rigid`, `strict_acute` and
  `reduce` derive the two common angles and prove the converse.
* `window` evaluates the exact open image using strict increase and the
  intermediate value theorem. `classification` and `unique` prove existence
  and uniqueness per label. `count` and `unlabelled` compute the cardinality
  with and without the redundant integer in the state. The finite count
  covers shifts from zero through π. Existence and uniqueness have no
  restriction on the shift.
* `loss` constructs a strict inclusion in the wrong direction and a loss
  of radius. `threshold` covers inclusion, count and radius at all positive
  loads. Radius is phrased as domination in absolute value. When the set is
  nonempty it includes zero and zero persists as load decreases.
* `regular_criterion` is the equivalence with endpoint matching. The proof
  includes the exclusion of nonnegative-pitch entries at an exit
  (`exit_lt_entry`), injectivity of the assignment and isolation of
  unmatched exits. The trigonometric rewriting of a match is in the paper.
* `branch_order` and `crossing` check angle ordering and the two zero
  tests. The signed-grid corollary, physical winding convention, conversion
  between load and coupling, smoothness, small examples and the elementary
  identification of the vertex model with edge coordinates are paper
  arguments. There is no claim of formal ODE theory or nonlinear stability
  at singular points.

## Kernel dependencies

Each of the following ten reports returned exactly
`[propext, Classical.choice, Quot.sound]`.

```text
window           classification     unique        count
loss             threshold          regular_criterion
unlabelled       branch_order       crossing
```

The source contains the corresponding `#print axioms` commands. There are no
project axioms, proof placeholders or native evaluation tactics.
