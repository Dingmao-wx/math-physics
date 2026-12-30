# Verification record

## Mathematical scope

The statement `BC.sharp` combines the global theorem `BC.upper`, openness and nonemptiness of `BC.region`, and `BC.attained`. Each finite set in the conclusion comes with a membership equivalence to `BC.Solves`, the original fixed-point equation with hyperbolic sine and cosine. Simplicity means a nonzero derivative of the residual. The upper bound is quantified over all real β and h and all a > 0. It also covers coincident shifts and β = 0.

The analytic estimates and the sign tests are proved in Lean. There are no precomputed numerical certificates. The literature discussion and the physical interpretation in the paper are outside the Lean statement. The open set is sufficient and no optimal temperature threshold is claimed.

## Kernel check

The single source file was elaborated twice with Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean run began in a separate directory containing only the source, with the existing dependency libraries on the Lean search path. The only imports are from mathlib. The compiler invocation through the single-worker runner was equivalent to

```sh
lean -j1 BlumeCapel.lean -o BlumeCapel.olean
```

Both checks returned exit code 0. The final three print commands reported

```text
'BC.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'BC.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'BC.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source uses no proof placeholders, new axioms, or native evaluation shortcut. No full dependency rebuild or fresh network installation was performed. The Lake files pin the dependency graph for reproduction.

## Related work

Mukherjee and Sumedha (2022), [arXiv:2203.05330v3](https://arxiv.org/abs/2203.05330v3), give the underlying fixed-point equation and the zero-temperature coexistence point used as motivation. The result here counts all real fixed points and proves finite-temperature attainment under explicit strict inequalities. No priority claim is made.
