# Verification scope

## Environment and method

The checked source is one independent module, `CrossFifth.lean`.
The toolchain is Lean 4.19.0 with mathlib at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The archive pins the dependencies in the Lake manifest. Verification
used the existing compiled mathlib for this revision and a clean local
module build. The low-priority scheduler ran the equivalent of

```sh
lean -j1 CrossFifth.lean -o CrossFifth.olean
```

The process exited successfully. No pre-existing project object was
used. The README describes a portable Lake invocation for the same
source. The local check did not perform a fresh network installation.

## Mathematical coverage

- `Cross.images` states the conjugated complex equation at a centred
  source, with unit outer masses and explicit exclusion of all five poles.
  `clear` proves equivalence after clearing the denominators.
- `axialRoots` and `axes` certify two positive roots per cubic and eight
  distinct axial images. `radial` and `off` give both directions of
  the strict off-axis reduction. `radii` bounds the finite set of
  admissible squared radii. `count` counts disjoint fibres.
- `Cross.formula` constructs the entire admissible set and proves
  finiteness and the exact image count. It includes repeated roots
  without assuming simplicity. Sets count coincident images once.
- `Cross.witness` proves the strict inequalities for the example by
  exact arithmetic. `Cross.maximal` proves the result for the full
  sufficient region, and `Cross.sharp` states the universal upper
  bound and existence of an attaining triple.
- The paper's continuity observation for the parameter neighbourhood,
  local analytic multiplicities and regularity corollary are separate
  arguments. None is a premise of the formal theorems.

## Kernel audit

The three directives at the end of the source reported

```text
'Cross.formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cross.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file imports only mathlib modules. It uses neither local axioms nor
proof placeholders. It does not rely on an external root finder, a sampled
parameter search, or native evaluation as a proof oracle.

