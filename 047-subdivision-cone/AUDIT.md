# Verification record

## Scope

The main theorem is `PortCone.regular_cone` in [Subdivision.lean](Subdivision.lean). Its inputs are a finite nonempty vertex type with decidable equality, a symmetric relation, a bijection from the d indices to the neighbours at each vertex, and d ≥ 3. A numbering exists by regularity. Irreflexivity and connectedness are unnecessary. Each incidence becomes one new vertex. The two incidences of an edge are paired by reversing their ordered endpoints.

| Part of the argument | Lean declarations in namespace PortCone |
| --- | --- |
| Incidence model and pairing | `reversePort`, `ends_injective`, `ends_reverse`, `reverse_twice` |
| Graph, degrees and normalized generator | `adj`, `deg`, `lap`, `hermitian`, `sums`, `degree_eq` |
| Matrix exponential and row estimate | `walk`, `walk_mulVec`, `row_energy`, `phase_error` |
| Mode construction and norm control | `profiles`, `lift_mode`, `energy`, `symmetric_readout` |
| Phase relation and error bound | `relation`, `separate`, `obstruction`, `probability_gap` |
| Approximation and supremum | `PGST`, `best`, `no_pgst`, `optimal_order`, `regular_cone` |

The probability estimate holds at each real time. The supremum is over nonnegative times. The two bounds proved for each deficit include the uniform upper bound 1. Together they give the claimed order. Section 4 of the paper sharpens the upper bounds at a particular time by a separate argument outside Lean.

## Checks

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The sole project module imports only mathlib modules. A clean run without any prior project object files used the installed, pinned dependency objects and the following compiler invocation, shown with relative paths.

```sh
lean -j1 Subdivision.lean -o Subdivision.olean
```

The run exited successfully without warnings. The reproducible Lake commands in [README.md](README.md) set up the dependency search path for the same source. No fresh dependency download or full library build was used during this check.

The four `#print axioms` commands produced

```text
'PortCone.probability_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PortCone.no_pgst' depends on axioms: [propext, Classical.choice, Quot.sound]
'PortCone.optimal_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'PortCone.regular_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The file introduces no additional axioms or proof placeholders. No spectral data, approximation oracle or numerical experiment is assumed.
