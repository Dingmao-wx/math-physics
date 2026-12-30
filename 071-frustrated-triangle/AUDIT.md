# Verification record

## Build

The toolchain is Lean 4.19.0. The mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The manifest locks the transitive dependencies. The proof is a single source module. Its clean check used prebuilt dependencies, with no prior local object for the module, and exited with code 0.

```sh
lean -j1 Triangle.lean -o Triangle.olean
```

The command above describes the compiler invocation with the dependency search path already set. The README gives the corresponding Lake workflow for a separate environment. The clean check used the compiler directly.

## Scope

The chart coordinates are half the endpoint difference and the endpoint mean relative to the third node. Each stable set is a subset of real coordinate pairs in a half-open fundamental domain. The input hypotheses are the parameter ranges. The proof derives the stable branches, establishes finiteness before using cardinalities, and computes the topological frontier in the real parameter plane.

Every declaration below printed exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms` in namespace `Triangle`.

| Theorems | Meaning |
| --- | --- |
| `node_model`, `edge_form`, `node_energy` | Original equilibrium equations, quadratic form and energy in chart coordinates |
| `reduction` | Necessary and sufficient conditions for either stability criterion |
| `count`, `low_count`, `high_count` | Finiteness and exact counts, including degenerate endpoints |
| `Mformula`, `crossover` | Radical expression and the equality test for the two thresholds |
| `diagram`, `attained`, `boundary` | Sharp upper bound, bistable domain, attainment and frontier |

The Boolean parameter selects a positive definite quadratic form or a strict local potential minimum. The paper proves the geometric chart interpretation, the relation to linear and nonlinear stability of the flow, and uniqueness of the switch by analytic arguments. The proof file makes no assertion about global convergence or basin measures. There are no extra postulates or external numerical certificates.

## Attribution

The scalar second-harmonic threshold is due to earlier work described in the paper. The zero-detuning network classification also has precedent. This note combines the scalar branch analysis with the transverse stability test and includes the equality cases. The literature review is not a priority guarantee.
