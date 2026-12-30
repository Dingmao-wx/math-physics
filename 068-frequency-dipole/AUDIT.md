# Verification record

The only local module is Dipole. It imports eight Mathlib modules. The pinned revision is c44e0c8ee63ca166450922a373c7409c5d26b00b for Lean 4.19.0. A serial build was followed by a second successful compilation from a fresh directory containing only the same source file. The build used preinstalled dependencies via LEAN_PATH and the compiler command below. The portable Lake configuration is provided for reproduction. No fresh dependency installation was performed.

```sh
lean -j1 Dipole.lean -o Dipole.olean
```

Each of the following declarations in namespace Dipole reported exactly the standard dependencies `[propext, Classical.choice, Quot.sound]` in both runs.

- `reduce`, `fold_spec`, `rising`
- `parameters`, `exact_range`, `strict_angle`
- `interior_positive`, `endpoint`
- `rational_order`, `Cell.ranking`

The source contains no placeholders, custom axioms or external decision procedures. The root is defined by classical choice. Existence and strict monotonicity on its isolating interval are proved. Comparisons do not require evaluating the root.

## Scope

`Lock` uses pi/2 minus each phase drop on both paths, with a closed principal box. Its equations require source balance for every pair of edges and the winding constraint. The form in `Stable` is tested on every nonzero pair of arrays with equal sums. The flag True selects positive definiteness and False selects semidefiniteness. No uniform-angle ansatz is an input. The passage from the vertex ODE to this edge representation is explained in Section 2 of the paper. Nonlinear stability in the presence of extra zero modes is outside the claim.

`normalize` creates a Cell for every admissible geometry and every integer winding. The ranking theorem permits any two cells of equal size with angles at most pi. The fixed-winding description and the worked example in the paper are consequences of this general comparison.
