# Verification record

## Scope and conventions

The formal model uses complex planar coordinates. The central label fixes
translation. One real constant Fourier coefficient fixes rotation locally.
The other four complex coefficients are unrestricted. The inverse and
the rotation convention are given in Section 2. The statement concerns
unconstrained planar shape changes in that slice. It makes no claim about
out-of-plane perturbations, global optimality or a full dynamical system.

| Declaration | Checked content |
| --- | --- |
| `Box.radial_min`, `Box.length_ratios` | Unique positive optimal scale and the two chord ratios |
| `Grid.covers_plane` | Bijection between the nine real coordinates plus the infinitesimal rotation and the ten relative displacement samples |
| `Grid.root_fifth`, `Grid.radial_node`, `Grid.chord`, `Grid.total_eq` | Root identity, displacement formulas and the sum of the fifteen pair energies |
| `Box.Params.roots` | Sign changes, localization, strict derivative signs at the roots and the negative fourth coefficient |
| `Grid.second_variation`, `Grid.Q_eq` | Quadratic limit of the physical energy and real component formula |
| `Wheel.form_diag`, `Wheel.radical_iff`, `Box.Params.modal_threshold` | Diagonalization, semidefiniteness and the two block radicals |
| `Grid.arcEnergy`, `Grid.critical_descent` | Fourth-order expansion along the corrected null direction and descent |
| `Grid.physical_threshold` | Two thresholds, local and strict minima, first-threshold descent and the exact radical conditions |

The displayed index and dimension counts in the paper follow by counting
the real squares and the free coordinates in the two copies of each block.
The formal theorem presents the radical equations and the block formulas
directly. The factor in the second-variation limit is the coefficient of the
squared real parameter, half of the usual directional Hessian.

## Clean build

- Lean 4.19.0, mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- Single source module. Every import is a mathlib module. No project
  object file, generated certificate file or external solver is needed.
- The final file was compiled from source by the serialized wrapper with
  the equivalent Lean invocation `lean -j1 Pentagon.lean -o Pentagon.olean`.
  The process returned 0 with no warnings or errors. The dependency cache
  was already present. The portable Lake project uses the corresponding
  pinned manifest. A fresh network dependency installation was not performed.
- The 27 explicit `#print axioms` reports contained only subsets of
  `propext`, `Classical.choice`, and `Quot.sound`. In particular, the
  reports for `Box.radial_min`, `Grid.covers_plane`,
  `Grid.physical_threshold` and `Grid.second_variation` each list exactly
  these three. The closed sign computations use kernel reduction.
- The release contains no custom axioms, proof placeholders, native
  decision procedures, precompiled modules or local dependency paths.
