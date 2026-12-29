# Verification report

## Environment and checks

The single project module was checked from source with Lean 4.19.0 (commit 6caaee842e94, release) and the installed mathlib 4.19.0 libraries. The portable manifest fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean check used the following compiler invocation with the existing library search path and no prior project object file.

```sh
lean -j1 Vortex.lean -o Vortex.olean
```

Exit status was zero with no warnings. The checked file imports only mathlib modules. The Lake configuration is supplied for reproduction. A fresh network installation was outside the audit.

Each of the following seven declarations in namespace `Vortex` reported exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| Declaration | Scope |
| --- | --- |
| `classification` | Universal thresholds, unique shape and speed for each positive ratio, collision conditions and the exact finite set cardinality |
| `enumeration` | Membership iff the paired co-rotating field vanishes in the fluid domain, with a cardinality formula |
| `events` | Squared-coordinate signs and the identity of the branches at the mergers |
| `thresholds` | Existence, ordering and uniqueness of the two threshold roots |
| `Z_mul` | Feasibility product at the two roots of the radial equation |
| `ratio_order` | Strict decrease of the circulation ratio in the normalized parameter |
| `crossings` | Explicit positive factors multiplying the distances to the thresholds in the squared-coordinate formulas |

## Interface to the paper

- `Ratio` exchanges the pairs when needed. `Balanced` states equality of the two angular velocities in the normalized geometry.
- `Stop` uses the paired field of equation (1), with positivity of both squared-distance products. The two coordinates use opposite signs of the shape parameter. The proof of `along` excludes the poles and `off_pair` proves both directions of the residual equations. The Lean residual `R` absorbs the factor Cw of Section 3.
- `signs` constructs only nonzero coordinates. The origin and axial points are counted separately. The disjoint union proof excludes double counting at each transition.
- The Biot–Savart derivation of the normalized formulas, the smooth square-root interpretation of the exact factors, and the Hessian classification are proved in the paper. Those analytic steps are outside the Lean statements.

The source contains no proof placeholders, project axioms or native decision procedures. The PDF was built twice and all six pages were inspected.
