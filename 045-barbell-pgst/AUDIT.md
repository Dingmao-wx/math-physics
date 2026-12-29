# Verification record

## Mathematical scope

The vertex type in `Bridge.lean` is `Bool × Option (Fin n)`. Thus each side has n + 1 vertices. The two vertices with absent local index are joined. The full matrix is specified entry by entry, with no quotient or spectral identity taken as a hypothesis.

The bridge vertices have degree n + 1 and the others have degree n. Multiplying the normalized Laplacian by D = n(n+1) gives the entries in `H`. The diagonal equals D, including the interior expression (n+1)² − (n+1). Off-diagonal entries are −n on the bridge, −√D between the endpoint and an interior vertex of its clique, −(n+1) between distinct interior vertices of a clique, and zero elsewhere. `laplacian` divides by D and `walk` uses the complex matrix exponential with sign −i.

| Declaration in Barbell | Checked result |
| --- | --- |
| `gap_irrational` | The discriminant has irrational square root for every n ≥ 2. |
| `mode_eigen`, `even_zero`, `even_top`, `odd_low`, `odd_high` | Four modes on the full matrix. |
| `exp_action`, `bridge_row` | Exponential on each mode and cancellation of interiors. |
| `grid` | Exact complex amplitude at each grid index. |
| `grid_dense` | Approximation of every value of the continuous exponential parametrization in every tail. |
| `bridge_PGST` | Arbitrarily late positive grid times with amplitude within ε of 1. |
| `classification` | For every integer clique order m ≥ 3 and ε > 0 a positive time gives modulus greater than 1 − ε. |

The conversion of the exponential parametrization to Cartesian ellipse coordinates and the compactness argument identifying the closure are in the paper. No separate graph-library translation or assertion about first hitting times is assumed.

## Clean check

Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The existing mathlib checkout matched this revision. With all previous project object files absent from the build directory and dependencies available on the Lean search path, the single module was recompiled using

```sh
lean -j1 Bridge.lean -o Bridge.olean
```

The check exited successfully without warnings. The direct compiler check used prebuilt dependencies. The Lake configuration and lock are supplied for independent reproduction. No auxiliary local module is imported.

The four final `#print axioms` commands each returned exactly `[propext, Classical.choice, Quot.sound]` for `Barbell.grid`, `Barbell.grid_dense`, `Barbell.bridge_PGST` and `Barbell.classification`. No project axioms, placeholders, native decision procedures or external computation certificates are used.

## Related results

The adjacency transfer theorem for this graph and the normalized adjacency spectral analysis are credited separately in the paper. The graph-specific statements here concern the normalized walk and its sampled complex amplitudes. No priority claim is made.
