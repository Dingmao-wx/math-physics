# Verification record

## Build

Lean 4.19.0 and mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The module was checked using the local pinned dependency build. The equivalent compiler invocation with that search path was

```sh
lean -j1 Corona.lean -o Corona.olean
```

The initial successful build and the clean rebuild both exited with code zero. The earlier object file was removed from the search path before the second build. The module imports only mathlib. The supplied Lake configuration is for reproduction. The audit used the compiler directly and did not rebuild mathlib.

## Scope

All entries below are in namespace `TwoHubs`. Each of the six `#print axioms` commands returned exactly `[propext, Classical.choice, Quot.sound]`.

| Declaration | Content |
| --- | --- |
| `amplitude` | Norm of the full transfer entry when m+k is positive |
| `no_common` | Neither PGST nor PST at m=0 |
| `square_case` | Coprime square roots, parity and all positive exact times |
| `nonsquare_case` | PGST alone when the reduced terms are not both squares |
| `classification` | Gcd reduction and both transfer equivalences for every positive m and nonnegative k |
| `families` | Three infinite families, one for each outcome |

The vertex index consists of the two hubs, the common neighbors and the two sets of private leaves. The normalized adjacency is specified entrywise by the inverse square roots of endpoint degree products on precisely the edges of this graph. There is no quotient-matrix assumption. The isolated case uses identity for the Laplacian on isolates. The off-diagonal conclusion is unchanged by any diagonal choice there.

The formal observable is the modulus of the transition entry. The paper also gives its complex phase, an elementary approximation argument, the large-time interpretation of PGST and additional distinct-ratio examples. The Lean statements use positive-time approximation, density of the additive subgroup and the scaling families. The paper and source agree on the classification including k=0.
