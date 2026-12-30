# Verification notes

The only project module is Bond.lean. It imports mathlib modules only. A clean compilation with no pre-existing object for this module finished with exit code 0. The checked source was copied into this package without editing. The build used the installed dependency cache, Lean 4.19.0 and mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. No dependencies were fetched. The portable Lake configuration uses that same revision.

The local single-slot wrapper invoked the following compiler command with the existing packages on LEAN_PATH.

```sh
lean -j1 Bond.lean -o Bond.olean
```

For replication with Lake see README.md. A fresh network installation was not performed.

## Kernel checks

Each command at the end of the source printed exactly the dependency list `[propext, Classical.choice, Quot.sound]` for its theorem. The namespace is Bond throughout.

| Theorem | Statement checked |
| --- | --- |
| spectralTest | Equivalence between spectral reality and the three polynomial inequalities |
| domain | Equivalence between spectral reality and the affine witness or diagonal test |
| higher | Existence of a Jordan chain of length three exactly at zero with t² = γ² = 2, existence of length four there and exclusion of length five |
| low | Reality for all 0 ≤ y ≤ x ≤ 1 + √2/2 |
| bound | Necessity of y ≤ x |
| twoParts | Both closed components with their strict endpoint orders and the singleton limit |
| onePart | A single closed initial interval for x > 2 |
| reentry | Exact parameter window for recovery below y = x |
| recovery | Exact parameter window allowing recovery at y = x |
| bondMonotone | Persistence down to x = y in the fixed-gain section |

The definitions Eig and RealSpectrum use the six rows of the complex operator. Three, Four and Five require successive preimages of a nonzero eigenvector. The proof uses transpose symmetry and explicit polynomial vectors to check the Jordan chain obstruction and construction. The section results concern Region in squared parameters. The theorem domain identifies this set with the spectrum condition for all positive real hoppings and all real gains.

The article also describes the determinant calculation and second-order blocks. The formalization derives the spectral test directly and does not assert a separate determinant identity or a classification theorem for order two. No numerical input, custom axioms or proof placeholders are used.
