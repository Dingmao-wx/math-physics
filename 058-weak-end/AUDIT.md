# Verification record

The single source module was checked with Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. It was rebuilt in an empty module directory containing only the source, with compiled dependencies on the Lean search path. The compiler invocation after scheduling was

```sh
lean -j1 WeakEnds.lean -o WeakEnds.olean
```

No local object files are distributed. The source contains six `#print axioms` commands. All six outputs were exactly `[propext, Classical.choice, Quot.sound]`.

| Declaration in namespace Weak | Content |
| --- | --- |
| evenLaw | Even path, explicit profile, first peak, time and height bounds |
| oddLaw | Odd path, existence of ordered real roots, profile, first peak and bounds |
| finite_window | Uniform error with explicit constants independent of inverse gaps |
| evenLoss | Quadratic loss near the even maximum |
| oddLoss | Quadratic loss with the smaller gap fraction in the radius and coefficient |
| suppression | Detuning estimate at every scaled time |

## Input convention

The input is a finite real spectral representation. The vectors in `Ends` are site coordinates in that representation. The two path predicates impose their orthonormality and the nearest-neighbor component equations for energies w in units of g. They allow unused orthogonal dimensions. The label D extends the B sites to represent boundary terms. Numbering starts at zero. The even index m gives 2m+2 sites. The odd index k gives 2k+3 sites, so m = k+1 in the paper. A diagonal change of site signs gives the displayed internal edge signs. The transfer probability is the squared modulus of the spectral sum W.

The effective equations, test vectors, spectral roots and estimates are proved from these inputs. The predicate `Result` packages the scaled phase rate, first-lobe monotonicity and peak value, profile estimate, arbitrary-time bound, and earliest maximizer with a finite radius test. Its time variable is τ and its phase variable is x. The scan is over nonnegative time. The suppression result allows all real times. In `finite_window`, a and b denote the two couplings to the effective middle site, and d the direct coupling. The products ad and bd vanish by construction for both laws.

The formal proof uses the scalar estimate of Section 5. The standard passage to a real orthogonal eigenbasis, the sharper operator constant in Section 1, asymptotic corollaries and the length converse are supplied in the paper. The verification was run against the pinned local dependencies without fetching a fresh dependency tree.
