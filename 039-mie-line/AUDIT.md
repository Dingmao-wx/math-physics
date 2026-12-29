# Verification record

The single source module was checked from a clean project build directory
using Lean 4.19.0, release commit `6caaee842e94`, and the prebuilt mathlib
environment for revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The check used the compiler directly with the dependency search path set.
The portable Lake configuration is supplied for reproduction.
No project object file or other project module was required as input.

```sh
lean -j1 MieLine.lean -o build/MieLine.olean
```

The compiler returned success with no warnings. The five
`#print axioms` commands each returned exactly
`[propext, Classical.choice, Quot.sound]`.

| Declaration in namespace Mie | Conclusion |
| --- | --- |
| generalMie | For q,k positive, the unique ordered equilibrium has symmetric gaps. Its transverse form has the stated positive-coefficient representation. |
| mieFour | For p positive, the original potential has a unique centered pair with b/a greater than three and the stated transverse form. |
| uniqueRatio | Exactly one ratio is realized. |
| mieInertia | An invertible real linear change of four coordinates makes the actual second derivative equal to minus two positive multiples of independent squares. |
| signForm | The three-square representation is strictly negative away from zero slope differences. |

## Statement and proof boundaries

The energy is defined along arbitrary straight variations by actual Euclidean
pair distances. Stationarity quantifies over all six adjacent differences.
Any triple of differences is realized by cumulative sums, independently
in the two coordinate directions. The first derivative is proved in
`first` and the equivalence with the three balance equations in `stat_iff`.
The function `second` computes a transverse second derivative using
`HasDerivAt` of the derivative. The six terms are combined in `hessian`.
The proof of `mieInertia` uses a linear equivalence on four real coordinates.
Thus the inertia is certified by congruence, with no spectral approximation.

The existence proof uses an intermediate value argument. Uniqueness uses
convexity of the power q+1 and strict monotonicity of two scalar functions.
The source contains no added axioms, proof placeholders or native evaluation
steps. The statements apply to positive exponents and positive gaps only.
The additional one-dimensional minimization observation, the upper ratio
estimate and the effect of limiting the allowed perturbations to mirror
symmetry are discussed analytically in the paper.

