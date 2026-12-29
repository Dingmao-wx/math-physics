# Verification record

## Kernel check

The development has one module. It imports mathlib directly and requires
no generated files from this project. Lean 4.19.0 (commit 6caaee842e94)
checked the source in a clean directory with no pre-existing object for
this module. The environment supplied prebuilt mathlib at
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The package and manifest
pin this revision.

The local scheduler ran the following compiler command with the existing
library path and one thread. The exit code was zero.

```sh
lean -j1 SoftTriangle.lean -o SoftTriangle.olean
```

All eight `#print axioms` queries returned exactly
`[propext, Classical.choice, Quot.sound]`. No additional axioms, proof
placeholders or external decision procedures are required. The compiler
also printed five optional suggestions to use `ring_nf`.

| Declaration in namespace Soft | What the statement checks |
| --- | --- |
| `cover` | Every Cartesian point has a representative in the closed sector with the same potential. |
| `critical_iff` | For positive radius, the two actual chart derivatives vanish precisely on the indicated rays at profile roots. |
| `pairAt` | Two roots below the fold, with their order, signs and level inequalities, given a proved crest. |
| `diagram` | The full orbit classification, including the origin, the two branches, the fold and the empty region above it. |
| `upper_increases` | Strict increase of the upper squared threshold with k. |
| `four` | Coexistence of a central mode and a noncentral mode orbit in normalized variables. |
| `unique_mode_orbit` | Exactly one noncentral mode representative below the upper transition. |
| `exact_interval` | The diagram and the open coexistence interval in the original parameters p, b and R. |

## Scope

The proof works in a fundamental sector. The Cartesian coordinate pair
(x,y) represents physical coordinates (x,√3 y). The endpoints of the
angular coordinate represent opposite **signed** axial radii after using
the triangle symmetries. The Lean predicate `Critical` is defined by the
radial and angular derivatives of the explicit sum. The origin is checked
for all directions. For a noncentral mode, `Mode` includes a strict
neighborhood inequality in the sector. The Hessian is not an input to
the classification. The formal saddle tests use radial inequalities
together with strict angular ordering.

Section 6 of the paper explains the smooth change of coordinates away
from zero, reflection across sector boundaries and the translation of
each axial representative into three distinct planar points. The code
states the classification by representatives, without a separate
cardinality theorem or a Cartesian Fréchet derivative statement.
Section 3's derivative orders and bound on the maximizer, the detailed
width and limit laws, and the global equal-height transition have
analytic proofs in the paper. The formal exponent dependence consists
of the exact interval and strict increase of the upper squared boundary.

## Reproduction scope

The clean check used the local prebuilt dependencies and the compiler
directly. The portable Lake files describe the corresponding dependency
graph. A new network checkout was not used in this audit.
