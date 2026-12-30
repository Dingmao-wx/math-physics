# Verification record

The sole local module is Dilute.lean. It imports only mathlib modules. The pinned toolchain is Lean 4.19.0 with mathlib revision c44e0c8ee63ca166450922a373c7409c5d26b00b. The clean check used the existing compiled dependencies on LEAN_PATH and a single worker with no prior Dilute.olean. The command executed by the scheduler was `lean -j1 Dilute.lean -o Dilute.olean`. It exited successfully. Lake reproduction instructions are in the README.

All five declarations printed the same axiom list, `[propext, Classical.choice, Quot.sound]`.

| Declaration | Content |
| --- | --- |
| Dilute.physical | Preservation of exactly five ordered real solutions under the change of variables |
| Dilute.count | Exact stationary-point criterion for scaled roots |
| Dilute.uniform | One-sided uniform finite field error at every physical positive stationary parameter |
| Dilute.twoBranches | Existence of the ordered triple when needed, the open interval between selected heights and uniform approximation |
| Dilute.endpoints | Necessary and sufficient-side bounds on the weight projection, with an explicit witness field for the inner inclusion |

The projection bounds are separate inclusions. They resolve the leading displacement at each endpoint. The paper proves more precise locations, the fixed-weight inversion and cusp asymptotics in Sections 3–5 by analysis. These refinements are outside the axiom reports.

All conventions, parameter ranges and proof correspondences are given in the paper. No experimental input is required.
