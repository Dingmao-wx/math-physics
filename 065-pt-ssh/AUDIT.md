# Verification scope

A fresh compilation of PtSSH.lean against Lean 4.19.0 and mathlib v4.19.0 used the existing dependency build and a single Lean thread. The compiler invocation was equivalent to `lean -j1 PtSSH.lean -o PtSSH.olean` with mathlib on the search path. The source has no project-local imports. The portable manifest pins mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. A separate network-based Lake installation was not performed.

| Result in namespace SSH | Checked statement |
| --- | --- |
| siteMode_iff | Equivalence of the normalized two-site equations with the propagated boundary residual |
| zeroMode | Zero energy exactly when the squared strength equals the square of t^m |
| bounds, exactWeak | Two-sided threshold bounds and equality for 0 < t ≤ 1 |
| strong | The quadratic inequality implies a finite-length upper bound |
| weakWindow, strongWindow | Explicit finite-size errors for the two signs of a |
| windowLimit, siteWindow | Limits in the cell and site conventions |
| early | An eight-site example where the zero-mode strength exceeds the threshold |

All ten `#print axioms` reports contain only `propext`, `Classical.choice` and `Quot.sound`. No project axioms or proof placeholders are used.

The mode definition uses the two boundary equations with the first amplitude fixed to one. The paper explains this normalization by propagation along nonzero bonds. There is no separate matrix-library encoding. The threshold uses a real infimum over strengths with a nonreal energy. Nonemptiness follows from the proof of `beyond`. The proof of `strong` constructs a broken-spectrum witness at the displayed trial value. The final optional parameter choice in the paper is an algebraic corollary of the finite-length bound.

The literature comparison concerns the simultaneous limit and its explicit error on the strong-bond side. No priority claim is made for the polynomial, the zero mode, or the fixed-parameter phase diagram.
