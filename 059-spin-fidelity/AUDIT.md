# Verification notes

## Environment and commands

Lean 4.19.0 (commit 6caaee842e94), mathlib v4.19.0 pinned at c44e0c8ee63ca166450922a373c7409c5d26b00b. The single project module was compiled from source with no project object file present, using the available prebuilt dependency search path. The compiler invocation was `lean -j1 Chain.lean -o Chain.olean`. The clean run exited successfully without diagnostics other than the requested axiom reports. The portable Lake files specify the same dependencies. A separate network-based Lake bootstrap was not run.

## Statements

- `phase_test` proves the integer phase test for the actual exponential. `necessary` and `sufficient` prove the two directions.
- `physical` and `coordinates` give the norm identity and inverse parametrization for arbitrary real diagonal directions.
- `uniform` controls the joint readout and diagonal error uniformly. `sharp` gives both the quadratic upper bound and attainment.
- `optimalTime` proves the two inequalities in `LocalCoefficient` for any nonzero perfect coupling and any perfect time. They bound both orders of local optimization from opposite sides with arbitrary coefficient tolerance.
- `chain_theorem` uses only the definition of first perfect transfer as hypothesis. It identifies the coefficient and separates all other weights by the threshold 2/3. `winner` proves first transfer and the exact value for either minimizing sign. `attained` supplies a positive witness.

The eleven axiom reports all gave `[propext, Classical.choice, Quot.sound]`. No placeholder, additional axiom or native decision procedure is used. The fourth-order refinement, reduced rational parametrization, explicit maximizing vector and stronger numerical separation in the paper are analytic corollaries outside the formal claims.

The four-page paper was compiled twice with pdfLaTeX and checked for layout and identifying metadata. It has an empty author field and no attachments.
