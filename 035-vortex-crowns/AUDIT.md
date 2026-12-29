# Verification record

## Statement and boundary

In Crowns.lean the theorem `Crowns.rotation` characterizes the site velocity equations. Theorem `Crowns.classification` combines them with imaginary reduced spectrum and gives the polynomial criterion. Theorem `Crowns.interval_classification` gives the two stable ranges and the rational enclosure of the threshold. The circulation and radius assumptions are explicit. The phase identities have a witness in `Crowns.has_phases`.

The inputs are the normalized point-vortex rotation sums and the complexified variational equations at each site, expressed on the translation, rotation and scale slice in Section 4. The unknown frequency equals i times the spectral parameter. Stability requires every frequency of a nonzero solution to be real, including zero. Interpolation is invertible. The sums, modal equations, stability implication, unstable eigenvector and real polynomial signs are proved in the file.

The passage from the physical ODE to these site equations and the identification of the symmetry directions are explained in the paper. The kernel does not verify the ODE differentiation, Jordan multiplicities, boundedness corollary or any nonlinear assertion.

## Build and trust

Lean 4.19.0, release commit `6caaee842e94`. Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The manifest pins the transitive dependencies. The single local module was compiled from source to an empty build directory with the matching prebuilt dependency libraries on the Lean search path.

```sh
lean -j1 Crowns.lean -o build/Crowns.olean
```

Exit status was zero. The seven `#print axioms` queries below each reported the same set, `[propext, Classical.choice, Quot.sound]`.

- `Crowns.interval_classification`
- `Crowns.has_phases`
- `Crowns.reversal`
- `Crowns.rotation`
- `Crowns.classification`
- `Crowns.interpolate_values`
- `Crowns.reconstruct`

No local axioms, proof placeholders or native decision procedures are used. The portable Lake commands are in the README. The source check used the existing dependency installation, without a fresh online dependency build.
