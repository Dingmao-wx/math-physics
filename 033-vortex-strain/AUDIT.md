# Verification record

## Environment

Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The manifest records transitive dependencies. The local check used the existing prebuilt dependency libraries, one Lean thread and a fresh output path. No prior project module was imported.

The clean compiler invocation, with Lean on the executable path and the dependency libraries on LEAN_PATH, was equivalent to

```sh
mkdir -p build
lean -j1 Strain.lean -o build/Strain.olean
```

The module compiled with exit status zero. The Lake instructions in the README are the portable build route. The check used the compiler directly and did not fetch packages into a fresh Lake checkout.

## Kernel dependencies

The four print commands at the end of the source reported

```text
'Strain.splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strain.Branch.positions' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strain.onlyCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Strain.Cap.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No custom axioms, omitted proofs or native evaluation are used.

## Scope

The formal input is the logarithmic stream function in the local radial and angular coordinates of the paper. The two angular charts have u = 2 cos θ given by −2+w² and 1+w. Both partial derivatives are calculated from that function. The reduction proves a local equivalence of the full pair of equations to the unique angular graph and a scalar level condition.

The formal results give the critical polynomial and its distinguished root, curvature, threshold and radius derivatives, ordering, strict concavity, and the complete per-chart level counts. They include exact displacement identities with analytic coefficients evaluated at the fold or at an intermediate radius. The main existence theorem supplies the hypotheses of the branch displacement theorem.

Physical normalization, the trigonometric identification of the charts, the exclusion of vertex-ray degeneracies, summing over the reflected copies, the conversion to angular and radial big-O estimates, the Hamiltonian types and the extension to arbitrary orientation are proved in the text. The counts are local. No claim concerns the dynamics of freely moving vortex sources under strain.

