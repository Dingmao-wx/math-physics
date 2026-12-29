# Verification record

Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned in the project files. The single project module was checked from source with prebuilt dependencies, no prior project object file and one compiler thread. The effective compiler command was `lean -j1 Rings.lean -o Rings.olean` with dependency paths supplied by the build environment. It exited with code 0. A style linter suggested replacing one tactic sequence on line 395 with a simpler sequence. There were no proof errors. A separate Lake dependency build was not run.

The following output came from the four axiom checks in the source.

```text
'Rings.doubleRing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rings.reentry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rings.angular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rings.small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

The potential is defined by two angular integrals with the uniform mass normalization. The parameter s denotes b². The predicate Circle requires positive radius and zero radial derivative. The theorem derivative computes the derivative everywhere under the parameter assumptions. The change of variables and its inverse on the admissible interval are proved in circle_iff and liftHit.

- doubleRing excludes four strictly ordered critical radii and characterizes the existence of three by a test on two roots of a quartic and three strict comparisons.
- reentry proves the existence of three ordered radii at the two outer sample values of s and uniqueness at the middle one. The upper bound gives exact counts.
- small quantifies over every positive mass ratio and every radius ratio greater than one.
- angular proves the integral identity by a differentiable antiderivative.

The identification of radial zeros with circles in the plane, the general counting rule at equality and the topological consequence of reentry are explained in the manuscript. The Lean claims concern distinct radii and do not require an assumption on multiplicities.

