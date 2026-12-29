# Verification record

## Scope

The only proof module is `Wheels.lean`. It starts with a vertex function, the scaled row action and the time-dependent power series for the hub entry. It proves the block recurrence, the irrational gap, convergence of this series to the two-block formula, approximation on the integer grid and strict inequality at every positive time. The statements use amplitude modulus, so taking the square gives the equivalent probability formulation.

The input of `classification` is a neighbor enumeration indexed by side, rim vertex and position. Its only numerical assumptions are positive order and positive internal degree. The graph application enumerates each internal neighbor once. The cycle instance uses addition and subtraction in `Fin m`. No spectral reduction, density condition, root existence or transfer criterion is assumed.

## Rebuild

The proof was checked with Lean 4.19.0 and the prebuilt mathlib dependency at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The final check ran the compiler on the source with a fresh output directory and the pinned libraries on the search path. The effective command was

```sh
lean -j1 Wheels.lean -o build/Wheels.olean
```

Exit status was zero, with no warnings. The two final `#print axioms` commands produced

```text
'Wheels.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wheels.wheel_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There are no local axioms, proof placeholders or native evaluation shortcuts. The Lake configuration is supplied for portability. A separate network installation of dependencies was not performed.

## Interpretation

The article uses a pigeonhole proof of half-turn approximation and a rational-root argument. Lean uses density of a subgroup of the reals and the irrationality test for square roots of integers. Both arguments identify the same two frequencies. The proof concerns continuous-time transfer between the two hubs. It does not classify other vertex pairs, unequal degrees or general irregular attachments.
