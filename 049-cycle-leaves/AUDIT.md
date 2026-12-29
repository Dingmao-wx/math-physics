# Verification record

The proof consists of one local module, CycleLeaves.lean. It imports selected mathlib modules and uses no generated proof data.

## Kernel checks

The verification environment supplied Lean 4.19.0 and mathlib v4.19.0. The package pins mathlib to c44e0c8ee63ca166450922a373c7409c5d26b00b. The clean check moved the previous local object out of the module path and ran the equivalent of the following command with the prebuilt dependencies on LEAN_PATH.

```sh
lean -j1 CycleLeaves.lean -o CycleLeaves.olean
```

The compiler exited successfully with no warnings. The three final axiom queries returned the following output.

```text
'TwoLeaves.noPST' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoLeaves.noPGST' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoLeaves.oddPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Reproduction via Lake is described in the README. No fresh dependency download or rebuild of mathlib was used for the audit.

## Statements and conventions

- `noPST` excludes perfect transfer for all cycle lengths at least three.
- `noPGST` excludes pretty good transfer at those lengths whose residue modulo four is nonzero.
- `oddPrime` gives the requested odd prime specialization.
- `count_eq` checks the indexing convention for cycle length.

The file defines the full vertex set by layers and side labels. It specifies twice the normalized adjacency directly by blocks in `twiceAdj`. The paper checks the block weights against the usual degree formula and explains how the labels give the cycle with two leaves. The formal predicates use the power series for the walk after removal of the global phase and test it on every real vertex function. These are the definitions in the formal statements. The paper explains their equivalence to the usual matrix conventions. There is no separate Lean translation theorem from a graph library or a matrix-exponential API.

The formal argument proves the lift and leaf difference equations, evaluates the power series on these modes, proves visibility of the entire folded spectrum, and obtains the exact and limiting phase conditions. It computes the first and second moments by orthogonal diagonalization and direct counting, then derives the contradictions by taking phase products or using integral parity. No spectral, transfer or arithmetic criterion is supplied as an extra hypothesis.
