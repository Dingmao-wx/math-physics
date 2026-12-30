# Verification record

## Environment and checks

- Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- A clean directory contained only `Main.lean` before verification. The file imports only mathlib modules. With the pinned dependency libraries on the Lean search path, the single-slot runner invoked `lean -j1 Main.lean -o Main.olean`. Exit status was zero with no warnings.
- The portable Lake configuration uses the same version and revision. The audit used the prebuilt dependency libraries directly. No clean network installation was tested.
- The file contains no proof holes, new axioms, unsafe declarations or native decision procedures. The terminal axiom reports were as follows.

```text
'Wells.treeLimits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wells.treePerfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wells.Pair.halfLine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wells.edge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

- `Wells.leaves` takes an interior graph and two attachment sites. `Pair.H` adds the two pendant sites, unit couplings and equal potentials. The attachment sites may coincide. The relevant distance in the formal statement is the interior distance, two less than the leaf distance.
- The evolution entry is defined by the spectral sum using mathlib's orthonormal eigenbasis of the real symmetric Hamiltonian. `Pair.halfLine` proves the least-upper-bound characterization for squared modulus on the nonnegative time axis. The edge theorem starts from the explicit symmetric and antisymmetric spectral formula for a single edge.
- `treeOrder` proves the cross moments from distance and uniqueness of paths. `treeLimits` uses equality of the diagonal moments before the interior distance in its first clause. Its second clause assumes a first nonzero difference strictly earlier. It proves the zero limit, the inverse-square coefficient for a gap of one, and two-sided positive order bounds for a gap of at least two. `treePerfect` covers equality through the interior distance.
- The finite recurrence and compactness argument prove the spectral estimates internally. The formal proof of the lower bound uses temporal averaging and differentiation of a finite sum. The article's separate polynomial argument, full-tree generating-function comparison and fixed-interval refinement are outside the formal claims.
