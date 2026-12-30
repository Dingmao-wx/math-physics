# Verification record

## Build

The direct build used the Lean 4.19.0 toolchain and existing compiled mathlib modules at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Both the project and the mathlib checkout specify Lean 4.19.0. The supplied manifest pins transitive dependencies. No dependency sources or binaries are bundled.

The final verification started in a directory containing only copies of the two Lean sources. Prior project object files were moved outside the compiler search path. With the project directory and prebuilt dependency libraries on the module path, these single-threaded commands both exited successfully.

```sh
lean -j1 Tunnel.lean -o Tunnel.olean
lean -j1 Walk.lean -o Walk.olean
```

The local build used the direct compiler under a serial resource wrapper. The Lake configuration is supplied for independent builds. A network-based fresh Lake installation was not run.

## Dependency audit

The clean build printed the following reports.

```text
'Tunnel.clique_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.graph_signal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.odd_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tunnel.two_leaves' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope

* `action` specifies the real adjacency action on all clique coordinates and the two leaves. `transfer` uses its powers in the exponential series. `fidelity` takes the supremum of squared norms over all real times.
* `intertwine`, `walk` and `graph_signal` justify the reduction and the spectral expansion from this action. `exists_spectrum` constructs the ordered roots. The end theorem takes only a finite vertex type, distinct attachment indices, the lower bound on Q and an arbitrary mismatch.
* `two_leaves` gives the maximum-amplitude and uniform modulus bounds with error 10/R. It also proves the finite inequalities controlling the window in terms of X, with the two-sided bounds on the mass and the phase factor given in the statement. `clique_transfer`, `realization` and `residues` give the auxiliary three-mode coupling and partial fraction formulas.
* The formal phase factor is the supremum of the absolute sampled sine. `full` uses the absence of an integer relation. `balanced` and `odd_case` use the lattice witness for the reciprocal denominator, available by the integer Bézout identity for a reduced fraction.
* The tighter constant 6, asymptotic corollaries, convergence on bounded rescaled times and two example sequences are proved in the paper. Their separate limit statements are outside the kernel audit.

The proof uses no project axioms, placeholders or native decision procedures.
