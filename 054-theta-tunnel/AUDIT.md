# Verification record

## Mathematical scope

The model uses unit edges with multiplicity. The three fields of `Theta.Graph` are K and the two excess lengths. The branch with excess zero is always present. No ordering of the other two is required.

* `Path` imposes both endpoint values and the adjacency recurrence at every interior vertex. `Eigen` includes the two endpoint rows with the potential and requires a nonzero coordinate on the graph. The auxiliary sequences are read only at actual sites.
* `reduce` takes symmetric and antisymmetric combinations. `barrier` and `Mode.unique` use a maximum principle. `root_exists`, `Root.profile` and `Root.eigen` prove existence and check the reconstructed vectors.
* `J` bounds each of three coefficients and an explicit cubic remainder. `Root.tail` controls the long power. `Root.branch` gives the signed branch expansion. `gap` averages the signs.
* `Theta.tunnel` provides the two distinct energies, excludes all other energies above two and proves both normalized error bounds. The absolute constants are `M` and `invB M`. The sufficient threshold is `max 32 (6*M)`. These proof constants are deliberately conservative. `A, L, C, Loss` denote the paper's a, b, c and L.
* `firstPeak` proves the first maximum for the cosine expression with arbitrary positive weights. `linear_zero`, `cancel`, `exactPair`, `exactTriple` and `specialGaps` verify the coefficient tests and exact gaps. The paper also explains simplicity by dimension, derives the weights from the spectral theorem, estimates the residual signal and changes variables for fixed K. Those additional arguments are outside the formal claims.

## Checks

A clean build used Lean 4.19.0, one CPU thread and an existing mathlib v4.19.0 environment. The source imports only mathlib. There was no previous object file in the clean directory. The compiler command inside the low-priority build wrapper was `lean -j1 Tunnel.lean -o Tunnel.olean`. Only style warnings about redundant tactic steps were reported. The Lake package is supplied for portability. Local checks used the compiler directly with the package search path set.

All seven printed axiom lists for `tunnel`, `firstPeak`, `specialGaps`, `linear_zero`, `cancel`, `exactPair` and `exactTriple` contained only `propext`, `Classical.choice` and `Quot.sound`. The version query in the source reports compiler metadata only. No external calculation is used to establish a theorem.

The paper compares the estimate with distance laws, one-chain boundary fields and graph readout bounds. No priority claim is made.
