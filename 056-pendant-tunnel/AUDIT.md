# Verification record

The single module Pendant.lean was checked from source in a clean build directory, using the installed Lean 4.19.0 toolchain and mathlib v4.19.0. The accompanying lock pins mathlib to c44e0c8ee63ca166450922a373c7409c5d26b00b. The check used the prebuilt dependency search path and the equivalent of the following command.

```sh
lean -j1 Pendant.lean -o Pendant.olean
```

The process exited with code 0. The source contains no proof placeholders or added axioms. Each of the six final declarations reported only propext, Classical.choice and Quot.sound.

| Declaration in namespace Pendant | Statement checked |
| --- | --- |
| uniform | Exactly two distinct high modes and the uniform probability estimate |
| peak | Absolute error bound for the supremum over nonnegative times |
| moving | Vanishing error along arbitrary positive short arms and nonnegative arm differences |
| limit | Limit for each fixed tree |
| full_iff | Eventual arm difference at most one is necessary and sufficient for unit limiting transfer |
| classification | Convergence to any real number is equivalent to eventual equality of the level to that number |

## Scope

The graph is numbered from a nearer endpoint. The short arm a is positive, the difference k is nonnegative, and the path has 2a+k edges. The leaf has index d+1 in the matrix. The recurrence uses a separate ghost indexing convention. The definitions adj, pot and ham specify all matrix entries. The eigenvalues and eigenvectors are taken from mathlib's Hermitian spectral theory. The amplitude is defined directly by spectral functional calculus with complex phases, and fidelity uses a real supremum. No extra spectral, gap or localization hypothesis is used in the six final results.

The paper explains the relabeling convention, the equivalent matrix exponential notation and the sine form of the phase difference. These notational identifications and the literature discussion are outside the formal statements. The estimates concern adjacency dynamics. They do not assert a uniform waiting time or perfect transfer at a fixed field.

The source was checked with the installed dependency tree. The portable Lake files specify how to reproduce that environment. A second dependency checkout was not performed.
