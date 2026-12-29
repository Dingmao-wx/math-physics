# Verification record

## Environment and procedure

The clean check used Lean 4.19.0 with mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. This revision matches the supplied manifest. The only local proof module was copied into a clean directory without a local compiled object. The single-worker runner supplied the existing compiled dependencies through the Lean search path and invoked

```sh
lean -j1 Bridge.lean -o Bridge.olean
```

The process exited with status zero. The distributed source is the checked file. Only the project module was rebuilt. The Lake commands in the README are the portable reproduction procedure.

## Formal scope

- `V m` has two centers and two indexed sets of leaves. `lap` specifies the normalized entries directly. `PST` requires positive time and equality of the evolved center vector to a unit scalar times the other center vector.
- `evolve` derives the eigenvector action of the matrix exponential from its convergent series. The four eigenvectors, center expansions and transpose symmetry are proved in the file.
- `real_times` gives the odd-integer phase equations for arbitrary positive weights. For coprime positive inputs the complete transfer schedule and first time are proved using the gcd. `First` includes attainment and the lower bound on all transfer times.
- `dyadic` takes the decomposition of the input as $m=2^e d$ with $d$ odd. Its conclusion is the equivalence with $p=2^{e+1}u$ for odd $u$. The gcd form works without a supplied decomposition.
- `G` uses a finite maximum over divisors coprime to the denominator. The extremal results include existence, uniqueness, least feasible numerator and simultaneous unboundedness of the weight and first transfer time.

The algebraic rearrangement excluding irrational bridges, the example and literature discussion appear in the paper. The formal real-weight theorem stops at the equivalent integer equations. The verification concerns positive leaf counts.

## Kernel dependencies

Each of the following ten declarations reported exactly `[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| Result | Checked declarations in Bridge |
| --- | --- |
| Phase reduction | `pst_phases`, `real_times` |
| Schedule and first time | `classification`, `earliest` |
| Valuation and least weight | `dyadic`, `least_weight` |
| Minimum and equality | `optimum`, `sharp_bound` |
| Joint unboundedness | `family`, `unbounded` |

The source contains no proof placeholders or project-specific axioms. The PDF was built twice with pdfLaTeX, visually inspected on all four pages, and checked for an empty author field and no attachments.
