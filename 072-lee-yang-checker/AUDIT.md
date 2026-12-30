# Verification record

## What was checked

The main result is `LY.checkerTriple` in Checker.lean. Its only input hypotheses are positive real couplings and a nonzero normalized tuple of three digits in Fin 9. It produces first zeros of both real partition sums and proves the strict order. The predicate `First` includes nonvanishing at every earlier positive field.

The convention is a spanning-tree voltage description, as derived in Section 2. Matrices differing by column permutations are represented by relabeling. Label 0 anchors the first column. For each other label 3i+j the shifts on (C,A,B) are (0,i,j). The final two labels carry an extra 9 so their distinguished neighbor is B. These tags remain attached under sorting. The symmetry that swaps A and B also flips the tag.

The partition sums are defined by pairing opposite spin configurations and summing the column choices recursively. The kernel proof starts from these definitions. The elementary correspondence to abstract graph covers and the usual complex exponential sum is given in the paper. No analytic Lee–Yang theorem or unproved claim about the signs of a certificate is assumed. The all-zero tuple, the transfer matrix interpretation and the supplementary counts are handled in the article.

## Build and trust boundary

A clean serial compilation on 2026-12-30 used Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. No project object files were present at the start. With the current directory, mathlib and its transitive build directories on LEAN_PATH, the compiler calls were equivalent to the following.

```sh
set -e
for m in CrossCore CrossModel CrossBlock1 CrossBlock2 CrossBlock3 CrossBlock4 CrossBlock5 CrossBlock6 Checker
do
  lean -j1 "$m.lean" -o "$m.olean"
done
```

All nine modules passed. The concluding `#print axioms` output was

```text
'LY.checkerTriple' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The finite checks use `decide +kernel`. Raw coefficients are packed in radix 2^60. After extraction the signed encoding uses radix 2^352 with row stride 66. The size and exponent bounds are verified in Lean. The sign argument is in `Lin.sign`, the pseudo-remainder identity in `rem_eq`, and the passage to a negative value or a shared root with negative polynomial derivative in `checkAt_ok`. The integer in `findIdx` stores candidate witnesses. The theorem `total` checks every witness and `preserved` verifies invariance.

The core proof framework was adapted from a single distinguished row calculation. The column-dependent weights, base coefficients, tagged symmetries and lift checks here use the alternating matrix. The release includes a portable Lake configuration. The audited build used existing dependencies directly, without a fresh dependency download.
