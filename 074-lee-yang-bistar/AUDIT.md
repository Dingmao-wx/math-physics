# Verification record

## Build

A fresh directory containing only the single project source was used with Lean 4.19.0, mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its prebuilt dependencies. The effective command was `lean -j1 Bistar.lean -o Bistar.olean`. The compiler returned zero without warnings. The release source was copied from this clean compilation. The Lake project pins the matching revision for reproduction. No dependency download or full Lake rebuild was used for this audit.

## Scope

The partition function is defined by a real sum over reversal pairs. With the first hub up there are two bridge cases, contributing initial field angles 2t and 0. A leaf aligned or opposed to its hub receives the corresponding positive Boltzmann weight and signed field increment. The factor 2 accounts for reversal. The identification with the complex exponential convention is explained in the paper. No general graph encoding or Lee–Yang circle theorem is required.

The reduction to two cosines, positivity before the first root, strict ordering, equality classification, existence and uniqueness of the limiting roots, and positive two-sequence gap limit are proved in the file. In particular, the hypotheses on the implicit constants in `asymptotics` are exactly the defining scalar equations with root intervals. Existence and uniqueness are separate proved theorems. The proof uses the derivative of the effective phase and the continuous divided difference of sine. The uniform bounds by subsequence compactness and the transfer examples are paper corollaries.

## Kernel dependencies

Each of the following eleven declarations was checked with `#print axioms` in namespace `Bistar`. Every output listed exactly `[propext, Classical.choice, Quot.sound]`.

- `existence`, `ordering`, `same_split`
- `Model.limit_exists`, `Model.anti`, `Model.unique`, `Model.limit_order`, `Model.endpoints`
- `Model.Series.field_limit`, `asymptotics`, `Model.coincident`

## Paper and attribution

The manuscript was compiled twice using pdfLaTeX. Four pages were rendered and checked. The author field is empty. The two references identify the pendant-leaf and interaction-variation results used for context. No novelty claim is made for the equal-leaf reduction. The comparison under redistribution and the normalized gap for coalescing proportions are the focus of this note.
