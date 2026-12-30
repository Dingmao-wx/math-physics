# Sharp decay of state transfer between two leaves with large equal potentials

[Article](moments.pdf) · [LaTeX](moments.tex) · [Lean proof](Main.lean) · [Verification record](AUDIT.md)

Let $B$ be the adjacency matrix after deleting the two leaves. Let $m$ be the first unequal closed-walk moment of their attachment vertices, $\Delta$ its difference, and $\ell$ their distance in the interior tree. The potential at both leaves is $Q$. Write $P$ for the supremum of the transfer probability over nonnegative time.

| Condition | As $Q$ tends to positive infinity |
| --- | --- |
| $m>\ell$, including equality of all moments | $P\to 1$ |
| $m=\ell$ | $P\to 4/(4+\Delta^2)$ |
| $m+1=\ell$ | $Q^2P\to 4/\Delta^2$ |
| $m+2\le\ell$ | $P=\Theta(Q^{-4})$ |

The single-edge case has probability supremum one. The qualitative split is known from the tunneling literature. The last two rows quantify the zero-limit regime. The article also proves a lower bound for a fixed observation interval.

## Reproduction

The project uses Lean 4.19.0 and a pinned mathlib revision. Run the following in this directory in an environment with Lean and the pinned dependencies available. Lake may need network access on a fresh machine.

```sh
lake build
lake env lean -j1 Main.lean
```

The second command prints the axiom dependencies of the four principal declarations. The article uses standard TeX Live packages.

```sh
pdflatex -no-shell-escape -halt-on-error moments.tex
pdflatex -no-shell-escape -halt-on-error moments.tex
```
