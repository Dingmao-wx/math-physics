# Perfect state transfer across a weighted double star

[Paper](main.pdf) · [TeX source](main.tex) · [Lean proof](Bridge.lean) · [Verification record](AUDIT.md)

Two centers with $m\ge 1$ unit-weight leaves each are joined by a bridge of weight $p/q>0$ in lowest terms. The walk uses the weighted normalized Laplacian and positive time.

Perfect transfer occurs exactly when $\nu_2(p)=\nu_2(m)+1$. All transfer times are odd multiples of $\pi(mq+p)/(2\gcd(m,p))$. For each odd denominator $q$, let $G$ be the largest divisor of $m$ coprime to $q$. The unique fastest bridge is $2G/q$. The lightest admissible bridge is $2^{\nu_2(m)+1}/q$. Neither the first time nor the weight has a finite maximum.

## Reproduce the results

Use Lean 4.19.0 with the mathlib revision in the checked-in Lake manifest. From this directory, with the pinned dependencies available, run

```sh
lake build Bridge
lake env lean Bridge.lean
```

The second command displays the ten axiom reports at the end of the source. The proof uses one project module. All theorem names belong to the namespace `Bridge`.

The manuscript uses pdfLaTeX and an inline bibliography. Compile twice for cross-references.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

The proof and manuscript require no simulation data.
