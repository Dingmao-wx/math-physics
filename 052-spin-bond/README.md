# Compensating a single end bond in a spin chain

[Paper](bond.pdf) · [LaTeX source](bond.tex) · [Verification record](AUDIT.md)

Consider a path on $n\ge5$ vertices with hopping $b>0$ on the first edge and $1$ elsewhere. The diagonal entries at the two ends are $Q+\delta$ and $Q$. The other diagonal entries vanish. Transfer probability is the squared modulus of the endpoint entry of $\exp(-itH)$.

For fixed $b$, there are readout times with transfer probability tending to one as $Q\to+\infty$ exactly when

$$
Q^{n-2}\left(\delta-\frac{1-b^2}{Q}\right)\longrightarrow0 .
$$

If this scaled residual converges to $2ba$ for finite $a$, the first principal peak has limiting height $1/(1+a^2)$ and time asymptotic to $\pi Q^{n-2}/(2b\sqrt{1+a^2})$. The peak is the earliest maximizer on the first lobe defined in Section 2 of the paper.

The estimates allow the length to vary. Section 5 gives the corrected field when $b$ varies with $Q$ and $b/Q\to0$. For instance, at fixed $n$ with $b=Q^{1-n}$, the simple field $(1-b^2)/Q$ yields limiting peak height $4/5$.

## Formal results

The three Lean files share the namespace `Bond` for mathematical declarations. The parameter `m` counts the interior vertices.

- [Basis.lean](Basis.lean) defines the matrix, proves the basic exponential identities and constructs two test columns with exact residuals.
- [Upper.lean](Upper.lean) proves the all-time probability bound, the time-dependent approximation, the peak estimates and the limits. See `threshold` and `first_peak` for the fixed-bond theorems and `exact_iff` and `peak_law` for varying bonds.
- [Audit.lean](Audit.lean) prints the axiom dependencies of 17 declarations.

## Reproduction

With elan installed, run these commands in this directory. The toolchain and package revisions are pinned. A fresh environment needs access to the toolchain and dependencies.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -j1 Audit.lean
```

For the paper, use pdfLaTeX with NewTX, TikZ, microtype, booktabs and fancyhdr. The figure is typeset from the analytic profile.

```sh
pdflatex -no-shell-escape -halt-on-error bond.tex
pdflatex -no-shell-escape -halt-on-error bond.tex
```
