# Two thresholds for a regular polygon with a negative central source

[Paper](main.pdf) · [Source](main.tex) · [Lean development](PolygonField.lean) · [Verification record](AUDIT.md)

For a regular unit polygon with $n \ge 3$ vertices, put weight one at each vertex and weight $-q$ at the centre, with $q>0$. Each source contributes its weight divided by squared distance. The counts below concern distinct finite planar equilibria away from all sources.

| Central magnitude | Planar count |
| --- | ---: |
| $0<q\le n$ | $n$ |
| $n<q<M$ | $3n$ |
| $q=M$ | $2n$ |
| $q>M$ | $n$ |

In log radius $t$, let $U(t)$ be the vertex-only potential on an edge bisector. Then $M=\max_t[-e^{2t}U'(t)/2]$. A circle of positive potential exists exactly when $q<T$, where $T=\max_t e^{2t}U(t)$. The two maxima are unique and $\max(n,n^2/8)<T<M$. The paper also gives the root locations, radial bounds, escape levels and a spatial corollary.

## Reproduction

The package pins Lean 4.19.0 and a matching mathlib revision. In an environment with those dependencies available, run the following commands from this directory.

```sh
lake build PolygonField
lake env lean PolygonField.lean
```

The second command prints the axiom lists. See [AUDIT.md](AUDIT.md) for scope and expected results. The single Lean module imports only mathlib modules.

To regenerate the article with a standard TeX Live installation, run the following commands in the same directory.

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

