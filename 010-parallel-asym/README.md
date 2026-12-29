# Critical circles of two parallel rings with signed weights

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean proof](SignedRings.lean) · [Verification](AUDIT.md)

Two uniform unit circles at heights $+h$ and $-h$ have weights $q$ and $1$, where $h>0$. The potential averages the reciprocal of **squared distance**. We count off-axis critical circles outside the two sources. Each rotation orbit is identified by its squared radius and height.

For $0<|q|\ne1$, put $m=\min(|q|,1/|q|)$ and $c=1+h^2$. Define

$$
d_\pm=\frac{1\pm\sqrt{1+4c}}{2c},\qquad
\ell=\sqrt{\max(0,h^2-d_+)},\qquad u=\sqrt{h^2-d_-},
$$

$$
L_h(t)=\frac{(h-t)^4(1+(h+t)^2)^3}{(h+t)^4(1+(h-t)^2)^3}.
$$

| Weights | Exactly one circle | Location |
| --- | --- | --- |
| Positive | $m^2<L_h(\ell)$ | Between the planes |
| Opposite signs | $m^2<L_h(u)$ | Outside the slab |

Otherwise there is no circle in this range of weights. The circle lies on the side with smaller absolute weight. Both $q=0$ and $q=-1$ give zero circles. The example $h=q=1/2$ attains the upper bound. The equal-weight comparison is included in the paper.

An earlier unpublished note gave the positive-weight test in physical height. The paper treats both signs with one rational parameter, proves uniqueness of the critical separation and derives the rate of collapse. The formal result covers the exact count for every real $q\ne1$.

## Reproduce the proof

Use Elan and the supplied Lean 4.19.0 toolchain file. From this directory with the pinned mathlib dependencies available, run

```sh
lake env lean -j1 SignedRings.lean
```

For a fresh environment, Lake can fetch the dependencies pinned in the manifest and the matching mathlib release cache. The default library target is also available through `lake build SignedRings`. The direct Lean command prints thirteen axiom reports. The entry points are `Twin.count`, `Twin.unique_circle` and `Twin.attained`.

## Typeset the article

Use pdfLaTeX with a full TeX Live distribution including New TX and microtype.

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

All mathematical content and references are in the source.
