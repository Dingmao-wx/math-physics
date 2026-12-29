# A uniform transfer gap for double cones over subdivided regular graphs

[Paper](transfer.pdf) · [LaTeX](transfer.tex) · [Lean proof](Subdivision.lean) · [Verification record](AUDIT.md)

Replace each edge of a nonempty finite regular graph by a path of length three. Join two independent apices to all vertices of the subdivision. Consider continuous-time evolution under the symmetric normalized Laplacian.

For every degree **d ≥ 3** and every real time, the apex-to-apex probability is at most **1 − 1/72200**. Pretty good transfer is impossible. For the supremal amplitude modulus F over nonnegative times, both 1 − F and 1 − F² have order Θ(1), uniformly in the original graph. The constants are explicit and need not be optimal.

An additional argument in Section 4 gives a modulus exceeding 2/7 at time π. This refinement is proved in the paper only.

## Reproducing the result

Use Lean 4.19.0 and the pinned dependencies in the manifest. From this directory, with the dependencies available, run

```sh
lake build Subdivision
lake env lean -j1 Subdivision.lean
```

The second command displays the axiom reports. The entry point for the ordinary regular graph model is `PortCone.regular_cone`. The file also handles any matching of the incidence ports.

To typeset the paper with a standard TeX Live installation, run

```sh
pdflatex -halt-on-error -interaction=nonstopmode transfer.tex
```
