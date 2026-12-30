# Static diagonal errors in a four-site transfer chain

For couplings 1, b, 1 and a real static diagonal error of Euclidean length ε, the smallest possible worst quadratic loss of transfer probability is (11 + √13)/24 times ε². The unique positive minimizing middle weight is 2/√3. Optimizing readout time locally does not change this coefficient.

- [Paper](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Chain.lean) in namespace Spin
- [Verification notes](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with the pinned dependency revisions in the manifest. From this directory, with dependencies available, run

```sh
lake build Chain
lake env lean -j1 Chain.lean
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The source includes the bibliography. No simulation data or auxiliary proof modules are required. The formal theorem concerns the quadratic coefficient for each fixed chain in a sufficiently small fixed readout window. See the last section of the paper for details of the analytic refinements.
