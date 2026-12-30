# Perfect transmission through one mass and two independently tunable springs

The four-page note in [main.pdf](main.pdf) gives the scattering calculation and proofs. [Chain.lean](Chain.lean) checks the classification in squared frequency. [AUDIT.md](AUDIT.md) specifies its scope.

For positive central mass `m` and spring constants `a,b`, use compliances `c=1/a,d=1/b`. All other parameters are one. Put

    A = 1 + m - c - d
    B = m (cd - (c+d)/2)
    C = m (c-d)
    H = A + 4B

The uniform cell transmits at every frequency in the open band. Every other cell has one simple reflection zero at squared frequency `-A/B` if `c=d` and `AH<0`, and none otherwise. The upper-edge power limit is zero for nonzero H and `1/(1+4C²)` for H equal to zero.

## Reproduction

Use the supplied toolchain and manifest with Lean 4.19.0 and the pinned mathlib checkout. From this directory with dependencies available, run

```sh
lake build Chain
lake env lean -j1 Chain.lean
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The single Lean module has no local imports. Its final commands display axiom dependencies. The paper uses fixed equation and bibliography numbers and needs one LaTeX pass. No data files or external figures are required.
