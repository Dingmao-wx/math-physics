# Weak strain splits the stagnation threshold of a rotating vortex triangle

The three outer vortices have unit circulation and occupy the cube roots of unity. The parameter g is the circulation of the central vortex. The prescribed strain is steady in the rotating frame. With t equal to 4π times its physical stream-function coefficient, the axial threshold has derivative L(c), and the two reflected thresholds have derivative −L(c)/2. Here L(r) = r²/(1−r²) and c is the small positive root of 2−9r+7r³−4r⁶ = 0.

* [Paper](strain.pdf) and [TeX source](strain.tex)
* [Lean proof](Strain.lean) and [scope and audit](AUDIT.md)

## Reproduction

Use Lean 4.19.0 with Lake and the pinned dependencies in the manifest. In a fresh copy of this directory with these dependencies available, run

```sh
lake build Strain
lake env lean Strain.lean
```

The last command prints the axiom dependencies for four declarations. The only project module is Strain. No proof needs a numerical input file, a solver or downloaded data.

With a standard TeX Live installation, rebuild the paper from this directory using

```sh
pdflatex -interaction=nonstopmode -halt-on-error strain.tex
```

## Reading the formalization

Start with `Strain.splitting` and expand `Branch`, `Diagram`, `Graph` and `Counts` for the precise quantifiers. The chart flag is false on the negative horizontal axis and true in each reflected neighbourhood. Each occurrence of a root count refers to one chart. The two copies of the true chart correspond to distinct points in the plane.

The parameter in the local gap formula is the exact circulation difference from the moving threshold. Replacing that threshold with its linear approximation inside a square root can lose accuracy near the fold.

