# Hub transfer in two cones joined by an edge

For every integer m ≥ 4, two copies of the wheel with rim size m connected only by an edge between the hubs have pretty good state transfer between those hubs and no perfect state transfer under the normalized Laplacian.

The same result holds when the rims are arbitrary simple regular graphs with equal order m and equal positive degree d. They can be different graphs. Positive integer multiples of 2π(m+1)(d+1) suffice to approach unit transfer amplitude.

- [Article](main.pdf) and [LaTeX source](main.tex)
- [Lean proof](Wheels.lean)
- [Verification notes](AUDIT.md)

## Build

Use Lean 4.19.0 as pinned in `lean-toolchain`. The Lake manifest pins mathlib and its dependencies. From this directory, with those dependencies available, run

```sh
lake build Wheels
lake env lean Wheels.lean
```

The second command prints the axioms of both main results. To regenerate the article with a standard TeX Live installation, run

```sh
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

## Reading the proof

`Wheels.scaled` is the row action of (m+1)(d+1) times the normalized Laplacian. `Wheels.amplitude` uses the corresponding inverse scaling of time in the exponential series. `Wheels.classification` proves the two transfer statements for all lists of d rim neighbors per vertex. `Wheels.wheel_transfer` specifies the two cyclic neighbors and specializes to m ≥ 4.

The graph interpretation uses lists of neighbors in a simple undirected regular graph. The formal proof only needs constant row length to compute the specified entry of the series. It makes no general claim of unitarity for arbitrary lists.
