# Verification record

## Scope

The primary theorem is `RingField.polygon` in [PolygonField.lean](PolygonField.lean). Its only parameter condition is the integer bound $n\ge3$. It constructs the radii in log coordinates, proves the variational characterizations and threshold ordering, and quantifies over every real $q>0$. It gives finiteness and the exact cardinality of the equilibrium set, including the equality cases.

The independent coordinates are the phase $x$ and log radius $t$. With $k$ a sector index, the point represented by $(k,x,t)$ is $e^t \exp(i(x+2\pi k)/n)$, for $-\pi<x\le\pi$. The finite sum uses $\cos((x+2\pi j)/n)$, a reindexing of the angular offsets to the vertices. The two partial derivatives are taken on the extended coordinate functions. The set constraint selects one representative at a sector edge.

| Mathematical step | Lean declarations in RingField |
| --- | --- |
| Potential and source condition | `V`, `distanceFormula`, `regularPhase`, `good` |
| Angular reduction including the unit circle | `kernel`, `onCircle`, `angular`, `sector` |
| Radial weight and energy derivatives | `qDer`, `vDer`, `eDer`, `qzero` |
| Sign change and branch structure | `Rmono`, `bendMid`, `crossing`, `vertex`, `arc`, `Arc.roots` |
| Cardinality and variational thresholds | `diagram`, `count`, `ridge`, `Ridge.levels`, `Ridge.peak`, `barrier`, `polygon` |
| Full angular radial bounds | `innerWall`, `outerWall`, `outerLimit` |

The coordinate interpretation in the Euclidean plane is given in the paper. The formal argument works directly in log-polar coordinates. Local Morse types, the nonzero third derivative at the fold, path supremum formulas and the spatial corollary are proved in the paper only.

## Build and axiom audit

The single project module was rebuilt on 2026-12-29 with Lean 4.19.0 and prebuilt mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Prior project object files were absent from the build search path. The local single-job runner invoked the equivalent of

```sh
lean -j1 PolygonField.lean -o PolygonField.olean
```

The build produced the object file without errors or warnings. No dependency checkout or full mathlib rebuild was required. The portable Lake configuration pins the dependency versions. The fresh Lake dependency installation workflow was not run. Reproduction commands are in [README.md](README.md).

The embedded `#print axioms` commands returned exactly `[propext, Classical.choice, Quot.sound]` for each of the following declarations.

- `polygon`, `innerWall`, `outerWall`, `outerLimit`
- `distanceFormula`, `regularPhase`, `sector`, `qzero`
- `Arc.roots`, `Ridge.levels`, `Ridge.peak`, `barrier`

No custom axioms, proof placeholders or native decision procedures occur in the source. Only mathlib modules are imported.

