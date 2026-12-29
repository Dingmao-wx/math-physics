# Formal verification and scope

## What the statements mean

The physical point (X,Y) has coordinates u = X+Y and v = X−Y in the formalization. The four squared distances to the vertices are C ± 2u and C ± 2v, where C = 2+(u²+v²)/2. The predicate `OK` requires all four to be positive. `Stationary` also requires both coordinate derivatives of the actual potential to vanish. The derivative computation is in `kernelD`, `dV` and `field_iff`.

The predicate `Five` specifies the complete set as the centre and all four independent sign choices (±x, ±x) in these coordinates for some x > 0. Each such orbit consists of four distinct points. `Three` gives three distinct positive diagonal representatives. By `stationary_iff` their sign choices give twelve distinct points, in addition to the centre.

## Checked results

| Declaration in the Square namespace | Content |
| --- | --- |
| `stationary_iff` | Equivalence between stationarity and equal absolute coordinates satisfying the scalar radial equation. |
| `classification` | The single-power case, the ordered pure radii, finiteness of the critical set of G and the exact criterion for failure of Five at every positive coefficient. |
| `onset` | Either every positive coefficient gives Five, or the least exceptional coefficient is t/(1−t), for t the least value in the finite set Starts. |
| `many` | For every fixed positive lower exponent, every sufficiently large real upper exponent admits a positive coefficient giving Three and failure of Five. |

The finite test uses compressed levels G and a/(1+a). The proof establishes existence of the pure cuts and verifies analyticity of the compressed curve. No assumption of simple critical points of the mixture is needed.

The count by open segments, the three-root conclusion for strict interior levels in Theorem 1, the further threshold in the upper exponent, the particular rational example, signed coefficients, rescaling and higher-dimensional reduction are paper arguments. The Lean construction proves three positive radii for a family of positive coefficients. No upper bound of thirteen is claimed.

## Rebuild and axioms

Lean 4.19.0 with mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The clean check used the prebuilt dependency libraries on the Lean search path, with no previous project object file. The sole module was rebuilt using the equivalent of

```sh
lean -j1 Square.lean -o Square.olean
```

The check exited successfully. The four axiom reports were

```text
'Square.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'Square.many' depends on axioms: [propext, Classical.choice, Quot.sound]
'Square.stationary_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Square.onset' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The source contains no proof holes or added axioms. The portable Lake files pin the same dependency revision. The local audit used direct compilation against the existing libraries. See the README for reproduction through Lake.
