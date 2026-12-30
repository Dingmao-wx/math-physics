# Verification record

## Build

The single source file was checked from a clean output directory by Lean 4.19.0 with mathlib v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). The serial runner set the library search path to installed dependencies and used the equivalent of

```sh
lean -j1 Diatomic.lean -o Diatomic.olean
```

The compiler exited successfully. The source imports only mathlib modules. The project files describe an independent Lake build with the same dependency revisions. The recorded check used the installed library path directly.

## Statements

All declarations below are in the namespace `Diatomic`.

| Declaration | Scope |
| --- | --- |
| `all_modes` | Original real balance equations and square summability iff the sum and difference satisfy explicit channel profiles and energy constraints |
| `counts` | Even and odd mode existence at each gap frequency, and the exact criterion for coincidence |
| `edge` | Triviality of decaying half-chain solutions at each gap endpoint |
| `half_cell` | Strict uniform error below half a cell |
| `upper_sharp`, `lower_sharp` | Limits of the signed error at fixed m as a decreases to zero and at a = 1 as m increases without bound |
| `second_term`, `critical` | One-sided expansion through the constant term and the leading coefficient in t |
| `detachment` | Limit of the squared-frequency separation divided by a² |

Each of these nine declarations returned exactly `[propext, Classical.choice, Quot.sound]` from `#print axioms`. The version display performs no proof step. The source contains no custom axioms, proof placeholders or native decision procedures.

## Interpretation

The hypothesis `Gap m w` means m w > 2 and w < 2. In a nonzero channel, `rho` selects the unique admissible root by a proved existence result. Its fallback outside the admissible region has no spectral meaning. The zero channel must vanish identically. The two free real amplitudes in the sum and difference recover the original displacements by an invertible linear change. Thus the counts follow without a finite-chain truncation or a numerical spectral calculation.

The paper supplies the periodic dispersion relation, the explicit bounded threshold solution, the extension to complex amplitudes, the comparison with the literature and the physical unit conversion. These interpretations are outside the listed Lean statements.
