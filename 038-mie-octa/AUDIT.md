# Verification record

## Scope

The proof uses simultaneous diagonalization of two real quadratic forms. Its input consists of real exponents with `0 < q` and `q < p`. All fifteen bonds enter the energy along an arbitrary displacement. The proof obtains derivatives from that energy.

| Mathematical step | Declarations in namespace `Octa` |
| --- | --- |
| Opposite pairs, two shells and physical inverse powers | `splitPair`, `shells`, `separation`, `radial` |
| Local derivatives of each bond and their sum | `termJ`, `edgeJ`, `diamJ`, `netJ`, `jets`, `J.read` |
| Unique equilibrium log edge length | `balance`, `stationary` |
| Mutually inverse changes of coordinates | `make_read`, `read_make` |
| Metric and second derivative in these coordinates | `metric`, `modesQ`, `spectrum` |
| Positive scale, ordering and relative bound | `mult_pos`, `bounds`, `stability` |
| Lowest-branch difference and strictly decreasing crossing | `gap`, `valley`, `topF`, `crossing` |

The field sizes in `Modes` give the multiplicities. The zero block has two triples for translations and infinitesimal rotations. The internal blocks are the breathing scalar, two axial scalars with equal eigenvalue, the shear triple and two triples for motion of pair centers. The squared displacement norm in `spectrum` uses radius units. Multiplication by `R2` converts it to the physical metric. The theorem gives the physical eigenvalue multiplier `mult` after this conversion.

The formal statement of the spectrum is the explicit invertible diagonalization. There is no separate characteristic polynomial computation. The geometric local minimum corollary, the 12–6 example, and the discussion of earlier work are outside the formal development.

## Clean replay

The single source module was checked from scratch, using Lean 4.19.0 and the prebuilt Mathlib checkout at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With the pinned libraries on the import path, the compiler invocation was

```sh
lean -j1 Octa.lean -o CleanOcta.olean
```

The compiler exited successfully. Each of the fourteen `#print axioms` queries at the end of the file returned exactly `[propext, Classical.choice, Quot.sound]`. The release contains the checked source and portable Lake configuration. The local verification used the compiler directly with the shared libraries. No dependencies or compiled objects are bundled.
