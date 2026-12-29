# Verification record

## Scope

The input is a real triple (R, m, q). The only physical restrictions are R > 1, m > 0 and q > 0. The formal image predicate uses the six reciprocal terms grouped into two triples with an explicit complex cube root of unity. It excludes both sets of poles. The origin is accounted for separately. Cardinalities are for sets, so repeated roots contribute only once.

The proof includes both directions of the orbit reduction, the real root bounds, the exact interval certificates, and topological openness and nonemptiness in the original parameter space. It uses no assumed bound for general rational harmonic functions. The formal statement concerns a fixed orientation of the inner triangle. A common rotation preserves image counts.

## Clean verification

Lean 4.19.0 and mathlib v4.19.0, pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The module imports only mathlib. With the dependencies on the Lean search path, a clean run with no earlier project object on the search path used the following compiler invocation through the serial runner.

```sh
lean -j1 Triangles.lean -o build/Triangles.olean
```

The compiler exited successfully without warnings. The three `#print axioms` reports were

```text
'Lens.formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lens.maximum_and_types' depends on axioms: [propext, Classical.choice, Quot.sound]
'Lens.double_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first theorem identifies the cardinality of the finite solution set. The second gives the universal upper bound and the exact equality criterion. The third combines the universal result with the two explicit regions. There are no project axioms or incomplete proofs. The mathematical arguments in the paper have a formal counterpart in the named module. Historical and bibliographic observations are outside the formal claims.
