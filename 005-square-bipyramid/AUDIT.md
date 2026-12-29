# Verification record

## Scope

The statement `Bip.bipyramid` quantifies over every positive real half-height h. It proves existence and uniqueness of the threshold pair (T,t), the full off-equatorial locus for each height, and that every null direction at every such point is zero. The parameters are T = the squared critical height and t = τ in the paper. The predicate `Cut` specifies 0 < t < 1/2 and M(t) = (T+t)^(−3/2). Its remaining equation uses `Nformula` to express the divided difference without division by zero. The strict comparison in `uniqueTest` applies on the entire interval up to 1.

The predicate `regularAt` requires six positive squared distances. The definition `field` expands the six inverse-cube contributions into coordinate components by grouping opposite sources. The identity `pair_id` and the results `convertW`, `field_eq`, `actual` and `transfer` connect the transformed equations and their first variations to that field. The predicate `singularDirection` tests all three derivatives along an arbitrary affine line through a point. The field is smooth on the ordinary domain, so this is the Jacobian kernel test.

The two nonempty cases give exact coordinate sets. Positive squared coordinates force two independent sign choices and a horizontal axis choice in the meridional case, and one sign choice in the axial case. These are the orbit and point counts in the paper. The formal statement describes the sets without group-action notation. The additional results `Bip.boundary` and `Bip.center` prove vertical degeneracy and field vanishing at the two attachments. The analytic discussion of branch limits and the other Hessian eigenvalues at these attachments is in the paper.

## Build and trust

The single source module was checked in a fresh output directory on 29 December 2026 using Lean 4.19.0, prebuilt mathlib 4.19.0 and dependencies. The pinned mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The verification command with the dependency search path supplied by the build environment was

```sh
lean -j1 Meridian.lean -o Meridian.olean
```

The process returned 0 without errors or warnings. The portable Lake configuration is included for reproduction. No dependency rebuild or fresh network installation was performed. The source declares no additional axioms, uses no proof placeholders and contains no native decision shortcuts. Its final kernel dependency queries produced

```text
'Bip.bipyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bip.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bip.center' depends on axioms: [propext, Classical.choice, Quot.sound]
```

