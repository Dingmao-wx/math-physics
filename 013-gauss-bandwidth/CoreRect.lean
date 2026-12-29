import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

open Filter Set Topology
namespace Rect

theorem rightWitness {p : ℝ → Prop} {a b : ℝ} (h : a < b) (hp : ∀ᶠ x in 𝓝[>] a, p x) :
    ∃ x, a < x ∧ x < b ∧ p x := by
  have hh : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  exact (hh.and (((gt_mem_nhds h).filter_mono nhdsWithin_le_nhds).and hp)).exists

theorem leftWitness {p : ℝ → Prop} {a b : ℝ} (h : a < b) (hp : ∀ᶠ x in 𝓝[<] b, p x) :
    ∃ x, x < b ∧ a < x ∧ p x := by
  have hh : ∀ᶠ x in 𝓝[<] b, x < b := self_mem_nhdsWithin
  exact (hh.and (((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).and hp)).exists

theorem minimumBetween {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (fc : ContinuousOn f (Icc a b)) (ha : IsLocalMax f a) (hb : IsLocalMax f b) :
    ∃ c ∈ Ioo a b, IsLocalMin f c := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) fc
  have aux : ∀ y ∈ Ioo a b, f y ≤ f x → IsLocalMin f y := by
    intro y hy hxy
    have hs : IsMinOn f (Icc a b) y := fun _ hz => hxy.trans (hmin hz)
    exact hs.isLocalMin (Icc_mem_nhds hy.1 hy.2)
  rcases hx.1.eq_or_lt with hx1 | hx1
  · subst x
    have h : ∀ᶠ t in 𝓝[>] a, f t ≤ f a := (show ∀ᶠ t in 𝓝 a, f t ≤ f a from ha).filter_mono
      nhdsWithin_le_nhds
    obtain ⟨y, hya, hyb, hy⟩ := rightWitness ab h
    exact ⟨y, ⟨hya, hyb⟩, aux y ⟨hya, hyb⟩ hy⟩
  rcases hx.2.eq_or_lt with hx2 | hx2
  · subst x
    have h : ∀ᶠ t in 𝓝[<] b, f t ≤ f b := (show ∀ᶠ t in 𝓝 b, f t ≤ f b from hb).filter_mono
      nhdsWithin_le_nhds
    obtain ⟨y, hyb, hya, hy⟩ := leftWitness ab h
    exact ⟨y, ⟨hya, hyb⟩, aux y ⟨hya, hyb⟩ hy⟩
  exact ⟨x, ⟨hx1, hx2⟩, aux x ⟨hx1, hx2⟩ le_rfl⟩

theorem downUnique {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (fc : ContinuousOn f (Icc a b))
    (down : ∀ x ∈ Icc a b, f x = 0 → ∃ v < (0 : ℝ), HasDerivAt f v x)
    (ha : f a = 0) (hb : f b = 0) : False := by
  obtain ⟨v, hv, da⟩ := down a (left_mem_Icc.mpr ab.le) ha
  have sa : ∀ᶠ x in 𝓝[>] a, slope f a x < 0 :=
    (da.hasDerivWithinAt (s := Ioi a)).limsup_slope_le' (lt_irrefl a) hv
  obtain ⟨u, au, ub, su⟩ := rightWitness ab sa
  change a < u at au
  change u < b at ub
  rw [slope_def_field, ha, sub_zero] at su
  have fu : f u < 0 := (div_neg_iff.mp su).resolve_left (by intro h; exact not_lt.mpr (sub_pos.mpr au).le h.2) |>.1
  have sub : Icc u b ⊆ Icc a b := Icc_subset_Icc au.le le_rfl
  have cp : IsCompact (Icc u b ∩ f ⁻¹' {0}) :=
    isCompact_Icc.of_isClosed_subset ((fc.mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨x, ⟨hx, fx⟩, hm⟩ := cp.exists_isMinOn
    ⟨b, right_mem_Icc.mpr ub.le, hb⟩ (continuousOn_id : ContinuousOn id _)
  change f x = 0 at fx
  have ux := hx.1.lt_of_ne (by intro h; rw [h,fx] at fu; exact lt_irrefl _ fu)
  obtain ⟨w, hw, dx⟩ := down x (sub hx) fx
  have sx : ∀ᶠ t in 𝓝[<] x, slope f x t < 0 :=
    (dx.hasDerivWithinAt (s := Iio x)).limsup_slope_le' (lt_irrefl x) hw
  obtain ⟨t, tx, ut, st⟩ := leftWitness ux sx
  change t < x at tx
  change u < t at ut
  rw [slope_def_field, fx, sub_zero] at st
  have ft : 0 < f t := (div_neg_iff.mp st).resolve_right
    (by intro h; exact not_lt.mpr (sub_neg.mpr tx).le h.2) |>.1
  have inc : Icc u t ⊆ Icc u b := Icc_subset_Icc le_rfl (tx.le.trans hx.2)
  obtain ⟨z, hz, fz⟩ := intermediate_value_Icc ut.le (fc.mono (inc.trans sub)) ⟨fu.le, ft.le⟩
  exact (not_le.mpr tx ((show x ≤ z from hm ⟨inc hz, fz⟩).trans hz.2))

structure Chain (s : Set ℝ) (f F S H : ℝ → ℝ) : Prop where
  seg : ∀ {x y}, x ∈ s → y ∈ s → Icc x y ⊆ s
  cf : ∀ x ∈ s, ContinuousAt f x
  cF : ∀ x ∈ s, ContinuousAt F x
  cS : ∀ x ∈ s, ContinuousAt S x
  cH : ∀ x ∈ s, ContinuousAt H x
  step₁ : ∀ x ∈ s, deriv f x = 0 → F x = 0
  step₂ : ∀ x ∈ s, deriv F x = 0 → S x = 1
  step₃ : ∀ x ∈ s, deriv S x = 0 → H x = 0
  down : ∀ x ∈ s, H x = 0 → ∃ v < (0 : ℝ), HasDerivAt H v x

variable {s : Set ℝ} {f F S H : ℝ → ℝ}

theorem Chain.noTriple (h : Chain s f F S H) {a b c : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (ab : a < b) (bc : b < c)
    (ma : IsLocalMax f a) (mb : IsLocalMax f b) (mc : IsLocalMax f c) : False := by
  have mid : ∀ x y, x ∈ s → y ∈ s → x < y → IsLocalMax f x → IsLocalMax f y →
      ∃ z ∈ Ioo x y, z ∈ s ∧ F z = 0 := by
    intro x y hx hy xy mx my
    obtain ⟨z, hz, mz⟩ := minimumBetween xy
      (fun t ht => (h.cf t (h.seg hx hy ht)).continuousWithinAt) mx my
    have zs := h.seg hx hy (Ioo_subset_Icc_self hz)
    exact ⟨z, hz, zs, h.step₁ z zs mz.deriv_eq_zero⟩
  have two : ∀ x y, x ∈ s → y ∈ s → x < y → F x = 0 → F y = 0 →
      ∃ z ∈ Ioo x y, z ∈ s ∧ S z = 1 := by
    intro x y hx hy xy fx fy
    obtain ⟨z, hz, dz⟩ := exists_deriv_eq_zero xy
      (fun t ht => (h.cF t (h.seg hx hy ht)).continuousWithinAt) (fx.trans fy.symm)
    have zs := h.seg hx hy (Ioo_subset_Icc_self hz)
    exact ⟨z, hz, zs, h.step₂ z zs dz⟩
  have one : ∀ x y, x ∈ s → y ∈ s → x < y → IsLocalMax f x → IsLocalMax f y →
      ∃ z ∈ Ioo x y, z ∈ s ∧ H z = 0 := by
    intro x y hx hy xy mx my
    obtain ⟨z, hz, zs, fz⟩ := mid x y hx hy xy mx my
    obtain ⟨u, hu, us, su⟩ := two x z hx zs hz.1 (h.step₁ x hx mx.deriv_eq_zero) fz
    obtain ⟨v, hv, vs, sv⟩ := two z y zs hy hz.2 fz (h.step₁ y hy my.deriv_eq_zero)
    obtain ⟨t, ht, dt⟩ := exists_deriv_eq_zero (hu.2.trans hv.1)
      (fun t ht => (h.cS t (h.seg us vs ht)).continuousWithinAt) (su.trans sv.symm)
    have ts := h.seg us vs (Ioo_subset_Icc_self ht)
    exact ⟨t, ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩, ts, h.step₃ t ts dt⟩
  obtain ⟨u, hu, us, zu⟩ := one a b ha hb ab ma mb
  obtain ⟨v, hv, vs, zv⟩ := one b c hb hc bc mb mc
  exact downUnique (hu.2.trans hv.1)
    (fun x hx => (h.cH x (h.seg us vs hx)).continuousWithinAt)
    (fun x hx => h.down x (h.seg us vs hx)) zu zv

end Rect

open Real Set
noncomputable section
namespace Rect

def Rate (f : ℝ → ℝ) (x W a : ℝ) := HasDerivAt f (f x * a * W) x
def part (f g : ℝ → ℝ) (x : ℝ) := f x / (f x + g x)

namespace Rate
variable {f g : ℝ → ℝ} {x W a b : ℝ}

theorem eq (df : Rate f x W a) (h : a = b) : Rate f x W b := h ▸ df

theorem deriv (df : Rate f x W a) : HasDerivAt f (f x * a * W) x := df

theorem mul (df : Rate f x W a) (dg : Rate g x W b) :
    Rate (fun z => f z * g z) x W (a+b) := by
  unfold Rate
  convert df.deriv.mul dg.deriv using 1
  ring

theorem scale (df : Rate f x W a) (c : ℝ) : Rate (fun z => c * f z) x W a := by
  unfold Rate
  convert df.deriv.const_mul c using 1
  ring

theorem quot (df : Rate f x W a) (dg : Rate g x W b) (hg : g x ≠ 0) :
    Rate (fun z => f z / g z) x W (a-b) := by
  unfold Rate
  convert df.deriv.div dg.deriv hg using 1
  field_simp
  <;> ring

theorem plus (df : Rate f x W a) (dg : Rate g x W b) (h : f x + g x ≠ 0) :
    Rate (fun z => f z + g z) x W (part f g x*a + (1-part f g x)*b) := by
  unfold Rate
  convert df.deriv.add dg.deriv using 1
  unfold part
  field_simp
  <;> ring

theorem share (df : Rate f x W a) (dg : Rate g x W b) (h : f x + g x ≠ 0) :
    Rate (part f g) x W ((1-part f g x)*(a-b)) := by
  exact (df.quot (df.plus dg h) h).eq (by unfold part; ring)

theorem log (df : Rate f x W a) (h : f x ≠ 0) :
    HasDerivAt (fun t => Real.log (f t)) (a*W) x := by
  convert df.deriv.log h using 1
  field_simp
  ring

end Rate

def th (x : ℝ) := sinh x / cosh x
def p (x : ℝ) := x - th x
def T (x : ℝ) := th x - x / cosh x ^ 2
def G (x : ℝ) := 2 * x^2 * th x / (cosh x ^ 2 * T x)
def H (x : ℝ) := G x * (G x - 2 - x / (sinh x * cosh x) + 2*x*th x)

theorem dth (x : ℝ) : HasDerivAt th (1 / cosh x ^ 2) x := by
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

theorem dp (x : ℝ) : HasDerivAt p (1 - 1 / cosh x ^ 2) x :=
  (hasDerivAt_id' x).sub (dth x)

theorem dT (x : ℝ) : HasDerivAt T (2*x*th x/cosh x^2) x := by
  have hc := (cosh_pos x).ne'
  convert (dth x).sub ((hasDerivAt_id' x).div ((hasDerivAt_cosh x).pow 2)
    (pow_ne_zero 2 hc)) using 1
  unfold th
  field_simp
  <;> ring

theorem th_pos {x : ℝ} (hx : 0 < x) : 0 < th x :=
  div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

theorem th_lt_one (x : ℝ) : th x < 1 := by
  rw [th, div_lt_one (cosh_pos x), sinh_eq, cosh_eq]
  linarith [exp_pos (-x)]

theorem T_pos {x : ℝ} (hx : 0 < x) : 0 < T x := by
  have h1 : 1 < cosh x := one_lt_cosh.mpr hx.ne'
  have h2 : x < sinh x := self_lt_sinh_iff.mpr hx
  have h3 := mul_lt_mul_of_pos_left h1 (sinh_pos_iff.mpr hx)
  have hc := cosh_pos x
  unfold T th
  field_simp
  <;> linarith [mul_lt_mul_of_pos_left (show x < sinh x * cosh x by linarith) hc]

theorem p_pos {x : ℝ} (hx : 0 < x) : 0 < p x := by
  have mono : StrictMonoOn p (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun y _ => (dp y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(dp y).deriv, sub_pos, div_lt_one (pow_pos (cosh_pos y) 2)]
    exact one_lt_pow₀ (one_lt_cosh.mpr hy.ne') (by decide)
  simpa [p, th] using mono (show (0 : ℝ) ∈ Ici 0 by simp) hx.le hx

theorem rateT {x W w : ℝ} (hx : 0 < x) (hw : x*w*W = 1) :
    Rate T x W (w*G x) := by
  have ht := (T_pos hx).ne'
  have hc := (cosh_pos x).ne'
  unfold Rate
  convert dT x using 1
  calc
    _ = 2*x*th x/cosh x^2 * (x*w*W) := by unfold G; field_simp; ring
    _ = _ := by rw [hw, mul_one]

theorem dG {x : ℝ} (hx : 0 < x) : HasDerivAt G (-H x / x) x := by
  have h1 := hx.ne'
  have h2 := (sinh_pos_iff.mpr hx).ne'
  have h3 := (cosh_pos x).ne'
  have h4 := (T_pos hx).ne'
  have dx : Rate (fun z => z) x (1/x) 1 := by
    unfold Rate
    convert hasDerivAt_id' x using 1
    field_simp
  have dt : Rate th x (1/x) (x / (sinh x * cosh x)) := by
    unfold Rate
    convert dth x using 1
    unfold th
    field_simp
    ring
  have dc : Rate cosh x (1/x) (x*th x) := by
    unfold Rate
    convert hasDerivAt_cosh x using 1
    unfold th
    field_simp
  have d := rateT (w:=1) (W:=1/x) hx (by field_simp)
  have r := ((((dx.mul dx).scale 2).mul dt).quot ((dc.mul dc).mul d)
    (mul_ne_zero (mul_ne_zero h3 h3) h4)).deriv
  simp only [← sq] at r
  change HasDerivAt (fun z => 2*z^2*th z/(cosh z^2*T z)) _ _ at r
  convert r using 1
  unfold H G
  ring

end Rect

open Real Set
noncomputable section
namespace Rect

def r (b x : ℝ) := th (b*x)-x
def domain (b : ℝ) := {x | 0 < x ∧ 0 < r b x}
def X (x : ℝ) := T x / p x
def Y (b x : ℝ) := T (b*x)/r b x
def w (b x : ℝ) := 1/(X x+Y b x)
def speed (b x : ℝ) := 1/(x*w b x)
def n (b x : ℝ) := part (Y b) X x
def q (b x : ℝ) := part p (r b) x
def ell (b x : ℝ) := part p (fun z => b*r b z) x
def delta (b x : ℝ) := w b x*(G x-G (b*x))
def k (b x : ℝ) := w b x*(3-(1-n b x)*G x-n b x*G (b*x))
def j (b x : ℝ) := 1+ell b x-3*n b x+k b x
def jz (b x : ℝ) := ell b x*(1-ell b x) -
  (1-n b x)*n b x*(1-delta b x)*(3-delta b x) +
  k b x*(1-2*n b x+k b x-2*w b x) +
  w b x^2*((1-n b x)*H x+n b x*H (b*x))
def J (b x : ℝ) := (p x+b*r b x)*(x*w b x)

variable {b x : ℝ}

theorem dscale (b x : ℝ) : HasDerivAt (fun z => b*z) b x := by
  simpa using (hasDerivAt_id' x).const_mul b

theorem segDom (hb : 0 < b) {u v : ℝ} (hu : u ∈ domain b) (hv : v ∈ domain b) :
    Icc u v ⊆ domain b := by
  have mono : StrictAntiOn (fun t => th (b*t)/t) (Ioi 0) := by
    have der : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => th (b*z)/z) (-T (b*t)/t^2) t := by
      intro t ht
      convert (((dth (b*t)).comp t (dscale b t)).div (hasDerivAt_id' t) ht.ne') using 1
      unfold T
      simp only [Function.comp_apply]
      ring
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Ioi,mem_Ioi] at ht
    rw [(der t ht).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (T_pos (mul_pos hb ht))) (pow_pos ht _)
  intro t ht
  have tp := hu.1.trans_le ht.1
  refine ⟨tp, sub_pos.mpr ?_⟩
  apply (one_lt_div tp).mp
  exact ((one_lt_div hv.1).mpr (sub_pos.mp hv.2)).trans_le (mono.antitoneOn tp hv.1 ht.2)

theorem pRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate p x (speed b x) (w b x + (1-n b x)) := by
  have px := p_pos hx.1
  have xp : 0 < X x := div_pos (T_pos hx.1) px
  have yp : 0 < Y b x := div_pos (T_pos (mul_pos hb hx.1)) hx.2
  have h : 1-n b x = X x * w b x := by
    unfold n part w
    rw [add_comm (Y b x)]
    field_simp
    <;> ring
  have xn := hx.1.ne'
  have wn : w b x ≠ 0 := (one_div_pos.mpr (add_pos xp yp)).ne'
  rw [h]
  unfold Rate speed
  convert dp x using 1
  calc
    _ = (p x + T x)/x := by unfold X; field_simp; ring
    _ = _ := by unfold T p; have hc := cosh_pos x; field_simp; ring

theorem rRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (r b) x (speed b x) (w b x - n b x) := by
  have rp : 0 < r b x := hx.2
  have xp : 0 < X x := div_pos (T_pos hx.1) (p_pos hx.1)
  have yp : 0 < Y b x := div_pos (T_pos (mul_pos hb hx.1)) rp
  have h : n b x = Y b x * w b x := by
    unfold n part w
    rw [add_comm (Y b x)]
    ring
  have xn := hx.1.ne'
  have wn : w b x ≠ 0 := (one_div_pos.mpr (add_pos xp yp)).ne'
  rw [h]
  unfold Rate speed
  convert ((dth (b*x)).comp x (dscale b x)).sub (hasDerivAt_id' x) using 1
  calc
    _ = (r b x - T (b*x))/x := by unfold Y; field_simp; ring
    _ = _ := by unfold r T; have hc := cosh_pos (b*x); field_simp; ring

theorem posW (hb : 0 < b) (hx : x ∈ domain b) : 0 < w b x :=
  one_div_pos.mpr (add_pos (div_pos (T_pos hx.1) (p_pos hx.1))
    (div_pos (T_pos (mul_pos hb hx.1)) hx.2))

theorem posSpeed (hb : 0 < b) (hx : x ∈ domain b) : 0 < speed b x :=
  one_div_pos.mpr (mul_pos hx.1 (posW hb hx))

theorem unitSpeed (hb : 0 < b) (hx : x ∈ domain b) : x*w b x*speed b x = 1 :=
  mul_one_div_cancel (mul_pos hx.1 (posW hb hx)).ne'

theorem qRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (q b) x (speed b x) (1-q b x) :=
  ((pRate hb hx).share (rRate hb hx) (add_pos (p_pos hx.1) hx.2).ne').eq
    (by unfold q; ring)

theorem ellRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (ell b) x (speed b x) (1-ell b x) :=
  ((pRate hb hx).share ((rRate hb hx).scale b) (add_pos (p_pos hx.1) (mul_pos hb hx.2)).ne').eq
    (by unfold ell; ring)

theorem XYRates (hb : 0 < b) (hx : x ∈ domain b) :
    Rate X x (speed b x) (w b x*G x-(w b x+(1-n b x))) ∧
    Rate (Y b) x (speed b x) (w b x*G (b*x)-(w b x-n b x)) := by
  have d1 := rateT hx.1 (unitSpeed hb hx)
  have d2 : Rate (fun z => T (b*z)) x (speed b x) (w b x*G (b*x)) := by
    unfold Rate
    convert (dT (b*x)).comp x (dscale b x) using 1
    have ht := T_pos (mul_pos hb hx.1)
    have hc := cosh_pos (b*x)
    calc
      _ = 2*(b*x)*th (b*x)/cosh (b*x)^2*b * (x*w b x*speed b x) := by
        unfold G
        field_simp
        <;> ring
      _ = _ := by rw [unitSpeed hb hx, mul_one]
  exact ⟨d1.quot (pRate hb hx) (p_pos hx.1).ne', d2.quot (rRate hb hx) hx.2.ne'⟩

theorem nRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (n b) x (speed b x) ((1-n b x)*(1-delta b x)) := by
  have xp : 0 < X x := div_pos (T_pos hx.1) (p_pos hx.1)
  have yp : 0 < Y b x := div_pos (T_pos (mul_pos hb hx.1)) hx.2
  obtain ⟨dx,dy⟩ := XYRates hb hx
  exact (dy.share dx (add_pos yp xp).ne').eq (by unfold n delta; ring)

theorem wRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (w b) x (speed b x) (1-2*n b x+k b x-2*w b x) := by
  have xp : 0 < X x := div_pos (T_pos hx.1) (p_pos hx.1)
  have yp : 0 < Y b x := div_pos (T_pos (mul_pos hb hx.1)) hx.2
  obtain ⟨dx,dy⟩ := XYRates hb hx
  have d1 : Rate (fun _ => 1) x (speed b x) 0 := by
    simp only [Rate, mul_zero, zero_mul]
    exact hasDerivAt_const x 1
  have h : part X (Y b) x = 1-n b x := by
    unfold n part
    rw [add_comm (Y b x)]
    field_simp
    <;> ring
  apply (d1.quot (dx.plus dy (add_pos xp yp).ne') (add_pos xp yp).ne').eq
  rw [h]
  unfold k
  ring

theorem JRate (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (J b) x (speed b x) (j b x) := by
  have dx : Rate (fun z => z) x (speed b x) (w b x) := by
    unfold Rate
    rw [unitSpeed hb hx]
    exact hasDerivAt_id' x
  have ds := (pRate hb hx).plus ((rRate hb hx).scale b)
    (add_pos (p_pos hx.1) (mul_pos hb hx.2)).ne'
  exact (ds.mul (dx.mul (wRate hb hx))).eq (by unfold j ell; ring)

theorem dGscaled (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (fun z => G (b*z)) (-w b x * H (b*x) * speed b x) x := by
  have xp := hx.1
  have wp := posW hb hx
  convert (dG (mul_pos hb hx.1)).comp x (dscale b x) using 1
  unfold speed
  field_simp
  <;> ring

theorem dk (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (k b) ((k b x*(1-2*n b x+k b x-2*w b x) +
       (1-n b x)*n b x*(1-delta b x)*delta b x +
       w b x^2*((1-n b x)*H x+n b x*H (b*x))) * speed b x) x := by
  have dg : HasDerivAt G (-w b x * H x * speed b x) x := by
    have xp : 0 < x := hx.1
    have wp := posW hb hx
    convert dG hx.1 using 1
    unfold speed
    field_simp
    <;> ring
  have dn := (nRate hb hx).deriv
  have dm := dn.const_sub 1
  have de := ((dm.mul dg).const_sub 3).sub (dn.mul (dGscaled hb hx))
  convert (wRate hb hx).deriv.mul de using 1
  unfold k delta
  ring

theorem dj (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (j b) (jz b x * speed b x) x := by
  convert (((ellRate hb hx).deriv.const_add 1).sub
    ((nRate hb hx).deriv.const_mul 3)).add (dk hb hx) using 1
  unfold jz
  ring

end Rect
open Real Set
noncomputable section
namespace Rect

def Good (a j az jz : ℝ) : Prop :=
  ∀ V U : ℝ, 0 < V → 0 < U → V*a+U*j = 0 →
    V*(a^2+az)+U*(j^2+jz)<0

theorem goodPlus {a i az iz : ℝ} (ha : 0 < a) (hi : 0 < i) : Good a i az iz := by
  intro V U hv hu he
  exact ((add_pos (mul_pos hv ha) (mul_pos hu hi)).ne' he).elim

theorem goodMinus {a i az iz : ℝ} (ha : a < 0) (hi : i < 0) : Good a i az iz := by
  intro V U hv hu he
  exact ((add_neg (mul_neg_of_pos_of_neg hv ha) (mul_neg_of_pos_of_neg hu hi)).ne he).elim

theorem goodUniform {a i az iz : ℝ}
    (ha : 4*az + (a-i)^2 < 0) (hi : 4*iz + (a-i)^2 < 0) : Good a i az iz := by
  intro V U hv hu he
  have h := add_neg (mul_neg_of_pos_of_neg hv ha) (mul_neg_of_pos_of_neg hu hi)
  have e : 4*(V*(a^2+az)+U*(i^2+iz)) + (V+U)*(a+i)^2 =
      V*(4*az+(a-i)^2)+U*(4*iz+(a-i)^2) := by
    linear_combination 4*(a+i)*he
  linarith only [h,e,mul_nonneg (add_pos hv hu).le (sq_nonneg (a+i))]

theorem goodCross {a i az iz : ℝ} (gap : 0 < a-i)
    (bound : 0 ≤ a → i ≤ 0 → (-i)*az + a*iz + a*(-i)*(a-i)<0) :
    Good a i az iz := by
  intro V U hv hu he
  have ha : 0 ≤ a := by
    by_contra! h
    exact (add_neg (mul_neg_of_pos_of_neg hv h) (mul_neg_of_pos_of_neg hu (show i < 0 by linarith))).ne he
  have hi : i ≤ 0 := by
    by_contra! h
    exact (add_pos (mul_pos hv (show 0 < a by linarith)) (mul_pos hu h)).ne' he
  have h := mul_neg_of_pos_of_neg (add_pos hv hu) (bound ha hi)
  have e : (a-i)*(V*(a^2+az)+U*(i^2+iz)) =
      (V+U)*((-i)*az+a*iz+a*(-i)*(a-i)) := by
    linear_combination (az-iz+(a-i)*(a+i))*he
  rw [← e] at h
  exact (mul_neg_iff.mp h).resolve_right (by intro t; exact not_lt.mpr gap.le t.1) |>.2

def Shape : Prop := ∀ b x : ℝ, 0 < b → x ∈ domain b →
  Good (1+ell b x-3*q b x) (j b x)
    (ell b x*(1-ell b x)-3*q b x*(1-q b x)) (jz b x)

def vertical (D b x : ℝ) := D^2*q b x*(1-q b x)*(b*(1-q b x)+q b x)
def alpha (b x : ℝ) := 1+ell b x-3*q b x
def S (D b x : ℝ) := vertical D b x + J b x
def slopeS (D b x : ℝ) := vertical D b x * alpha b x + J b x * j b x

variable {D b x : ℝ}
theorem q_bounds (hx : x ∈ domain b) : 0 < q b x ∧ q b x < 1 := by
  have hp := p_pos hx.1
  have hr : 0 < r b x := hx.2
  have h := add_pos hp hr
  exact ⟨div_pos hp h,(div_lt_one h).mpr (lt_add_of_pos_right _ hr)⟩

theorem posVert (hD : 0 < D) (hb : 0 < b) (hx : x ∈ domain b) :
    0 < vertical D b x := by
  obtain ⟨hq,hq'⟩ := q_bounds hx
  have h1 := sub_pos.mpr hq'
  unfold vertical
  positivity

theorem posJ (hb : 0 < b) (hx : x ∈ domain b) : 0 < J b x :=
  mul_pos (add_pos (p_pos hx.1) (mul_pos hb hx.2)) (mul_pos hx.1 (posW hb hx))

theorem shareEll (hb : 0 < b) (hx : x ∈ domain b) :
    q b x/(b*(1-q b x)+q b x) = ell b x := by
  have hp := p_pos hx.1
  have hr : 0 < r b x := hx.2
  have h1 := sub_pos.mpr (q_bounds hx).2
  rw [div_eq_iff (add_pos (mul_pos hb h1) (q_bounds hx).1).ne']
  unfold ell q part
  field_simp
  <;> ring

theorem dvertical (D : ℝ) (hb : 0 < b) (hx : x ∈ domain b) :
    Rate (vertical D b) x (speed b x) (alpha b x) := by
  have hq := qRate hb hx
  have h1 : Rate (fun z => 1-q b z) x (speed b x) (-q b x) := by
    unfold Rate
    convert hq.deriv.const_sub 1 using 1
    ring
  have hp := add_pos (mul_pos hb (sub_pos.mpr (q_bounds hx).2)) (q_bounds hx).1
  have hc : Rate (fun z => b*(1-q b z)+q b z) x (speed b x) (ell b x-q b x) := by
    rw [← shareEll hb hx]
    unfold Rate
    convert ((h1.scale b).deriv.add hq.deriv) using 1
    field_simp
    <;> ring
  exact (((hq.scale (D^2)).mul h1).mul hc).eq (by unfold alpha; ring)

theorem dS (D : ℝ) (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (S D b) (slopeS D b x * speed b x) x := by
  convert (dvertical D hb hx).deriv.add (JRate hb hx).deriv using 1
  unfold slopeS
  ring

theorem dSlope (D : ℝ) (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (slopeS D b)
      ((vertical D b x*(alpha b x^2+(ell b x*(1-ell b x)-3*q b x*(1-q b x))) +
        J b x*(j b x^2+jz b x))*speed b x) x := by
  have da : HasDerivAt (alpha b) ((ell b x*(1-ell b x)-3*q b x*(1-q b x))*speed b x) x := by
    convert ((ellRate hb hx).deriv.const_add 1).sub ((qRate hb hx).deriv.const_mul 3) using 1
    ring
  convert ((dvertical D hb hx).deriv.mul da).add ((JRate hb hx).deriv.mul (dj hb hx)) using 1
  ring

theorem slopeDown (shape : Shape) (hD : 0 < D) (hb : 0 < b) (hx : x ∈ domain b)
    (h : slopeS D b x = 0) :
    ∃ v < (0:ℝ), HasDerivAt (slopeS D b) v x :=
  ⟨_, mul_neg_of_neg_of_pos (shape b x hb hx _ _ (posVert hD hb hx) (posJ hb hx) h)
    (posSpeed hb hx), dSlope D hb hx⟩

end Rect
open Real Set Filter Topology
noncomputable section
namespace Rect

/-- u denotes vertical distance measured down from the upper row. -/
def L (b x u : ℝ) := log (cosh (b*x)) - b*((1+x^2+u^2)/2)
def density (D b : ℝ) (z : ℝ × ℝ) :=
  exp (L 1 z.1 z.2) + b*exp (L b z.1 (D-z.2))

def curve (D b x : ℝ) := (x,D*q b x)
def profile (D b x : ℝ) := density D b (curve D b x)
def F (D b x : ℝ) := log (p x) - log (r b x) - 2 * log b +
  L 1 x (D*q b x) - L b x (D-D*q b x)

theorem rowDeriv {X U : ℝ → ℝ} {x y z : ℝ} (b : ℝ)
    (dx : HasDerivAt X y x) (du : HasDerivAt U z x) :
    HasDerivAt (fun t => L b (X t) (U t)) (b*((th (b*X x)-X x)*y - U x*z)) x := by
  have ch : HasDerivAt (fun t => cosh (b*X t)) (sinh (b*X x)*(b*y)) x :=
    (dx.const_mul b).cosh
  have dh := ch.log (cosh_pos (b*X x)).ne'
  have de := ((((dx.pow 2).const_add 1).add (du.pow 2)).div_const 2).const_mul b
  convert dh.sub de using 1
  unfold th
  ring

theorem denDeriv {X U : ℝ → ℝ} {x y z : ℝ} (D b : ℝ)
    (dx : HasDerivAt X y x) (du : HasDerivAt U z x) :
    HasDerivAt (fun t => density D b (X t,U t))
    (-exp (L 1 (X x) (U x)) * (p (X x)*y + U x*z) +
       b^2*exp (L b (X x) (D-U x)) * (r b (X x)*y + (D-U x)*z)) x := by
  convert (rowDeriv 1 dx du).exp.add
    ((rowDeriv b dx (du.const_sub D)).exp.const_mul b) using 1
  simp only [p,r,one_mul]
  ring

variable {D b x u : ℝ}
theorem inRows (hD : 0 < D) (hb : 0 < b) (hm : IsLocalMax (density D b) (x,u)) :
    0 < u ∧ u < D ∧ exp (L 1 x u)*u = b^2*exp (L b x (D-u))*(D-u) := by
  have hv : IsLocalMax (fun t => density D b (x,t)) u :=
    hm.comp_continuous (g := fun t => (x,t)) (by fun_prop)
  have h := hv.hasDerivAt_eq_zero
    (denDeriv D b (hasDerivAt_const u x) (hasDerivAt_id' u))
  simp only [mul_zero,zero_add,mul_one,neg_mul] at h
  have e : exp (L 1 x u)*u = b^2*exp (L b x (D-u))*(D-u) := by linarith
  have h1 := exp_pos (L 1 x u)
  have h2 := mul_pos (pow_pos hb 2) (exp_pos (L b x (D-u)))
  refine ⟨?_,?_,e⟩
  · by_contra! hle
    have ht := mul_pos h2 (sub_pos.mpr (hle.trans_lt hD))
    linarith only [e, ht, mul_nonpos_of_nonneg_of_nonpos h1.le hle]
  · by_contra! hge
    have hn := mul_nonpos_of_nonneg_of_nonpos h2.le (sub_nonpos.mpr hge)
    linarith only [e,hn,mul_pos h1 (hD.trans_le hge)]

theorem onCurve (hD : 0 < D) (hb : 0 < b) (hx : 0 < x)
    (hm : IsLocalMax (density D b) (x,u)) : x ∈ domain b ∧ u = D*q b x := by
  have hh : IsLocalMax (fun t => density D b (t,u)) x :=
    hm.comp_continuous (g := fun t => (t,u)) (by fun_prop)
  have h := hh.hasDerivAt_eq_zero (denDeriv D b (hasDerivAt_id' x) (hasDerivAt_const x u))
  simp only [mul_one,mul_zero,add_zero,neg_mul] at h
  obtain ⟨_,_,e⟩ := inRows hD hb hm
  have h1 := exp_pos (L 1 x u)
  have h2 := mul_pos (pow_pos hb 2) (exp_pos (L b x (D-u)))
  have rp : 0 < r b x := by
    by_contra! hle
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos h2.le hle,mul_pos h1 (p_pos hx)]
  refine ⟨⟨hx,rp⟩,?_⟩
  unfold q part
  rw [← mul_div_assoc,eq_div_iff (add_pos (p_pos hx) rp).ne']
  apply mul_left_cancel₀ h2.ne'
  linear_combination u*h + p x*e

theorem dF (D : ℝ) (hb : 0 < b) (hx : x ∈ domain b) :
    HasDerivAt (F D b) ((1-S D b x)*speed b x) x := by
  have dq := (qRate hb hx).deriv.const_mul D
  have dl := (pRate hb hx).log (p_pos hx.1).ne'
  have dr := (rRate hb hx).log hx.2.ne'
  have hJ : J b x * speed b x = p x + b*r b x := by
    rw [J, mul_assoc, unitSpeed hb hx,mul_one]
  convert (((dl.sub dr).sub_const (2*log b)).add (rowDeriv 1 (hasDerivAt_id' x) dq)).sub
    (rowDeriv b (hasDerivAt_id' x) (dq.const_sub D)) using 1
  rw [S, sub_mul, add_mul, hJ]
  simp only [one_mul,vertical,p,r]
  ring

theorem profileStep (hD : 0 < D) (hb : 0 < b) (hx : x ∈ domain b)
    (hz : deriv (profile D b) x = 0) : F D b x = 0 := by
  have dq := (qRate hb hx).deriv.const_mul D
  have h := (denDeriv D b (hasDerivAt_id' x) dq).deriv
  unfold profile curve at hz
  rw [h] at hz
  simp only [mul_one,neg_mul] at hz
  have hp := p_pos hx.1
  have hr : 0 < r b x := hx.2
  have eq : p x*(D-D*q b x)=r b x*(D*q b x) := by
    unfold q part
    field_simp
    <;> ring
  obtain ⟨hq,hq'⟩ := q_bounds hx
  have hd := sub_pos.mpr hq'
  have hw := posSpeed hb hx
  have fac : 0 < p x+D*q b x*(D*(q b x*(1-q b x)*speed b x)) := by positivity
  have he : exp (L 1 x (D*q b x))*p x =
      b^2 * exp (L b x (D-D*q b x))*r b x := by
    apply mul_right_cancel₀ fac.ne'
    linear_combination -p x*hz +
       (b^2*exp (L b x (D-D*q b x)) * (D*(q b x*(1-q b x)*speed b x))) * eq
  have hl := congrArg Real.log he
  rw [log_mul (exp_pos _).ne' hp.ne',log_mul (mul_pos (pow_pos hb 2) (exp_pos _)).ne' hr.ne',
    log_mul (pow_pos hb 2).ne' (exp_pos _).ne',log_pow,log_exp,log_exp] at hl
  unfold F
  norm_num at hl
  linarith

theorem positiveChain (shape : Shape) (hD : 0 < D) (hb : 0 < b) :
    Chain (domain b) (profile D b) (F D b) (S D b) (slopeS D b) where
  seg := fun hx hy => segDom hb hx hy
  cf := fun x hx => (denDeriv D b (hasDerivAt_id' x)
    ((qRate hb hx).deriv.const_mul D)).continuousAt
  cF := fun x hx => (dF D hb hx).continuousAt
  cS := fun x hx => (dS D hb hx).continuousAt
  cH := fun x hx => (dSlope D hb hx).continuousAt
  step₁ := fun _ hx => profileStep hD hb hx
  step₂ := by
    intro x hx h
    rw [(dF D hb hx).deriv] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (posSpeed hb hx).ne')).symm
  step₃ := by
    intro x hx h
    rw [(dS D hb hx).deriv] at h
    exact (mul_eq_zero.mp h).resolve_right (posSpeed hb hx).ne'
  down := fun _ hx => slopeDown shape hD hb hx

end Rect
