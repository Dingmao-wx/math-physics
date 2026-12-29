import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp





noncomputable section
open Set
namespace Rings

def U (A t : ℝ) := t^2 + A
def P (A B t : ℝ) := U A t * U B (1-t) -
  3*t*(1-t)*((1-t)*U A t + t*U B (1-t))

theorem ctsOfD {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt

private theorem rise {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {x y : ℝ} (hxy : x < y) (hf : f x < f y) : ∃ t ∈ Ioo x y, 0 < g t := by
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f g hxy
    (ctsOfD h).continuousOn (fun a _ => h a)
  exact ⟨t, ht, e.symm ▸ div_pos (sub_pos.mpr hf) (sub_pos.mpr hxy)⟩

private theorem fall {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {x y : ℝ} (hxy : x < y) (hf : f y < f x) : ∃ t ∈ Ioo x y, g t < 0 := by
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f g hxy
    (ctsOfD h).continuousOn (fun a _ => h a)
  exact ⟨t, ht, e.symm ▸ div_neg_of_neg_of_pos (sub_neg.mpr hf) (sub_pos.mpr hxy)⟩

theorem flat {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    {x y : ℝ} (hxy : x < y) (hf : f x = f y) : ∃ t ∈ Ioo x y, g t = 0 :=
  exists_hasDerivAt_eq_zero hxy (ctsOfD h).continuousOn hf (fun a _ => h a)

private theorem oscillation {f g j k : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (i : ∀ t, HasDerivAt g (j t) t)
    (l : ∀ t, HasDerivAt j (k t) t) (m : StrictAnti k)
    (a : 0 < f 0) (b : 0 < f 1)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1)
    (ex : f x = 0) (ey : f y = 0) (ez : f z = 0) : False := by
  obtain ⟨p, ⟨_, px⟩, hp⟩ := fall h hx (ex ▸ a : f x < f 0)
  obtain ⟨q, ⟨xq, qy⟩, hq⟩ := flat h hxy (ex.trans ey.symm)
  obtain ⟨r, ⟨yr, rz⟩, hr⟩ := flat h hyz (ey.trans ez.symm)
  obtain ⟨s, ⟨zs, _⟩, hs⟩ := rise h hz (ez ▸ b : f z < f 1)
  obtain ⟨u, ⟨_, uq⟩, hu⟩ := rise i (px.trans xq) (hp.trans_eq hq.symm)
  obtain ⟨v, ⟨qv, vr⟩, hv⟩ := flat i (qy.trans yr) (hq.trans hr.symm)
  obtain ⟨w, ⟨rw, _⟩, hw⟩ := rise i (rz.trans zs) (hr.trans_lt hs)
  obtain ⟨c, ⟨_, cv⟩, hc⟩ := fall l (uq.trans qv) (hv.trans_lt hu)
  obtain ⟨d, ⟨vd, _⟩, hd⟩ := rise l (vr.trans rw) (hv.trans_lt hw)
  exact lt_asymm (m (cv.trans vd)) (hc.trans hd)

theorem P_left {A B : ℝ} (a : 0 < A) (b : 0 < B) : 0 < P A B 0 := by
  simp [P, U]
  positivity

theorem P_right {A B : ℝ} (a : 0 < A) (b : 0 < B) : 0 < P A B 1 := by
  simp [P, U]
  positivity

theorem noThree {A B : ℝ} (a : 0 < A) (b : 0 < B)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z < 1)
    (ex : P A B x = 0) (ey : P A B y = 0) (ez : P A B z = 0) : False := by
  let C := 4 - 3*A + 3*B
  let D := 7*A - 2*B - 2
  let g := fun t : ℝ => -8*t^3 + 3*C*t^2 + 2*D*t - 5*A
  let j := fun t : ℝ => -24*t^2 + 6*C*t + 2*D
  let k := fun t : ℝ => -48*t + 6*C
  have h : ∀ t, HasDerivAt (P A B) (g t) t := by
    intro t
    have e : P A B = fun u : ℝ => -2*u^4 + C*u^3 + D*u^2 - 5*A*u + (A+A*B) := by
      funext u
      unfold P U C D
      ring
    rw [e]
    have T := hasDerivAt_id' t
    convert (((((T.pow 4).const_mul (-2)).add ((T.pow 3).const_mul C)).add
      ((T.pow 2).const_mul D)).sub (T.const_mul (5*A))).add_const (A+A*B) using 1
    unfold g
    ring
  have i : ∀ t, HasDerivAt g (j t) t := by
    intro t
    have T := hasDerivAt_id' t
    convert (((((T.pow 3).const_mul (-8)).add ((T.pow 2).const_mul (3*C))).add
      (T.const_mul (2*D))).sub_const (5*A)) using 1
    unfold j
    ring
  have l : ∀ t, HasDerivAt j (k t) t := by
    intro t
    have T := hasDerivAt_id' t
    convert ((((T.pow 2).const_mul (-24)).add (T.const_mul (6*C))).add_const (2*D)) using 1
    unfold k
    ring
  have m : StrictAnti k := by intro u v huv; unfold k; linarith
  exact oscillation h i l m (P_left a b) (P_right a b) hx hxy hyz hz ex ey ez

end Rings
end
noncomputable section
open Set
namespace Rings

def N (A t : ℝ) := t^2 * U A (1-t)^3
def M (A t : ℝ) := (1-t)^2 * U A t^3
def F (A B t : ℝ) := N B t / (N B t + M A t)
def K (q : ℝ) := q^2 / (1 + q^2)
def Df (A B t : ℝ) := 2*t*(1-t)*U A t^2*U B (1-t)^2*P A B t /
  (N B t + M A t)^2

variable {A B x y z w l q : ℝ}

theorem up (a : 0 < A) (t : ℝ) : 0 < U A t := add_pos_of_nonneg_of_pos (sq_nonneg t) a

theorem den (a : 0 < A) (b : 0 < B) (t : ℝ) : 0 < N B t + M A t := by
  unfold N M
  have h := up a t
  have j := up b (1-t)
  by_cases e : t = 0
  · subst t
    simp
    positivity
  · positivity

theorem dF (a : 0 < A) (b : 0 < B) (t : ℝ) : HasDerivAt (F A B) (Df A B t) t := by
  have T := hasDerivAt_id' t
  have S := T.const_sub 1
  have n : HasDerivAt (N B) (2*t*U B (1-t)^3-6*t^2*U B (1-t)^2*(1-t)) t := by
    convert (T.pow 2).mul (((S.pow 2).add_const B).pow 3) using 1
    unfold U
    ring
  have m : HasDerivAt (M A) (-2*(1-t)*U A t^3+6*(1-t)^2*U A t^2*t) t := by
    convert (S.pow 2).mul (((T.pow 2).add_const A).pow 3) using 1
    unfold U
    ring
  convert n.div (n.add m) (den a b t).ne' using 1
  unfold Df P N M
  ring

theorem cF (a : 0 < A) (b : 0 < B) : Continuous (F A B) := ctsOfD (dF a b)

theorem fZero (A B : ℝ) : F A B 0 = 0 := by simp [F, N]
theorem fOne (b : 0 < B) (A : ℝ) : F A B 1 = 1 := by
  simp [F, N, M, U, b.ne']

theorem kBounds (hq : 0 < q) : 0 < K q ∧ K q < 1 := by
  unfold K
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem between (a : 0 < A) (b : 0 < B) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hxy : x < y) (e : F A B x = F A B y) : ∃ t ∈ Ioo x y, P A B t = 0 := by
  obtain ⟨t, ht, h⟩ := flat (dF a b) hxy e
  refine ⟨t, ht, ?_⟩
  have t0 := hx.trans_lt ht.1
  have t1 := sub_pos.mpr (ht.2.trans_le hy)
  have u := up a t
  have v := up b (1-t)
  have non : 2*t*(1-t)*U A t^2*U B (1-t)^2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right
    (pow_ne_zero 2 (den a b t).ne'))).resolve_left non

theorem branch (a : 0 < A) (b : 0 < B) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (h : ∀ t ∈ Ioo x y, P A B t ≠ 0) :
    StrictMonoOn (F A B) (Icc x y) ∨ StrictAntiOn (F A B) (Icc x y) := by
  have aux : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, u < v → F A B u ≠ F A B v := by
    intro u hu v hv uv e
    obtain ⟨t, ht, et⟩ := between a b (hx.trans hu.1) (hv.2.trans hy) uv e
    exact h t ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩ et
  apply ContinuousOn.strictMonoOn_of_injOn_Icc' hxy.le (cF a b).continuousOn
  intro u hu v hv e
  rcases lt_trichotomy u v with hlt | he | hgt
  · exact (aux u hu v hv hlt e).elim
  · exact he
  · exact (aux v hv u hu hgt e.symm).elim

def Hits (A B l q t : ℝ) : Prop := l < t ∧ t < 1 ∧ F A B t = K q
def Three (p : ℝ → Prop) : Prop := ∃ x y z, x < y ∧ y < z ∧ p x ∧ p y ∧ p z
def AtMostThree (p : ℝ → Prop) : Prop :=
  ∀ x y z w, x < y → y < z → z < w → p x → p y → p z → p w → False
def Test (A B l q : ℝ) : Prop :=
  ∃ u v, l < u ∧ u < v ∧ v < 1 ∧ P A B u = 0 ∧ P A B v = 0 ∧
    F A B l < K q ∧ K q < F A B u ∧ F A B v < K q

theorem bound (a : 0 < A) (b : 0 < B) (hl : 0 ≤ l) : AtMostThree (Hits A B l q) := by
  rintro x y z w xy yz zw ⟨lx,_,ex⟩ ⟨ly,y1,ey⟩ ⟨lz,z1,ez⟩ ⟨_,w1,ew⟩
  obtain ⟨u, hu, eu⟩ := between a b (hl.trans lx.le) y1.le xy (ex.trans ey.symm)
  obtain ⟨v, hv, ev⟩ := between a b (hl.trans ly.le) z1.le yz (ey.trans ez.symm)
  obtain ⟨t, ht, et⟩ := between a b (hl.trans lz.le) w1.le zw (ez.trans ew.symm)
  exact noThree a b (hl.trans_lt (lx.trans hu.1)) (hu.2.trans hv.1)
    (hv.2.trans ht.1) (ht.2.trans w1) eu ev et

theorem enough (a : 0 < A) (b : 0 < B) (hq : 0 < q) {u v : ℝ}
    (lu : l < u) (uv : u < v) (v1 : v < 1)
    (el : F A B l < K q) (eu : K q < F A B u) (ev : F A B v < K q) :
    Three (Hits A B l q) := by
  have h := cF a b
  have e1 : K q < F A B 1 := (kBounds hq).2.trans_eq (fOne b A).symm
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo lu.le h.continuousOn
    (show K q ∈ Ioo _ _ from ⟨el,eu⟩)
  obtain ⟨y, hy, ey⟩ := intermediate_value_Ioo' uv.le h.continuousOn
    (show K q ∈ Ioo _ _ from ⟨ev,eu⟩)
  obtain ⟨z, hz, ez⟩ := intermediate_value_Ioo v1.le h.continuousOn
    (show K q ∈ Ioo _ _ from ⟨ev,e1⟩)
  exact ⟨x,y,z,hx.2.trans hy.1,hy.2.trans hz.1,⟨hx.1,hx.2.trans (uv.trans v1),ex⟩,
    ⟨lu.trans hy.1,hy.2.trans v1,ey⟩,⟨lu.trans (uv.trans hz.1),hz.2,ez⟩⟩

theorem criterion (a : 0 < A) (b : 0 < B) (hl : 0 ≤ l) (hq : 0 < q) :
    Three (Hits A B l q) ↔ Test A B l q := by
  constructor
  · rintro ⟨x,y,z,xy,yz,⟨lx,_,ex⟩,⟨ly,y1,ey⟩,⟨_,z1,ez⟩⟩
    obtain ⟨u, hu, eu⟩ := between a b (hl.trans lx.le) y1.le xy (ex.trans ey.symm)
    obtain ⟨v, hv, ev⟩ := between a b (hl.trans ly.le) z1.le yz (ey.trans ez.symm)
    have lu := lx.trans hu.1
    have u0 := hl.trans_lt lu
    have uv := hu.2.trans hv.1
    have v1 := hv.2.trans z1
    refine ⟨u,v,lu,uv,v1,eu,ev,?_⟩
    have left : StrictMonoOn (F A B) (Icc 0 u) := by
      refine (branch a b le_rfl u0 (uv.trans v1).le
        (fun t ht et => noThree a b ht.1 ht.2 uv v1 et eu ev)).resolve_right ?_
      intro h
      have bad := h (left_mem_Icc.mpr u0.le) ⟨(hl.trans lx.le),hu.1.le⟩ (hl.trans_lt lx)
      rw [ex, fZero] at bad
      exact lt_asymm bad (kBounds hq).1
    have right : StrictMonoOn (F A B) (Icc v 1) := by
      refine (branch a b (u0.trans uv).le v1 le_rfl
        (fun t ht et => noThree a b u0 uv ht.1 ht.2 eu ev et)).resolve_right ?_
      intro h
      have bad := h ⟨hv.2.le,z1.le⟩ (right_mem_Icc.mpr v1.le) z1
      rw [ez, fOne b] at bad
      exact lt_asymm bad (kBounds hq).2
    have xm : x ∈ Icc (0:ℝ) u := ⟨hl.trans lx.le,hu.1.le⟩
    exact ⟨(left ⟨hl,lu.le⟩ xm lx).trans_eq ex,
      ex.symm.trans_lt (left xm (right_mem_Icc.mpr u0.le) hu.1),
      (right (left_mem_Icc.mpr v1.le) ⟨hv.2.le,z1.le⟩ hv.2).trans_eq ez⟩
  · rintro ⟨u,v,lu,uv,v1,_,_,el,eu,ev⟩
    exact enough a b hq lu uv v1 el eu ev

end Rings
end
noncomputable section
open Real
namespace Rings

private theorem rational (C H X Y : ℝ) (h : 0 < H) (z : 0 < C-X)
    (e : X^2 + Y^2 = C^2 - H^2) :
    (1 + 2 * (((X * (C+H-X) - Y * (0 - -Y)) / (C+H-X)^2) /
      (1 + (Y / (C+H-X))^2))) / H = 1 / (C-X) := by
  have w : 0 < C+H-X := by linarith
  have u : 0 < (C+H-X)^2 + Y^2 := by positivity
  have p : 1 + (Y / (C+H-X))^2 = ((C+H-X)^2 + Y^2)/(C+H-X)^2 := by
    rw [div_pow, add_div, div_self (by positivity : (C+H-X)^2 ≠ 0)]
  rw [p, div_div_div_cancel_right₀ (by positivity : (C+H-X)^2 ≠ 0)]
  field_simp
  linarith only [congrArg (fun x => x*(C-X+H)) e]

def primitive (C D H t : ℝ) :=
  (t + 2 * arctan (D * sin t / (C+H-D*cos t))) / H

private theorem dPrimitive (C D H t : ℝ) (h : 0 < H) (e : H^2 = C^2-D^2)
    (z : 0 < C-D*cos t) :
    HasDerivAt (primitive C D H) (1 / (C-D*cos t)) t := by
  have wh : C+H-D*cos t ≠ 0 := by linarith
  have s := (hasDerivAt_sin t).const_mul D
  have c := ((hasDerivAt_cos t).const_mul D).const_sub (C+H)
  have d := ((hasDerivAt_id' t).add (((s.div c wh).arctan).const_mul 2)).div_const H
  convert d using 1
  have r := rational C H (D*cos t) (D*sin t) h z (by
    rw [e]
    nlinarith [congrArg (fun x => D^2*x) (sin_sq_add_cos_sq t)])
  simpa only [neg_mul, mul_neg, zero_sub, neg_neg, div_eq_mul_inv, one_mul, mul_comm,
    mul_left_comm, mul_assoc] using r.symm

def average (a s r : ℝ) :=
  (∫ t in (0:ℝ)..2*π, 1 / (r^2+s+a^2-2*a*r*cos t)) / (2*π)

theorem angular (a r : ℝ) {s : ℝ} (hs : 0 < s) :
    average a s r = 1 / √((r^2+s-a^2)^2+4*a^2*s) := by
  let C := r^2+s+a^2
  let D := 2*a*r
  let H := √((r^2+s-a^2)^2+4*a^2*s)
  have z : ∀ t, 0 < C - D*cos t := by
    intro t
    unfold C D
    rcases le_total 0 (2*a*r) with hp | hn
    · nlinarith [sq_nonneg (r-a), mul_le_mul_of_nonneg_left (cos_le_one t) hp]
    · nlinarith [sq_nonneg (r+a), mul_le_mul_of_nonpos_left (neg_one_le_cos t) hn]
  have u : 0 < (r^2+s-a^2)^2+4*a^2*s := by
    by_cases ha : a = 0
    · subst a
      simp
      positivity
    · positivity
  have h := Real.sqrt_pos.2 u
  have e : H^2 = C^2-D^2 := by
    unfold H C D
    rw [Real.sq_sqrt u.le]
    ring
  have cts : Continuous (fun t => 1 / (C-D*cos t)) :=
    continuous_const.div (continuous_const.sub (continuous_const.mul continuous_cos))
      (fun t => (z t).ne')
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => dPrimitive C D H t h e (z t)) (cts.intervalIntegrable 0 (2*π))
  change (∫ t in (0:ℝ)..2*π, 1 / (C-D*cos t)) / (2*π) = 1 / H
  rw [f]
  simp only [primitive, sin_two_pi, sin_zero, mul_zero, zero_div, arctan_zero, add_zero, sub_zero]
  have hp := Real.pi_pos
  field_simp
  exact mul_comm _ _

end Rings
end
noncomputable section
open Real Set
namespace Rings

def gap (R : ℝ) := R^2 - 1
def scale (R s : ℝ) := 4*s / gap R^2
def coord (R s r : ℝ) := (r^2+s-1) / gap R
def cut (R s : ℝ) := max 0 ((s-1)/gap R)
def potential (R s q r : ℝ) := average 1 s r + q * average R s r
def Circle (R s q r : ℝ) : Prop := 0 < r ∧ deriv (potential R s q) r = 0

def W (A t : ℝ) := 1 / √(U A t)
def J (A t : ℝ) := t / (√(U A t))^3

variable {A B R s q r t : ℝ}

theorem gapPos (hR : 1 < R) : 0 < gap R := by unfold gap; nlinarith
theorem scalePos (hR : 1 < R) (hs : 0 < s) : 0 < scale R s := by
  have := gapPos hR
  unfold scale
  positivity

private theorem factor {a d Z u : ℝ} (hd : 0 < d) (hs : 0 < s)
    (e : (r^2+s-a^2)^2+4*a^2*s = d^2 * U Z u) :
    average a s r = W Z u / d := by
  rw [angular a r hs, e, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  unfold W
  simp only [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc, mul_left_comm]

theorem normalized (hR : 1 < R) (hs : 0 < s) (q : ℝ) :
    potential R s q = fun r =>
    (W (scale R s) (coord R s r) + q * W (R^2*scale R s) (1-coord R s r)) / gap R := by
  funext r
  have d := gapPos hR
  have e : average 1 s r = W (scale R s) (coord R s r) / gap R := by
    apply factor d hs
    unfold U scale coord
    field_simp
  have f : average R s r = W (R^2*scale R s) (1-coord R s r) / gap R := by
    apply factor d hs
    unfold U scale coord
    field_simp
    unfold gap
    ring
  unfold potential
  rw [e, f, add_div, mul_div_assoc]

private theorem dW (a : 0 < A) (t : ℝ) : HasDerivAt (W A) (-J A t) t := by
  have u := up a t
  have v := Real.sqrt_pos.2 u
  have du : HasDerivAt (U A) (2*t) t := by
    convert (hasDerivAt_pow 2 t).add_const A using 1
    norm_num
  convert (hasDerivAt_const t (1:ℝ)).div (du.sqrt u.ne') v.ne' using 1
  unfold J
  field_simp
  ring_nf
  rw [show (√(U A t))^3 = U A t * √(U A t) by rw [pow_succ, Real.sq_sqrt u.le]]
  ring

theorem derivative (hR : 1 < R) (hs : 0 < s) (q r : ℝ) :
    deriv (potential R s q) r =
    (q * J (R^2*scale R s) (1-coord R s r) - J (scale R s) (coord R s r)) *
      (2*r/gap R) / gap R := by
  have a := scalePos hR hs
  have b : 0 < R^2*scale R s := by
    have : 0 < R := by linarith
    positivity
  have dc : HasDerivAt (coord R s) (2*r/gap R) r := by
    convert (((hasDerivAt_pow 2 r).add_const s).sub_const 1).div_const (gap R) using 1
    norm_num
  rw [normalized hR hs]
  have d := ((dW a _).comp r dc).add (((dW b _).comp r (dc.const_sub 1)).const_mul q)
  convert (d.div_const (gap R)).deriv using 1
  <;> ring

private theorem squareLevel (a : 0 < A) (b : 0 < B) (t q : ℝ) :
    (J A t)^2 = (q * J B (1-t))^2 ↔ F A B t = K q := by
  have u := up a t
  have v := up b (1-t)
  have dk : 0 < 1+q^2 := by positivity
  unfold F K
  rw [div_eq_div_iff (den a b t).ne' dk.ne']
  unfold J
  rw [mul_pow q, div_pow, div_pow, ← pow_mul, ← pow_mul]
  rw [show 3*2 = (2*3:ℕ) by decide, pow_mul, pow_mul, Real.sq_sqrt u.le,
    Real.sq_sqrt v.le, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  unfold N M
  constructor <;> intro h <;> linarith only [h]

theorem stationary (a : 0 < A) (b : 0 < B) (hq : 0 < q) (t : ℝ) :
    J A t = q * J B (1-t) ↔ 0 < t ∧ t < 1 ∧ F A B t = K q := by
  have u := Real.sqrt_pos.2 (up a t)
  have v := Real.sqrt_pos.2 (up b (1-t))
  constructor
  · intro e
    refine ⟨?_,?_,(squareLevel a b t q).mp (congrArg (fun x : ℝ => x^2) e)⟩
    · by_contra! ht
      have h : 0 < 1-t := by linarith
      have p : 0 < J A t := by rw [e]; unfold J; positivity
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg ht (pow_nonneg u.le 3))) p
    · by_contra! ht
      have p : 0 < q * J B (1-t) := by
        rw [← e]
        have : 0 < t := by linarith
        unfold J
        positivity
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hq.le
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (pow_nonneg v.le 3)))) p
  · rintro ⟨ht,h1,e⟩
    have h := sub_pos.mpr h1
    have p : 0 < J A t := by unfold J; positivity
    have m : 0 < q * J B (1-t) := by unfold J; positivity
    exact (sq_eq_sq₀ p.le m.le).mp ((squareLevel a b t q).mpr e)

theorem circle_iff (hR : 1 < R) (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) :
    Circle R s q r ↔ Hits (scale R s) (R^2*scale R s) (cut R s) q (coord R s r) := by
  have a := scalePos hR hs
  have d := gapPos hR
  have rp : 0 < R := by linarith
  have b : 0 < R^2*scale R s := by positivity
  have lt : (s-1)/gap R < coord R s r := by
    unfold coord
    exact (div_lt_div_iff_of_pos_right d).mpr (by nlinarith)
  have nz : 2*r/gap R ≠ 0 := by positivity
  unfold Circle Hits cut
  rw [and_iff_right hr, derivative hR hs, div_eq_zero_iff, or_iff_left d.ne',
    mul_eq_zero, or_iff_left nz, sub_eq_zero, eq_comm, stationary a b hq, max_lt_iff,
    and_iff_left lt]

end Rings
end
noncomputable section
namespace Rings

variable {R s q x y t : ℝ}

theorem ordered (hR : 1 < R) (s : ℝ) (x0 : 0 < x) (y0 : 0 < y) :
    coord R s x < coord R s y ↔ x < y := by
  unfold coord
  rw [div_lt_div_iff_of_pos_right (gapPos hR)]
  constructor
  · intro h
    by_contra! e
    nlinarith
  · intro h
    nlinarith

theorem liftHit (hR : 1 < R) (hs : 0 < s) (hq : 0 < q)
    (e : Hits (scale R s) (R^2*scale R s) (cut R s) q t) :
    ∃ r, Circle R s q r ∧ coord R s r = t := by
  have c : (s-1)/gap R < t := (max_lt_iff.mp e.1).2
  have d := gapPos hR
  have h : 0 < t*gap R-s+1 := by linarith [(div_lt_iff₀ d).mp c]
  have f : coord R s (Real.sqrt (t*gap R-s+1)) = t := by
    unfold coord
    rw [Real.sq_sqrt h.le, div_eq_iff d.ne']
    ring
  exact ⟨_,(circle_iff hR hs hq (Real.sqrt_pos.2 h)).mpr (f.symm ▸ e),f⟩

theorem upper (hR : 1 < R) (hs : 0 < s) (hq : 0 < q) : AtMostThree (Circle R s q) := by
  intro x y z w xy yz zw ex ey ez ew
  have a := scalePos hR hs
  have rp : 0 < R := by linarith
  have b : 0 < R^2*scale R s := by positivity
  exact bound a b (le_max_left _ _) _ _ _ _
    ((ordered hR s ex.1 ey.1).mpr xy) ((ordered hR s ey.1 ez.1).mpr yz)
    ((ordered hR s ez.1 ew.1).mpr zw) ((circle_iff hR hs hq ex.1).mp ex)
    ((circle_iff hR hs hq ey.1).mp ey) ((circle_iff hR hs hq ez.1).mp ez)
    ((circle_iff hR hs hq ew.1).mp ew)

theorem transfer (hR : 1 < R) (hs : 0 < s) (hq : 0 < q) :
    Three (Circle R s q) ↔ Three (Hits (scale R s) (R^2*scale R s) (cut R s) q) := by
  constructor
  · rintro ⟨x,y,z,xy,yz,ex,ey,ez⟩
    exact ⟨_,_,_,(ordered hR s ex.1 ey.1).mpr xy,(ordered hR s ey.1 ez.1).mpr yz,
      (circle_iff hR hs hq ex.1).mp ex,(circle_iff hR hs hq ey.1).mp ey,
      (circle_iff hR hs hq ez.1).mp ez⟩
  · rintro ⟨u,v,w,uv,vw,eu,ev,ew⟩
    obtain ⟨x,ex,rfl⟩ := liftHit hR hs hq eu
    obtain ⟨y,ey,rfl⟩ := liftHit hR hs hq ev
    obtain ⟨z,ez,rfl⟩ := liftHit hR hs hq ew
    exact ⟨x,y,z,(ordered hR s ex.1 ey.1).mp uv,(ordered hR s ey.1 ez.1).mp vw,ex,ey,ez⟩

theorem sharpTest (hR : 1 < R) (hs : 0 < s) (hq : 0 < q) :
    Three (Circle R s q) ↔ Test (scale R s) (R^2*scale R s) (cut R s) q := by
  have rp : 0 < R := by linarith
  have a := scalePos hR hs
  exact (transfer hR hs hq).trans (criterion a (by positivity) (le_max_left _ _) hq)

theorem doubleRing {b : ℝ} (hR : 1 < R) (hb : 0 < b) (hq : 0 < q) :
    AtMostThree (Circle R (b^2) q) ∧
    (Three (Circle R (b^2) q) ↔ Test (scale R (b^2)) (R^2*scale R (b^2)) (cut R (b^2)) q) :=
  ⟨upper hR (by positivity) hq, sharpTest hR (by positivity) hq⟩

end Rings
end
noncomputable section
open Set
namespace Rings

private theorem middle {q : ℝ} (hq : 0 < q) (low : 16/17 < K q) :
    ∃! t, Hits (2/9) (8/9) 0 q t := by
  let A : ℝ := 2/9
  let B : ℝ := 8/9
  let u : ℝ := 1/3
  have a : 0 < A := by norm_num [A]
  have b : 0 < B := by norm_num [B]
  have hu : 0 < u := by norm_num [u]
  have eu : P A B u = 0 := by norm_num [P,U,A,B,u]
  have fu : F A B u = 16/17 := by norm_num [F,N,M,U,A,B,u]
  have ph : P A B (1/2) < 0 := by norm_num [P,U,A,B]
  have fh : F A B (1/2) < F A B u := by rw [fu]; norm_num [F,N,M,U,A,B]
  have cp : Continuous (P A B) := by unfold P U; fun_prop
  obtain ⟨w, hw, ew⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/2 ≤ 1)
    cp.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨ph,P_right a b⟩)
  have uw : u < w := lt_trans (by norm_num [u]) hw.1
  have w1 := hw.2
  have first : StrictMonoOn (F A B) (Icc 0 u) := by
    refine (branch a b le_rfl hu (uw.trans w1).le
      (fun t ht et => noThree a b ht.1 ht.2 uw w1 et eu ew)).resolve_right ?_
    intro h
    have bad := h (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu
    rw [fu,fZero] at bad
    norm_num at bad
  have mid : StrictAntiOn (F A B) (Icc u w) := by
    refine (branch a b hu.le uw w1.le
      (fun t ht et => noThree a b hu ht.1 ht.2 w1 eu et ew)).resolve_left ?_
    intro h
    exact lt_asymm fh (h (left_mem_Icc.mpr uw.le) ⟨by norm_num [u],hw.1.le⟩
      (by norm_num [u]))
  have last := branch a b (hu.trans uw).le w1 le_rfl
    (fun t ht et => noThree a b hu uw ht.1 ht.2 eu ew et)
  have only : ∀ x, Hits A B 0 q x → x ∈ Icc w 1 := by
    rintro x ⟨hx,h1,e⟩
    refine ⟨?_,h1.le⟩
    by_contra! xw
    have bad : F A B x ≤ F A B u := by
      rcases le_total x u with h | h
      · exact first.monotoneOn ⟨hx.le,h⟩ (right_mem_Icc.mpr hu.le) h
      · exact mid.antitoneOn (left_mem_Icc.mpr uw.le) ⟨h,xw.le⟩ h
    rw [e,fu] at bad
    exact (not_lt_of_ge bad) low
  have h0 : F A B 0 < K q := by rw [fZero]; exact (kBounds hq).1
  have h1 : K q < F A B 1 := by rw [fOne b]; exact (kBounds hq).2
  obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1)
    (cF a b).continuousOn (show K q ∈ Ioo _ _ from ⟨h0,h1⟩)
  have hit : Hits A B 0 q x := ⟨hx.1,hx.2,ex⟩
  refine ⟨x,hit,?_⟩
  intro y hy
  have inj : InjOn (F A B) (Icc w 1) := last.elim (fun h => h.injOn) (fun h => h.injOn)
  exact inj (only y hy) (only x hit) (hy.2.2.trans ex.symm)

theorem reentry {q : ℝ} (hq : 0 < q) (lo : 16 < q^2) (hi : q^2 < 401/25) :
    Three (Circle 2 (1/4) q) ∧ (∃! r, Circle 2 (1/2) q r) ∧
    Three (Circle 2 (27/50) q) := by
  have denK : 0 < 1+q^2 := by positivity
  have low : 16/17 < K q := by
    unfold K
    rw [lt_div_iff₀ denK]
    linarith
  have high : K q < 401/426 := by
    unfold K
    rw [div_lt_iff₀ denK]
    linarith
  have hR : (1:ℝ) < 2 := by norm_num
  refine ⟨?_,?_,?_⟩
  · apply (transfer hR (by norm_num) hq).mpr
    norm_num [scale,gap,cut,max_def]
    apply enough (by norm_num) (by norm_num) hq (u := 1/5) (v := 1/2)
      (by norm_num) (by norm_num) (by norm_num)
    · rw [fZero]; exact (kBounds hq).1
    · exact high.trans (by norm_num [F,N,M,U])
    · exact lt_trans (by norm_num [F,N,M,U]) low
  · have hs : (0:ℝ) < 1/2 := by norm_num
    have unique : ∃! t, Hits (scale 2 (1/2)) (2^2*scale 2 (1/2)) (cut 2 (1/2)) q t := by
      norm_num [scale,gap,cut,max_def]
      exact middle hq low
    obtain ⟨t,hit,one⟩ := unique
    obtain ⟨x,hx,ex⟩ := liftHit hR hs hq hit
    refine ⟨x,hx,?_⟩
    intro y hy
    have ey := one _ ((circle_iff hR hs hq hy.1).mp hy)
    rcases lt_trichotomy y x with e|e|e
    · exact ((ordered hR _ hy.1 hx.1 |>.mpr e).ne (ey.trans ex.symm)).elim
    · exact e
    · exact ((ordered hR _ hx.1 hy.1 |>.mpr e).ne (ex.trans ey.symm)).elim
  · apply (transfer hR (by norm_num) hq).mpr
    norm_num [scale,gap,cut,max_def]
    apply enough (by norm_num) (by norm_num) hq (u := 7/20) (v := 9/20)
      (by norm_num) (by norm_num) (by norm_num)
    · rw [fZero]; exact (kBounds hq).1
    · exact high.trans (by norm_num [F,N,M,U])
    · exact lt_trans (by norm_num [F,N,M,U]) low

#print axioms doubleRing
#print axioms reentry
#print axioms angular
end Rings
end
noncomputable section
open Set Filter
open scoped Topology
namespace Rings

def limiting (t : ℝ) := (1-t)^4 / ((1-t)^4 + t^4)

private theorem atZero (R : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun s => F (scale R s) (R^2 * scale R s) t) (𝓝 0) (𝓝 (limiting t)) := by
  have t0 := ht.1
  have t1 := sub_pos.mpr ht.2
  have e : F (scale R 0) (R^2 * scale R 0) t = limiting t := by
    simp only [scale, mul_zero, zero_div, F, N, M, U, add_zero, limiting]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [← e]
  change ContinuousAt (fun s => F (scale R s) (R^2 * scale R s) t) 0
  unfold F M N U scale
  apply ContinuousAt.div
  · fun_prop
  · fun_prop
  · simp only [mul_zero, zero_div, add_zero]
    positivity

theorem small {R q : ℝ} (hR : 1 < R) (hq : 0 < q) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < s → Three (Circle R s q) := by
  have c : Continuous limiting := by
    unfold limiting
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro x
      by_cases e : x = 0
      · norm_num [e]
      · positivity
  obtain ⟨k0,k1⟩ := kBounds hq
  have e0 : limiting 0 = 1 := by norm_num [limiting]
  have e1 : limiting 1 = 0 := by norm_num [limiting]
  obtain ⟨u, hu, eu⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1)
    c.continuousOn (show (1+K q)/2 ∈ Ioo (limiting 1) (limiting 0) from
      ⟨by linarith,by linarith⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' hu.2.le c.continuousOn
    (show K q/2 ∈ Ioo (limiting 1) (limiting u) from ⟨by linarith,by linarith⟩)
  have h := (atZero R hu).eventually (Ioi_mem_nhds (show K q < limiting u by linarith))
  have j := (atZero R (show v ∈ Ioo (0:ℝ) 1 from ⟨hu.1.trans hv.1,hv.2⟩)).eventually
    (Iio_mem_nhds (show limiting v < K q by linarith))
  filter_upwards [h,j,Iio_mem_nhds (by norm_num : (0:ℝ) < 1)] with s es fs ss
  intro hs
  have a := scalePos hR hs
  have rp : 0 < R := by linarith
  have e : cut R s = 0 := max_eq_left
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ss)) (gapPos hR).le)
  apply (transfer hR hs hq).mpr
  rw [e]
  exact enough a (by positivity) hq hu.1 hv.1 hv.2 (by rw [fZero]; exact k0) es fs

#print axioms small
end Rings
end
