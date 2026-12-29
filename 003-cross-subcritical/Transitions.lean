-- Adapted from Riesz equilibria of the regular cross-polytope, revision 47ba5bb.
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Topology Real
namespace Octa
set_option maxHeartbeats 1200000

lemma mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x) :
    ∃ x ∈ Ioo a b, deriv f x = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)

def Q (k b t : ℝ) := -2*b^2*(k-t)^2*(1-t) +
  b*(3*k^3-6*k^2+5*k^2*t+(6-7*k)*t^2-t^3) +
  (6*k^3-4*k^2+(12*k^2-16*k)*t+(6*k-4)*t^2)

lemma qmono {k b : ℝ} (hk : 2 ≤ k) (hb : 0 < b) :
    StrictMonoOn (fun y => Q k b (y^2)) (Ico (0:ℝ) 1) := by
  intro x hx y hy hxy
  have hs : 0 ≤ x^2 := sq_nonneg _
  have ht : 0 < y^2 := pow_pos (hx.1.trans_lt hxy) 2
  have hst : x^2 < y^2 := by nlinarith [hx.1]
  have ht1 : y^2 < 1 := by nlinarith [hy.1, hy.2]
  change Q k b (x^2) < Q k b (y^2)
  generalize x^2 = s, y^2 = t at *
  have hs1 := hst.trans ht1
  have H : 0 < 5*k^2-(7*k-6)*(s+t)-(s^2+s*t+t^2) := by
    nlinarith [mul_nonneg (show 0 ≤ 7*k-6 by linarith)
      (show 0 ≤ 2-(s+t) by linarith), mul_nonneg (sub_nonneg.mpr hs1.le) (sub_nonneg.mpr ht1.le),
      mul_nonneg hs (sub_nonneg.mpr ht1.le), sq_nonneg (k-2)]
  have K : 0 < 12*k^2-16*k+(6*k-4)*(s+t) := by
    nlinarith [mul_pos (show 0 < 6*k-4 by linarith) (add_pos_of_nonneg_of_pos hs ht)]
  have J : 0 < (k-t)^2+(2*k-s-t)*(1-s) := by
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) (by linarith))
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hst)
    (add_pos (add_pos (mul_pos (show 0 < 2*b^2 by positivity) J) (mul_pos hb H)) K)
    using 1
  unfold Q
  ring

def A (k y : ℝ) := k+y^2
def M (k y : ℝ) := A k y - 2*y
def P (k y : ℝ) := A k y + 2*y
def C (k b y : ℝ) := 2*b*y*(k-y^2)
def U (k b y : ℝ) := A k y*M k y - C k b y*(1-y)
def V (k b y : ℝ) := A k y*P k y + C k b y*(1+y)
def dU (k b y : ℝ) := 2*y*M k y + A k y*(2*y-2) -
    (2*b*(k-3*y^2)*(1-y)-C k b y)
def dV (k b y : ℝ) := 2*y*P k y + A k y*(2*y+2) +
    (2*b*(k-3*y^2)*(1+y)+C k b y)

lemma certificate (k b y : ℝ) :
    (dU k b y * V k b y - U k b y * dV k b y) * (M k y * P k y) +
      4*(k-y^2)*(b+1)*U k b y*V k b y =
    8*b*y^2*(k-y^2)*Q k b (y^2) := by
  unfold dU dV U V C M P A Q
  ring

lemma bounds {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    0 < A k y ∧ 0 < M k y ∧ 0 < P k y ∧ 0 < k-y^2 ∧ 0 < V k b y := by
  have ha : 0 < A k y := by unfold A; nlinarith
  have hm : 0 < M k y := by unfold M A; nlinarith [sq_nonneg (y-1)]
  have hp : 0 < P k y := by unfold P; linarith [hy.1]
  have ht : 0 < k-y^2 := by nlinarith [hy.1,hy.2]
  refine ⟨ha,hm,hp,ht,?_⟩
  have hy0 := hy.1
  unfold V C
  positivity

def R (k b y : ℝ) := (P k y / M k y) ^ (b+1) * (U k b y / V k b y)

lemma basicD (k y : ℝ) :
    HasDerivAt (A k) (2*y) y ∧ HasDerivAt (M k) (2*y-2) y ∧
    HasDerivAt (P k) (2*y+2) y := by
  have ha : HasDerivAt (A k) (2*y) y := by
    unfold A
    convert ((hasDerivAt_id' y).pow 2).const_add k using 1
    norm_num
  have h := (hasDerivAt_id' y).const_mul (2:ℝ)
  rw [mul_one] at h
  exact ⟨ha,ha.sub h,ha.add h⟩

lemma polyD (k b y : ℝ) :
    HasDerivAt (U k b) (dU k b y) y ∧ HasDerivAt (V k b) (dV k b y) y := by
  obtain ⟨ha,hm,hp⟩ := basicD k y
  have hi := hasDerivAt_id' y
  have hc : HasDerivAt (C k b) (2*b*(k-3*y^2)) y := by
    convert (hi.const_mul (2*b)).mul ((hi.pow 2).const_sub k) using 1
    norm_num
    ring
  constructor
  · convert (ha.mul hm).sub (hc.mul (hi.const_sub 1)) using 1
    unfold dU
    ring
  · convert (ha.mul hp).add (hc.mul (hi.const_add 1)) using 1
    unfold dV
    ring

lemma ratioD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (R k b) y ∧ ∃ w : ℝ, 0 < w ∧
    deriv (R k b) y = w * Q k b (y^2) := by
  obtain ⟨_,hm,hp,ht,hv⟩ := bounds hk hb (Ioo_subset_Icc_self hy)
  obtain ⟨_,dm,dp⟩ := basicD k y
  obtain ⟨du,dv⟩ := polyD k b y
  have hpm := div_pos hp hm
  have h : HasDerivAt (fun z => (P k z / M k z) ^ (b+1))
      ((P k y / M k y) ^ (b+1) * (4*(k-y^2)*(b+1)) / (M k y * P k y)) y := by
    convert (dp.div dm hm.ne').rpow_const (p := b+1) (.inl hpm.ne') using 1
    rw [Real.rpow_sub_one hpm.ne']
    field_simp
    unfold M P A
    ring
  have d := h.mul (du.div dv hv.ne')
  have hy0 := hy.1
  refine ⟨d.differentiableAt,
    (P k y / M k y) ^ (b+1) * (8*b*y^2*(k-y^2)) / (M k y * P k y * V k b y ^ 2),
    by positivity, ?_⟩
  unfold R
  rw [d.deriv]
  have eq := certificate k b y
  field_simp
  linear_combination ((P k y / M k y) ^ (b+1)) * V k b y ^ 3 * M k y * P k y * eq

def L (k b y : ℝ) := (M k y / A k y)^(-b)
def B (k b y : ℝ) := (P k y / A k y)^(-b)
def F (k b y : ℝ) := (1-y)*L k b y - (1+y)*B k b y - (2*(3-k)/k)*y
def H (k b y : ℝ) := F k b y / y
def dF (k b y : ℝ) :=
    -L k b y + (1-y)*(L k b y*(2*b*(k-y^2))/(A k y*M k y)) -
    (B k b y - (1+y)*(B k b y*(2*b*(k-y^2))/(A k y*P k y))) - 2*(3-k)/k

lemma forceD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Icc (0:ℝ) 1) :
    HasDerivAt (F k b) (dF k b y) y := by
  obtain ⟨ha,hm,hp,_,_⟩ := bounds hk hb hy
  obtain ⟨da,dm,dp⟩ := basicD k y
  have dl : HasDerivAt (L k b) (L k b y*(2*b*(k-y^2))/(A k y*M k y)) y := by
    have hm' := (div_pos hm ha).ne'
    convert (dm.div da ha.ne').rpow_const (p := -b) (.inl hm') using 1
    rw [Real.rpow_sub_one hm']
    unfold L
    field_simp
    unfold M A
    ring
  have db : HasDerivAt (B k b) (-(B k b y*(2*b*(k-y^2))/(A k y*P k y))) y := by
    have hp' := (div_pos hp ha).ne'
    convert (dp.div da ha.ne').rpow_const (p := -b) (.inl hp') using 1
    rw [Real.rpow_sub_one hp']
    unfold B
    field_simp
    unfold P A
    ring
  have hi := hasDerivAt_id' y
  convert (((hi.const_sub 1).mul dl).sub ((hi.const_add 1).mul db)).sub
    (hi.const_mul (2*(3-k)/k)) using 1
  unfold dF
  ring

lemma shapeD {k b y : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (H k b) y ∧ ∃ w : ℝ, 0 < w ∧
      deriv (H k b) y = w * (1 - R k b y) := by
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨ha,hm,hp,_,hv⟩ := bounds hk hb hy'
  have d := (forceD hk hb hy').div (hasDerivAt_id' y) hy.1.ne'
  have hB : 0 < B k b y := Real.rpow_pos_of_pos (div_pos hp ha) _
  have hy0 := hy.1
  have hk0 : 0 < k := by linarith
  have eq : (P k y / M k y) ^ (b+1) = L k b y / B k b y * (P k y / M k y) := by
    rw [Real.rpow_add (div_pos hp hm), Real.rpow_one]
    unfold L B
    rw [Real.rpow_neg (div_pos hm ha).le, Real.rpow_neg (div_pos hp ha).le,
      inv_div_inv, ← Real.div_rpow (div_pos hp ha).le (div_pos hm ha).le,
      div_div_div_cancel_right₀ ha.ne']
  refine ⟨d.differentiableAt, B k b y * V k b y / (y^2*A k y*P k y),
    by positivity, ?_⟩
  unfold H R
  rw [d.deriv, eq]
  unfold dF F
  field_simp
  unfold U V C
  ring

def diff (s a b t : ℝ) := (a-s*t)^(-b) - (a+s*t)^(-b)
def pair (a b t : ℝ) := (a-2*t)^(-b) + (a+2*t)^(-b)

def dd (s a b t : ℝ) := s*b*((a-s*t)^(-b-1) + (a+s*t)^(-b-1))

lemma derivDiff {s a b t : ℝ} (hm : 0 < a-s*t) (hp : 0 < a+s*t) :
    HasDerivAt (diff s a b) (dd s a b t) t := by
  have h := (hasDerivAt_id' t).const_mul s
  convert ((h.const_sub a).rpow_const (p := -b) (.inl hm.ne')).sub
    ((h.const_add a).rpow_const (p := -b) (.inl hp.ne')) using 1
  unfold dd
  ring

lemma dd_lt {s a b x y : ℝ} (hs : 0 < s) (hb : 0 < b) (hx : 0 ≤ x)
    (hxy : x < y) (hy : s*y < a) : dd s a b x < dd s a b y := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (dd s a b)
      (s^2*b*(b+1)*((a-s*t)^(-b-1-1) - (a+s*t)^(-b-1-1))) t := by
    intro t ht
    have hm : 0 < a-s*t := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt hy)
    have hp : 0 < a+s*t := by linarith [mul_nonneg hs.le (hx.trans ht.1)]
    have h := (hasDerivAt_id' t).const_mul s
    convert (((h.const_sub a).rpow_const (p := -b-1) (.inl hm.ne')).add
      ((h.const_add a).rpow_const (p := -b-1) (.inl hp.ne'))).const_mul (s*b) using 1
    ring
  obtain ⟨t,ht,he⟩ := mvt (f := dd s a b) hxy (fun z hz => (hd z hz).differentiableAt)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv] at he
  have hm := sub_pos.mpr ((mul_lt_mul_of_pos_left ht.2 hs).trans hy)
  have hl : a-s*t < a+s*t := by linarith [mul_pos hs (hx.trans_lt ht.1)]
  have hpow : (a+s*t)^(-b-1-1) < (a-s*t)^(-b-1-1) :=
    Real.rpow_lt_rpow_of_neg hm hl (by linarith)
  apply sub_pos.mp
  apply (div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp
  rw [← he]
  exact mul_pos (by positivity) (sub_pos.mpr hpow)

lemma diff_mvt {s a b x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hxy : x < y) (hy : s*y < a) :
    ∃ t ∈ Ioo x y, dd s a b t = (diff s a b y - diff s a b x)/(y-x) := by
  have hd : ∀ t ∈ Icc x y, HasDerivAt (diff s a b) (dd s a b t) t := by
    intro t ht
    have hm := sub_pos.mpr ((mul_le_mul_of_nonneg_left ht.2 hs.le).trans_lt hy)
    exact derivDiff hm (by linarith [mul_nonneg hs.le (hx.trans ht.1)])
  exact exists_hasDerivAt_eq_slope _ _ hxy
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))

lemma secant {a b x y w : ℝ} (hb : 0 < b) (hx : 0 < x) (hxy : x < y)
    (hy : 2*y < a) (ex : diff 2 a b x = x*w) (ey : diff 2 a b y = y*w) : False := by
  obtain ⟨t,ht,et⟩ := diff_mvt (b := b) (s := 2) (a := a) (by norm_num) le_rfl hx (by linarith)
  obtain ⟨u,hu,eu⟩ := diff_mvt (b := b) (by norm_num) hx.le hxy hy
  have h := dd_lt (s := 2) (a := a) (by norm_num) hb ht.1.le (ht.2.trans hu.1) (by linarith [hu.2])
  rw [et,eu,ex,ey,show diff 2 a b 0 = 0 by simp [diff],sub_zero,sub_zero,
    ← sub_mul,mul_div_cancel_left₀ _ hx.ne',mul_div_cancel_left₀ _ (sub_ne_zero.mpr hxy.ne')] at h
  exact lt_irrefl _ h

end Octa
open Octa
namespace Cross
def Fn (n k b y : ℝ) := F k b y - (2*(n-3)/k)*y
def Hn (n k b y : ℝ) := H k b y - 2*(n-3)/k

lemma Fn_eq {y : ℝ} (n k b : ℝ) (hy : y ≠ 0) : Fn n k b y = y * Hn n k b y := by
  unfold Fn Hn H
  field_simp
  ring

def G (n k b t : ℝ) :=
  let a := 1+k*t^2
  diff 2 a b t - t*(k*pair a b t + 2*(n-k)*a^(-b))

lemma rad_neg {n k b t : ℝ} (hk : 1 ≤ k) (hk' : k ≤ n) (h : 1 ≤ k*t)
    (ht : 0 < t) : G n k b t < 0 := by
  let a := 1+k*t^2
  have ha : 0 < a := by unfold a; nlinarith [sq_nonneg t]
  have hm : 0 ≤ a-2*t := by unfold a; nlinarith [sq_nonneg (t-1),sq_nonneg t]
  have hp : 0 < a+2*t := by linarith
  have e : G n k b t = (1-k*t)*(a-2*t)^(-b) -
      (1+k*t)*(a+2*t)^(-b) - 2*(n-k)*t*a^(-b) := by
    unfold G diff pair a
    ring
  rw [e]
  have q := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.rpow_nonneg hm (-b))
  have w := mul_pos (show 0 < 1+k*t by linarith) (Real.rpow_pos_of_pos hp (-b))
  have g : 0 ≤ n-k := by linarith
  exact sub_neg.mpr ((sub_neg.mpr (q.trans_lt w)).trans_le (by positivity))

lemma rescale {n k b t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) :
    Fn n k b (k*t) = G n k b t / (1+k*t^2)^(-b) := by
  have hk0 : 0 < k := by linarith
  have ha : 0 < 1+k*t^2 := by positivity
  have hm : 0 < 1+k*t^2-2*t := by nlinarith [sq_nonneg (t-1),sq_nonneg t]
  have hp : 0 < 1+k*t^2+2*t := by positivity
  have lm : M k (k*t) / A k (k*t) = (1+k*t^2-2*t)/(1+k*t^2) := by
    have h : 0 < A k (k*t) := by unfold A; positivity
    apply (div_eq_div_iff h.ne' ha.ne').mpr
    unfold M A
    ring
  have lp : P k (k*t) / A k (k*t) = (1+k*t^2+2*t)/(1+k*t^2) := by
    have h : 0 < A k (k*t) := by unfold A; positivity
    apply (div_eq_div_iff h.ne' ha.ne').mpr
    unfold P A
    ring
  have hw := Real.rpow_pos_of_pos ha (-b)
  unfold Fn F L B G diff pair
  rw [lm,lp,Real.div_rpow hm.le ha.le,Real.div_rpow hp.le ha.le]
  field_simp
  ring

end Cross
end

/- Shape -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

abbrev I := Ioo (0:ℝ) 1
abbrev J := Icc (0:ℝ) 1

def h (n k b : ℝ) := dslope (Fn n k b) 0

lemma fD (n : ℝ) (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ J) :
    HasDerivAt (Fn n k b) (dF k b y - 2*(n-3)/k) y := by
  simpa only [mul_one] using (forceD hk hb hy).sub
    ((hasDerivAt_id' y).const_mul (2*(n-3)/k))

lemma fzero (n k b : ℝ) : Fn n k b 0 = 0 := by simp [Fn,F,L,B,M,P,A]

lemma hzero (n : ℝ) (hk : 2 ≤ k) (hb : 0 < b) :
    h n k b 0 = (4*b-2*n)/k := by
  have hk0 : 0 < k := by linarith
  rw [h, dslope_same, (fD n hk hb (y := 0) (by simp [J])).deriv]
  simp [dF,L,B,M,P,A,hk0.ne']
  field_simp
  ring

lemma mul_h (n k b y : ℝ) : y * h n k b y = Fn n k b y := by
  simpa only [sub_zero,smul_eq_mul,fzero,h] using sub_smul_dslope (Fn n k b) 0 y

lemma hcont (n : ℝ) (hk : 2 ≤ k) (hb : 0 < b) : ContinuousOn (h n k b) J := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rcases eq_or_ne y 0 with rfl|hne
  · exact continuousAt_dslope_same.mpr (fD n hk hb hy).differentiableAt
  · exact (continuousAt_dslope_of_ne hne).mpr (fD n hk hb hy).continuousAt

lemma hdif (n : ℝ) (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ I) :
    DifferentiableAt ℝ (h n k b) y ∧
    ∃ w : ℝ, 0 < w ∧ deriv (h n k b) y = w * (1 - R k b y) := by
  have eq : h n k b =ᶠ[𝓝 y] Hn n k b := by
    filter_upwards [lt_mem_nhds hy.1] with t ht
    exact mul_left_cancel₀ (ne_of_gt ht) ((mul_h n k b t).trans (Fn_eq n k b (ne_of_gt ht)))
  obtain ⟨hd,w,hw,e⟩ := shapeD hk hb hy
  have hh := hd.hasDerivAt.sub_const (2*(n-3)/k)
  have ha : HasDerivAt (h n k b) (deriv (H k b) y) y := hh.congr_of_eventuallyEq eq
  exact ⟨ha.differentiableAt,w,hw,ha.deriv.trans e⟩

lemma hstep (n : ℝ) (hk : 2 ≤ k) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t ∈ Ioo x y, ∃ w : ℝ, 0 < w ∧ h n k b y - h n k b x = w * (1-R k b t) := by
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope (h n k b) hxy
    ((hcont n hk hb).mono (Icc_subset_Icc hx hy))
    (fun u hu => (hdif n hk hb ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩).1.differentiableWithinAt)
  obtain ⟨w,hw,he⟩ := (hdif n hk hb ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩).2
  refine ⟨t,ht,w*(y-x),mul_pos hw (sub_pos.mpr hxy),?_⟩
  rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp e,he]
  ring

lemma rstep (hk : 2 ≤ k) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    ∃ t ∈ Ioo x y, ∃ w : ℝ, 0 < w ∧ R k b y - R k b x = w * Q k b (t^2) := by
  have hc : ContinuousOn (R k b) (Icc x y) := by
    intro u hu
    obtain ⟨_,hm,hp,_,hv⟩ := bounds hk hb ⟨hx.trans hu.1,hu.2.trans hy⟩
    have d := (basicD k u).2
    have p := polyD k b u
    exact (((d.2.div d.1 hm.ne').rpow_const (p := b+1) (.inl (div_pos hp hm).ne')).mul
      (p.1.div p.2 hv.ne')).continuousAt.continuousWithinAt
  obtain ⟨t,ht,e⟩ := exists_deriv_eq_slope (R k b) hxy hc
    (fun u hu => (ratioD hk hb ⟨hx.trans_lt hu.1,hu.2.trans_le hy⟩).1.differentiableWithinAt)
  obtain ⟨w,hw,he⟩ := (ratioD hk hb ⟨hx.trans_lt ht.1,ht.2.trans_le hy⟩).2
  refine ⟨t,ht,w*(y-x),mul_pos hw (sub_pos.mpr hxy),?_⟩
  rw [← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp e,he]
  ring

lemma rzero (hk : 2 ≤ k) (b : ℝ) : R k b 0 = 1 := by
  have hk0 : 0 < k := by linarith
  simp [R,U,V,C,M,P,A,hk0.ne']

lemma qzero (k b : ℝ) : Q k b (0^2) = k^2*(b+2)*(3*k-2*b-2) := by unfold Q; ring

lemma turnUnique (hk : 2 ≤ k) (hb : 0 < b) (hx : x ∈ I) (hy : y ∈ I)
    (ex : R k b x = 1) (ey : R k b y = 1) : x = y := by
  have aux (a c : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1)
      (ea : R k b a = 1) (ec : R k b c = 1) : False := by
    obtain ⟨s,hs,u,hu,h1⟩ := rstep hk hb le_rfl ha (hac.trans hc).le
    obtain ⟨t,ht,v,hv,h2⟩ := rstep hk hb ha.le hac hc.le
    rw [rzero hk,ea,sub_self] at h1
    rw [ec,ea,sub_self] at h2
    have m : Q k b (s^2) < Q k b (t^2) := qmono hk hb
      ⟨hs.1.le,hs.2.trans (hac.trans hc)⟩ ⟨(ha.trans ht.1).le,ht.2.trans hc⟩ (hs.2.trans ht.1)
    rw [(mul_eq_zero.mp h1.symm).resolve_left hu.ne',
      (mul_eq_zero.mp h2.symm).resolve_left hv.ne'] at m
    exact lt_irrefl _ m
  exact le_antisymm (le_of_not_gt fun e => aux y x hy.1 e hx.2 ey ex)
    (le_of_not_gt fun e => aux x y hx.1 e hy.2 ex ey)

lemma vanish (hk : 2 ≤ k) (hb : 0 < b) (hn : 2*b ≤ n) (hkb : 2*b+2 ≤ 3*k)
    (hy : y ∈ I) : Fn n k b y < 0 := by
  obtain ⟨t,ht,u,hu,e⟩ := hstep n hk hb le_rfl hy.1 hy.2.le
  obtain ⟨s,hs,v,hv,f⟩ := rstep hk hb le_rfl ht.1 (ht.2.trans hy.2).le
  have m : Q k b (0^2) < Q k b (s^2) := qmono hk hb ⟨le_rfl,one_pos⟩
    ⟨hs.1.le,hs.2.trans (ht.2.trans hy.2)⟩ hs.1
  rw [qzero] at m
  have q : 0 < Q k b (s^2) := lt_of_le_of_lt
    (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) m
  rw [rzero hk] at f
  have r := sub_pos.mp (f.symm ▸ mul_pos hv q : 0 < R k b t - 1)
  rw [← mul_h n k b y]
  apply mul_neg_of_pos_of_neg hy.1
  rw [hzero n hk hb] at e
  exact lt_of_lt_of_le (sub_neg.mp (e.symm ▸ mul_neg_of_pos_of_neg hu (sub_neg.mpr r) :
    h n k b y - (4*b-2*n)/k < 0)) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
end Cross
end

/- Roots -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}


def posAt (n k b : ℝ) := ∃ y ∈ I, 0 < Fn n k b y
def root (n k b y : ℝ) := y ∈ I ∧ Fn n k b y = 0
def foldAt (n k b y : ℝ) := root n k b y ∧ R k b y = 1

lemma posTop (hk : 2 ≤ k) (hb : 0 < b) (hn : 2*b = n) (hkb : 3*k < 2*b+2) :
    posAt n k b := by
  have hq : Q k b (0^2) < 0 := by
    rw [qzero]
    exact mul_neg_of_pos_of_neg (mul_pos (by nlinarith) (by linarith)) (by linarith)
  have hc : Continuous (fun s : ℝ => Q k b (s^2)) := by unfold Q; fun_prop
  have he : ∀ᶠ s : ℝ in 𝓝[>] 0, Q k b (s^2) < 0 :=
    (hc.continuousAt.continuousWithinAt).eventually (gt_mem_nhds hq)
  have he' : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ I :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))
  obtain ⟨y,hy,q⟩ := (he'.and he).exists
  obtain ⟨t,ht,u,hu,e⟩ := hstep n hk hb le_rfl hy.1 hy.2.le
  obtain ⟨s,hs,v,hv,f⟩ := rstep hk hb le_rfl ht.1 (ht.2.trans hy.2).le
  have m : Q k b (s^2) < Q k b (y^2) :=
    qmono hk hb ⟨hs.1.le,hs.2.trans (ht.2.trans hy.2)⟩ ⟨hy.1.le,hy.2⟩ (hs.2.trans ht.2)
  rw [rzero hk] at f
  have r : R k b t < 1 := sub_neg.mp (by rw [f]; exact mul_neg_of_pos_of_neg hv (m.trans q))
  rw [hzero n hk hb,show 4*b-2*n = 0 by linarith,zero_div,sub_zero] at e
  refine ⟨y,hy,?_⟩
  rw [← mul_h n k b y,e]
  exact mul_pos hy.1 (mul_pos hu (sub_pos.mpr r))

lemma fone (hk : 2 ≤ k) (hn : k ≤ n) (b : ℝ) : Fn n k b 1 < 0 := by
  have hk0 : 0 < k := by linarith
  have he : k*(1/k) = 1 := by field_simp
  have g := rescale (n := n) (b := b) hk (one_div_pos.mpr hk0)
  rw [he] at g
  rw [g]
  exact div_neg_of_neg_of_pos (rad_neg (by linarith) hn he.ge (one_div_pos.mpr hk0))
    (by positivity)

lemma root_h (hy : y ∈ I) : root n k b y ↔ h n k b y = 0 := by
  rw [root, and_iff_right hy, ← mul_h n k b y, mul_eq_zero, or_iff_right hy.1.ne']

lemma between (hk : 2 ≤ k) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1)
    (ex : h n k b x = 0) (ey : h n k b y = 0) :
    ∃ t ∈ Ioo x y, R k b t = 1 := by
  obtain ⟨t,ht,u,hu,e⟩ := hstep n hk hb hx hxy hy.le
  rw [ex,ey,sub_zero] at e
  exact ⟨t,ht,(sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hu.ne')).symm⟩

lemma noThree (hk : 2 ≤ k) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z < 1) (ex : h n k b x = 0) (ey : h n k b y = 0) (ez : h n k b z = 0) :
    False := by
  obtain ⟨s,hs,f⟩ := between hk hb hx hxy (hyz.trans hz) ex ey
  obtain ⟨t,ht,g⟩ := between hk hb (hx.trans hxy.le) hyz hz ey ez
  exact (hs.2.trans ht.1).ne (turnUnique hk hb
    ⟨hx.trans_lt hs.1, hs.2.trans (hyz.trans hz)⟩
    ⟨(hx.trans_lt hxy).trans ht.1, ht.2.trans hz⟩ f g)

lemma onlyFold (hk : 2 ≤ k) (hb : 0 < b) (fx : foldAt n k b x)
    (ry : root n k b y) : y = x := by
  have hx := fx.1.1
  have hy := ry.1
  have ex := (root_h hx).mp fx.1
  have ey := (root_h hy).mp ry
  rcases lt_trichotomy y x with e|e|e
  · obtain ⟨t,ht,g⟩ := between hk hb hy.1.le e hx.2 ey ex
    exact (ht.2.ne (turnUnique hk hb ⟨hy.1.trans ht.1,ht.2.trans hx.2⟩ hx g fx.2)).elim
  · exact e
  · obtain ⟨t,ht,g⟩ := between hk hb hx.1.le e hy.2 ex ey
    exact (ht.1.ne (turnUnique hk hb hx ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩ fx.2 g)).elim

lemma peakFold (hk : 2 ≤ k) (hb : 0 < b) (rx : root n k b x) (neg : ¬posAt n k b) :
    foldAt n k b x := by
  have hm : IsLocalMax (h n k b) x := by
    filter_upwards [isOpen_Ioo.mem_nhds rx.1] with y hy
    change h n k b y ≤ h n k b x
    rw [(root_h rx.1).mp rx]
    exact le_of_not_gt fun e => neg ⟨y,hy,by rw [← mul_h n k b y]; exact mul_pos hy.1 e⟩
  obtain ⟨w,hw,e⟩ := (hdif n hk hb rx.1).2
  rw [hm.deriv_eq_zero] at e
  exact ⟨rx,(sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hw.ne')).symm⟩

lemma outerRoot (hk : 2 ≤ k) (hn : k ≤ n) (hb : 0 < b) (hx : x ∈ I)
    (hp : 0 < Fn n k b x) : ∃ y, x < y ∧ root n k b y := by
  have hc : ContinuousOn (Fn n k b) (Icc x 1) :=
    fun y hy => (fD n hk hb ⟨hx.1.le.trans hy.1,hy.2⟩).continuousAt.continuousWithinAt
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo' hx.2.le hc
    (show (0:ℝ) ∈ Ioo _ _ from ⟨fone hk hn b,hp⟩)
  exact ⟨y,hy.1,⟨hx.1.trans hy.1,hy.2⟩,ey⟩

lemma twoRoots (hk : 2 ≤ k) (hn : k ≤ n) (hb : 0 < b) (hlt : 2*b < n)
    (hp : posAt n k b) : ∃ x y, x < y ∧ root n k b x ∧ root n k b y ∧
      ∀ z, root n k b z → z = x ∨ z = y := by
  obtain ⟨s,hs,ps⟩ := hp
  obtain ⟨y,sy,ry⟩ := outerRoot hk hn hb hs ps
  have neg : h n k b 0 < 0 := by
    rw [hzero n hk hb]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← mul_h n k b s] at ps
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo hs.1.le
    ((hcont n hk hb).mono (Icc_subset_Icc le_rfl hs.2.le))
    (show (0:ℝ) ∈ Ioo _ _ from ⟨neg,pos_of_mul_pos_right ps hs.1.le⟩)
  have xy := hx.2.trans sy
  have ey := (root_h ry.1).mp ry
  refine ⟨x,y,xy,(root_h ⟨hx.1,hx.2.trans hs.2⟩).mpr ex,ry,?_⟩
  intro z rz
  have ez := (root_h rz.1).mp rz
  rcases lt_trichotomy z x with e|e|e
  · exact (noThree hk hb rz.1.1.le e xy ry.1.2 ez ex ey).elim
  · exact .inl e
  rcases lt_trichotomy z y with g|g|g
  · exact (noThree hk hb hx.1.le e g ry.1.2 ex ez ey).elim
  · exact .inr g
  · exact (noThree hk hb hx.1.le xy g rz.1.2 ex ey ez).elim

lemma topRoot (hk : 2 ≤ k) (hn : k ≤ n) (hb : 0 < b) (ht : 2*b = n)
    (ha : 3*k < n+2) : ∃! y, root n k b y := by
  obtain ⟨s,hs,ps⟩ := posTop hk hb ht (by linarith)
  obtain ⟨y,_,ry⟩ := outerRoot hk hn hb hs ps
  refine ⟨y,ry,?_⟩
  intro z rz
  have ez := (root_h rz.1).mp rz
  have ey := (root_h ry.1).mp ry
  have e0 : h n k b 0 = 0 := by rw [hzero n hk hb,show 4*b-2*n = 0 by linarith,zero_div]
  rcases lt_trichotomy z y with e|e|e
  · exact (noThree hk hb le_rfl rz.1.1 e ry.1.2 e0 ez ey).elim
  · exact e
  · exact (noThree hk hb le_rfl ry.1.1 e rz.1.2 e0 ey ez).elim
end Cross
end

/- Cut -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

variable {c : ℝ}

lemma incB (n : ℝ) (hk : 2 ≤ k) (hy : y ∈ I) (hbc : b < c) :
    Fn n k b y < Fn n k c y := by
  obtain ⟨ha,hm,_,_,_⟩ := bounds hk one_pos (Ioo_subset_Icc_self hy)
  have l : L k b y < L k c y :=
    rpow_lt_rpow_of_exponent_gt (div_pos hm ha)
      ((div_lt_one ha).mpr (by unfold M; linarith [hy.1])) (neg_lt_neg hbc)
  have r : B k c y < B k b y :=
    rpow_lt_rpow_of_exponent_lt ((one_lt_div ha).mpr (by unfold P; linarith [hy.1]))
      (neg_lt_neg hbc)
  unfold Fn F
  have lp := mul_lt_mul_of_pos_left l (sub_pos.mpr hy.2)
  have rp := mul_lt_mul_of_pos_left r (show 0 < 1+y by linarith [hy.1])
  linarith only [lp,rp]

lemma joint (n : ℝ) (hk : 2 ≤ k) (a : ℝ × ℝ) (ha : a.2 ∈ J) :
    ContinuousAt (fun w : ℝ × ℝ => Fn n k w.1 w.2) a := by
  obtain ⟨hA,hm,hp,_,_⟩ := bounds hk one_pos ha
  obtain ⟨dA,dm,dp⟩ := basicD k a.2
  have l : ContinuousAt (fun w : ℝ × ℝ => L k w.1 w.2) a :=
    (((dm.div dA hA.ne').continuousAt.comp (continuous_snd.continuousAt (x := a))).rpow
      continuous_fst.continuousAt.neg (.inl (div_pos hm hA).ne'))
  have r : ContinuousAt (fun w : ℝ × ℝ => B k w.1 w.2) a :=
    (((dp.div dA hA.ne').continuousAt.comp (continuous_snd.continuousAt (x := a))).rpow
      continuous_fst.continuousAt.neg (.inl (div_pos hp hA).ne'))
  unfold Fn F
  exact ((((continuousAt_const.sub continuous_snd.continuousAt).mul l).sub
    ((continuousAt_const.add continuous_snd.continuousAt).mul r)).sub
    (continuousAt_const.mul continuous_snd.continuousAt)).sub
    (continuousAt_const.mul continuous_snd.continuousAt)

lemma lowerPos (hk : 2 ≤ k) (hbc : c < b) (hp : posAt n k b) :
    ∃ a ∈ Ioo c b, posAt n k a := by
  obtain ⟨y,hy,py⟩ := hp
  have ct : ContinuousAt (fun a => Fn n k a y) b :=
    (joint n hk (b,y) (Ioo_subset_Icc_self hy)).comp (f := fun a : ℝ => (a,y)) (x := b)
      (continuousAt_id.prodMk continuousAt_const)
  have ev : ∀ᶠ a : ℝ in 𝓝[<] b, 0 < Fn n k a y :=
    ct.continuousWithinAt.eventually (lt_mem_nhds py)
  have el : ∀ᶠ a : ℝ in 𝓝[<] b, c < a := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hbc)
  have er : ∀ᶠ a : ℝ in 𝓝[<] b, a < b := self_mem_nhdsWithin
  obtain ⟨a,hp',hl,hr⟩ := (ev.and (el.and er)).exists
  exact ⟨a,⟨hl,hr⟩,y,hy,hp'⟩

lemma barrier (hk : 2 ≤ k) (hb : 0 < b) (hn : 2*b < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ≤ b, ∀ y ∈ I, 0 ≤ Fn n k a y → δ ≤ y := by
  have h0 : h n k b 0 < 0 := by
    rw [hzero n hk hb]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have ct : ContinuousAt (h n k b) 0 :=
    continuousAt_dslope_same.mpr (fD n hk hb (y := 0) (by simp [J])).differentiableAt
  have ev : ∀ᶠ y : ℝ in 𝓝[>] 0, h n k b y < 0 :=
    ct.continuousWithinAt.eventually (gt_mem_nhds h0)
  obtain ⟨δ,hδ,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  refine ⟨δ,hδ,?_⟩
  intro a hab y hy hfy
  by_contra! hl
  have hyb : Fn n k b y < 0 := by
    rw [← mul_h n k b y]
    exact mul_neg_of_pos_of_neg hy.1 (sub ⟨hy.1,hl⟩)
  rcases hab.eq_or_lt with rfl|h'
  · exact not_le_of_gt hyb hfy
  · exact not_le_of_gt hyb (hfy.trans (incB n hk hy h').le)

def Cut (n k c : ℝ) := (3*k-2)/2 < c ∧ c < n/2 ∧
  (∃ y, root n k c y) ∧ ¬posAt n k c

lemma cutExists (hk : 2 ≤ k) (hn : k ≤ n) (ha : 3*k < n+2) :
    ∃ c, Cut n k c := by
  let a := (3*k-2)/2
  have h0 : 0 < a := by unfold a; linarith
  obtain ⟨b,⟨hab,hbn⟩,pb⟩ := lowerPos hk (show a < n/2 by unfold a; linarith)
    (posTop hk (by linarith) (by ring : 2*(n/2) = n) (by linarith))
  obtain ⟨δ,hδ,hbar⟩ := barrier hk (h0.trans hab) (by linarith : 2*b < n)
  let box := Icc a b ×ˢ Icc δ 1
  let S := {w : ℝ × ℝ | w ∈ box ∧ 0 ≤ Fn n k w.1 w.2}
  have compact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun w : ℝ × ℝ => Fn n k w.1 w.2) box :=
    fun w hw => (joint n hk w ⟨hδ.le.trans hw.2.1,hw.2.2⟩).continuousWithinAt
  have sc : IsCompact S := compact.of_isClosed_subset
    (compact.isClosed.isClosed_le continuousOn_const hc) (fun _ hw => hw.1)
  obtain ⟨u,hu,pu⟩ := pb
  have sne : S.Nonempty :=
    ⟨(b,u),⟨⟨hab.le,le_rfl⟩,hbar b le_rfl u hu pu.le,hu.2.le⟩,pu.le⟩
  obtain ⟨⟨c,y⟩,⟨⟨⟨ac,cb⟩,dy,y1⟩,py⟩,hmin⟩ :=
    sc.exists_isMinOn sne continuous_fst.continuousOn
  change a ≤ c at ac
  change c ≤ b at cb
  change δ ≤ y at dy
  change y ≤ 1 at y1
  change 0 ≤ Fn n k c y at py
  have hy : y ∈ I := ⟨hδ.trans_le dy,y1.lt_of_ne (by
    intro e; rw [e] at py; exact not_le_of_gt (fone hk hn c) py)⟩
  have hac : a < c := ac.lt_of_ne (by
    intro e
    have hlo : 2*c+2 ≤ 3*k := by unfold a at e; linarith
    exact not_le_of_gt (vanish hk (h0.trans_le ac) (by linarith : 2*c ≤ n) hlo hy) py)
  have neg : ¬posAt n k c := by
    intro pos
    obtain ⟨t,⟨at',tc⟩,v,hv,pv⟩ := lowerPos hk hac pos
    have tb := tc.le.trans cb
    have mem : (t,v) ∈ S := ⟨⟨⟨at'.le,tb⟩,hbar t tb v hv pv.le,hv.2.le⟩,pv.le⟩
    exact not_le_of_gt tc (show c ≤ t from isMinOn_iff.mp hmin _ mem)
  exact ⟨c,hac,cb.trans_lt hbn,⟨y,hy,le_antisymm
    (le_of_not_gt (fun h' => neg ⟨y,hy,h'⟩)) py⟩,neg⟩

lemma above (hk : 2 ≤ k) (hc : Cut n k c) (hlt : c < b) : posAt n k b := by
  obtain ⟨y,hy,ey⟩ := hc.2.2.1
  exact ⟨y,hy,lt_of_eq_of_lt ey.symm (incB n hk hy hlt)⟩

lemma below (hk : 2 ≤ k) (hc : Cut n k c) (hlt : b < c) (y : ℝ) (hy : y ∈ I) :
    Fn n k b y < 0 := by
  exact lt_of_lt_of_le (incB n hk hy hlt)
    (le_of_not_gt fun e => hc.2.2.2 ⟨y,hy,e⟩)

lemma atCut (hk : 2 ≤ k) (hc : Cut n k c) :
    ∃ x, foldAt n k c x ∧ ∀ y, root n k c y → y = x := by
  have hcp : 0 < c := by linarith [hc.1]
  obtain ⟨x,hx⟩ := hc.2.2.1
  have hf := peakFold hk hcp hx hc.2.2.2
  exact ⟨x,hf,fun _ => onlyFold hk hcp hf⟩

lemma foldUnique (hk : 2 ≤ k) (hn : k ≤ n) (hc : Cut n k c)
    (hb : 0 < b) (hlt : 2*b < n) (fx : foldAt n k b x) : b = c := by
  rcases lt_trichotomy b c with e|e|e
  · exact ((below hk hc e x fx.1.1).ne fx.1.2).elim
  · exact e
  · obtain ⟨s,t,st,rs,rt,_⟩ := twoRoots hk hn hb hlt (above hk hc e)
    exact (st.ne ((onlyFold hk hb fx rs).trans (onlyFold hk hb fx rt).symm)).elim
end Cross
end

/- Order -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

variable {j c : ℝ}

def arg (k t : ℝ) := 2*t/(1+k*t^2)

lemma argI (hk : 2 ≤ k) (hx : 0 < x) : arg k x ∈ I := by
  have hk0 : 0 < k := by linarith
  refine ⟨div_pos (by positivity) (by positivity),(div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [sq_nonneg (x-1),sq_nonneg x]

lemma scaled (n b : ℝ) (hk : 2 ≤ k) (x : ℝ) :
    Fn n k b (k*x) = (1-k*x)*(1-arg k x)^(-b) -
      (1+k*x)*(1+arg k x)^(-b) - 2*(n-k)*x := by
  have hk0 : 0 < k := by linarith
  have ha : 0 < A k (k*x) := by unfold A; positivity
  have hb : 0 < 1+k*x^2 := by positivity
  have l : M k (k*x) / A k (k*x) = 1-arg k x := by
    unfold arg
    field_simp
    unfold M A
    ring
  have r : P k (k*x) / A k (k*x) = 1+arg k x := by
    unfold arg
    field_simp
    unfold P A
    ring
  unfold Fn F L B
  rw [l,r]
  field_simp
  ring

lemma pairGt (hb : 1 < b) (hz : z ∈ I) :
    2 < (1-z)^(-b) + (1+z)^(-b) := by
  have m := dd_lt (a := 1) one_pos (sub_pos.mpr hb) le_rfl hz.1 (by simpa using hz.2)
  unfold dd at m
  simp only [one_mul,sub_zero,add_zero,one_rpow,show -(b-1)-1 = -b by ring] at m
  norm_num at m; exact lt_of_mul_lt_mul_left m (sub_pos.mpr hb).le

lemma decK (n : ℝ) (hj : 2 ≤ j) (hjk : j < k) (hb : 1 < b)
    (hx : 0 < x) (hkt : k*x < 1) :
    Fn n k b (k*x) < Fn n j b (j*x) := by
  have hk := hj.trans hjk.le
  have hj0 : 0 < j := by linarith
  have hk0 : 0 < k := by linarith
  have z := argI hk hx
  have w := argI hj hx
  have zw : arg k x < arg j x :=
    div_lt_div_of_pos_left (by positivity) (by positivity)
      (by linarith [mul_lt_mul_of_pos_right hjk (pow_pos hx 2)])
  have l := rpow_lt_rpow_of_neg (sub_pos.mpr w.2) (sub_lt_sub_left zw 1) (by linarith : -b < 0)
  have r := rpow_lt_rpow_of_neg (show 0 < 1+arg k x by linarith [z.1])
    (show 1+arg k x < 1+arg j x by linarith) (by linarith : -b < 0)
  have p := mul_pos (mul_pos (sub_pos.mpr hjk) hx) (sub_pos.mpr (pairGt hb z))
  have lp := mul_lt_mul_of_pos_left l (show 0 < 1-j*x by
    linarith [mul_lt_mul_of_pos_right hjk hx])
  have rp := mul_lt_mul_of_pos_left r (show 0 < 1+j*x by positivity)
  rw [scaled n b hk, scaled n b hj]
  linarith only [p,lp,rp]

theorem ordered (hj : 2 ≤ j) (hjk : j < k) (cj : Cut n j c) (ck : Cut n k b) : c < b := by
  obtain ⟨y,hy,ey⟩ := ck.2.2.1
  have hk0 : 0 < k := by linarith
  have hx := div_pos hy.1 hk0
  have e : k*(y/k) = y := by field_simp
  have hkt : k*(y/k) < 1 := by rw [e]; exact hy.2
  have q := decK n hj hjk (by linarith [ck.1] : 1 < b) hx hkt
  rw [e,ey] at q
  have jI : j*(y/k) ∈ I := ⟨mul_pos (by linarith) hx,
    (mul_lt_mul_of_pos_right hjk hx).trans hkt⟩
  by_contra! h
  rcases h.eq_or_lt with rfl|lt
  · exact cj.2.2.2 ⟨_,jI,q⟩
  · exact not_le_of_gt (below hj cj lt _ jI) q.le
end Cross
end

/- Axis -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

def ax (n b t : ℝ) :=
  dslope (diff 1 1 (2*b-1)) 0 t - 2*(n-1)*(1+t^2)^(-b)

lemma axzero (n b : ℝ) : ax n b 0 = 4*b-2*n := by
  have d := derivDiff (s := 1) (a := 1) (t := 0) (b := 2*b-1) (by norm_num) (by norm_num)
  rw [ax,dslope_same,d.deriv]
  simp [dd]
  ring

lemma axmul (n b t : ℝ) :
    t*ax n b t = diff 1 1 (2*b-1) t - 2*(n-1)*t*(1+t^2)^(-b) := by
  have e := sub_smul_dslope (diff 1 1 (2*b-1)) 0 t
  simp only [sub_zero,smul_eq_mul,show diff 1 1 (2*b-1) 0 = 0 by simp [diff]] at e
  rw [ax,mul_sub,e]
  ring

lemma axG (n b : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : G n 1 b x = x * ax n b x := by
  have hm := sub_pos.mpr hx.2
  have hp : 0 < 1+x := by linarith [hx.1]
  have ep : ∀ z : ℝ, 0 < z → z*(z^2)^(-b) = z^(-(2*b-1)) := by
    intro z hz
    rw [← Real.rpow_natCast_mul hz.le]
    rw [show -(2*b-1) = 1 + (↑(2:ℕ):ℝ)*(-b) by norm_num; ring,
      Real.rpow_add hz, Real.rpow_one]
  rw [axmul]
  unfold G diff pair
  simp only [one_mul]
  rw [show 1+x^2-2*x = (1-x)^2 by ring, show 1+x^2+2*x = (1+x)^2 by ring,
    ← ep _ hm, ← ep _ hp]
  ring

lemma axlt (hn : 3 ≤ n) (hb : 1 < b) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    ax n b x < ax n b y := by
  let r := 2*b-1
  have hr : 0 < r := by unfold r; linarith
  have h0 : diff 1 1 r 0 = 0 := by simp [diff]
  have ypos := hx.trans_lt hxy
  have sec (u : ℝ) (hu : 0 < u) :
      dslope (diff 1 1 r) 0 u = diff 1 1 r u / u := by
    rw [dslope_of_ne _ hu.ne',slope_def_field,h0,sub_zero,sub_zero]
  have sl : dslope (diff 1 1 r) 0 x < dslope (diff 1 1 r) 0 y := by
    rw [sec _ ypos]
    rcases hx.eq_or_lt with e|e
    · subst x
      obtain ⟨t,ht,et⟩ := diff_mvt (s := 1) (a := 1) (b := r) one_pos le_rfl hxy (by linarith)
      have m := dd_lt (a := 1) one_pos hr le_rfl ht.1 (by linarith [ht.2])
      rw [et,h0,sub_zero,sub_zero] at m
      rw [dslope_same,(derivDiff (by norm_num : (0:ℝ) < 1-1*0) (by norm_num)
        (b := r)).deriv]
      exact m
    obtain ⟨t,ht,et⟩ := diff_mvt (s := 1) (a := 1) (b := r) one_pos le_rfl e (by linarith)
    obtain ⟨u,hu,eu⟩ := diff_mvt (s := 1) (a := 1) (b := r) one_pos hx hxy (by linarith)
    have m := dd_lt (a := 1) one_pos hr ht.1.le (ht.2.trans hu.1) (by linarith [hu.2])
    rw [et,eu,h0,sub_zero,sub_zero,div_lt_div_iff₀ e (sub_pos.mpr hxy)] at m
    rw [sec _ e,div_lt_div_iff₀ e ypos]
    linarith
  unfold ax
  apply lt_of_lt_of_le (sub_lt_sub_right sl _)
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_left
    (rpow_lt_rpow_of_neg (show 0 < 1+x^2 by positivity)
      (show 1+x^2 < 1+y^2 by nlinarith) (by linarith : -b < 0)).le (by linarith)

lemma axpos (hn : 3 ≤ n) (hb : 1 < b) : ∃ x ∈ Ioo (0:ℝ) 1, 0 < ax n b x := by
  let x := 1 - (2*n)⁻¹
  have hn0 : 1 < 2*n := by linarith
  have hx : 0 < x := sub_pos.mpr (inv_lt_one_of_one_lt₀ hn0)
  have hx1 : x < 1 := sub_lt_self _ (inv_pos.mpr (by linarith))
  have l : 2*n < (1-x)^(-(2*b-1)) := by
    have e : (1-x)^(-(1:ℝ)) = 2*n := by rw [rpow_neg_one]; unfold x; rw [sub_sub_cancel,inv_inv]
    exact lt_of_eq_of_lt e.symm
      (rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith) (by linarith))
  have u : (1+x)^(-(2*b-1)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have v : (1+x^2)^(-b) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
  have w : 2*(n-1)*x*(1+x^2)^(-b) ≤ 2*(n-1) :=
    (mul_le_of_le_one_right (mul_nonneg (by linarith) hx.le) v).trans
      (mul_le_of_le_one_right (by linarith) hx1.le)
  refine ⟨x,⟨hx,hx1⟩,pos_of_mul_pos_right ?_ hx.le⟩
  rw [axmul,diff,one_mul]
  linarith

lemma axRoot (hn : 3 ≤ n) (hb : 1 < b) (hbn : 2*b < n) :
    ∃! x, x ∈ Ioo (0:ℝ) 1 ∧ G n 1 b x = 0 := by
  obtain ⟨z,hz,pz⟩ := axpos hn hb
  have hc : ContinuousOn (ax n b) (Icc 0 z) := by
    intro t ht
    have d := derivDiff (s := 1) (a := 1) (b := 2*b-1) (t := t)
      (by linarith [ht.2,hz.2]) (by linarith [ht.1])
    have sc : ContinuousAt (dslope (diff 1 1 (2*b-1)) 0) t := by
      rcases eq_or_ne t 0 with rfl|ne
      · exact continuousAt_dslope_same.mpr d.differentiableAt
      · exact (continuousAt_dslope_of_ne ne).mpr d.continuousAt
    have ct : ContinuousAt (fun u : ℝ => 1+u^2) t := by fun_prop
    exact (sc.sub (continuousAt_const.mul
      (ct.rpow_const (p := -b) (.inl (by dsimp; positivity))))).continuousWithinAt
  have neg : ax n b 0 < 0 := by rw [axzero]; linarith
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo hz.1.le hc
    (show (0:ℝ) ∈ Ioo _ _ from ⟨neg,pz⟩)
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans hz.2⟩
  refine ⟨x,⟨hi,by rw [axG n b hi,ex,mul_zero]⟩,?_⟩
  rintro y ⟨hy,ey⟩
  rw [axG n b hy] at ey
  have e := (mul_eq_zero.mp ey).resolve_left hy.1.ne'
  rcases lt_trichotomy y x with lt|eq|gt
  · exact ((axlt hn hb hy.1.le lt hi.2).ne (e.trans ex.symm)).elim
  · exact eq
  · exact ((axlt hn hb hi.1.le gt hy.2).ne (ex.trans e.symm)).elim

lemma axNone (hn : 3 ≤ n) (hb : 1 < b) (hbn : 2*b = n)
    (hx : x ∈ Ioo (0:ℝ) 1) : G n 1 b x ≠ 0 := by
  have h := axlt hn hb le_rfl hx.1 hx.2
  rw [axzero,show 4*b-2*n = 0 by linarith] at h
  rw [axG n b hx]
  exact (mul_pos hx.1 h).ne'
end Cross
end

/- Geometry -/
-- Adapted from Riesz equilibria of the regular cross-polytope, revision 47ba5bb.
noncomputable section
open Set Filter Topology Real
open Octa
namespace Cross
set_option maxHeartbeats 1200000

abbrev Point (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def base (x : Point d) := 1 + ∑ i, x i ^ 2
def dot (x v : Point d) := ∑ i, x i * v i
def away (x : Point d) := ∀ i, 2*|x i| < base x
def potential (p : ℝ) (x : Point d) := ∑ i, pair (base x) (p/2) (x i)
def weight (b : ℝ) (x : Point d) := ∑ i, pair (base x) b (x i)
def field (b : ℝ) (x : Point d) (i : Fin d) := diff 2 (base x) b (x i) - x i * weight b x
def grad (p : ℝ) (x : Point d) : Point d := p • field (p/2+1) x

lemma baseD (x : Point d) : ∃ D : Point d →L[ℝ] ℝ,
    HasFDerivAt base D x ∧ ∀ v, D v = 2*dot x v := by
  have df (i : Fin d) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (df i).mul (df i))
  unfold base
  simp only [pow_two]
  refine ⟨_, h.const_add (1:ℝ), ?_⟩
  intro v
  simp [ContinuousLinearMap.sum_apply,dot,Finset.mul_sum,two_mul,Finset.sum_add_distrib]

lemma pairD (p : ℝ) (x : Point d) (hx : away x) (i : Fin d) :
    ∃ D : Point d →L[ℝ] ℝ, HasFDerivAt (fun z => pair (base z) (p/2) (z i)) D x ∧
    ∀ v, D v = p * (diff 2 (base x) (p/2+1) (x i) * v i -
      pair (base x) (p/2+1) (x i) * dot x v) := by
  obtain ⟨D,hD,eD⟩ := baseD x
  have di := (hasFDerivAt_apply (𝕜 := ℝ) i x).const_smul (2:ℝ)
  simp only [smul_eq_mul] at di
  have hm : 0 < base x - 2*x i := by linarith [hx i,le_abs_self (x i)]
  have hp : 0 < base x + 2*x i := by linarith [hx i,neg_le_abs (x i)]
  have h := ((hD.sub di).rpow_const (p := -(p/2)) (.inl hm.ne')).add
    ((hD.add di).rpow_const (p := -(p/2)) (.inl hp.ne'))
  refine ⟨_,h,?_⟩
  intro v
  simp [eD,diff,pair,show -(p/2+1) = -(p/2)-1 by ring]
  ring


lemma gradient_eq (p : ℝ) {x : Point d} (hx : away x) :
    ∃ D : Point d →L[ℝ] ℝ, HasFDerivAt (potential p) D x ∧ ∀ v, D v = dot (grad p x) v := by
  choose D hD eD using pairD p x hx
  refine ⟨∑ i, D i, HasFDerivAt.sum (fun i _ => hD i), ?_⟩
  intro v
  simp only [ContinuousLinearMap.sum_apply,eD,dot,grad,Pi.smul_apply,smul_eq_mul,field,weight]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum
     (s := Finset.univ) (a := ∑ j, pair (base x) (p/2+1) (x j)), ← Finset.sum_sub_distrib,
     Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma grad_zero {p : ℝ} (hp : 0 < p) {x : Point d} (hx : away x) :
    HasFDerivAt (potential p) (0 : Point d →L[ℝ] ℝ) x ↔
      ∀ i, diff 2 (base x) (p/2+1) (x i) = x i * weight (p/2+1) x := by
  obtain ⟨D,hD,eD⟩ := gradient_eq p hx
  constructor
  · intro h i
    have e := eD (fun j => if j = i then 1 else 0)
    rw [hD.unique h] at e
    simp [dot,grad,field,hp.ne',sub_eq_zero] at e
    exact e
  · intro he
    have e : D = 0 := by
      ext v
      rw [eD]
      simp [dot,grad,field,he]
    rw [e] at hD
    exact hD

def vertex (i : Fin d) (s : ℝ) : Point d := fun j => if j = i then s else 0
def sqdist (x z : Point d) := ∑ i, (x i-z i)^2
def riesz (p : ℝ) (x : Point d) := ∑ i : Fin d,
  ((√(sqdist x (vertex i 1)))^(-p) + (√(sqdist x (vertex i (-1))))^(-p))
def nonsource (x : Point d) := ∀ i, x ≠ vertex i 1 ∧ x ≠ vertex i (-1)
def equilibria (d : ℕ) (p : ℝ) :=
  {x : Point d | nonsource x ∧ HasFDerivAt (riesz p) (0 : Point d →L[ℝ] ℝ) x}

lemma dist_pos (x z : Point d) : 0 < sqdist x z ↔ x ≠ z := by
  have h : 0 ≤ sqdist x z := by unfold sqdist; positivity
  rw [lt_iff_le_and_ne, and_iff_right h, ne_comm]
  unfold sqdist
  simp [Ne,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i-z i)),
    sub_eq_zero,funext_iff]

lemma expanded (x : Point d) (i : Fin d) :
    sqdist x (vertex i 1) = base x - 2*x i ∧
    sqdist x (vertex i (-1)) = base x + 2*x i := by
  have e (s : ℝ) : sqdist x (vertex i s) =
      (∑ j, x j ^ 2) + (s^2-2*s*x i) := by
    have h (j : Fin d) : (x j-vertex i s j)^2 =
        x j^2 + if j = i then s^2-2*s*x i else 0 := by
      by_cases hj : j = i
      · subst j; simp [vertex]; ring
      · simp [vertex,hj]
    simp [sqdist,h,Finset.sum_add_distrib]
  rw [e,e]
  unfold base
  constructor <;> ring

lemma away_iff (x : Point d) : nonsource x ↔ away x := by
  unfold nonsource away
  apply forall_congr'
  intro i
  rw [← dist_pos,← dist_pos,(expanded x i).1,(expanded x i).2]
  rcases le_total 0 (x i) with h|h
  · rw [abs_of_nonneg h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith
  · rw [abs_of_nonpos h]; constructor <;> intro hx <;> first | linarith | constructor <;> linarith

lemma model_eq (p : ℝ) : (riesz p : Point d → ℝ) = potential p := by
  funext x
  have h (v : Point d) : (√(sqdist x v))^(-p) = (sqdist x v)^(-(p/2)) := by
    have hp : 0 ≤ sqdist x v := by unfold sqdist; positivity
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp,show (1:ℝ)/2 * -p = -(p/2) by ring]
  unfold riesz potential pair
  simp only [h]
  simp only [(expanded x _).1,(expanded x _).2]


lemma mem_equilibria {p : ℝ} (hp : 0 < p) (x : Point d) : x ∈ equilibria d p ↔
    away x ∧ ∀ i, diff 2 (base x) (p/2+1) (x i) = x i * weight (p/2+1) x := by
  simp only [equilibria,Set.mem_setOf_eq,away_iff,model_eq]
  exact and_congr_right fun hx => grad_zero hp hx

lemma origin {p : ℝ} (hp : 0 < p) : (0 : Point d) ∈ equilibria d p := by
  rw [mem_equilibria hp]
  simp [away,base,diff]

def supp (x : Point d) : Finset (Fin d) := Finset.univ.filter fun i => x i ≠ 0
def size (x : Point d) := (supp x).card
def pattern (t : ℝ) (x : Point d) := ∀ i, x i = 0 ∨ |x i| = t
def layer (d k : ℕ) (t : ℝ) := {x : Point d | pattern t x ∧ size x = k}

@[simp] lemma mem_supp {x : Point d} {i : Fin d} : i ∈ supp x ↔ x i ≠ 0 := by
  simp [supp]

lemma size_le (x : Point d) : size x ≤ d := by
  simpa using (Finset.card_le_univ (supp x))

@[simp] lemma size_zero {x : Point d} : size x = 0 ↔ x = 0 := by
  simp [size, Finset.ext_iff, funext_iff]

lemma sum_pattern {x : Point d} {t : ℝ} (h : pattern t x) {f : ℝ → ℝ}
    (hf : f (-t) = f t) :
    ∑ i, f (x i) = size x * f t + ((d:ℝ) - size x)*f 0 := by
  have e (i : Fin d) : f (x i) = (if x i ≠ 0 then (1:ℝ) else 0)*(f t-f 0) + f 0 := by
    by_cases hi : x i = 0
    · simp [hi]
    rw [if_pos hi,one_mul,sub_add_cancel]
    have he := (h i).resolve_left hi
    rcases abs_eq (show 0 ≤ t by rw [← he]; exact abs_nonneg _ ) |>.mp he with h'|h'
    · rw [h']
    · rw [h',hf]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_boole,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold size supp
  ring

lemma squarePattern {t : ℝ} {x : Point d} (h : pattern t x) :
    base x = 1+size x*t^2 := by
  unfold base
  rw [sum_pattern h (f := fun z => z^2) (by ring)]
  ring

lemma weightPattern {t : ℝ} {x : Point d} (h : pattern t x) (b : ℝ) :
    weight b x = size x * pair (base x) b t + 2*((d:ℝ)-size x)*(base x)^(-b) := by
  unfold weight
  rw [sum_pattern h (f := pair (base x) b) (by simp [pair,sub_eq_add_neg,add_comm])]
  simp [pair]
  ring

lemma absEq (a b w u : ℝ) :
    diff 2 a b u = u*w ↔ diff 2 a b |u| = |u| * w := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h]
    have e : diff 2 a b (-u) = -diff 2 a b u := by
      simp [diff,sub_eq_add_neg,add_comm]
    rw [e,neg_mul,neg_inj]

lemma get_pattern {p : ℝ} (hp : 0 < p) {x : Point d} (hc : x ∈ equilibria d p) (hx : x ≠ 0) :
    ∃ t, 0 < t ∧ pattern t x ∧ G d (size x) (p/2+1) t = 0 := by
  obtain ⟨ha,he⟩ := (mem_equilibria hp x).mp hc
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    apply hx
    ext i
    exact of_not_not (fun h' => h ⟨i,h'⟩)
  have eq (j : Fin d) := (absEq _ _ _ _).mp (he j)
  have hb : 0 < p/2+1 := by linarith
  have h : pattern |x i| x := by
    intro j
    by_cases hj : x j = 0
    · exact .inl hj
    right
    rcases lt_trichotomy |x j| |x i| with lt|e|gt
    · exact (secant hb (abs_pos.mpr hj) lt (ha i) (eq j) (eq i)).elim
    · exact e
    · exact (secant hb (abs_pos.mpr hi) gt (ha j) (eq i) (eq j)).elim
  refine ⟨_,abs_pos.mpr hi,h,?_⟩
  have en := eq i
  rw [weightPattern h,squarePattern h] at en
  exact sub_eq_zero.mpr en

abbrev Word (d : ℕ) := Fin d → Option Bool


def digit (t : ℝ) : Option Bool → ℝ
  | none => 0
  | some false => -t
  | some true => t

def decode (t : ℝ) (w : Word d) : Point d := fun i => digit t (w i)
def encode (x : Point d) : Word d :=
  fun i => if x i = 0 then none else some (decide (0 < x i))
def active (w : Word d) := Finset.univ.filter fun i => w i ≠ none
def wt (w : Word d) := (active w).card

@[simp] lemma mem_active {w : Word d} {i : Fin d} : i ∈ active w ↔ w i ≠ none := by
  simp [active]

lemma decode_spec {t : ℝ} (ht : 0 < t) (w : Word d) :
    encode (decode t w) = w ∧ pattern t (decode t w) ∧ size (decode t w) = wt w := by
  have hn : ¬0 < -t := by linarith
  refine ⟨?_,?_,?_⟩
  · ext i
    unfold encode decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,ht.ne',ht,hn]
  · intro i
    unfold decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,abs_of_pos ht]
  · unfold size wt
    congr 1
    ext i
    rw [mem_supp,mem_active]
    unfold decode
    cases w i with
    | none => simp [digit]
    | some b => cases b <;> simp [digit,ht.ne']

lemma encode_spec {t : ℝ} (ht : 0 < t) {x : Point d} (h : pattern t x) :
    decode t (encode x) = x ∧ wt (encode x) = size x := by
  have e : decode t (encode x) = x := by
    ext i
    unfold decode encode
    by_cases hi : x i = 0
    · simp [hi,digit]
    rw [if_neg hi]
    rcases (abs_eq ht.le).mp ((h i).resolve_left hi) with h'|h'
    · simp [h',ht,digit]
    · simp [h',show ¬ 0 < -t by linarith,digit]
  exact ⟨e,by rw [← (decode_spec ht (encode x)).2.2,e]⟩

def fill (s : Finset (Fin d)) (f : ↥s → Bool) : Word d :=
  fun i => if h : i ∈ s then some (f ⟨i,h⟩) else none

lemma active_fill (s : Finset (Fin d)) (f : ↥s → Bool) : active (fill s f) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [fill,h]

lemma fill_inj (s : Finset (Fin d)) : Function.Injective (fill s) := by
  intro f g e
  ext i
  simpa [fill,i.property] using congrFun e i.val

lemma fill_word (w : Word d) : ∃ f, fill (active w) f = w := by
  refine ⟨fun i => (w i.val).getD false, ?_⟩
  funext i
  unfold fill
  by_cases h : i ∈ active w
  · rw [dif_pos h]
    have hn := mem_active.mp h
    cases hw : w i with
    | none => exact (hn hw).elim
    | some b => simp [hw]
  · rw [dif_neg h]
    exact (of_not_not (fun hn => h (mem_active.mpr hn))).symm

def choices (s : Finset (Fin d)) := Finset.univ.image (fill s)

lemma mem_choices {s : Finset (Fin d)} {w : Word d} : w ∈ choices s ↔ active w = s := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
    exact active_fill _ _
  · rintro rfl
    obtain ⟨f,e⟩ := fill_word w
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,e⟩

lemma weight_card (d k : ℕ) :
    {w : Word d | wt w = k}.ncard = d.choose k * 2^k := by
  let ss := Finset.powersetCard k (Finset.univ : Finset (Fin d))
  have he : {w : Word d | wt w = k} = ↑(ss.biUnion choices) := by
    ext w
    simp [ss,Finset.mem_biUnion,mem_choices,Finset.mem_powersetCard,wt]
  have hd : (↑ss : Set (Finset (Fin d))).PairwiseDisjoint choices := by
    intro s _ t _ h
    exact Finset.disjoint_left.mpr fun w hs ht => h ((mem_choices.mp hs).symm.trans
      (mem_choices.mp ht))
  rw [he]
  have aux (s : Finset (Word d)) : (↑s : Set (Word d)).ncard = s.card := by simp
  rw [aux,Finset.card_biUnion hd]
  calc
    _ = ∑ _s ∈ ss, 2^k := by
      apply Finset.sum_congr rfl
      intro s hs
      have e := (Finset.mem_powersetCard.mp hs).2
      simp [choices,Finset.card_image_of_injective _ (fill_inj s),Fintype.card_fun,e]
    _ = _ := by simp [ss,Finset.card_powersetCard]

lemma layer_card (d k : ℕ) {t : ℝ} (ht : 0 < t) :
    (layer d k t).ncard = d.choose k * 2^k := by
  have inj : Function.Injective (decode (d := d) t) :=
    Function.LeftInverse.injective (g := encode) (fun w => (decode_spec ht w).1)
  have he : layer d k t = decode t '' {w : Word d | wt w = k} := by
    ext x
    constructor
    · rintro ⟨h,e⟩
      obtain ⟨hx,hw⟩ := encode_spec ht h
      exact ⟨encode x,hw.trans e,hx⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(decode_spec ht w).2.1,(decode_spec ht w).2.2.trans hw⟩
  rw [he,Set.ncard_image_of_injective _ inj,weight_card]

end Cross
end

/- Rays -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

variable {d l : ℕ} {p t : ℝ}

def amp (n k p y : ℝ) := y ∈ Ioo (0:ℝ) 1 ∧ G n k (p/2+1) (y/k) = 0

lemma amp_iff (hk : 1 ≤ k) (hn : k ≤ n) (p : ℝ) (ht : 0 < t) :
    amp n k p (k*t) ↔ G n k (p/2+1) t = 0 := by
  have hk0 : 0 < k := by linarith
  unfold amp
  rw [mul_div_cancel_left₀ _ hk0.ne']
  refine ⟨And.right,fun e => ⟨⟨mul_pos hk0 ht,?_⟩,e⟩⟩
  exact lt_of_not_ge fun h => (rad_neg hk hn h ht).ne e

lemma onLayer (hp : 0 < p) {v : Point d} (hv : pattern t v)
    (hl : 1 ≤ size v) (ht : 0 < t) :
    v ∈ equilibria d p ↔ amp d (size v) p ((size v:ℝ)*t) := by
  have hk : (1:ℝ) ≤ size v := by exact_mod_cast hl
  have hn : (size v:ℝ) ≤ d := by exact_mod_cast size_le v
  rw [mem_equilibria hp,amp_iff hk hn p ht]
  constructor
  · rintro ⟨_,he⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (supp v).card from hl)
    have e := (absEq _ _ _ _).mp (he i)
    rw [(hv i).resolve_left (mem_supp.mp hi),weightPattern hv,squarePattern hv] at e
    exact sub_eq_zero.mpr e
  · intro e
    have hkt : (size v:ℝ)*t < 1 := lt_of_not_ge fun h => (rad_neg hk hn h ht).ne e
    have ht1 : t < 1 := by nlinarith
    constructor
    · intro i
      rw [squarePattern hv]
      have hm : 2*t < 1+(size v:ℝ)*t^2 := by
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht1.ne),sq_nonneg t]
      rcases hv i with hi|hi
      · rw [hi,abs_zero]; linarith
      · rwa [hi]
    · intro i
      rw [absEq,weightPattern hv,squarePattern hv]
      rcases hv i with hi|hi
      · simp [hi,diff]
      · rw [hi]
        exact sub_eq_zero.mp e

theorem allPoints (hp : 0 < p) (v : Point d) :
    v ∈ equilibria d p ↔ v = 0 ∨
      (v ≠ 0 ∧ ∃ t, 0 < t ∧ pattern t v ∧ amp d (size v) p ((size v:ℝ)*t)) := by
  by_cases h : v = 0
  · subst v; simp [origin hp]
  have hl : 1 ≤ size v := Nat.one_le_iff_ne_zero.mpr (mt size_zero.mp h)
  constructor
  · intro hc
    obtain ⟨u,hu,hv,_⟩ := get_pattern hp hc h
    exact .inr ⟨h,u,hu,hv,(onLayer hp hv hl hu).mp hc⟩
  · rintro (e|⟨_,u,hu,hv,ha⟩)
    · exact (h e).elim
    · exact (onLayer hp hv hl hu).mpr ha

theorem along (hp : 0 < p) (w : Word d) (hw : 1 ≤ wt w) (ht : 0 < t) :
    decode t w ∈ equilibria d p ↔ amp d (wt w) p ((wt w:ℝ)*t) := by
  obtain ⟨_,h,e⟩ := decode_spec ht w
  rw [onLayer hp h (by rwa [e]) ht,e]

theorem layerSize (hp : 0 < p) (hl : 1 ≤ l) (ht : 0 < t)
    (ha : amp d l p ((l:ℝ)*t)) :
    layer d l t ⊆ equilibria d p ∧ (layer d l t).ncard = d.choose l * 2^l := by
  refine ⟨?_,layer_card d l ht⟩
  rintro v ⟨hv,he⟩
  exact (onLayer hp hv (by rwa [he]) ht).mpr (by rwa [he])
end Cross
end

/- Subcritical -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

variable {p q j : ℝ}

lemma normalized (hk : 2 ≤ k) (n p y : ℝ) :
    amp n k p y ↔ root n k (p/2+1) y := by
  unfold amp root
  apply and_congr_right
  intro hy
  have hk0 : 0 < k := by linarith
  have e := rescale (n := n) (b := p/2+1) hk (div_pos hy.1 hk0)
  rw [show k*(y/k) = y by field_simp] at e
  rw [e,div_eq_zero_iff,or_iff_left (by positivity)]

def Zeroes (n k p : ℝ) := ∀ y, ¬amp n k p y
def Single (n k p : ℝ) := ∃! y, amp n k p y
def Double (n k p : ℝ) := ∃ x y, x < y ∧ amp n k p x ∧ amp n k p y ∧
  ∀ z, amp n k p z → z = x ∨ z = y
def threshold (n k p : ℝ) := Cut n k (p/2+1)
def collision (n k p y : ℝ) := 0 < p ∧ p < n-2 ∧ foldAt n k (p/2+1) y

lemma sharp (hk : 2 ≤ k) (hn : k ≤ n) (ht : threshold n k q) :
    3*k-4 < q ∧ q < n-2 ∧ ∃ x, collision n k q x ∧
      ∀ p y, collision n k p y → p = q ∧ y = x := by
  unfold threshold at ht
  obtain ⟨x,hx,ux⟩ := atCut hk ht
  have lo := ht.1
  have hi := ht.2.1
  refine ⟨by linarith,by linarith,x,⟨by linarith,by linarith,hx⟩,?_⟩
  rintro p y ⟨hp,hl,fy⟩
  have e := foldUnique hk hn ht (by linarith : 0 < p/2+1) (by linarith) fy
  rw [e] at fy
  exact ⟨by linarith,ux y fy.1⟩

lemma phase (hk : 2 ≤ k) (hn : k ≤ n) (ha : 3*k < n+2) (ht : threshold n k q)
    (hp : 0 < p) (_hl : p ≤ n-2) :
    (p < q → Zeroes n k p) ∧ (p = q → Single n k p) ∧
    (q < p → p < n-2 → Double n k p) ∧ (p = n-2 → Single n k p) := by
  unfold threshold at ht
  have hb : 0 < p/2+1 := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro lt y h
    have r := (normalized hk n p y).mp h
    exact (below hk ht (by linarith : p/2+1 < q/2+1) y r.1).ne r.2
  · rintro rfl
    obtain ⟨x,hx,ux⟩ := atCut hk ht
    exact ⟨x,(normalized hk n _ _).mpr hx.1,fun y h => ux y ((normalized hk n _ _).mp h)⟩
  · intro gt lt
    obtain ⟨x,y,xy,rx,ry,u⟩ := twoRoots hk hn hb (by linarith)
      (above hk ht (by linarith : q/2+1 < p/2+1))
    exact ⟨x,y,xy,(normalized hk n _ _).mpr rx,(normalized hk n _ _).mpr ry,
      fun z hz => u z ((normalized hk n _ _).mp hz)⟩
  · intro e
    obtain ⟨x,hx,ux⟩ := topRoot hk hn hb (by linarith) ha
    exact ⟨x,(normalized hk n _ _).mpr hx,fun y h => ux y ((normalized hk n _ _).mp h)⟩

theorem diagram (hn : 3 ≤ n) :
    (∀ p : ℝ, 0 < p → p < n-2 → Single n 1 p) ∧ Zeroes n 1 (n-2) ∧
    (∀ k : ℝ, 2 ≤ k → n+2 ≤ 3*k → ∀ p : ℝ, 0 < p → p ≤ n-2 → Zeroes n k p) ∧
    (∀ k : ℝ, 2 ≤ k → k ≤ n → 3*k < n+2 →
      ∃ q, threshold n k q ∧ 3*k-4 < q ∧ q < n-2 ∧
      (∃ x, collision n k q x ∧ ∀ p y, collision n k p y → p = q ∧ y = x) ∧
      ∀ p : ℝ, 0 < p → p ≤ n-2 →
        (p < q → Zeroes n k p) ∧ (p = q → Single n k p) ∧
        (q < p → p < n-2 → Double n k p) ∧ (p = n-2 → Single n k p)) ∧
    (∀ j k p q, 2 ≤ j → j < k → threshold n j p → threshold n k q → p < q) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp hl
    simpa only [Single,amp,div_one] using axRoot hn (by linarith : 1 < p/2+1) (by linarith)
  · rintro x ⟨hx,e⟩
    rw [div_one] at e
    exact axNone hn (by linarith : 1 < (n-2)/2+1) (by ring) hx e
  · intro k hk h p hp hl y hy
    obtain ⟨h1,h2⟩ := (normalized hk n p y).mp hy
    exact (vanish hk (by linarith : 0 < p/2+1) (by linarith : 2*(p/2+1) ≤ n)
      (by linarith) h1).ne h2
  · intro k hk hkn ha
    obtain ⟨c,hc⟩ := cutExists hk hkn ha
    have ht : threshold n k (2*c-2) := by
      rw [threshold,show (2*c-2)/2+1=c by ring]; exact hc
    obtain ⟨lo,hi,eq⟩ := sharp hk hkn ht
    exact ⟨_,ht,lo,hi,eq,fun _ hp hl => phase hk hkn ha ht hp hl⟩
  · intro j k p q hj hjk hp hq
    have e := ordered hj hjk hp hq
    linarith

theorem classification {d : ℕ} (hd : 3 ≤ d) (hp : 0 < p) (hl : p ≤ (d:ℝ)-2) :
    (∀ v : Point d, v ∈ equilibria d p ↔ v = 0 ∨
      (v ≠ 0 ∧ ∃ t, 0 < t ∧ pattern t v ∧ amp d (size v) p ((size v:ℝ)*t))) ∧
    (∀ w : Word d, 1 ≤ wt w → ∀ t : ℝ, 0 < t →
      (decode t w ∈ equilibria d p ↔ amp d (wt w) p ((wt w:ℝ)*t))) ∧
    (∀ l : ℕ, 1 ≤ l → ∀ t : ℝ, 0 < t → amp d l p ((l:ℝ)*t) →
      layer d l t ⊆ equilibria d p ∧ (layer d l t).ncard = d.choose l * 2^l) ∧
    (p < (d:ℝ)-2 → Single d 1 p) ∧ (p = (d:ℝ)-2 → Zeroes d 1 p) ∧
    (∀ k : ℝ, 2 ≤ k → (d:ℝ)+2 ≤ 3*k → Zeroes d k p) ∧
    (∀ k : ℝ, 2 ≤ k → k ≤ d → 3*k < (d:ℝ)+2 →
      ∃ q, threshold d k q ∧ 3*k-4 < q ∧ q < (d:ℝ)-2 ∧
      (∃ x, collision d k q x ∧ ∀ r y, collision d k r y → r = q ∧ y = x) ∧
      (p < q → Zeroes d k p) ∧ (p = q → Single d k p) ∧
      (q < p → p < (d:ℝ)-2 → Double d k p) ∧ (p = (d:ℝ)-2 → Single d k p)) ∧
    (∀ j k r q, 2 ≤ j → j < k → threshold d j r → threshold d k q → r < q) := by
  obtain ⟨a,b,c,e,o⟩ := diagram (show (3:ℝ) ≤ d by exact_mod_cast hd)
  refine ⟨allPoints hp,fun w hw _ ht => along hp w hw ht,
    fun _ h _ ht => layerSize hp h ht,a p hp,fun he => he.symm ▸ b,
    fun k hk h => c k hk h p hp hl,?_,o⟩
  intro k hk hkn ha
  obtain ⟨q,hq,lo,hi,eq,ph⟩ := e k hk hkn ha
  exact ⟨q,hq,lo,hi,eq,ph p hp hl⟩
end Cross

#print axioms Cross.classification
#print axioms Cross.diagram
#print axioms Cross.allPoints
#print axioms Cross.ordered
end

/- Contact -/

noncomputable section
open Set Filter Topology Real Octa
namespace Cross
set_option maxHeartbeats 1400000
variable {n k b x y z : ℝ}

theorem collision_iff (hk : 2 ≤ k) {p : ℝ} :
    collision n k p y ↔ 0 < p ∧ p < n-2 ∧ y ∈ I ∧ Fn n k (p/2+1) y = 0 ∧
      deriv (Fn n k (p/2+1)) y = 0 := by
  unfold collision foldAt root
  rw [and_assoc (a := y ∈ I)]
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro ey
  let a := p/2+1
  have hb : 0 < a := by unfold a; linarith
  have hz : h n k a y = 0 := (root_h hy).mp ⟨hy,ey⟩
  obtain ⟨hd,w,hw,e⟩ := hdif n hk hb hy
  have de : HasDerivAt (Fn n k a) (1*h n k a y + y*deriv (h n k a) y) y := by
    have d := (hasDerivAt_id' y).mul hd.hasDerivAt
    rw [show Fn n k a = fun u => u * h n k a u from funext (fun u => (mul_h n k a u).symm)]; exact d
  change R k a y = 1 ↔ deriv (Fn n k a) y = 0
  rw [de.deriv,hz,mul_zero,zero_add,e,mul_eq_zero,or_iff_right hy.1.ne',
    mul_eq_zero,or_iff_right hw.ne',sub_eq_zero,eq_comm]

theorem strictTurn (hk : 2 ≤ k) (hb : 0 < b) (hy : y ∈ I) (e : R k b y = 1) :
    0 < deriv (R k b) y := by
  obtain ⟨t,ht,w,hw,f⟩ := rstep hk hb le_rfl hy.1 hy.2.le
  rw [e,rzero hk,sub_self] at f
  have qt := (mul_eq_zero.mp f.symm).resolve_left hw.ne'
  have m : Q k b (t^2) < Q k b (y^2) := qmono hk hb ⟨ht.1.le,ht.2.trans hy.2⟩
    ⟨hy.1.le,hy.2⟩ ht.2
  rw [qt] at m
  obtain ⟨u,hu,g⟩ := (ratioD hk hb hy).2
  rw [g]
  exact mul_pos hu m
end Cross
#print axioms Cross.collision_iff
#print axioms Cross.strictTurn
end
