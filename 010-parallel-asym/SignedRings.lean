import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.GCongr

noncomputable section
-- Single-ring lemmas adapted from the equal-weight Coaxial.lean (unpublished).

namespace Twin

def A (x t : ℝ) := 1 + x + t ^ 2
def D (x t : ℝ) := A x t ^ 2 - 4 * x
def W (x t : ℝ) := Real.sqrt (D x t) ^ 3
def F (x t : ℝ) := (A x t - 2) / W x t
def G (x t : ℝ) := t * A x t / W x t

lemma decomp (x t : ℝ) : D x t = (A x t - 2)^2 + 4 * t^2 := by
  unfold D A
  ring

lemma regular_iff (x t : ℝ) : 0 < D x t ↔ ¬ (x = 1 ∧ t = 0) := by
  rw [decomp]
  constructor
  · rintro hp ⟨rfl, rfl⟩
    norm_num [A] at hp
  · intro h
    by_cases ht : t = 0
    · subst t
      have hn : A x 0 - 2 ≠ 0 := by
        unfold A
        intro e
        exact h ⟨by linarith, rfl⟩
      positivity
    · positivity

lemma A_pos {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : 0 < A x t := by
  unfold A
  positivity

lemma W_pos {x t : ℝ} (hd : 0 < D x t) : 0 < W x t := by
  unfold W
  positivity
lemma D_neg (x t : ℝ) : D x (-t) = D x t := by simp [D,A]
lemma F_neg (x t : ℝ) : F x (-t) = F x t := by simp [F,W,D_neg,A]
lemma G_neg (x t : ℝ) : G x (-t) = -G x t := by simp [G,W,D_neg,A,neg_div]
abbrev Space := ℝ × ℝ × ℝ
def radiusSq (p : Space) := p.1^2 + p.2.1^2
def single (c : ℝ) (p : Space) := (Real.sqrt (D (radiusSq p) (p.2.2-c)))⁻¹
def potential (h q : ℝ) (p : Space) := q * single h p + single (-h) p
def away (h : ℝ) (p : Space) :=
  ¬ (radiusSq p = 1 ∧ (p.2.2 = h ∨ p.2.2 = -h))
lemma away_iff (h : ℝ) (p : Space) :
    away h p ↔ 0 < D (radiusSq p) (p.2.2-h) ∧ 0 < D (radiusSq p) (p.2.2+h) := by
  simp only [away, regular_iff, sub_eq_zero, add_eq_zero_iff_eq_neg, and_or_left, not_or]

def ray (p v : Space) (u : ℝ) := p + u • v
@[simp] lemma ray_zero (p v : Space) : ray p v 0 = p := by simp [ray]
lemma ray_deriv (p v : Space) : HasDerivAt (ray p v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)

def dotXY (p v : Space) := p.1*v.1 + p.2.1*v.2.1

lemma single_diff {c : ℝ} {p : Space} (hd : 0 < D (radiusSq p) (p.2.2-c)) :
    DifferentiableAt ℝ (single c) p := by
  apply DifferentiableAt.inv
  · apply DifferentiableAt.sqrt
    · unfold D A radiusSq
      fun_prop
    · exact hd.ne'
  · exact (Real.sqrt_pos.mpr hd).ne'

lemma coord (x y : ℝ) : HasDerivAt (fun u : ℝ => x + u*y) y 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x)

lemma single_ray {c : ℝ} {p : Space} (v : Space) (hd : 0 < D (radiusSq p) (p.2.2-c)) :
    HasDerivAt (single c ∘ ray p v)
      (-2 * (dotXY p v * F (radiusSq p) (p.2.2-c) + v.2.2 * G (radiusSq p) (p.2.2-c))) 0 := by
  have hX : HasDerivAt (fun u => radiusSq (ray p v u)) (2 * dotXY p v) 0 := by
    change HasDerivAt (fun u : ℝ => (p.1 + u*v.1)^2 + (p.2.1 + u*v.2.1)^2) _ 0
    convert ((coord p.1 v.1).pow 2).add ((coord p.2.1 v.2.1).pow 2) using 1
    unfold dotXY
    norm_num
    ring
  have hT : HasDerivAt (fun u => (ray p v u).2.2-c) v.2.2 0 :=
    (coord p.2.2 v.2.2).sub_const c
  have hA := (hX.const_add 1).add (hT.pow 2)
  have hD := (hA.pow 2).sub (hX.const_mul 4)
  have hd' : 0 < D (radiusSq (ray p v 0)) ((ray p v 0).2.2-c) := by simpa
  have hs := (hD.sqrt hd'.ne').inv (Real.sqrt_pos.mpr hd').ne'
  convert hs using 1
  simp only [ray_zero, F, G, W, D, A, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

def radial (h q : ℝ) (p : Space) :=
  q * F (radiusSq p) (p.2.2-h) + F (radiusSq p) (p.2.2+h)
def vertical (h q : ℝ) (p : Space) :=
  q * G (radiusSq p) (p.2.2-h) + G (radiusSq p) (p.2.2+h)

lemma differential (q : ℝ) {h : ℝ} {p : Space} (ha : away h p) (v : Space) :
    fderiv ℝ (potential h q) p v = -2 * (dotXY p v * radial h q p + v.2.2 * vertical h q p) := by
  obtain ⟨hd, he⟩ := (away_iff h p).mp ha
  rw [← sub_neg_eq_add] at he
  have hp : DifferentiableAt ℝ (potential h q) p := ((single_diff hd).const_mul q).add (single_diff he)
  have hf : HasFDerivAt (potential h q) (fderiv ℝ (potential h q) p) (ray p v 0) := by
    rw [ray_zero]
    exact hp.hasFDerivAt
  have d := hf.comp_hasDerivAt 0 (ray_deriv p v)
  have e := ((single_ray v hd).const_mul q).add (single_ray v he)
  rw [d.unique e]
  unfold radial vertical
  rw [sub_neg_eq_add]
  ring

theorem stationary_iff (q : ℝ) {h : ℝ} {p : Space} (ha : away h p) :
    HasFDerivAt (potential h q) (0 : Space →L[ℝ] ℝ) p ↔
      (radiusSq p = 0 ∨ radial h q p = 0) ∧ vertical h q p = 0 := by
  obtain ⟨hd, he⟩ := (away_iff h p).mp ha
  rw [← sub_neg_eq_add] at he
  have hp : DifferentiableAt ℝ (potential h q) p := ((single_diff hd).const_mul q).add (single_diff he)
  constructor
  · intro hz
    have e := hz.fderiv
    have ex := differential q ha (p.1,p.2.1,0)
    have ez := differential q ha (0,0,1)
    rw [e] at ex ez
    simp only [ContinuousLinearMap.zero_apply, dotXY, mul_zero, zero_mul, add_zero, zero_add,
      one_mul, ← sq] at ex ez
    exact ⟨mul_eq_zero.mp (show radiusSq p * radial h q p = 0 by unfold radiusSq; linarith), by linarith⟩
  · rintro ⟨hr, hv⟩
    have heq : fderiv ℝ (potential h q) p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [differential q ha, hv]
      rcases hr with hr|hr
      · unfold radiusSq at hr
        have hx : p.1 = 0 := by nlinarith [sq_nonneg p.2.1]
        have hy : p.2.1 = 0 := by nlinarith [sq_nonneg p.1]
        simp [dotXY, hx, hy]
      · simp [hr]
    rw [← heq]
    exact hp.hasFDerivAt

/-! Exact evaluation of the uniform circular average by a periodic correction
to a linear primitive. No choice of a polar angle is needed. -/
open Real

private def U (b c t : ℝ) := b*cos t + c*sin t
private def J (b c t : ℝ) := b*sin t - c*cos t

private lemma norm_id (b c t : ℝ) : U b c t ^ 2 + J b c t ^ 2 = b^2+c^2 := by
  unfold U J
  linear_combination (b^2+c^2) * Real.sin_sq_add_cos_sq t

private lemma U_deriv (b c t : ℝ) : HasDerivAt (U b c) (-J b c t) t := by
  convert ((Real.hasDerivAt_cos t).const_mul b).add ((Real.hasDerivAt_sin t).const_mul c) using 1
  unfold J
  ring

private lemma J_deriv (b c t : ℝ) : HasDerivAt (J b c) (U b c t) t := by
  convert ((Real.hasDerivAt_sin t).const_mul b).sub ((Real.hasDerivAt_cos t).const_mul c) using 1
  unfold U
  ring

private lemma gap {a b c r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : r^2 = a^2-(b^2+c^2)) (t : ℝ) : 0 < a-U b c t := by
  apply sub_pos.mpr
  apply lt_of_pow_lt_pow_left₀ 2 ha.le
  nlinarith only [norm_id b c t, he, sq_pos_of_pos hr, sq_nonneg (J b c t)]

private def primitive (a b c r t : ℝ) :=
  (t + 2 * arctan (J b c t / (a+r-U b c t))) / r

private lemma primitiveSlope {a u v r : ℝ} (hr : 0 < r) (hd : 0 < a-u)
    (he : r^2 = a^2-(u^2+v^2)) :
    (1 + 2 * (((u*(a+r-u)-v*v)/(a+r-u)^2) / (1+(v/(a+r-u))^2))) / r =
      (a-u)⁻¹ := by
  have hk : 0 < a+r-u := by linarith
  have hq : 0 < (a+r-u)^2 + v^2 := by positivity
  have e : 1+(v/(a+r-u))^2 = ((a+r-u)^2 + v^2)/(a+r-u)^2 := by
    rw [div_pow, add_div, div_self (by positivity)]
  rw [e, div_div_div_cancel_right₀ (by positivity : (a+r-u)^2 ≠ 0)]
  field_simp
  linear_combination -(a-u+r) * he

private lemma primitive_deriv {a b c r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : r^2 = a^2-(b^2+c^2)) (t : ℝ) :
    HasDerivAt (primitive a b c r) ((a-U b c t)⁻¹) t := by
  have hd := gap ha hr he t
  have hk : a+r-U b c t ≠ 0 := by linarith
  have hu := (U_deriv b c t).const_sub (a+r)
  rw [neg_neg] at hu
  have hf := (J_deriv b c t).div hu hk
  have hh := ((hasDerivAt_id' t).add (hf.arctan.const_mul 2)).div_const r
  convert hh using 1
  rw [← primitiveSlope (v := J b c t) hr hd (by rw [norm_id]; exact he)]
  ring

lemma circular_mean {a b c r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : r^2 = a^2-(b^2+c^2)) :
    (∫ t in (0:ℝ)..2*π, (a-(b*cos t + c*sin t))⁻¹) / (2*π) = r⁻¹ := by
  have hc : Continuous (fun t => (a-U b c t)⁻¹) := by
    apply Continuous.inv₀
    · unfold U
      fun_prop
    · intro t
      exact (gap ha hr he t).ne'
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*π) (fun t _ => primitive_deriv ha hr he t)
    (hc.intervalIntegrable _ _)
  change (∫ t in (0:ℝ)..2*π, (a-U b c t)⁻¹) / (2*π) = _
  rw [e]
  simp only [primitive, U, J, sin_two_pi, cos_two_pi, sin_zero, cos_zero]
  field_simp
  ring

/-- Squared Euclidean distance to the point at angle t on the ring at height c. -/
def distSq (c : ℝ) (p : Space) (t : ℝ) :=
  (p.1 - cos t)^2 + (p.2.1 - sin t)^2 + (p.2.2-c)^2

def average (c : ℝ) (p : Space) :=
  (∫ t in (0:ℝ)..2*π, (distSq c p t)⁻¹) / (2*π)

def integralPotential (h q : ℝ) (p : Space) := q * average h p + average (-h) p

lemma dist_formula (c : ℝ) (p : Space) (t : ℝ) :
    distSq c p t = A (radiusSq p) (p.2.2-c) - (2*p.1*cos t + 2*p.2.1*sin t) := by
  unfold distSq A radiusSq
  linear_combination Real.sin_sq_add_cos_sq t

theorem average_eq {c : ℝ} {p : Space} (hd : 0 < D (radiusSq p) (p.2.2-c)) :
    average c p = single c p := by
  unfold average single
  simp_rw [dist_formula]
  apply circular_mean (A_pos (by unfold radiusSq; positivity) _) (Real.sqrt_pos.mpr hd)
  rw [Real.sq_sqrt hd.le]
  unfold D radiusSq
  ring

lemma away_nhds {h : ℝ} {p : Space} (ha : away h p) :
    ∀ᶠ q in nhds p, away h q := by
  have hopen : IsOpen {q : Space | away h q} := by
    simp_rw [away_iff]
    apply IsOpen.inter
    · exact isOpen_lt (show Continuous (fun _ : Space => (0:ℝ)) from continuous_const)
        (show Continuous (fun q : Space => D (radiusSq q) (q.2.2-h)) by
          unfold D A radiusSq
          fun_prop)
    · exact isOpen_lt (show Continuous (fun _ : Space => (0:ℝ)) from continuous_const)
        (show Continuous (fun q : Space => D (radiusSq q) (q.2.2+h)) by
          unfold D A radiusSq
          fun_prop)
  exact hopen.mem_nhds ha

def Hit (h q x z : ℝ) : Prop :=
  0 < x ∧ 0 < D x (z-h) ∧ 0 < D x (z+h) ∧
  q * F x (z-h) + F x (z+h) = 0 ∧ q * G x (z-h) + G x (z+h) = 0

def Circles (h q : ℝ) : Set (ℝ × ℝ) :=
  {w | ∃ p : Space, (radiusSq p, p.2.2) = w ∧ 0 < radiusSq p ∧ away h p ∧
    HasFDerivAt (integralPotential h q) (0 : Space →L[ℝ] ℝ) p}

theorem integral_test (h q : ℝ) (p : Space) :
    (0 < radiusSq p ∧ away h p ∧
      HasFDerivAt (integralPotential h q) (0 : Space →L[ℝ] ℝ) p) ↔
    Hit h q (radiusSq p) p.2.2 := by
  unfold Hit
  refine and_congr_right fun hx => ?_
  rw [← and_assoc, ← away_iff]
  refine and_congr_right fun ha => ?_
  have he : Filter.EventuallyEq (nhds p) (integralPotential h q) (potential h q) := by
    refine (away_nhds ha).mono fun y hy => ?_
    obtain ⟨hd,hs⟩ := (away_iff h y).mp hy
    rw [← sub_neg_eq_add] at hs
    unfold integralPotential potential
    rw [average_eq hd, average_eq hs]
  rw [show (HasFDerivAt (integralPotential h q) (0 : Space →L[ℝ] ℝ) p) ↔
      HasFDerivAt (potential h q) (0 : Space →L[ℝ] ℝ) p from
    ⟨fun a => a.congr_of_eventuallyEq he.symm, fun a => a.congr_of_eventuallyEq he⟩,
    stationary_iff q ha, or_iff_right hx.ne']
  rfl

theorem mem_circles (h q x z : ℝ) : (x,z) ∈ Circles h q ↔ Hit h q x z := by
  constructor
  · rintro ⟨p, e, hp⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (integral_test h q p).mp hp
  · intro e
    let p : Space := (√x,0,z)
    have r : radiusSq p = x := by simp [radiusSq, p, Real.sq_sqrt e.1.le]
    exact ⟨p, by rw [r], (integral_test h q p).mpr (by rw [r]; exact e)⟩

end Twin

namespace Twin
open Set Real

def C (h : ℝ) := 1+h^2
def delta (h t : ℝ) := h^2-t^2
def E (h t : ℝ) := 1+delta h t
def P (h t : ℝ) := E h t - C h * delta h t ^ 2
def X (h t : ℝ) := P h t / E h t ^ 2
def Z (h t : ℝ) := t / E h t
def V (a : ℝ) := 1+a^2
def L (h t : ℝ) := (h-t)^4 * V (h+t)^3 / ((h+t)^4 * V (h-t)^3)
def upperRoot (h : ℝ) := (1+√(1+4*C h))/(2*C h)
def lowerRoot (h : ℝ) := (1-√(1+4*C h))/(2*C h)
def lo (h : ℝ) := √(h^2-upperRoot h)
def hi (h : ℝ) := √(h^2-lowerRoot h)
def Fits (h q t : ℝ) : Prop :=
  t ∈ Ioo (lo h) (hi h) ∧ 0 < q*(h-t) ∧ q^2 = L h t
def Allows (h q : ℝ) : Prop :=
  (0 < q ∧ q^2 < L h (lo h)) ∨ (q < 0 ∧ q^2 < L h (hi h))

lemma cp (h : ℝ) : 0 < C h := by unfold C; positivity
lemma vp (a : ℝ) : 0 < V a := by unfold V; positivity
lemma lo_nonneg (h : ℝ) : 0 ≤ lo h := sqrt_nonneg _
lemma lo_lt {h : ℝ} (hh : 0 < h) : lo h < h := by
  have hc := cp h
  rw [lo, sqrt_lt' hh]
  exact sub_lt_self _ (by unfold upperRoot; positivity)
lemma lt_hi {h : ℝ} (hh : 0 < h) : h < hi h := by
  have hc := cp h
  have hs : 1 < √(1+4*C h) := lt_sqrt_of_sq_lt (by linarith)
  have hn : lowerRoot h < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  rw [hi, lt_sqrt hh.le]
  linarith

lemma domain {h t : ℝ} (ht : 0 < t) :
    t ∈ Ioo (lo h) (hi h) ↔ 0 < P h t := by
  have hc := cp h
  have hb : 0 < 2*C h := by positivity
  have hs : 0 < √(1+4*C h) := by positivity
  have eq : (√(1+4*C h))^2 - (2*C h*delta h t-1)^2 = 4*C h*P h t := by
    rw [sq_sqrt (by positivity)]
    unfold P E
    ring
  have step : 0 < P h t ↔ |2*C h*delta h t-1| < √(1+4*C h) := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hs.le, sq_abs]
    conv_rhs => rw [← sub_pos, eq]
    exact ⟨fun e => mul_pos (by positivity) e, fun e => pos_of_mul_pos_right e (by positivity)⟩
  rw [step, abs_lt, mem_Ioo, lo, hi, sqrt_lt' ht, lt_sqrt ht.le]
  have a : h^2-upperRoot h < t^2 ↔ 2*C h*delta h t-1 < √(1+4*C h) := by
    rw [sub_lt_comm, upperRoot, lt_div_iff₀ hb]
    unfold delta
    constructor <;> intro e <;> linarith
  have b : t^2 < h^2-lowerRoot h ↔ -√(1+4*C h) < 2*C h*delta h t-1 := by
    rw [lt_sub_comm, lowerRoot, div_lt_iff₀ hb]
    unfold delta
    constructor <;> intro e <;> linarith
  rw [a,b,and_comm]

lemma epos {h t : ℝ} (hp : 0 < P h t) : 0 < E h t := by
  unfold P at hp
  exact lt_of_le_of_lt (mul_nonneg (cp h).le (sq_nonneg _)) (sub_pos.mp hp)

lemma small {h t : ℝ} (hp : 0 < P h t) : delta h t < 1 := by
  have eq : P h t = (1-delta h t)*E h t^2 - t^2*delta h t^2 := by
    unfold P E C delta
    ring
  have he := epos hp
  have ht := mul_nonneg (sq_nonneg t) (sq_nonneg (delta h t))
  have hl : 0 < (1-delta h t)*E h t^2 := by linarith
  exact sub_pos.mp (pos_of_mul_pos_left hl (sq_nonneg _))

private lemma ratio_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hp : a*b < 1) :
    a^4*V b^3 < b^4*V a^3 := by
  have h1 : a*V b < b*V a := by
    unfold V
    linarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hp)]
  have h2 : (a*V b)^3 ≤ (b*V a)^3 :=
    pow_le_pow_left₀ (mul_nonneg ha (vp b).le) h1.le _
  have hb := ha.trans_lt hab
  have va := vp a
  calc
    _ = a*(a*V b)^3 := by ring
    _ ≤ a*(b*V a)^3 := mul_le_mul_of_nonneg_left h2 ha
    _ < b*(b*V a)^3 := mul_lt_mul_of_pos_right hab (by positivity)
    _ = _ := by ring

theorem light {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (hp : 0 < P h t) :
    L h t < 1 := by
  have hv := vp (h-t)
  rw [L, div_lt_one (by positivity)]
  have he := epos hp
  have hd := small hp
  unfold E delta at he
  unfold delta at hd
  have ab : |h-t| < h+t := abs_lt.mpr ⟨by linarith, by linarith⟩
  have dd : |h-t| *(h+t) < 1 := by
    rw [← abs_of_pos (show 0 < h+t by positivity), ← abs_mul, abs_lt]
    constructor <;> linarith
  have aux := ratio_lt (abs_nonneg _) ab dd
  rw [show |h-t|^4 = (h-t)^4 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul],
      show V |h-t| = V (h-t) by simp [V]] at aux
  exact aux


def Bkt (h t : ℝ) := 2*V (h-t)*V (h+t) - 3*delta h t*E h t

lemma bkt_pos {h t : ℝ} (hp : 0 < P h t) : 0 < Bkt h t := by
  have hb : Bkt h t = (2-delta h t)*E h t + 8*t^2 := by
    unfold Bkt V E delta
    ring
  rw [hb]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [small hp]) (epos hp)) (by positivity)

private lemma slope_id (a b u v e h : ℝ) (hb : 0 < b) (hu : 0 < u) :
    4*(a/b)^3*(-2*h/b^2)*(v/u)^3 + (a/b)^4*(3*(v/u)^2*(4*h*e/u^2)) =
    -(4*h*a^3*v^2*(2*u*v-3*(a*b)*e))/(b^5*u^4) := by
  field_simp
  ring

lemma slope {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    HasDerivAt (L h)
      (-(4*h*(h-t)^3*V (h+t)^2*Bkt h t)/((h+t)^5*V (h-t)^4)) t := by
  have hb : 0 < h+t := by positivity
  have hu := vp (h-t)
  have ha := (hasDerivAt_id' t).const_sub h
  have hb' := (hasDerivAt_id' t).const_add h
  have hg : HasDerivAt (fun y => (h-y)/(h+y)) (-2*h/(h+t)^2) t := by
    convert ha.div hb' hb.ne' using 1
    ring
  have hj : HasDerivAt (fun y => V (h+y)/V (h-y)) (4*h*E h t/V (h-t)^2) t := by
    convert ((hb'.pow 2).const_add 1).div ((ha.pow 2).const_add 1) hu.ne' using 1
    unfold V E delta
    norm_num
    ring
  rw [show L h = fun y => ((h-y)/(h+y))^4*(V (h+y)/V (h-y))^3 by
        ext y; simp only [L, div_pow, div_mul_div_comm]]
  convert (hg.pow 4).mul (hj.pow 3) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  unfold Bkt
  rw [show delta h t = (h-t)*(h+t) by unfold delta; ring]
  exact (slope_id _ _ _ _ _ _ hb hu).symm

lemma cont {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) : ContinuousOn (L h) (Icc a b) :=
  fun _ ht => (slope hh (ha.trans ht.1)).continuousAt.continuousWithinAt

theorem decreasing {h : ℝ} (hh : 0 < h) : StrictAntiOn (L h) (Icc (lo h) h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cont hh (lo_nonneg h))
  rw [interior_Icc]
  intro t ht
  have hto := (lo_nonneg h).trans_lt ht.1
  have hp := (domain hto).mp ⟨ht.1,ht.2.trans (lt_hi hh)⟩
  rw [(slope hh hto.le).deriv]
  have hd := sub_pos.mpr ht.2
  have hb := bkt_pos hp
  have hu := vp (h-t)
  have hv := vp (h+t)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

theorem increasing {h : ℝ} (hh : 0 < h) : StrictMonoOn (L h) (Icc h (hi h)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont hh hh.le)
  rw [interior_Icc]
  intro t ht
  have hto := hh.trans ht.1
  have hp := (domain hto).mp ⟨(lo_lt hh).trans ht.1,ht.2⟩
  rw [(slope hh hto.le).deriv, show h-t = -(t-h) by ring]
  have hd := sub_pos.mpr ht.1
  have hb := bkt_pos hp
  have hu := vp (-(t-h))
  have hv := vp (h+t)
  rw [show (-(t-h))^3 = -(t-h)^3 by ring, mul_neg, neg_mul, neg_mul, neg_neg]
  positivity

lemma at_source (h : ℝ) : L h h = 0 := by simp [L]

lemma signs {h q t : ℝ} (f : Fits h q t) :
    (0 < q ∧ t < h) ∨ (q < 0 ∧ h < t) := by
  simpa only [sub_pos, sub_neg] using (mul_pos_iff.mp f.2.1)

theorem fits_unique {h q t v : ℝ} (hh : 0 < h) (ft : Fits h q t) (fv : Fits h q v) :
    t = v := by
  have eq := ft.2.2.symm.trans fv.2.2
  rcases signs ft with ⟨a,b⟩|⟨a,b⟩ <;> rcases signs fv with ⟨c,d⟩|⟨c,d⟩
  · exact (decreasing hh).injOn ⟨ft.1.1.le,b.le⟩ ⟨fv.1.1.le,d.le⟩ eq
  · linarith
  · linarith
  · exact (increasing hh).injOn ⟨b.le,ft.1.2.le⟩ ⟨d.le,fv.1.2.le⟩ eq

theorem range_test {h q : ℝ} (hh : 0 < h) : (∃ t, Fits h q t) ↔ Allows h q := by
  have hl := lo_lt hh
  have hu := lt_hi hh
  constructor
  · rintro ⟨t,ft⟩
    rcases signs ft with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a,ft.2.2.trans_lt ((decreasing hh) ⟨le_rfl,hl.le⟩
        ⟨ft.1.1.le,b.le⟩ ft.1.1)⟩
    · exact Or.inr ⟨a,ft.2.2.trans_lt ((increasing hh) ⟨b.le,ft.1.2.le⟩
        ⟨hu.le,le_rfl⟩ ft.1.2)⟩
  · rintro (⟨a,b⟩|⟨a,b⟩)
    · have y : q^2 ∈ Ioo (L h h) (L h (lo h)) :=
        ⟨by rw [at_source]; positivity,b⟩
      obtain ⟨t,ht,e⟩ := intermediate_value_Ioo' hl.le (cont hh (lo_nonneg h)) y
      exact ⟨t,⟨ht.1,ht.2.trans hu⟩,mul_pos a (sub_pos.mpr ht.2),e.symm⟩
    · have y : q^2 ∈ Ioo (L h h) (L h (hi h)) :=
        ⟨by rw [at_source]; exact sq_pos_of_ne_zero a.ne,b⟩
      obtain ⟨t,ht,e⟩ := intermediate_value_Ioo hu.le (cont hh hh.le) y
      exact ⟨t,⟨hl.trans ht.1,ht.2⟩,mul_pos_of_neg_of_neg a (sub_neg.mpr ht.1),e.symm⟩

end Twin

namespace Twin
open Real Set

def Bal (h q x z : ℝ) : Prop :=
  q*(A x (z-h)-2)*W x (z+h) + (A x (z+h)-2)*W x (z-h) = 0 ∧
  q*((z-h)*A x (z-h))*W x (z+h) + (z+h)*A x (z+h)*W x (z-h) = 0

lemma clear_test {h q x z : ℝ} (ha : 0 < D x (z-h)) (hb : 0 < D x (z+h)) :
    Hit h q x z ↔ 0 < x ∧ Bal h q x z := by
  have u := W_pos ha
  have v := W_pos hb
  simp only [Hit, ha, hb, true_and, F, G, Bal]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [← mul_div_assoc, div_add_div _ _ u.ne' v.ne', div_eq_zero_iff]
    simp [u.ne',v.ne',mul_comm (W x (z-h))]
  · rw [← mul_div_assoc, div_add_div _ _ u.ne' v.ne', div_eq_zero_iff]
    simp [u.ne',v.ne',mul_comm (W x (z-h))]

private lemma determinant {h q x z : ℝ} (hh : 0 < h) (b : Bal h q x z)
    (ha : 0 < D x (z-h)) :
    (1+x+h^2+z^2)^2 - 2*(1+x+h^2+z^2) = 4*C h*z^2 := by
  have hn := (W_pos ha).ne'
  have eq : ((A x (z-h)-2)*((z+h)*A x (z+h)) -
    (A x (z+h)-2)*((z-h)*A x (z-h))) * W x (z-h) = 0 := by
    linear_combination (A x (z-h)-2)*b.2 - ((z-h)*A x (z-h))*b.1
  have e := (mul_eq_zero.mp eq).resolve_right hn
  apply mul_left_cancel₀ hh.ne'
  unfold A at e
  unfold C
  linear_combination e / 2

lemma parametrize {h q x z : ℝ} (hh : 0 < h) (hz : 0 < z) (f : Hit h q x z) :
    ∃ t, t ∈ Ioo (lo h) (hi h) ∧ x = X h t ∧ z = Z h t := by
  have b := ((clear_test f.2.1 f.2.2.1).mp f).2
  have hx := f.1
  let k := (1+x+h^2+z^2)/2
  have hk : 0 < k := by unfold k; positivity
  have eq : k^2-k = C h*z^2 := by
    unfold k
    linear_combination determinant hh b f.2.1 / 4
  let t := C h*z/k
  have hc := cp h
  have ht : 0 < t := by unfold t; positivity
  have et : t*k = C h*z := div_mul_cancel₀ _ hk.ne'
  have ec : E h t*k = C h := by
    have ee : E h t = C h - t^2 := by unfold E C delta; ring
    apply mul_right_cancel₀ hk.ne'
    rw [ee]
    linear_combination C h*eq - (t*k+C h*z)*et
  have he : 0 < E h t := pos_of_mul_pos_left (show 0 < E h t*k by rw [ec]; exact hc) hk.le
  have ez : z*E h t = t := by
    apply mul_right_cancel₀ hk.ne'
    rw [mul_assoc, ec, et, mul_comm]
  have ex : x*E h t^2 = P h t := by
    have en : P h t = 2*C h*E h t - C h*E h t^2 - t^2 := by
      unfold P E C delta
      ring
    rw [en]
    unfold k at ec
    unfold C at ec ⊢
    linear_combination 2*E h t*ec - (z*E h t+t)*ez
  have hp : 0 < P h t := by rw [← ex]; positivity
  exact ⟨t,(domain ht).mpr hp,(eq_div_iff (by positivity : E h t^2 ≠ 0)).mpr ex,
    (eq_div_iff he.ne').mpr ez⟩

private lemma chart_id {h t x z : ℝ} (he : 0 < E h t)
    (ex : x = X h t) (ez : z = Z h t) :
    E h t*(A x (z-h)-2) = 2*t*(t-h) ∧
    E h t*(A x (z+h)-2) = 2*t*(t+h) ∧
    E h t*(z-h) = (t-h)*(C h+h*t) ∧
    E h t*(z+h) = (t+h)*(C h-h*t) := by
  have xx := (eq_div_iff (by positivity : E h t^2 ≠ 0)).mp ex
  have zz := (eq_div_iff he.ne').mp ez
  have km : E h t*(1+x+h^2+z^2) = 2*C h := by
    apply mul_left_cancel₀ he.ne'
    have ei : P h t + t^2 + C h*E h t^2 = 2*C h*E h t := by
      unfold P C E delta
      ring
    unfold C at ei ⊢
    linear_combination xx + (z*E h t+t)*zz + ei
  have ed : E h t = C h - t^2 := by unfold E C delta; ring
  unfold A
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination km - 2*h*zz - 2*ed
  · linear_combination km + 2*h*zz - 2*ed
  · unfold C at ed ⊢
    linear_combination zz - h*ed
  · unfold C at ed ⊢
    linear_combination zz + h*ed


private lemma square_test {q a b u v w r s : ℝ}
    (ha : a ≠ 0) (hb : 0 < b) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hw : 0 < w) (er : w*r^2 = a^6*v^3) (es : w*s^2 = b^6*u^3) :
    q*a*s = b*r ↔ 0 < q*a ∧ q^2 = a^4*v^3/(b^4*u^3) := by
  have he : (q*a*s)^2 = (b*r)^2 ↔ q^2 = a^4*v^3/(b^4*u^3) := by
    rw [eq_div_iff (by positivity)]
    calc
      _ ↔ w*(q*a*s)^2 = w*(b*r)^2 := (mul_right_inj' hw.ne').symm
      _ ↔ a^2*b^2*(q^2*(b^4*u^3)) = a^2*b^2*(a^4*v^3) := by
        rw [show w*(q*a*s)^2 = a^2*b^2*(q^2*(b^4*u^3)) by
              linear_combination q^2*a^2*es,
            show w*(b*r)^2 = a^2*b^2*(a^4*v^3) by
              linear_combination b^2*er]
      _ ↔ _ := mul_right_inj' (by positivity)
  constructor
  · intro e
    exact ⟨pos_of_mul_pos_left (show 0 < q*a*s by rw [e]; positivity) hs.le,
      he.mp (congrArg (· ^ 2) e)⟩
  · rintro ⟨hp,eq⟩
    exact (sq_eq_sq₀ (mul_pos hp hs).le (mul_pos hb hr).le).mp (he.mpr eq)

private lemma scaled_W {x y e c a b : ℝ} (_he : 0 < e) (hc : 0 < c)
    (hd : e^2*D x y = 4*c*a^2*b) (ha : a ≠ 0) (hb : 0 < b) :
    0 < D x y ∧ (e^2/(4*c))^3 * W x y^2 = a^6*b^3 := by
  have pos : 0 < D x y :=
    pos_of_mul_pos_right (show 0 < e^2*D x y by rw [hd]; positivity) (sq_nonneg _)
  refine ⟨pos,?_⟩
  have aux : e^2/(4*c)*D x y = a^2*b := by
    rw [div_mul_eq_mul_div, hd, div_eq_iff (by positivity)]
    ring
  unfold W
  rw [show (√(D x y)^3)^2 = D x y^3 by rw [← pow_mul, mul_comm (3:ℕ), pow_mul, sq_sqrt pos.le],
    ← mul_pow, aux]
  ring

lemma chart_test {h t q x z : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (lo h) (hi h))
    (ex : x = X h t) (ez : z = Z h t) :
    Hit h q x z ↔ Fits h q t := by
  have pt := (lo_nonneg h).trans_lt ht.1
  have hp := (domain pt).mp ht
  have he := epos hp
  have hx : 0 < x := by rw [ex,X]; positivity
  have hc := cp h
  obtain ⟨ar,as',zr,zs⟩ := chart_id he ex ez
  have dr : E h t^2 * D x (z-h) = 4*C h*(h-t)^2*V (h+t) := by
    rw [decomp, mul_add, ← mul_pow, show E h t^2*(4*(z-h)^2) = 4*(E h t*(z-h))^2 by ring,
      ar,zr]
    unfold C V
    ring
  have ds : E h t^2 * D x (z+h) = 4*C h*(h+t)^2*V (h-t) := by
    rw [decomp, mul_add, ← mul_pow, show E h t^2*(4*(z+h)^2) = 4*(E h t*(z+h))^2 by ring,
      as',zs]
    unfold C V
    ring
  by_cases ha : h-t = 0
  · constructor
    · intro f
      have g := f.2.1
      rw [ha] at dr
      have j : 0 < E h t^2*D x (z-h) := by positivity
      rw [dr] at j
      norm_num at j
    · intro f
      have g := f.2.1
      rw [ha, mul_zero] at g
      exact (lt_irrefl _ g).elim
  have hb : 0 < h+t := by positivity
  obtain ⟨du,ru⟩ := scaled_W he hc dr ha (vp _)
  obtain ⟨dv,rv⟩ := scaled_W he hc ds hb.ne' (vp _)
  have sqtest := square_test (q := q) ha hb (vp _) (W_pos du) (W_pos dv)
    (by positivity) ru rv
  rw [clear_test du dv, and_iff_right hx, Fits, and_iff_right ht, L, ← sqtest]
  have ed : E h t = C h - t^2 := by unfold E C delta; ring
  have uv : E h t*A x (z-h) = 2*(C h-h*t) := by linear_combination ar + 2*ed
  have vv : E h t*A x (z+h) = 2*(C h+h*t) := by linear_combination as' + 2*ed
  constructor
  · intro b
    apply mul_left_cancel₀ (show 2*t ≠ 0 by positivity)
    linear_combination -E h t*b.1 + q*W x (z+h)*ar + W x (z-h)*as'
  · intro eq
    constructor
    · apply mul_left_cancel₀ he.ne'
      linear_combination q*W x (z+h)*ar + W x (z-h)*as' - 2*t*eq
    · apply mul_left_cancel₀ (show E h t^2 ≠ 0 by positivity)
      have ur : E h t^2*((z-h)*A x (z-h)) = (t-h)*(C h+h*t)*(2*(C h-h*t)) := by
        rw [show E h t^2*((z-h)*A x (z-h)) =
            (E h t*(z-h))*(E h t*A x (z-h)) by ring,zr,uv]
      have us : E h t^2*((z+h)*A x (z+h)) = (t+h)*(C h-h*t)*(2*(C h+h*t)) := by
        rw [show E h t^2*((z+h)*A x (z+h)) =
            (E h t*(z+h))*(E h t*A x (z+h)) by ring,zs,vv]
      linear_combination q*W x (z+h)*ur + W x (z-h)*us - 2*(C h+h*t)*(C h-h*t)*eq

end Twin

namespace Twin
open Set Real

theorem upper_iff {h q x z : ℝ} (hh : 0 < h) (hz : 0 < z) :
    Hit h q x z ↔ ∃ t, Fits h q t ∧ x = X h t ∧ z = Z h t := by
  constructor
  · intro f
    obtain ⟨t,ht,ex,ez⟩ := parametrize hh hz f
    exact ⟨t,(chart_test hh ht ex ez).mp f,ex,ez⟩
  · rintro ⟨t,ft,ex,ez⟩
    exact (chart_test hh ft.1 ex ez).mpr ft

lemma upper_bound {h q x z : ℝ} (hh : 0 < h) (hz : 0 < z) (f : Hit h q x z) :
    q^2 < 1 := by
  obtain ⟨t,ft,-,-⟩ := (upper_iff hh hz).mp f
  have pt := (lo_nonneg h).trans_lt ft.1.1
  exact ft.2.2.trans_lt (light hh pt ((domain pt).mp ft.1))

lemma upper_unique {h q x z y w : ℝ} (hh : 0 < h) (hz : 0 < z) (hw : 0 < w)
    (f : Hit h q x z) (g : Hit h q y w) : x = y ∧ z = w := by
  obtain ⟨t,ft,ex,ez⟩ := (upper_iff hh hz).mp f
  obtain ⟨v,fv,ey,ew⟩ := (upper_iff hh hw).mp g
  rw [fits_unique hh ft fv] at ex ez
  exact ⟨ex.trans ey.symm, ez.trans ew.symm⟩

lemma realized {h q : ℝ} (hh : 0 < h) (a : Allows h q) :
    ∃ x z, 0 < z ∧ Hit h q x z := by
  obtain ⟨t,ft⟩ := (range_test hh).mpr a
  have ht := (lo_nonneg h).trans_lt ft.1.1
  exact ⟨X h t,Z h t,div_pos ht (epos ((domain ht).mp ft.1)),
    (chart_test hh ft.1 rfl rfl).mpr ft⟩

lemma nonzero {h q x z : ℝ} (f : Hit h q x z) : q ≠ 0 := by
  intro hq
  obtain ⟨hx,_,hs,e,g⟩ := f
  have hn := (W_pos hs).ne'
  simp only [hq,zero_mul,zero_add,F,G,div_eq_zero_iff,hn,or_false] at e g
  have hz := (mul_eq_zero.mp g).resolve_right (A_pos hx.le _).ne'
  rw [hz] at hs e
  exact (regular_iff _ _).mp hs ⟨by unfold A at e; linarith,rfl⟩

lemma flip {h q x z : ℝ} (f : Hit h q x z) : Hit h q⁻¹ x (-z) := by
  have hn := nonzero f
  obtain ⟨hx,ha,hb,e,g⟩ := f
  unfold Hit
  rw [show -z-h = -(z+h) by ring, show -z+h = -(z-h) by ring,
    D_neg,D_neg,F_neg,F_neg,G_neg,G_neg]
  refine ⟨hx,hb,ha,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    linarith

lemma mid {h q x : ℝ} (hh : 0 < h) (f : Hit h q x 0) : q = 1 := by
  obtain ⟨hx,_,hs,_,g⟩ := f
  rw [zero_sub,zero_add,G_neg] at g
  rw [zero_add] at hs
  have hg : 0 < G x h := div_pos (mul_pos hh (A_pos hx.le h)) (W_pos hs)
  apply mul_right_cancel₀ hg.ne'
  linarith

lemma lower_bound {h q x z : ℝ} (hh : 0 < h) (hz : z < 0) (f : Hit h q x z) :
    1 < q^2 := by
  have eq := upper_bound hh (neg_pos.mpr hz) (flip f)
  rw [inv_pow, inv_eq_one_div, div_lt_iff₀ (sq_pos_of_ne_zero (nonzero f)), one_mul] at eq
  exact eq

theorem unique_circle {h q : ℝ} (hh : 0 < h) (hq : q ≠ 1) : (Circles h q).Subsingleton := by
  rintro ⟨x,z⟩ fx ⟨y,w⟩ fy
  have f := (mem_circles _ _ _ _).mp fx
  have g := (mem_circles _ _ _ _).mp fy
  rcases lt_trichotomy z 0 with hz|rfl|hz
  · rcases lt_trichotomy w 0 with hw|rfl|hw
    · obtain ⟨a,b⟩ := upper_unique hh (neg_pos.mpr hz) (neg_pos.mpr hw) (flip f) (flip g)
      exact Prod.ext a (neg_injective b)
    · exact (hq (mid hh g)).elim
    · exact (lt_asymm (lower_bound hh hz f) (upper_bound hh hw g)).elim
  · exact (hq (mid hh f)).elim
  · rcases lt_trichotomy w 0 with hw|rfl|hw
    · exact (lt_asymm (lower_bound hh hw g) (upper_bound hh hz f)).elim
    · exact (hq (mid hh g)).elim
    · obtain ⟨a,b⟩ := upper_unique hh hz hw f g
      exact Prod.ext a b

theorem exists_circle {h q : ℝ} (hh : 0 < h) (hq : q ≠ 1) :
    (Circles h q).Nonempty ↔ Allows h q ∨ Allows h q⁻¹ := by
  constructor
  · rintro ⟨⟨x,z⟩,f⟩
    have g := (mem_circles _ _ _ _).mp f
    rcases lt_trichotomy z 0 with hz|rfl|hz
    · obtain ⟨t,ft,-,-⟩ := (upper_iff hh (neg_pos.mpr hz)).mp (flip g)
      exact Or.inr ((range_test hh).mp ⟨t,ft⟩)
    · exact (hq (mid hh g)).elim
    · obtain ⟨t,ft,-,-⟩ := (upper_iff hh hz).mp g
      exact Or.inl ((range_test hh).mp ⟨t,ft⟩)
  · rintro (a|a)
    · obtain ⟨x,z,_,f⟩ := realized hh a
      exact ⟨(x,z),(mem_circles _ _ _ _).mpr f⟩
    · obtain ⟨x,z,_,f⟩ := realized hh a
      have g := flip f
      rw [inv_inv] at g
      exact ⟨(x,-z),(mem_circles _ _ _ _).mpr g⟩

open Classical in
theorem count {h q : ℝ} (hh : 0 < h) (hq : q ≠ 1) :
    (Circles h q).ncard = if Allows h q ∨ Allows h q⁻¹ then 1 else 0 := by
  split_ifs with a
  · obtain ⟨p,hp⟩ := (exists_circle hh hq).mpr a
    have hs : Circles h q = {p} := by
      ext y
      exact ⟨fun hy => mem_singleton_iff.mpr (unique_circle hh hq hy hp),
        fun hy => (mem_singleton_iff.mp hy).symm ▸ hp⟩
    rw [hs, ncard_singleton]
  · have hs := not_nonempty_iff_eq_empty.mp (mt (exists_circle hh hq).mp a)
    rw [hs,ncard_empty]

theorem attained : (Circles (1/2) (1/2)).ncard = 1 := by
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hlow : lo (1/2) = 0 := by
    apply Real.sqrt_eq_zero_of_nonpos
    rw [sub_nonpos, upperRoot, le_div_iff₀ (by have := cp (1/2); positivity)]
    unfold C
    nlinarith [Real.sqrt_nonneg (1+4*(1+(1/2:ℝ)^2))]
  have a : Allows (1/2) (1/2) := Or.inl ⟨hp,by rw [hlow]; norm_num [L,V]⟩
  rw [count hp (by norm_num : (1/2:ℝ) ≠ 1), if_pos (Or.inl a)]

#print axioms average_eq
#print axioms chart_test
#print axioms parametrize
#print axioms decreasing
#print axioms increasing
#print axioms integral_test
#print axioms mem_circles
#print axioms upper_iff
#print axioms range_test
#print axioms unique_circle
#print axioms exists_circle
#print axioms count
#print axioms attained
end Twin
