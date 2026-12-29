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

noncomputable section
namespace Perpendicular

abbrev Space := ℝ × ℝ × ℝ

def ray (p v : Space) (u : ℝ) := p + u • v
@[simp] lemma ray_zero (p v : Space) : ray p v 0 = p := by simp [ray]
lemma ray_deriv (p v : Space) : HasDerivAt (ray p v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)

lemma coord (x y : ℝ) : HasDerivAt (fun u : ℝ => x + u*y) y 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add x)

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

private lemma slope {a u v r : ℝ} (hr : 0 < r) (hd : 0 < a-u)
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
  rw [← slope (v := J b c t) hr hd (by rw [norm_id]; exact he)]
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

def s (p : Space) := p.1^2 + p.2.1^2 + p.2.2^2
def D (p : Space) := (s p - 1)^2 + 4*p.2.2^2
def E (b : ℝ) (p : Space) := (s p - b)^2 + 4*b*p.1^2
def regular (b : ℝ) (p : Space) := 0 < D p ∧ 0 < E b p

lemma regular_iff {b : ℝ} (hb : 0 < b) (p : Space) :
    regular b p ↔ ¬ (s p = 1 ∧ p.2.2 = 0) ∧ ¬ (s p = b ∧ p.1 = 0) := by
  unfold regular D E
  apply and_congr
  · constructor
    · rintro hp ⟨h, hz⟩
      norm_num [h, hz] at hp
    · intro h
      by_cases hz : p.2.2 = 0
      · have hn : s p - 1 ≠ 0 := sub_ne_zero.mpr fun e => h ⟨e,hz⟩
        positivity
      · positivity
  · constructor
    · rintro hp ⟨h,hx⟩
      norm_num [h,hx] at hp
    · intro h
      by_cases hx : p.1 = 0
      · have hn : s p - b ≠ 0 := sub_ne_zero.mpr fun e => h ⟨e,hx⟩
        positivity
      · positivity

def integral (a q : ℝ) (p : Space) :=
  (∫ t in (0:ℝ)..2*π, ((p.1-cos t)^2 + (p.2.1-sin t)^2 + p.2.2^2)⁻¹) / (2*π) +
  q^2 * ((∫ t in (0:ℝ)..2*π, (p.1^2 + (p.2.1-a*cos t)^2 + (p.2.2-a*sin t)^2)⁻¹) / (2*π))

def critical (a q : ℝ) (p : Space) := regular (a^2) p ∧
  HasFDerivAt (integral a q) (0 : Space →L[ℝ] ℝ) p

def potential (b q : ℝ) (p : Space) :=
  (sqrt (D p))⁻¹ + q^2 * (sqrt (E b p))⁻¹

lemma evaluation {a : ℝ} (ha : 1 < a) (q : ℝ) {p : Space} (hp : regular (a^2) p) :
    integral a q p = potential (a^2) q p := by
  have h1 : ∀ t, (p.1-cos t)^2 + (p.2.1-sin t)^2 + p.2.2^2 =
      s p + 1 - (2*p.1*cos t + 2*p.2.1*sin t) := by
    intro t
    unfold s
    linear_combination sin_sq_add_cos_sq t
  have h2 : ∀ t, p.1^2 + (p.2.1-a*cos t)^2 + (p.2.2-a*sin t)^2 =
      s p + a^2 - (2*a*p.2.1*cos t + 2*a*p.2.2*sin t) := by
    intro t
    unfold s
    linear_combination a^2 * sin_sq_add_cos_sq t
  have ha' : 0 < a := by linarith
  unfold integral potential
  simp_rw [h1, h2]
  congr 1
  · apply circular_mean (by unfold s; positivity) (sqrt_pos.mpr hp.1)
    rw [sq_sqrt hp.1.le]
    unfold D s
    ring
  · apply congrArg (q^2 * ·)
    apply circular_mean (by unfold s; positivity) (sqrt_pos.mpr hp.2)
    rw [sq_sqrt hp.2.le]
    unfold E s
    ring

def weight (d : ℝ) := (sqrt d ^ 3)⁻¹
def Y (b q : ℝ) (p : Space) :=
  (s p - 1)*weight (D p) + (s p - b)*(q^2*weight (E b p))
def X (b q : ℝ) (p : Space) := Y b q p + 2*b*(q^2*weight (E b p))
def Z (b q : ℝ) (p : Space) := Y b q p + 2*weight (D p)
def balance (b q : ℝ) (p : Space) :=
  p.1 * X b q p = 0 ∧ p.2.1 * Y b q p = 0 ∧ p.2.2 * Z b q p = 0

private lemma diff {b q : ℝ} {p : Space} (hp : regular b p) :
    DifferentiableAt ℝ (potential b q) p := by
  unfold potential
  apply DifferentiableAt.add
  · apply DifferentiableAt.inv
    · apply DifferentiableAt.sqrt _ hp.1.ne'
      unfold D s
      fun_prop
    · exact (sqrt_pos.mpr hp.1).ne'
  · apply DifferentiableAt.const_mul
    apply DifferentiableAt.inv
    · apply DifferentiableAt.sqrt _ hp.2.ne'
      unfold E s
      fun_prop
    · exact (sqrt_pos.mpr hp.2).ne'

private lemma along {b q : ℝ} {p : Space} (hp : regular b p) (v : Space) :
    HasDerivAt (potential b q ∘ ray p v)
      (-2 * (p.1*X b q p*v.1 + p.2.1*Y b q p*v.2.1 + p.2.2*Z b q p*v.2.2)) 0 := by
  have hx : HasDerivAt (fun t => (ray p v t).1) v.1 0 := coord _ _
  have hy : HasDerivAt (fun t => (ray p v t).2.1) v.2.1 0 := coord _ _
  have hz : HasDerivAt (fun t => (ray p v t).2.2) v.2.2 0 := coord _ _
  have hs : HasDerivAt (fun t => s (ray p v t))
      (2*(p.1*v.1+p.2.1*v.2.1+p.2.2*v.2.2)) 0 := by
    convert (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)) using 1
    simp only [ray_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hd := ((hs.sub_const 1).pow 2).add ((hz.pow 2).const_mul 4)
  have he := ((hs.sub_const b).pow 2).add ((hx.pow 2).const_mul (4*b))
  have hd' : 0 < D (ray p v 0) := by rw [ray_zero]; exact hp.1
  have he' : 0 < E b (ray p v 0) := by rw [ray_zero]; exact hp.2
  have hu := (hd.sqrt hd'.ne').inv (sqrt_pos.mpr hd').ne'
  have hw := (he.sqrt he'.ne').inv (sqrt_pos.mpr he').ne'
  convert hu.add (hw.const_mul (q^2)) using 1
  simp only [ray_zero, X, Z, Y, weight, D, E, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

lemma stationary {b q : ℝ} {p : Space} (hp : regular b p) :
    HasFDerivAt (potential b q) (0 : Space →L[ℝ] ℝ) p ↔ balance b q p := by
  have hf := (diff (q := q) hp).hasFDerivAt
  have der (v : Space) : fderiv ℝ (potential b q) p v =
      -2 * (p.1*X b q p*v.1 + p.2.1*Y b q p*v.2.1 + p.2.2*Z b q p*v.2.2) := by
    have hf' : HasFDerivAt (potential b q) (fderiv ℝ (potential b q) p) (ray p v 0) := by
      rw [ray_zero]; exact hf
    exact (hf'.comp_hasDerivAt 0 (ray_deriv p v)).unique (along hp v)
  constructor
  · intro h
    have e := h.fderiv
    have xx := der (1,0,0)
    have yy := der (0,1,0)
    have zz := der (0,0,1)
    simp only [e, ContinuousLinearMap.zero_apply, mul_one, mul_zero, add_zero, zero_add] at xx yy zz
    exact ⟨by linarith only [xx], by linarith only [yy], by linarith only [zz]⟩
  · rintro ⟨hx,hy,hz⟩
    have e : fderiv ℝ (potential b q) p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [der, hx, hy, hz]
      simp
    rw [e] at hf
    exact hf

theorem critical_iff {a : ℝ} (ha : 1 < a) (q : ℝ) (p : Space) :
    critical a q p ↔ regular (a^2) p ∧ balance (a^2) q p := by
  refine and_congr_right fun hp => ?_
  have hopen : IsOpen {w | regular (a^2) w} := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (show Continuous D by unfold D s; fun_prop)
    · exact isOpen_lt continuous_const (show Continuous (E (a^2)) by unfold E s; fun_prop)
  have eq : Filter.EventuallyEq (nhds p) (integral a q) (potential (a^2) q) :=
    Filter.Eventually.mono (hopen.mem_nhds hp) fun _ h => evaluation ha q h
  rw [← stationary hp]
  exact ⟨fun h => h.congr_of_eventuallyEq eq.symm, fun h => h.congr_of_eventuallyEq eq⟩

end Perpendicular
end

noncomputable section
namespace Perpendicular

private lemma signed_sq_inj {t u : ℝ} (e : t*|t| = u*|u|) : t = u := by
  have h := congrArg abs e
  rw [abs_mul, abs_mul, abs_abs, abs_abs] at h
  have he : |t| = |u| := by nlinarith [abs_nonneg t, abs_nonneg u]
  rw [he] at e
  by_cases hu : u = 0
  · simpa [hu] using he
  · exact mul_right_cancel₀ (abs_ne_zero.mpr hu) e

private lemma unit_term {t : ℝ} (ht : t ≠ 0) : t*weight (t^2) = (t*|t|)⁻¹ := by
  unfold weight
  rw [Real.sqrt_sq_eq_abs]
  have hp := abs_pos.mpr ht
  field_simp
  linear_combination -|t| * sq_abs t

/-- One signed equation solves all three axes. -/
lemma scalar {t u q : ℝ} (hq : 0 < q) (sep : t ≠ u) :
    (0 < t^2 ∧ 0 < u^2) ∧ t*weight (t^2) + u*(q^2*weight (u^2)) = 0 ↔
    u + q*t = 0 := by
  have step (ht : t ≠ 0) (hu : u ≠ 0) :
      t*weight (t^2) + u*(q^2*weight (u^2)) = 0 ↔ u + q*t = 0 := by
    rw [show u*(q^2*weight (u^2)) = q^2*(u*weight (u^2)) by ring,
        unit_term ht, unit_term hu, ← div_eq_mul_inv, ← one_div, ← eq_neg_iff_add_eq_zero,
        ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    have e : -(q^2)*(t*|t|) = (- (q*t))*|-(q*t)| := by
      rw [abs_neg, abs_mul, abs_of_pos hq]
      ring
    rw [one_mul, e, ← eq_neg_iff_add_eq_zero]
    exact ⟨signed_sq_inj, fun h => by rw [h]⟩
  constructor
  · rintro ⟨⟨ht,hu⟩,h⟩
    exact (step (by intro e; simp [e] at ht) (by intro e; simp [e] at hu)).mp h
  · intro h
    have ht : t ≠ 0 := by intro e; rw [e] at h; exact sep (by linarith)
    have hu : u ≠ 0 := by
      intro e
      apply ht
      exact (mul_eq_zero.mp (show q*t = 0 by linarith)).resolve_left hq.ne'
    exact ⟨⟨sq_pos_of_ne_zero ht,sq_pos_of_ne_zero hu⟩,(step ht hu).mpr h⟩

theorem axes {b q : ℝ} (hb : 1 < b) (hq : 0 < q)
    {p : Space} (hp : regular b p) (h : balance b q p) :
    (p.2.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.2 = 0) ∨ (p.1 = 0 ∧ p.2.1 = 0) := by
  have hu : 0 < weight (D p) := by unfold weight; have := hp.1; positivity
  have hv : 0 < q^2*weight (E b p) := by unfold weight; have := hp.2; positivity
  rcases h with ⟨hx,hy,hz⟩
  by_cases y : p.2.1 = 0
  · by_cases x : p.1 = 0
    · exact .inr (.inr ⟨x,y⟩)
    left
    refine ⟨y, ?_⟩
    by_contra z
    have e : X b q p + Z b q p = 2*s p*(weight (D p) + q^2*weight (E b p)) := by
      unfold X Z Y
      ring
    have hs : 0 < s p := by unfold s; positivity
    have hpos : 0 < X b q p + Z b q p := by rw [e]; positivity
    rw [(mul_eq_zero.mp hx).resolve_left x, (mul_eq_zero.mp hz).resolve_left z] at hpos
    simp at hpos
  · have hy' := (mul_eq_zero.mp hy).resolve_left y
    have hb' : 0 < b := by linarith
    have xp : 0 < X b q p := by unfold X; rw [hy']; positivity
    have zp : 0 < Z b q p := by unfold Z; rw [hy']; positivity
    exact .inr (.inl ⟨(mul_eq_zero.mp hx).resolve_right xp.ne',
      (mul_eq_zero.mp hz).resolve_right zp.ne'⟩)

def sol (b q : ℝ) (p : Space) := regular b p ∧ balance b q p

lemma onX {b q x : ℝ} (hb : 1 < b) (hq : 0 < q) (hx : x ≠ 0) :
    sol b q (x,0,0) ↔ x^2 = (q-b)/(1+q) := by
  have e : E b (x,0,0) = (x^2+b)^2 := by simp [E,s]; ring
  have d : D (x,0,0) = (x^2-1)^2 := by simp [D,s]
  have c : X b q (x,0,0) = (x^2-1)*weight ((x^2-1)^2) +
      (x^2+b)*(q^2*weight ((x^2+b)^2)) := by
    unfold X Y
    rw [e,d]
    simp [s]
    ring
  simp only [sol, regular, balance, e, d, c, zero_mul, and_true, mul_eq_zero, hx, false_or]
  rw [scalar hq (by linarith), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma onY {b q y : ℝ} (hb : 1 < b) (hq : 0 < q) (hy : y ≠ 0) :
    sol b q (0,y,0) ↔ y^2 = (b+q)/(1+q) := by
  have e : E b (0,y,0) = (y^2-b)^2 := by simp [E,s]
  have d : D (0,y,0) = (y^2-1)^2 := by simp [D,s]
  have c : Y b q (0,y,0) = (y^2-1)*weight ((y^2-1)^2) +
      (y^2-b)*(q^2*weight ((y^2-b)^2)) := by
    unfold Y
    rw [e,d]
    simp [s]
  simp only [sol, regular, balance, e, d, c, zero_mul, true_and, and_true, mul_eq_zero, hy, false_or]
  rw [scalar hq (by linarith), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma onZ {b q z : ℝ} (hb : 1 < b) (hq : 0 < q) (hz : z ≠ 0) :
    sol b q (0,0,z) ↔ z^2 = (b-q)/(1+q) := by
  have e : E b (0,0,z) = (z^2-b)^2 := by simp [E,s]
  have d : D (0,0,z) = (z^2+1)^2 := by simp [D,s]; ring
  have c : Z b q (0,0,z) = (z^2+1)*weight ((z^2+1)^2) +
      (z^2-b)*(q^2*weight ((z^2-b)^2)) := by
    unfold Z Y
    rw [e,d]
    simp [s]
    ring
  simp only [sol, regular, balance, e, d, c, zero_mul, true_and, mul_eq_zero, hz, false_or]
  rw [scalar hq (by linarith), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

lemma origin {b : ℝ} (hb : 1 < b) (q : ℝ) : sol b q (0,0,0) := by
  have h : 0 < b := by linarith
  simp [sol, regular, balance, D, E, s]
  positivity

def listed (b q : ℝ) (p : Space) :=
  p = (0,0,0) ∨
  (p.2.1 = 0 ∧ p.2.2 = 0 ∧ p.1^2 = (q-b)/(1+q)) ∨
  (p.1 = 0 ∧ p.2.2 = 0 ∧ p.2.1^2 = (b+q)/(1+q)) ∨
  (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2^2 = (b-q)/(1+q))

theorem classification {a q : ℝ} (ha : 1 < a) (hq : 0 < q) (p : Space) :
    critical a q p ↔ listed (a^2) q p := by
  have hb : 1 < a^2 := by nlinarith
  rw [critical_iff ha]
  change sol (a^2) q p ↔ _
  rcases p with ⟨x,y,z⟩
  constructor
  · intro h
    have ax := axes hb hq h.1 h.2
    dsimp only at ax
    rcases ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · by_cases hx : x = 0
      · left; rw [hx]
      exact .inr (.inl ⟨rfl,rfl,(onX hb hq hx).mp h⟩)
    · by_cases hy : y = 0
      · left; rw [hy]
      exact .inr (.inr (.inl ⟨rfl,rfl,(onY hb hq hy).mp h⟩))
    · by_cases hz : z = 0
      · left; rw [hz]
      exact .inr (.inr (.inr ⟨rfl,rfl,(onZ hb hq hz).mp h⟩))
  · simp only [listed, Prod.mk.injEq]
    rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩)
    · exact origin hb q
    · by_cases hx : x = 0
      · rw [hx]; exact origin hb q
      exact (onX hb hq hx).mpr h
    · by_cases hy : y = 0
      · rw [hy]; exact origin hb q
      exact (onY hb hq hy).mpr h
    · by_cases hz : z = 0
      · rw [hz]; exact origin hb q
      exact (onZ hb hq hz).mpr h

end Perpendicular
end

noncomputable section
namespace Perpendicular

private lemma roots {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    x^2 = t ↔ x = Real.sqrt t ∨ x = -Real.sqrt t := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt ht]

def points (a q : ℝ) := {p | critical a q p}

def fiveZ (u v : ℝ) : Finset Space :=
  {(0,0,0),(0,u,0),(0,-u,0),(0,0,v),(0,0,-v)}

def fiveX (u v : ℝ) : Finset Space :=
  {(0,0,0),(0,u,0),(0,-u,0),(v,0,0),(-v,0,0)}

lemma below {a q : ℝ} (ha : 1 < a) (hq : 0 < q) (hlt : q < a^2) :
    points a q = ↑(fiveZ (Real.sqrt ((a^2+q)/(1+q))) (Real.sqrt ((a^2-q)/(1+q)))) := by
  ext ⟨x,y,z⟩
  have ex : x^2 ≠ (q-a^2)/(1+q) :=
    ne_of_gt (lt_of_lt_of_le (div_neg_of_neg_of_pos (by linarith) (by positivity)) (sq_nonneg x))
  have hy : 0 < (a^2+q)/(1+q) := by positivity
  have hz : 0 < (a^2-q)/(1+q) := div_pos (by linarith) (by positivity)
  change critical a q _ ↔ _
  rw [classification ha hq]
  simp only [listed, fiveZ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, ex, roots hy.le, roots hz.le, and_false, false_or]
  tauto

lemma above {a q : ℝ} (ha : 1 < a) (hq : 0 < q) (hgt : a^2 < q) :
    points a q = ↑(fiveX (Real.sqrt ((a^2+q)/(1+q))) (Real.sqrt ((q-a^2)/(1+q)))) := by
  ext ⟨x,y,z⟩
  have ez : z^2 ≠ (a^2-q)/(1+q) :=
    ne_of_gt (lt_of_lt_of_le (div_neg_of_neg_of_pos (by linarith) (by positivity)) (sq_nonneg z))
  have hy : 0 < (a^2+q)/(1+q) := by positivity
  have hx : 0 < (q-a^2)/(1+q) := div_pos (by linarith) (by positivity)
  change critical a q _ ↔ _
  rw [classification ha hq]
  simp only [listed, fiveX, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, ez, roots hy.le, roots hx.le, and_false, or_false]
  tauto

lemma at_threshold {a : ℝ} (ha : 1 < a) :
    points a (a^2) = ↑({(0,0,0),(0,Real.sqrt ((a^2+a^2)/(1+a^2)),0),
      (0,-Real.sqrt ((a^2+a^2)/(1+a^2)),0)} : Finset Space) := by
  ext ⟨x,y,z⟩
  have ha' : 0 < a := by linarith
  have hy : 0 < (a^2+a^2)/(1+a^2) := by positivity
  change critical a (a^2) _ ↔ _
  rw [classification ha (by positivity)]
  simp only [listed, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, roots hy.le, sub_self, zero_div, sq_eq_zero_iff]
  tauto

private lemma cards {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (fiveZ u v).card = 5 ∧ (fiveX u v).card = 5 := by
  have h : u ≠ -u := by linarith
  have k : v ≠ -v := by linarith
  simp only [fiveZ, fiveX, Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hv.ne, hu.ne', hv.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, Finset.not_mem_empty, h, k]


theorem number {a q : ℝ} (ha : 1 < a) (hq : 0 < q) :
    (points a q).ncard = if q = a^2 then 3 else 5 := by
  have hu : 0 < Real.sqrt ((a^2+q)/(1+q)) := by positivity
  rcases lt_trichotomy q (a^2) with h|h|h
  · have hv := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h) (by positivity : 0 < 1+q))
    rw [below ha hq h, Set.ncard_coe_Finset, if_neg h.ne]
    exact (cards hu hv).1
  · subst q
    have hd : Real.sqrt ((a^2+a^2)/(1+a^2)) ≠ -Real.sqrt ((a^2+a^2)/(1+a^2)) := by linarith
    rw [at_threshold ha, Set.ncard_coe_Finset, if_pos rfl]
    simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hu.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, hd]

  · have hv := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h) (by positivity : 0 < 1+q))
    rw [above ha hq h, Set.ncard_coe_Finset, if_neg h.ne']
    exact (cards hu hv).2

theorem unit_points {a : ℝ} (ha : 1 < a) :
    points a 1 = ↑(fiveZ (Real.sqrt ((a^2+1)/2)) (Real.sqrt ((a^2-1)/2))) := by
  simpa only [one_add_one_eq_two] using below ha zero_lt_one (by nlinarith)

theorem no_mixed {a q : ℝ} (ha : 1 < a) (hq : 0 < q) {p : Space} (h : critical a q p) :
    p.1*p.2.1 = 0 ∧ p.1*p.2.2 = 0 ∧ p.2.1*p.2.2 = 0 := by
  have hp := (critical_iff ha q p).mp h
  rcases axes (by nlinarith : 1 < a^2) hq hp.1 hp.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    simp [h1,h2]

private lemma count_plane (a : ℝ) (f : Space → ℝ) (w : Finset Space)
    (h : points a 1 = ↑w) :
    {p | critical a 1 p ∧ f p = 0}.ncard = (w.filter fun p => f p = 0).card := by
  rw [← Set.ncard_coe_Finset]
  congr 1
  ext p
  change (p ∈ points a 1 ∧ f p = 0) ↔ _
  simp [h]

theorem unit_counts {a : ℝ} (ha : 1 < a) :
    (points a 1).ncard = 5 ∧
    {p | critical a 1 p ∧ p.2.2 = 0}.ncard = 3 ∧
    {p | critical a 1 p ∧ p.1 = 0}.ncard = 5 ∧
    {p | critical a 1 p ∧ p.2.1 = 0}.ncard = 3 := by
  have hu : 0 < Real.sqrt ((a^2+1)/2) := by positivity
  have hv : 0 < Real.sqrt ((a^2-1)/2) := Real.sqrt_pos.mpr (by nlinarith)
  have h : Real.sqrt ((a^2+1)/2) ≠ -Real.sqrt ((a^2+1)/2) := by linarith
  have k : Real.sqrt ((a^2-1)/2) ≠ -Real.sqrt ((a^2-1)/2) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unit_points ha, Set.ncard_coe_Finset]
    exact (cards hu hv).1
  · rw [count_plane a (fun p => p.2.2) _ (unit_points ha)]
    simp only [fiveZ, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hv.ne, hu.ne', hv.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, Finset.not_mem_empty, h, k]

  · rw [count_plane a (fun p => p.1) _ (unit_points ha)]
    simp only [fiveZ, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hv.ne, hu.ne', hv.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, Finset.not_mem_empty, h, k]

  · rw [count_plane a (fun p => p.2.1) _ (unit_points ha)]
    simp only [fiveZ, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hv.ne, hu.ne', hv.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, Finset.not_mem_empty, h, k]



def orthant (i j k : ℝ) (p : Space) := 0 ≤ i*p.1 ∧ 0 ≤ j*p.2.1 ∧ 0 ≤ k*p.2.2

theorem open_empty {a q : ℝ} (ha : 1 < a) (hq : 0 < q) (i j k : ℝ) :
    {p | critical a q p ∧ 0 < i*p.1 ∧ 0 < j*p.2.1 ∧ 0 < k*p.2.2} = ∅ := by
  ext p
  change (critical a q p ∧ 0 < i*p.1 ∧ 0 < j*p.2.1 ∧ 0 < k*p.2.2) ↔ False
  rw [iff_false]
  rintro ⟨hp,hx,hy,_⟩
  rcases mul_eq_zero.mp (no_mixed ha hq hp).1 with h|h
  · simp [h] at hx
  · simp [h] at hy

theorem closed_three {a j k : ℝ} (ha : 1 < a) (i : ℝ) (hj : j ≠ 0) (hk : k ≠ 0) :
    {p | critical a 1 p ∧ orthant i j k p}.ncard = 3 := by
  classical
  let u := Real.sqrt ((a^2+1)/2)
  let v := Real.sqrt ((a^2-1)/2)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := Real.sqrt_pos.mpr (by nlinarith)
  have h : {p | critical a 1 p ∧ orthant i j k p} =
      ↑((fiveZ u v).filter (orthant i j k)) := by
    ext p
    change (p ∈ points a 1 ∧ _) ↔ _
    simp [unit_points ha, u, v]
  rw [h, Set.ncard_coe_Finset]
  rcases lt_or_gt_of_ne (mul_ne_zero hj hu.ne') with hy|hy <;>
    rcases lt_or_gt_of_ne (mul_ne_zero hk hv.ne') with hz|hz <;>
    simp only [fiveZ, Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, hu.ne, hv.ne, hu.ne', hv.ne', neg_eq_zero, zero_eq_neg,
      and_false, false_and, false_or, or_false, true_and, and_true, eq_self, if_true, if_false,
      Finset.card_singleton, Finset.card_empty, orthant, mul_neg, neg_nonneg, mul_zero, le_refl,
      hy.le, hz.le, not_le.mpr hy, not_le.mpr hz,
      Finset.not_mem_empty]


end Perpendicular

#print Perpendicular.integral
#print Perpendicular.critical
#print axioms Perpendicular.regular_iff
#print axioms Perpendicular.evaluation
#print axioms Perpendicular.classification
#print axioms Perpendicular.no_mixed
#print axioms Perpendicular.number
#print axioms Perpendicular.unit_points
#print axioms Perpendicular.unit_counts

#print axioms Perpendicular.open_empty
#print axioms Perpendicular.closed_three
