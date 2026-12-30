import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Real Set Filter Topology
namespace Book

-- h = 2 J, q = exp (-2 K)
def u (h : ℝ) := sinh h / cosh h
def phi (h t : ℝ) := arctan (u h * tan t)
def w (h t : ℝ) := cos (phi h t) / cosh h
def A (x : ℝ) := arccos (-x)
def angle (m : ℕ) (h t : ℝ) := 2*t + m * phi h t
def gap (m : ℕ) (q h t : ℝ) := angle m h t - A (q * w h t ^ m)
def arc := Ico (0 : ℝ) (π/2)

variable {m : ℕ} {q h t s : ℝ}
lemma up (hh : 0 < h) : 0 < u h :=
  div_pos (sinh_pos_iff.mpr hh) (cosh_pos h)
lemma un (hh : 0 ≤ h) : 0 ≤ u h := by
  rcases hh.eq_or_lt with rfl|hp
  · simp [u]
  · exact (up hp).le

lemma inside (ht : t ∈ arc) : t ∈ Ioo (-(π/2)) (π/2) :=
  ⟨lt_of_lt_of_le (by linarith [pi_pos]) ht.1, ht.2⟩
lemma cp (ht : t ∈ arc) : 0 < cos t := cos_pos_of_mem_Ioo (inside ht)
lemma phin (hh : 0 ≤ h) (ht : t ∈ arc) : 0 ≤ phi h t := by
  unfold phi
  exact arctan_zero ▸ (show arctan 0 ≤ arctan (u h * tan t) from
    arctan_strictMono.monotone (mul_nonneg (un hh)
      (tan_nonneg_of_nonneg_of_le_pi_div_two ht.1 ht.2.le)))
lemma phip (hh : 0 < h) (ht : t ∈ Ioo (0 : ℝ) (π/2)) : 0 < phi h t := by
  simpa only [arctan_zero] using arctan_strictMono
    (mul_pos (up hh) (tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2))
lemma wp (h t : ℝ) : 0 < w h t := div_pos (cos_arctan_pos _) (cosh_pos _)
lemma wle (h t : ℝ) : w h t ≤ 1 :=
  (div_le_one (cosh_pos _)).mpr ((cos_le_one _).trans (one_le_cosh h))
lemma wlt (hh : 0 < h) (t : ℝ) : w h t < 1 :=
  (div_lt_one (cosh_pos _)).mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hh.ne'))
lemma Am : Monotone A := fun _ _ hxy => antitone_arccos (neg_le_neg hxy)
lemma Ap (hq : 0 ≤ q) : 0 < A q := arccos_pos.mpr (by linarith)
lemma Ale (q : ℝ) : A q ≤ π := arccos_le_pi _
lemma Alt (hq : q < 1) : A q < π :=
  (Ale q).lt_of_ne (fun e => by have := arccos_eq_pi.mp e; linarith)
lemma Ac (hq : q ∈ Icc (0 : ℝ) 1) : cos (A q) = -q :=
  cos_arccos (neg_le_neg hq.2) (by linarith [hq.1])

lemma phile (hh : 0 ≤ h) (hs : s ∈ arc) (ht : t ∈ arc) (hst : s ≤ t) :
    phi h s ≤ phi h t :=
  arctan_strictMono.monotone (mul_le_mul_of_nonneg_left
    (strictMonoOn_tan.monotoneOn (inside hs) (inside ht) hst) (un hh))
lemma wanti (hh : 0 ≤ h) (hs : s ∈ arc) (ht : t ∈ arc) (hst : s ≤ t) :
    w h t ≤ w h s :=
  div_le_div_of_nonneg_right (cos_le_cos_of_nonneg_of_le_pi (phin hh hs)
    ((arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])) (phile hh hs ht hst))
    (cosh_pos _).le
lemma inc (m : ℕ) (hq : 0 ≤ q) (hh : 0 ≤ h) : StrictMonoOn (gap m q h) arc := by
  intro s hs t ht hst
  simp only [gap, sub_eq_add_neg]
  apply add_lt_add_of_lt_of_le
  · exact add_lt_add_of_lt_of_le (by linarith) (mul_le_mul_of_nonneg_left
      (phile hh hs ht hst.le) (Nat.cast_nonneg _))
  · apply neg_le_neg
    exact Am (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (wp h t).le (wanti hh hs ht hst.le) _) hq)
lemma cont (m : ℕ) (q h : ℝ) : ContinuousOn (gap m q h) arc := by
  intro t ht
  have ht' := continuousAt_tan.mpr (cp ht).ne'
  have hp : ContinuousAt (phi h) t :=
    continuous_arctan.continuousAt.comp (continuousAt_const.mul ht')
  have hw : ContinuousAt (w h) t :=
    (continuous_cos.continuousAt.comp hp).div_const _
  exact ContinuousAt.continuousWithinAt ((continuousAt_const.mul continuousAt_id |>.add
    (continuousAt_const.mul hp)).sub (continuous_arccos.continuousAt.comp
      (continuousAt_const.mul (hw.pow m)).neg))

lemma zeroArc : (0 : ℝ) ∈ arc := ⟨le_rfl, by linarith [pi_pos]⟩
lemma start (m : ℕ) (hq : 0 ≤ q) (h : ℝ) : gap m q h 0 < 0 := by
  have hA := Ap (mul_nonneg hq (pow_nonneg (wp h 0).le m))
  simpa [gap, angle, phi, w] using hA
lemma cross (hm : m ≠ 0) (hq : q ∈ Icc (0 : ℝ) 1) (hh : 0 < h) :
    ∃ t ∈ arc, gap m q h t = 0 := by
  let b := A (q * w h 0 ^ m) / 2
  have hb : b ∈ arc := by
    have hp := Ap (mul_nonneg hq.1 (pow_nonneg (wp h 0).le m))
    have he := Alt (lt_of_le_of_lt (mul_le_of_le_one_left
      (pow_nonneg (wp h 0).le m) hq.2) (pow_lt_one₀ (wp h 0).le (wlt hh 0) hm))
    exact ⟨by unfold b; linarith, by unfold b; linarith⟩
  have hsub : Icc 0 b ⊆ arc := fun x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have he : 0 ≤ gap m q h b := by
    have hab := Am (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (wp h b).le
      (wanti hh.le zeroArc hb hb.1) m) hq.1)
    have heq : 2*b = A (q * w h 0 ^ m) := by unfold b; ring
    unfold gap angle
    linarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (phin hh.le hb)]
  obtain ⟨t, ht, et⟩ := intermediate_value_Icc hb.1 ((cont m q h).mono hsub)
    (show (0:ℝ) ∈ Icc (gap m q h 0) (gap m q h b) from ⟨(start m hq.1 h).le, he⟩)
  exact ⟨t,hsub ht,et⟩
end Book
end

noncomputable section
open Real Set
namespace Book
open Complex (I)
def wave (x : ℝ) : ℂ := Complex.exp (x * I)
def pages (m : ℕ) (z : ℂ) : ℂ :=
  ∑ σ : Fin m → Bool, ∏ j, Complex.exp (if σ j then z else -z)

-- The four spine assignments, with the common exp(K) divided out.
def Z (m : ℕ) (q h t : ℝ) : ℂ :=
  wave (2*t) * pages m (h + t*I) +
  wave (-(2*t)) * pages m (- (h : ℂ) + t*I) +
  2 * (q : ℂ) * pages m (t*I)

def First (m : ℕ) (q h t : ℝ) : Prop :=
  0 < t ∧ Z m q h t = 0 ∧ ∀ x : ℝ, 0 < x → x < t → Z m q h x ≠ 0

lemma evalPages (m : ℕ) (z : ℂ) : pages m z = (2 * Complex.cosh z)^m := by
  have H := Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun _ b => Complex.exp (if b then z else -z))
  unfold pages
  rw [← H]
  simp [Fintype.sum_bool, Complex.cosh, add_comm]; ring_nf

def B (h t : ℝ) := 2 * cos t / w h t
lemma polar (h : ℝ) {t : ℝ} (ht : cos t ≠ 0) :
    2 * Complex.cosh ((h : ℂ) + t * I) = (B h t : ℂ) * wave (phi h t) := by
  have hc : cos (phi h t) ≠ 0 := (cos_arctan_pos _).ne'
  have hH := (cosh_pos h).ne'
  have hr : B h t * cos (phi h t) = 2 * cosh h * cos t := by
    unfold B w
    field_simp; ring
  have hi : B h t * sin (phi h t) = 2 * sinh h * sin t := by
    have he : sin (phi h t) / cos (phi h t) = (sinh h / cosh h) * (sin t / cos t) := by
      rw [← tan_eq_sin_div_cos, ← tan_eq_sin_div_cos, phi, tan_arctan, u]
    unfold B w
    field_simp at he ⊢
    linarith
  unfold wave
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.exp_mul_I]
  have er := congrArg Complex.ofReal hr
  have ei := congrArg Complex.ofReal hi
  push_cast at er ei
  linear_combination -er - I * ei

lemma wavePair (x : ℝ) : wave x + wave (-x) = 2 * (cos x : ℂ) := by
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.sin_neg,
    Complex.cos_neg, Complex.ofReal_cos]
  ring

lemma branch (m : ℕ) (h t : ℝ) (ht : cos t ≠ 0) :
    wave (2*t) * pages m (h + t*I) = (B h t : ℂ)^m * wave (angle m h t) := by
  rw [evalPages, polar h ht, mul_pow]
  unfold wave angle
  push_cast
  rw [add_mul, mul_assoc (m : ℂ), Complex.exp_add, Complex.exp_nat_mul]
  ring

lemma normalized (m : ℕ) (q h t : ℝ) (ht : cos t ≠ 0) :
    Z m q h t = 2 * (B h t : ℂ)^m * ↑(cos (angle m h t) + q * w h t ^ m) := by
  have en := branch m h (-t) (by rwa [cos_neg])
  have ew : w h (-t) = w h t := by simp [w, phi]
  have eb : B h (-t) = B h t := by simp [B, ew]
  have ea : angle m h (-t) = -angle m h t := by
    simp only [angle, phi, tan_neg, mul_neg, arctan_neg]; ring
  have ep : pages m ((h:ℂ) + ↑(-t)*I) = pages m (-(h:ℂ) + t*I) := by
    rw [evalPages, evalPages, ← Complex.cosh_neg ((h:ℂ) + ↑(-t)*I)]
    push_cast
    ring_nf
  rw [ep, eb, ea, mul_neg] at en
  have ew' : 2 * (cos t : ℂ) = (B h t : ℂ) * (w h t : ℂ) := by
    unfold B
    exact_mod_cast (div_mul_cancel₀ (2 * cos t) (wp h t).ne').symm
  unfold Z
  rw [branch m h t ht, en, ← mul_add, wavePair, evalPages, Complex.cosh_mul_I,
    ← Complex.ofReal_cos, ew', mul_pow]
  push_cast
  ring

end Book
end

noncomputable section
open Set Real Filter Topology
namespace Book
variable {m : ℕ} {q h t : ℝ}
open scoped Classical
def T (m : ℕ) (q h : ℝ) :=
  if H : ∃ x ∈ arc, gap m q h x = 0 then H.choose else A q / 2

lemma root (hm : m ≠ 0) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 < h) :
    T m q h ∈ arc ∧ gap m q h (T m q h) = 0 := by
  rw [T, dif_pos (cross hm hq hh)]
  exact (cross hm hq hh).choose_spec

lemma weight (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (h t : ℝ) :
    q * w h t ^ m ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg hq.1 (pow_nonneg (wp h t).le _),
    mul_le_one₀ hq.2 (pow_nonneg (wp h t).le _) (pow_le_one₀ (wp h t).le (wle h t))⟩

lemma early (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (ht : t ∈ arc) (he : gap m q h t < 0) : Z m q h t ≠ 0 := by
  rw [normalized m q h t (cp ht).ne']
  have han : 0 ≤ angle m h t :=
    add_nonneg (mul_nonneg (by norm_num) ht.1) (mul_nonneg (Nat.cast_nonneg _) (phin hh ht))
  have hc := cos_lt_cos_of_nonneg_of_le_pi han (Ale _) (sub_neg.mp he)
  rw [Ac (weight m hq h t)] at hc
  have hb : 0 < B h t := div_pos (mul_pos (by norm_num) (cp ht)) (wp h t)
  have hr : 0 < cos (angle m h t) + q * w h t ^ m := by linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne')))
    (Complex.ofReal_ne_zero.mpr hr.ne')

lemma firstCross (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (ht : t ∈ arc) (he : gap m q h t = 0) : First m q h t := by
  refine ⟨ht.1.lt_of_ne ?_, ?_, ?_⟩
  · rintro rfl
    exact (start m hq.1 h).ne he
  · rw [normalized m q h t (cp ht).ne', sub_eq_zero.mp he, Ac (weight m hq h t)]
    simp
  · intro x hx hxt
    have hxa : x ∈ arc := ⟨hx.le,hxt.trans ht.2⟩
    exact early m hq hh hxa ((inc m hq.1 hh hxa ht hxt).trans_eq he)

lemma flat (hf : m = 0 ∨ h = 0) (q t : ℝ) : gap m q h t = 2*t - A q := by
  rcases hf with rfl|rfl <;> simp [gap, angle, w, phi, u]

lemma Tflat (hf : m = 0 ∨ h = 0) (q : ℝ) : T m q h = A q / 2 := by
  unfold T
  split
  · rename_i e
    have H := e.choose_spec.2
    rw [flat hf] at H
    linarith
  · rfl

theorem first (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    First m q h (T m q h) := by
  by_cases hf : m = 0 ∨ h = 0
  · rw [Tflat hf]
    by_cases hl : q < 1
    · exact firstCross hq hh ⟨by linarith [Ap hq.1], by linarith [Alt hl]⟩
        (by rw [flat hf]; ring)
    have eq := hq.2.antisymm (not_lt.mp hl)
    subst q
    rw [A, arccos_neg_one]
    refine ⟨by linarith [pi_pos], ?_, ?_⟩
    · have ep : wave (2*(π/2)) + wave (-(2*(π/2))) = -2 := by
        rw [wavePair, show 2*(π/2) = π by ring, cos_pi]; norm_num
      rcases hf with rfl|rfl
      · simp only [Z, evalPages, pow_zero, mul_one, ep, Complex.ofReal_one]; ring
      · simp only [Z, Complex.ofReal_zero, zero_add, neg_zero, ← add_mul, ep, Complex.ofReal_one]
        ring
    · intro x hx hx'
      apply early m hq hh ⟨hx.le,hx'⟩
      rw [flat hf, A, arccos_neg_one]
      linarith
  · push_neg at hf
    exact firstCross hq hh (root hf.1 hq (hh.lt_of_ne (Ne.symm hf.2))).1
      (root hf.1 hq (hh.lt_of_ne (Ne.symm hf.2))).2


lemma upper (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    T m q h ≤ π/2 := by
  by_cases hf : m = 0 ∨ h = 0
  · rw [Tflat hf]; linarith [Ale q]
  push_neg at hf
  exact (root hf.1 hq (hh.lt_of_ne (Ne.symm hf.2))).1.2.le

lemma equation (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    angle m h (T m q h) = A (q * w h (T m q h) ^ m) := by
  apply sub_eq_zero.mp
  change gap m q h _ = 0
  by_cases hf : m = 0 ∨ h = 0
  · rw [flat hf,Tflat hf]; ring
  push_neg at hf
  exact (root hf.1 hq (hh.lt_of_ne (Ne.symm hf.2))).2

theorem decreasing (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 < h) : StrictAnti (fun m => T m q h) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  obtain ⟨ht,he⟩ := root (Nat.succ_ne_zero m) hq hh
  by_contra! hn
  have hs : T m q h ∈ arc := ⟨(first m hq hh.le).1.le,hn.trans_lt ht.2⟩
  have hi := (inc (m+1) hq.1 hh.le).monotoneOn hs ht hn
  have ha := equation m hq hh.le
  have hw := Am (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (wp h (T m q h)).le (wle h _) (Nat.le_succ m)) hq.1)
  have hp := phip hh (show T m q h ∈ Ioo (0:ℝ) (π/2) from ⟨(first m hq hh.le).1,hs.2⟩)
  rw [he] at hi
  unfold gap angle at hi
  unfold angle at ha
  push_cast at hi
  linarith
end Book
end
noncomputable section
open Set Real Filter Topology
namespace Book
variable {m : ℕ} {q h x : ℝ}
def P (m : ℕ) (q h : ℝ) := phi h (T m q h)
lemma Pmem (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    P m q h ∈ arc := by
  refine ⟨?_, arctan_lt_pi_div_two _⟩
  unfold P phi
  simpa only [arctan_zero] using arctan_strictMono.monotone (mul_nonneg (un hh)
    (tan_nonneg_of_nonneg_of_le_pi_div_two (first m hq hh).1.le (upper m hq hh)))

lemma boundP (m : ℕ) (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 ≤ h) :
    m * P m q h ≤ π := by
  have e := (equation m hq hh).trans_le (Ale _)
  unfold angle at e
  unfold P
  linarith [(first m hq hh).1]

lemma cubic (hx : x ∈ arc) (hx' : x ≤ 1) : 0 ≤ tan x - x ∧ tan x - x ≤ x^3 := by
  refine ⟨sub_nonneg.mpr (le_tan hx.1 hx.2), ?_⟩
  have hc : 1 - x^2/2 ≤ cos x := one_sub_sq_div_two_le_cos
  have hd : 1/2 ≤ cos x := by nlinarith [hx.1]
  have he : tan x * cos x ≤ x := by
    rw [tan_eq_sin_div_cos, div_mul_cancel₀ _ (cp hx).ne']
    exact sin_le hx.1
  have hp : 0 ≤ x^3 := pow_nonneg hx.1 _
  apply le_of_mul_le_mul_right _ (cp hx)
  linarith [mul_le_mul_of_nonneg_left hc hx.1,mul_le_mul_of_nonneg_left hd hp]

lemma defect {C : ℝ} (hx : x ∈ arc) (hb : (m:ℝ)*x ≤ C) (hm : C ≤ (m:ℝ)) (hp : 0 < (m:ℝ)) :
    0 ≤ (m:ℝ)^3*(tan x - x) ∧ (m:ℝ)^3*(tan x - x) ≤ C^3 := by
  have e := cubic hx (le_of_mul_le_mul_left (by simpa using hb.trans hm) hp)
  refine ⟨mul_nonneg (by positivity) e.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left e.2 (pow_nonneg hp.le _)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hp.le hx.1) hb _)

lemma smallP (hq : q ∈ Icc (0:ℝ) 1) {H : ℕ → ℝ} (hh : ∀ n, 0 ≤ H n) :
    Tendsto (fun n => P n q (H n)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat π) (Eventually.of_forall fun n => (Pmem n hq (hh n)).1)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by rw [mul_comm]; exact boundP n hq (hh n))

lemma powerP (hq : q ∈ Icc (0:ℝ) 1) {H : ℕ → ℝ} (hh : ∀ n, 0 ≤ H n) :
    Tendsto (fun n => cos (P n q (H n)) ^ n) atTop (𝓝 1) := by
  have l := tendsto_const_nhds (x := (1:ℝ)) |>.sub ((smallP hq hh).const_mul π)
  simp only [mul_zero,sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
  · intro n
    let y := P n q (H n)
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hy : y ∈ arc := Pmem n hq (hh n)
    have hb : (n:ℝ)*y ≤ π := boundP n hq (hh n)
    have hc : 1 - y^2/2 ≤ cos y := one_sub_sq_div_two_le_cos
    have hp := one_add_mul_le_pow (show -2 ≤ cos y - 1 by linarith [cp hy]) n
    rw [show 1 + (cos y - 1) = cos y by ring] at hp
    change 1 - π*y ≤ cos y ^ n
    linarith [mul_le_mul_of_nonneg_right hb hy.1, mul_le_mul_of_nonneg_left hc hn,
      mul_nonneg hn (sq_nonneg y)]
  · intro n
    exact pow_le_one₀ (cp (Pmem n hq (hh n))).le (cos_le_one _)
end Book
end
noncomputable section
open Set Real Filter Topology
namespace Book
variable {H : ℕ → ℝ} {q h x c d : ℝ}

def U (h : ℝ) := dslope sinh 0 h / cosh h
def L (h : ℝ) := dslope log 1 (cosh h) * dslope sinh 0 h ^ 2 / (cosh h + 1)

lemma ds (f : ℝ → ℝ) (x y : ℝ) : (y-x) * dslope f x y = f y - f x :=
  sub_smul_dslope f x y
lemma ds0 {f : ℝ → ℝ} (hf : f 0 = 0) (y : ℝ) : y * dslope f 0 y = f y := by
  simpa [hf] using ds f 0 y
lemma uId (h : ℝ) : h * U h = u h := by
  rw [U, ← mul_div_assoc, ds0 sinh_zero, u]
lemma logId (h : ℝ) : h^2 * L h = log (cosh h) := by
  have hp := cosh_pos h
  have he : h^2 * dslope sinh 0 h ^ 2 = (cosh h - 1)*(cosh h + 1) := by
    rw [← mul_pow, ds0 sinh_zero]; linarith [cosh_sq_sub_sinh_sq h]
  calc
    _ = ((h^2 * dslope sinh 0 h ^ 2) / (cosh h + 1)) * dslope log 1 (cosh h) := by
      unfold L; ring
    _ = _ := by rw [he, mul_div_cancel_right₀ _ (by positivity), ds, log_one, sub_zero]

lemma dsLim {l : Filter ℕ} {f : ℝ → ℝ} {a z : ℝ} (hf : HasDerivAt f z a)
    (hl : Tendsto H l (𝓝 a)) : Tendsto (fun n => dslope f a (H n)) l (𝓝 z) := by
  have he : dslope f a a = z := by rw [dslope_same, hf.deriv]
  rw [← he]
  exact (continuousAt_dslope_same.mpr hf.differentiableAt).tendsto.comp hl

lemma limU {l : Filter ℕ} (hl : Tendsto H l (𝓝 0)) : Tendsto (fun n => U (H n)) l (𝓝 1) := by
  have hs := dsLim (hasDerivAt_sinh 0) hl
  have hc := (continuous_cosh.tendsto 0).comp hl
  simpa [U, Function.comp_def] using hs.div hc (cosh_pos _).ne'
lemma limL (hl : Tendsto H atTop (𝓝 0)) : Tendsto (fun n => L (H n)) atTop (𝓝 (1/2)) := by
  have hs := dsLim (hasDerivAt_sinh 0) hl
  have hc : Tendsto (fun n => cosh (H n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cosh.tendsto 0).comp hl
  have hd := dsLim (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)) hc
  convert (hd.mul (hs.pow 2)).div (hc.add_const 1) (by norm_num) using 2
  norm_num

def X (n : ℕ) (q h : ℝ) := A (q * w h (T n q h) ^ n)
def M (n : ℕ) (h : ℝ) := n * u h

lemma weightId (n : ℕ) (q h : ℝ) :
    q * w h (T n q h)^n =
    q * (cos (P n q h)^n * exp (-(n * h^2 * L h))) := by
  rw [mul_assoc (n:ℝ), logId, exp_neg, exp_nat_mul, exp_log (cosh_pos _)]
  unfold w P
  rw [div_pow, div_eq_mul_inv]

lemma limX (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0))
    (hd : Tendsto (fun n => n * H n ^ 2) atTop (𝓝 d)) :
    Tendsto (fun n => X n q (H n)) atTop (𝓝 (A (q * exp (-(d/2))))) := by
  have he := (Real.continuous_exp.tendsto _).comp (hd.mul (limL hl)).neg
  have ha := ((powerP hq hh).mul he).const_mul q
  simp only [one_mul, ← div_eq_mul_one_div] at ha
  simp only [X, weightId]
  exact (continuous_arccos.tendsto _).comp ha.neg

lemma limXinf (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0))
    (hd : Tendsto (fun n => n * H n ^ 2) atTop atTop) :
    Tendsto (fun n => X n q (H n)) atTop (𝓝 (π/2)) := by
  have he : Tendsto (fun n => exp (-(n * H n ^ 2 * L (H n)))) atTop (𝓝 0) := by
    simp only [exp_neg]
    exact (Real.tendsto_exp_atTop.comp (hd.atTop_mul_pos (by norm_num) (limL hl))).inv_tendsto_atTop
  have ha := ((powerP hq hh).mul he).const_mul q
  simp only [mul_zero] at ha
  simp only [X, weightId]
  rw [← arccos_zero, ← (neg_zero : -(0:ℝ) = 0)]
  exact (continuous_arccos.tendsto _).comp ha.neg


lemma transfer {l : Filter ℕ} (hle : l ≤ atTop) (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (ha : Tendsto (fun n => X n q (H n)) l (𝓝 x)) :
    Tendsto (fun n => 2*T n q (H n) + M n (H n) * tan (T n q (H n))) l (𝓝 x) := by
  have he : Tendsto (fun n : ℕ => (n:ℝ)*(tan (P n q (H n))- P n q (H n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (π^3))
    · filter_upwards with n
      have hy := Pmem n hq (hh n)
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (le_tan hy.1 hy.2))
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop π),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with n hn hn'
      have hp : 0 < (n:ℝ) := by linarith
      have b := defect (Pmem n hq (hh n)) (boundP n hq (hh n)) hn hp
      apply (le_div_iff₀ hp).mpr
      have hb := mul_le_mul_of_nonneg_right hn' (mul_nonneg (sq_nonneg (n:ℝ))
        (sub_nonneg.mpr (le_tan (Pmem n hq (hh n)).1 (Pmem n hq (hh n)).2)))
      linarith [b.2]
  rw [← add_zero x]
  apply (ha.add (he.mono_left hle)).congr'
  filter_upwards with n
  unfold X M P
  rw [← equation n hq (hh n), angle, phi, tan_arctan]; ring

lemma MId (n : ℕ) (h : ℝ) : M n h = n*h*U h := by rw [mul_assoc, uId, M]

lemma high {l : Filter ℕ} (hle : l ≤ atTop) (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H l (𝓝 0))
    (hm : Tendsto (fun n => n * H n) l atTop)
    (ha : Tendsto (fun n => X n q (H n)) l (𝓝 x)) :
    Tendsto (fun n => n * H n * T n q (H n)) l (𝓝 x) := by
  have hu := limU hl
  have hv : Tendsto (fun n => M n (H n)) l atTop := by
    simp only [MId]
    exact hm.atTop_mul_pos zero_lt_one hu
  have ht := transfer hle hq hh ha
  have hz : Tendsto (fun n => T n q (H n)) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.div_atTop hv)
      (Eventually.of_forall fun n => (first n hq (hh n)).1.le)
    filter_upwards [hv.eventually (eventually_gt_atTop 0), (eventually_gt_atTop (0:ℕ)).filter_mono hle] with n hn hn'
    have hp : 0 < H n := (hh n).lt_of_ne (by
      intro e; simp [M, ← e, u] at hn)
    have hy := (root hn'.ne' hq hp).1
    apply (le_div_iff₀ hn).mpr
    rw [mul_comm]
    exact le_add_of_nonneg_of_le (by linarith [hy.1])
      (mul_le_mul_of_nonneg_left (le_tan hy.1 hy.2) hn.le)
  have hd := dsLim (hasDerivAt_tan (x := 0) (by simp)) hz
  have lim := (ht.sub (hz.const_mul 2)).div (hu.mul hd) (by simp)
  simp only [cos_zero, one_pow, div_one, mul_one, mul_zero, sub_zero] at lim
  apply lim.congr'
  filter_upwards [(hu.mul hd).eventually_ne (show 1 * (1 / cos 0 ^ 2) ≠ (0:ℝ) by simp)] with n hn
  simp only [Pi.div_apply]
  rw [add_sub_cancel_left, div_eq_iff hn, MId, ← ds0 tan_zero (T n q (H n))]
  ring
end Book
end
noncomputable section
open Real Set Filter Topology
namespace Book
variable {H : ℕ → ℝ} {q c d x : ℝ}
def Target (q c x : ℝ) : Prop :=
  0 < x ∧ x ≤ π/2 ∧ (x = π/2 → c = 0) ∧ 2*x + c * tan x = A q

lemma existsTarget (hq : q ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) : ∃ x, Target q c x := by
  rcases hc.eq_or_lt with rfl|hp
  · exact ⟨A q/2,by linarith [Ap hq.1], by linarith [Ale q],fun _ => rfl,by ring⟩
  let f := fun y => (2*y - A q) * cos y + c * sin y
  have hf : Continuous f := by unfold f; fun_prop
  have hl : f 0 < 0 := by simpa [f] using Ap hq.1
  have hr : 0 < f (π/2) := by simpa [f] using hp
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ π/2 by linarith [pi_pos])
    hf.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f (π/2)) from ⟨hl.le,hr.le⟩)
  have hx' : x ∈ arc := ⟨hx.1,hx.2.lt_of_ne (by rintro rfl; exact hr.ne' he)⟩
  refine ⟨x,hx.1.lt_of_ne (by rintro rfl; exact hl.ne he),hx.2,fun e => (hx'.2.ne e).elim,?_⟩
  unfold f at he
  rw [tan_eq_sin_div_cos]
  have hcx := (cp hx').ne'
  field_simp
  linarith

lemma comparison {s t b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ π/2)
    (ht' : t ≤ π/2) (hb : 0 ≤ b) (hbs : s = π/2 → b = 0) (hbt : t = π/2 → b = 0) :
    |s-t| ≤ |(2*s + b * tan s) - (2*t + b * tan t)| := by
  rcases hb.eq_or_lt with rfl|hp
  · rw [zero_mul,zero_mul,add_zero,add_zero,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (s-t)]
  have hsa := inside (show s ∈ arc from ⟨hs,hs'.lt_of_ne (fun e => hp.ne' (hbs e))⟩)
  have hta := inside (show t ∈ arc from ⟨ht,ht'.lt_of_ne (fun e => hp.ne' (hbt e))⟩)
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_left (strictMonoOn_tan.monotoneOn hsa hta h) hp.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left (strictMonoOn_tan.monotoneOn hta hsa h) hp.le]

lemma uniqTarget (hc : 0 ≤ c) {y : ℝ} (hx : Target q c x) (hy : Target q c y) : x = y := by
  have e := comparison hx.1.le hy.1.le hx.2.1 hy.2.1 hc hx.2.2.1 hy.2.2.1
  rw [hx.2.2.2, hy.2.2.2, sub_self, abs_zero] at e
  exact sub_eq_zero.mp (abs_nonpos_iff.mp e)

theorem finiteWindow (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0))
    (hm : Tendsto (fun n => n * H n) atTop (𝓝 c)) :
    ∃! x, Target q c x ∧ Tendsto (fun n => T n q (H n)) atTop (𝓝 x) := by
  have hc := ge_of_tendsto hm (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg n) (hh n))
  obtain ⟨y,hy⟩ := existsTarget hq hc
  refine ⟨y, ⟨hy,?_⟩,fun z hz => uniqTarget hc hz.1 hy⟩
  have hd : Tendsto (fun n => n * H n ^ 2) atTop (𝓝 0) := by
    simpa only [sq,mul_assoc,mul_zero] using hm.mul hl
  have ha := limX hq hh hl hd
  simp only [zero_div,neg_zero,exp_zero,mul_one] at ha
  have ht := transfer le_rfl hq hh ha
  have hu : Tendsto (fun n => M n (H n)) atTop (𝓝 c) := by
    simp only [MId]; simpa only [mul_one] using hm.mul (limU hl)
  by_cases hb : y = π/2
  · have e := hy.2.2.1 hb
    have eq : 2*y = A q := by simpa [e] using hy.2.2.2
    -- A zero limiting mass at the pole needs one-sided tests.
    apply tendsto_order.mpr
    constructor
    · intro a ha'
      obtain ⟨z,hz,hz'⟩ := exists_between (max_lt ha' hy.1)
      have hza : z ∈ arc := ⟨((le_max_right a 0).trans hz.le),by linarith⟩
      have hu' := (hu.mul_const (tan z)).const_add (2*z)
      have hg := ht.eventually_const_lt (show 2*z+(y-z) < A q by linarith)
      have hg' := hu'.eventually_lt_const (show 2*z+c*tan z < 2*z+(y-z) by rw [e]; linarith)
      filter_upwards [hg,hg'] with n hn hn'
      by_contra! he
      have hs : T n q (H n) ∈ arc := ⟨(first n hq (hh n)).1.le,by linarith [(le_max_left a 0).trans hz.le]⟩
      have hm' : 0 ≤ M n (H n) := mul_nonneg (Nat.cast_nonneg _) (un (hh n))
      have hz0 := (le_max_left a 0).trans hz.le
      have e' := mul_le_mul_of_nonneg_left (strictMonoOn_tan.monotoneOn (inside hs)
        (inside hza) (he.trans hz0)) hm'
      linarith
    · intro b hb'
      exact Eventually.of_forall fun n => (upper n hq (hh n)).trans_lt (by linarith)
  have ht' := (hu.mul_const (tan y)).const_add (2*y)
  rw [hy.2.2.2] at ht'
  have ha' := (ht.sub ht').abs
  rw [sub_self, abs_zero] at ha'
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha'
    (Eventually.of_forall fun n => dist_nonneg)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.dist_eq]
  apply comparison (first n hq (hh n)).1.le hy.1.le (upper n hq (hh n)) hy.2.1
    (mul_nonneg (Nat.cast_nonneg _) (un (hh n))) _ (fun e => (hb e).elim)
  intro e
  rcases (hh n).eq_or_lt with he|he
  · simp [M, ← he,u]
  exact ((root hn.ne' hq he).1.2.ne e).elim

theorem secondWindow (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0))
    (hm : Tendsto (fun n => n * H n) atTop atTop)
    (hd : Tendsto (fun n => n * H n ^ 2) atTop (𝓝 d)) :
    Tendsto (fun n => n * H n * T n q (H n)) atTop (𝓝 (A (q * exp (-(d/2))))) :=
  high le_rfl hq hh hl hm (limX hq hh hl hd)

theorem beyond (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0))
    (hm : Tendsto (fun n => n * H n) atTop atTop)
    (hd : Tendsto (fun n => n * H n ^ 2) atTop atTop) :
    Tendsto (fun n => n * H n * T n q (H n)) atTop (𝓝 (π/2)) :=
  high le_rfl hq hh hl hm (limXinf hq hh hl hd)
end Book
end
noncomputable section
open Set Real Filter Topology
namespace Book
variable {q h x : ℝ} {m : ℕ}
lemma Aestimate (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ A x - π/2 ∧ A x - π/2 ≤ π/2*x := by
  have h0 : 0 ≤ A x - π/2 := by
    have e := Am hx.1
    simpa [A,sub_nonneg] using e
  have he := mul_le_sin h0 (by linarith [Ale x])
  rw [sin_sub,cos_pi_div_two,sin_pi_div_two, Ac hx] at he
  have hp := mul_le_mul_of_nonneg_left he pi_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ pi_pos.ne'] at hp
  exact ⟨h0,by linarith⟩

lemma exponential (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * (1 / cosh h)^n ≤ 1 :=
  (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : (0:ℝ) ≤ 1/cosh h)
    ((div_lt_one (cosh_pos _)).mpr (one_lt_cosh.mpr hh.ne'))).eventually
      (ge_mem_nhds zero_lt_one)
lemma near (hq : q ∈ Icc (0:ℝ) 1)
    (he : (m:ℝ)^2 * (1 / cosh h)^m ≤ 1) :
    0 ≤ (m:ℝ)^2 * (X m q h - π/2) ∧ (m:ℝ)^2 * (X m q h - π/2) ≤ π/2 := by
  have ha := Aestimate (weight m hq h (T m q h))
  refine ⟨mul_nonneg (sq_nonneg _) ha.1, ?_⟩
  have hb : q * w h (T m q h)^m ≤ (1/cosh h)^m :=
    (mul_le_of_le_one_left (pow_nonneg (wp _ _).le _) hq.2).trans
      (pow_le_pow_left₀ (wp _ _).le
        (div_le_div_of_nonneg_right (cos_le_one _) (cosh_pos h).le) _)
  unfold X
  calc
    _ ≤ (m:ℝ)^2 * (π/2 * (1/cosh h)^m) :=
      mul_le_mul_of_nonneg_left (ha.2.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (sq_nonneg _)
    _ = π/2 * ((m:ℝ)^2 * (1/cosh h)^m) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) he

lemma Tbound (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 < h) (hm : π ≤ (m:ℝ)) :
    (m:ℝ) * T m q h ≤ 2*π / u h := by
  have hp := pi_pos.trans_le hm
  have hx := Pmem m hq hh.le
  have hb := boundP m hq hh.le
  have he := cubic hx (le_of_mul_le_mul_left (by simpa using hb.trans hm) hp)
  have hl : P m q h ≤ 1 := le_of_mul_le_mul_left (by simpa using hb.trans hm) hp
  have h3 := pow_le_pow_of_le_one hx.1 hl (show 1 ≤ 3 by decide)
  rw [pow_one] at h3
  have hy := (root (by exact_mod_cast hp.ne') hq hh).1
  have ht : u h * T m q h ≤ tan (P m q h) := by
    rw [P, phi, tan_arctan]
    exact mul_le_mul_of_nonneg_left (le_tan hy.1 hy.2) (up hh).le
  apply (le_div_iff₀ (up hh)).mpr
  have e : u h * T m q h ≤ 2 * P m q h := by linarith [he.2]
  linarith [mul_le_mul_of_nonneg_left e hp.le]

def C (h : ℝ) := π/2 + π^3 + u h * (2*π/u h)^3 + 2*π/u h^2
def two (m : ℕ) (h : ℝ) := π/(2*u h*m) - π/(u h^2*m^2)

theorem expansion (hq : q ∈ Icc (0:ℝ) 1) (hh : 0 < h) :
    ∀ᶠ m : ℕ in atTop, |T m q h - two m h| ≤ (C h/u h) / m^3 := by
  filter_upwards [exponential hh, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop π),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*π/u h))] with m he hm hm'
  have hp := pi_pos.trans_le hm
  have hu := up hh
  have ha := near hq he
  have hb := defect (Pmem m hq hh.le) (boundP m hq hh.le) hm hp
  have ht := (root (by exact_mod_cast hp.ne') hq hh).1
  have hc := defect ht (Tbound hq hh hm) hm' hp
  have hi : X m q h = 2*T m q h + m * P m q h := (equation m hq hh.le).symm
  have hd : tan (P m q h) = u h * tan (T m q h) := tan_arctan _
  have hid : ((m:ℝ) * u h + 2) * (m:ℝ)^2 * (T m q h - two m h) =
      (m:ℝ)^2 * (X m q h - π/2) + (m:ℝ)^3 * (tan (P m q h) - P m q h)
      - u h * ((m:ℝ)^3 * (tan (T m q h) - T m q h)) + 2*π/u h^2 := by
    rw [hi, hd, two]
    field_simp
    ring
  have hj : |((m:ℝ) * u h + 2) * (m:ℝ)^2 * (T m q h - two m h)| ≤ C h := by
    rw [hid]
    have hpos : 0 ≤ 2*π/u h^2 := by positivity
    unfold C
    apply abs_le.mpr
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, mul_le_mul_of_nonneg_left hc.2 hu.le,
      mul_nonneg hu.le hc.1, pi_pos, pow_nonneg pi_pos.le 3]
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((m:ℝ) * u h + 2) * (m:ℝ)^2)] at hj
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)^3), le_div_iff₀ hu]
  linarith [mul_nonneg (sq_nonneg (m:ℝ)) (abs_nonneg (T m q h - two m h))]
end Book
end
noncomputable section
open Set Real Filter Topology
namespace Book

theorem moving {q : ℝ} {H : ℕ → ℝ} (hq : q ∈ Icc (0:ℝ) 1) (hh : ∀ n, 0 ≤ H n)
    (hl : Tendsto H atTop (𝓝 0)) (hm : Tendsto (fun n => n * H n) atTop atTop) :
    Tendsto (fun n => n * H n * T n q (H n) - A (q * exp (-(n * H n ^ 2 / 2))))
      atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun n => exp (-(n * H n ^ 2 / 2))
  have hy : ∀ n, y n ∈ Icc (0:ℝ) 1 := fun n =>
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨b,_,g,hg,hb⟩ := isCompact_Icc.tendsto_subseq (fun n => hy (f n))
  refine ⟨g, ?_⟩
  let l := map (f ∘ g) atTop
  have hle : l ≤ atTop := hf.comp hg.tendsto_atTop
  have hy' : Tendsto y l (𝓝 b) := tendsto_map'_iff.mpr hb
  have hr : Tendsto (fun n => 2*L (H n)) l (𝓝 1) := by
    convert ((limL hl).const_mul 2).mono_left hle using 2
    norm_num
  have he : Tendsto (fun n => exp (-(n * H n ^ 2 * L (H n)))) l (𝓝 b) := by
    have e := hy'.rpow hr (Or.inr zero_lt_one)
    rw [Real.rpow_one] at e
    apply e.congr'
    filter_upwards with n
    unfold y
    rw [← Real.exp_mul]
    congr 1
    ring
  have ha : Tendsto (fun n => X n q (H n)) l (𝓝 (A (q*b))) := by
    have e := (((powerP hq hh).mono_left hle).mul he).const_mul q
    rw [one_mul] at e
    simp only [X,weightId]
    exact (continuous_arccos.tendsto _).comp e.neg
  have ht := high hle hq hh (hl.mono_left hle) (hm.mono_left hle) ha
  have hw : Tendsto (fun n => A (q * y n)) l (𝓝 (A (q*b))) :=
    (continuous_arccos.tendsto _).comp (hy'.const_mul q).neg
  have e := ht.sub hw
  rw [sub_self] at e
  exact tendsto_map'_iff.mp e

-- Undo the positive normalization and use the physical spine coupling.
def partition (m : ℕ) (K J t : ℝ) : ℂ :=
  (exp K : ℂ) * (wave (2*t) * pages m (↑(2*J) + t*Complex.I) +
    wave (-(2*t)) * pages m (-↑(2*J) + t*Complex.I)) +
    2 * (exp (-K) : ℂ) * pages m (t*Complex.I)

lemma physical (m : ℕ) (K J t : ℝ) :
    partition m K J t = ↑(exp K) * Z m (exp (-(2*K))) (2*J) t := by
  have e : (exp (-K) : ℂ) = (exp K : ℂ) * ↑(exp (-(2*K))) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show K + -(2*K) = -K by ring]
  unfold partition Z
  rw [e]
  push_cast
  ring

theorem firstPhysical (m : ℕ) {J K : ℝ} (hk : 0 ≤ K) (hj : 0 ≤ J) :
    IsLeast {t : ℝ | 0 < t ∧ partition m K J t = 0} (T m (exp (-(2*K))) (2*J)) := by
  have hq : exp (-(2*K)) ∈ Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩
  have he := first m hq (show 0 ≤ 2*J by linarith)
  refine ⟨⟨he.1, by rw [physical, he.2.1, mul_zero]⟩,?_⟩
  intro x hx
  have h := hx.2
  rw [physical] at h
  exact le_of_not_gt (fun hlt => he.2.2 x hx.1 hlt
    ((mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')))
end Book
#print axioms Book.firstPhysical
#print axioms Book.Tflat
#print axioms Book.decreasing
#print axioms Book.expansion
#print axioms Book.finiteWindow
#print axioms Book.moving
#print axioms Book.secondWindow
#print axioms Book.beyond
end
