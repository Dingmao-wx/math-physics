import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope

/-!
Two labelled paths of length m oriented from S to T.
Path entries are principal representatives of edge differences. The shared
edge uses the sum on the first path. Tangent differences close over the reals.
-/
noncomputable section
open Real Finset
namespace Shared
abbrev Path (m : ℕ) := Fin m → ℝ
variable {m : ℕ}

def total (x : Path m) : ℝ := ∑ i, x i

def energy (x p : Path m) : ℝ := ∑ i, cos (x i) * (p i)^2

def Strict (a : ℝ) (x y : Path m) : Prop :=
  ∀ p q : Path m, total p = total q → (p ≠ 0 ∨ q ≠ 0) →
    a * cos (total x) * total p ^ 2 < energy x p + energy y q

def Locked (a : ℝ) (x y : Path m) : Prop :=
  (∀ i, |x i| ≤ π) ∧ (∀ i, |y i| ≤ π) ∧
  (∃ k : ℤ, total x - total y = k * (2 * π)) ∧
  (∀ i j, sin (x i) = sin (x j)) ∧ (∀ i j, sin (y i) = sin (y j)) ∧
  (∀ i j, sin (x i) + sin (y j) = a * sin (total x)) ∧ Strict a x y

def ExistsLock (m : ℕ) (a : ℝ) : Prop :=
  ∃ x y : Path m, Locked a x y ∧ (x ≠ 0 ∨ y ≠ 0)

def Acute (x : ℝ) : Prop := x ∈ Set.Ioo (-(π / 2)) (π / 2)

def Pair (m : ℕ) (a x y : ℝ) : Prop :=
  Acute x ∧ Acute y ∧
  (∃ k : ℤ, (m : ℝ) * x - m * y = k * (2 * π)) ∧
  sin x + sin y = a * sin (m * x) ∧
  m * a * cos (m * x) < cos x + cos y

def flat (m : ℕ) (x : ℝ) : Path m := fun _ => x

@[simp] lemma total_flat (x : ℝ) : total (flat m x) = m * x := by
  simp [total, flat]

@[simp] lemma energy_zero (x : Path m) : energy x 0 = 0 := by simp [energy]
@[simp] lemma total_zero : total (0 : Path m) = 0 := by simp [total]

lemma rigidity (hm : 2 ≤ m) (x : Path m)
    (hb : ∀ i, |x i| ≤ π) (hf : ∀ i j, sin (x i) = sin (x j))
    (hd : ∀ p : Path m, total p = 0 → p ≠ 0 → 0 < energy x p) :
    ∃ u, Acute u ∧ x = flat m u := by
  have hpos (i : Fin m) : 0 < cos (x i) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
      let z : Fin m := ⟨0, by omega⟩
      let w : Fin m := ⟨1, by omega⟩
      by_cases h : z = i
      · exact ⟨w, by rw [← h]; simp [w,z]⟩
      · exact ⟨z,h⟩
    classical
    let p : Path m := fun t => (if t = i then 1 else 0) - (if t = j then 1 else 0)
    have hp : total p = 0 := by simp [total, p, sum_sub_distrib]
    have hn : p ≠ 0 := by
      intro he
      have := congrFun he i
      simp [p, Ne.symm hj] at this
    have he : energy x p = cos (x i) + cos (x j) := by
      have he' (t : Fin m) : cos (x t) * p t ^ 2 =
          (if t = i then cos (x i) else 0) + (if t = j then cos (x j) else 0) := by
        by_cases hi : t = i
        · subst t; simp [p, Ne.symm hj]
        by_cases hj' : t = j
        · subst t; simp [p,hj]
        simp [p,hi,hj']
      simp [energy, he', sum_add_distrib]
    have hp' := hd p hp hn
    rw [he] at hp'
    have h1 := sin_sq_add_cos_sq (x i)
    rw [hf i j] at h1
    have h2 := sin_sq_add_cos_sq (x j)
    by_contra! h
    nlinarith [mul_pos hp' (show 0 < cos (x j) - cos (x i) by linarith)]
  have ha (i : Fin m) : Acute (x i) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (hb i)
    constructor
    · by_contra! h
      have hh := cos_nonpos_of_pi_div_two_le_of_le (x := -x i) (by linarith)
        (by linarith [pi_pos])
      rw [cos_neg] at hh
      exact not_le_of_gt (hpos i) hh
    · by_contra! h
      exact not_le_of_gt (hpos i) (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
  let i : Fin m := ⟨0, by omega⟩
  refine ⟨x i, ha i, funext fun j => ?_⟩
  exact injOn_sin (Set.Ioo_subset_Icc_self (ha j)) (Set.Ioo_subset_Icc_self (ha i)) (hf j i)

lemma variance (x : ℝ) (p : Path m) (b : ℝ) :
    energy (flat m x) p =
    cos x * (∑ i, (p i - b)^2) + cos x * (2 * b * total p - m * b^2) := by
  have h (i : Fin m) : (p i - b)^2 = p i ^ 2 - 2 * b * p i + b^2 := by ring
  simp only [energy, flat, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, total]
  ring

lemma spread (x : ℝ) (hx : Acute x) (p : Path m) (b : ℝ) :
    0 ≤ cos x * ∑ i, (p i - b)^2 := by
  exact mul_nonneg (cos_pos_of_mem_Ioo hx).le (sum_nonneg fun _ _ => sq_nonneg _)

lemma energy_pos (x : ℝ) (hx : Acute x) (p : Path m) (hp : p ≠ 0) :
    0 < energy (flat m x) p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  exact sum_pos' (fun _ _ => mul_nonneg (cos_pos_of_mem_Ioo hx).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (cos_pos_of_mem_Ioo hx) (sq_pos_of_ne_zero hi)⟩

lemma strict_flat (hm : 2 ≤ m) {x y a : ℝ} (hx : Acute x) (hy : Acute y) :
    Strict a (flat m x) (flat m y) ↔ m * a * cos (m * x) < cos x + cos y := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  constructor
  · intro h
    have hn : flat m 1 ≠ 0 := by
      intro he
      have := congrFun he ⟨0,by omega⟩
      simp [flat] at this
    have H := h (flat m 1) (flat m 1) rfl (.inl hn)
    rw [total_flat, total_flat] at H
    simp [energy,flat] at H
    apply lt_of_mul_lt_mul_left _ hm'.le
    nlinarith only [H]
  · intro h p q he hn
    rw [total_flat]
    by_cases hp : total p = 0
    · rw [hp, zero_pow (by decide : 2 ≠ 0), mul_zero]
      have hnn (z : ℝ) (hz : Acute z) (r : Path m) :
          0 ≤ energy (flat m z) r :=
        sum_nonneg fun _ _ => mul_nonneg (cos_pos_of_mem_Ioo hz).le (sq_nonneg _)
      rcases hn with h1 | h2
      · exact add_pos_of_pos_of_nonneg (energy_pos x hx p h1) (hnn y hy q)
      · exact add_pos_of_nonneg_of_pos (hnn x hx p) (energy_pos y hy q h2)
    let b := total p / m
    have hb : 2 * b * total p - m * b^2 = total p ^ 2 / m := by
      dsimp [b]; field_simp; ring
    have hh : a * cos (m * x) * total p ^ 2 <
        (cos x + cos y) * (total p ^ 2 / m) := by
      rw [← mul_div_assoc, lt_div_iff₀ hm']
      nlinarith only [mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hp)]
    rw [variance x p b, variance y q b, ← he, hb]
    linarith [spread x hx p b, spread y hy q b]

theorem reduction (hm : 2 ≤ m) {a : ℝ} {p q : Path m} :
    Locked a p q ↔ ∃ x y, p = flat m x ∧ q = flat m y ∧ Pair m a x y := by
  let i : Fin m := ⟨0,by omega⟩
  constructor
  · rintro ⟨bp,bq,hk,fp,fq,hs,ht⟩
    obtain ⟨x,hx,rfl⟩ := rigidity hm p bp fp (by
      intro r hr hn
      simpa [hr] using ht r 0 (by simp [hr]) (.inl hn))
    obtain ⟨y,hy,rfl⟩ := rigidity hm q bq fq (by
      intro r hr hn
      simpa using ht 0 r (by simp [hr]) (.inr hn))
    refine ⟨x,y,rfl,rfl,hx,hy,by simpa using hk,?_,(strict_flat hm hx hy).mp ht⟩
    simpa only [total_flat] using hs i i
  · rintro ⟨x,y,rfl,rfl,hx,hy,hk,hs,ht⟩
    have hbound {z : ℝ} (hz : Acute z) : |z| ≤ π :=
      abs_le.mpr ⟨by linarith [hz.1,pi_pos],by linarith [hz.2,pi_pos]⟩
    refine ⟨fun _ => hbound hx,fun _ => hbound hy,by simpa using hk,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ => ?_,(strict_flat hm hx hy).mpr ht⟩
    rw [total_flat]; exact hs

theorem existence_reduction (hm : 2 ≤ m) {a : ℝ} :
    ExistsLock m a ↔ ∃ x y, Pair m a x y ∧ (x ≠ 0 ∨ y ≠ 0) := by
  have hflat (x : ℝ) : flat m x ≠ 0 ↔ x ≠ 0 := by
    constructor
    · rintro h rfl; exact h rfl
    · exact fun h he => h (congrFun he ⟨0,by omega⟩)
  constructor
  · rintro ⟨p,q,h,hn⟩
    obtain ⟨x,y,rfl,rfl,hxy⟩ := (reduction hm).mp h
    exact ⟨x,y,hxy,by simpa only [hflat] using hn⟩
  · rintro ⟨x,y,h,hn⟩
    exact ⟨_,_,(reduction hm).mpr ⟨x,y,rfl,rfl,h⟩,by simpa only [hflat] using hn⟩
end Shared
end

noncomputable section
open Real
namespace Shared

theorem persistent {m : ℕ} (hm : 3 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    ExistsLock m a := by
  have hm' : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  let x := π / m
  have hpos : 0 < x := div_pos pi_pos hm0
  have hlt : x < π / 2 := by
    apply (div_lt_iff₀ hm0).mpr
    nlinarith [pi_pos]
  have hx : Acute x := ⟨by linarith [pi_pos],hlt⟩
  have hy : Acute (-x) := ⟨by linarith,by linarith [pi_pos]⟩
  have hmx : (m : ℝ) * x = π := mul_div_cancel₀ _ hm0.ne'
  apply (existence_reduction (by omega : 2 ≤ m)).mpr
  refine ⟨x,-x,⟨hx,hy,⟨1,?_⟩,?_,?_⟩,Or.inl hpos.ne'⟩
  · rw [mul_neg, hmx]; norm_num; ring
  · simp [hmx]
  · rw [hmx, cos_pi, cos_neg]
    linarith [cos_pos_of_mem_Ioo hx, mul_nonneg hm0.le ha]

theorem diamond {a : ℝ} : ExistsLock 2 a ↔ 1 < a := by
  rw [existence_reduction (by decide : 2 ≤ 2)]
  constructor
  · rintro ⟨x,y,⟨hx,hy,⟨k,hk⟩,hs,_⟩,hn⟩
    norm_num at hk hs
    have he : x = y := by
      have hxy : sin (x - y) = 0 := by
        rw [show x - y = k * π by linarith, sin_int_mul_pi]
      have hz := (sin_eq_zero_iff_of_lt_of_lt (x := x - y)
        (by linarith [hx.1,hy.2]) (by linarith [hx.2,hy.1])).mp hxy
      exact sub_eq_zero.mp hz
    subst y
    have hn' : x ≠ 0 := hn.elim id id
    have hsn : sin x ≠ 0 := mt (sin_eq_zero_iff_of_lt_of_lt
      (x := x) (by linarith [hx.1,pi_pos]) (by linarith [hx.2,pi_pos])).mp hn'
    rw [two_mul x, sin_add] at hs
    have hc : a * cos x = 1 := by
      apply mul_right_cancel₀ hsn
      linarith
    have hlt : cos x < 1 := by
      nlinarith [sin_sq_add_cos_sq x, sq_pos_of_ne_zero hsn]
    apply lt_of_mul_lt_mul_right _ (cos_pos_of_mem_Ioo hx).le
    linarith
  · intro ha
    have ha0 : 0 < a := by linarith
    have h : 1 / a < 1 := by rw [div_lt_iff₀ ha0]; linarith
    have hp : 0 < 1 / a := by positivity
    let x := arccos (1 / a)
    have hx0 : 0 < x := arccos_pos.mpr h
    have hx : Acute x := ⟨by linarith [pi_pos],arccos_lt_pi_div_two.mpr hp⟩
    have hc : a * cos x = 1 := by
      rw [show cos x = 1 / a from cos_arccos (by linarith) h.le, mul_div_cancel₀ _ ha0.ne']
    refine ⟨x,x,⟨hx,hx,⟨0,by simp⟩,?_,?_⟩,Or.inl hx0.ne'⟩
    · norm_num
      rw [two_mul x, sin_add]
      linarith only [congrArg (fun t : ℝ => t * sin x) hc]
    · norm_num
      rw [two_mul x, cos_add]
      have hh := mul_pos ha0 (sq_pos_of_ne_zero
        (sin_pos_of_pos_of_lt_pi hx0 (by linarith [hx.2,pi_pos])).ne')
      linarith only [congrArg (fun t : ℝ => t * cos x) hc, hh]

/-- Each cycle has n edges, including the common edge of weight -a. -/
theorem threshold {n : ℕ} (hn : 3 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ExistsLock (n - 1) a ↔ 4 ≤ n ∨ 1 < a := by
  by_cases h : 4 ≤ n
  · exact iff_of_true (persistent (by omega) ha) (Or.inl h)
  · rw [show n - 1 = 2 by omega, diamond, or_iff_right h]

end Shared
end

noncomputable section
open Real Set Filter Topology
namespace Shared

def flow (m v u : ℝ) := sin (m * (u + v))
def tilt (m v u : ℝ) := cos (m * (u + v))
def test (m v u : ℝ) := cos u * flow m v u - m * sin u * tilt m v u
def ratio (m v u : ℝ) := dslope (flow m v) 0 u / dslope sin 0 u

/-- A positive half-wave, possibly cut at its peak by the acute-angle bound. -/
structure Wave (m v L R : ℝ) : Prop where
  large : 1 < m
  base : sin (m * v) = 0
  left : 0 ≤ L
  right : R ≤ π / 2
  start : flow m v L = 0
  orient : tilt m v L = 1
  width : m * (R - L) = π ∨ m * (R - L) = π / 2

variable {m v L R u z C a : ℝ}

lemma flow_deriv (m v u : ℝ) : HasDerivAt (flow m v) (tilt m v u * m) u := by
  simpa [flow,tilt] using (((hasDerivAt_id' u).add_const v).const_mul m).sin

lemma tilt_deriv (m v u : ℝ) : HasDerivAt (tilt m v) (-flow m v u * m) u := by
  simpa [flow,tilt] using (((hasDerivAt_id' u).add_const v).const_mul m).cos

lemma test_deriv (m v u : ℝ) :
    HasDerivAt (test m v) ((m^2 - 1) * sin u * flow m v u) u := by
  convert ((hasDerivAt_cos u).mul (flow_deriv m v u)).sub
    (((hasDerivAt_sin u).const_mul m).mul (tilt_deriv m v u)) using 1
  ring

lemma ratio_zero (m v : ℝ) : ratio m v 0 = tilt m v 0 * m := by
  rw [ratio,dslope_same,dslope_same,(flow_deriv _ _ _).deriv,(hasDerivAt_sin _).deriv]
  simp

lemma ratio_pos_arg (h0 : sin (m * v) = 0) (hu : 0 < u) :
    ratio m v u = flow m v u / sin u := by
  have h : flow m v 0 = 0 := by simp [flow,h0]
  rw [ratio,dslope_of_ne _ hu.ne',dslope_of_ne _ hu.ne',slope_def_field,slope_def_field,
    h,sin_zero,sub_zero,sub_zero,sub_zero,div_div_div_cancel_right₀ hu.ne']

lemma ratio_cont (h : Wave m v L R) (hu : u ∈ Icc L R) :
    ContinuousAt (ratio m v) u := by
  rcases (h.left.trans hu.1).eq_or_lt with he | hp
  · subst u
    exact (continuousAt_dslope_same.mpr (flow_deriv m v 0).differentiableAt).div
      (continuousAt_dslope_same.mpr (hasDerivAt_sin 0).differentiableAt)
      (by rw [dslope_same,(hasDerivAt_sin _).deriv,cos_zero]; norm_num)
  · have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [hu.2,h.right,pi_pos])
    exact ((flow_deriv m v u).continuousAt.div (hasDerivAt_sin u).continuousAt hs.ne').congr
      ((eventually_gt_nhds hp).mono fun _ hx => (ratio_pos_arg h.base hx).symm)

lemma Wave.lr (h : Wave m v L R) : L < R := by
  have h0 := h.large
  by_contra! he
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by linarith) (sub_nonpos.mpr he)
  rcases h.width with hw | hw <;> linarith [pi_pos]

lemma Wave.shift (h : Wave m v L R) (x : ℝ) :
    flow m v x = sin (m * (x - L)) ∧ tilt m v x = cos (m * (x - L)) := by
  have hs := h.start
  have ht := h.orient
  unfold flow at hs
  unfold tilt at ht
  unfold flow tilt
  rw [show m * (x + v) = m * (L + v) + m * (x - L) by ring, sin_add,cos_add,hs,ht]
  simp

lemma Wave.positive (h : Wave m v L R) (hu : u ∈ Ioo L R) :
    0 < sin u ∧ 0 < flow m v u := by
  have hm : 0 < m := by linarith [h.large]
  rw [(h.shift u).1]
  refine ⟨sin_pos_of_pos_of_lt_pi (h.left.trans_lt hu.1) (by linarith [hu.2,h.right,pi_pos]),
    sin_pos_of_pos_of_lt_pi (mul_pos hm (sub_pos.mpr hu.1)) ?_⟩
  have hh := mul_lt_mul_of_pos_left (sub_lt_sub_right hu.2 L) hm
  rcases h.width with hw | hw <;> linarith [pi_pos]

theorem Wave.increasing (h : Wave m v L R) : StrictMonoOn (test m v) (Icc L R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (test_deriv m v x).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  obtain ⟨hs,hf⟩ := h.positive hx
  rw [(test_deriv _ _ _).deriv]
  exact mul_pos (mul_pos (by nlinarith [h.large]) hs) hf

theorem Wave.root (h : Wave m v L R) : ∃! z, z ∈ Icc L R ∧ test m v z = 0 := by
  have hl : test m v L ≤ 0 := by
    rw [test,h.start,h.orient,mul_zero,mul_one,zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (by linarith [h.large])
      (sin_nonneg_of_nonneg_of_le_pi h.left (by linarith [h.lr,h.right,pi_pos])))
  have hr : 0 ≤ test m v R := by
    rw [test,(h.shift R).1,(h.shift R).2]
    have hr0 := h.left.trans h.lr.le
    rcases h.width with hw | hw
    · rw [hw,sin_pi,cos_pi,mul_zero,mul_neg_one,zero_sub,neg_neg]
      exact mul_nonneg (by linarith [h.large])
        (sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith [h.right,pi_pos]))
    · rw [hw,sin_pi_div_two,cos_pi_div_two,mul_one,mul_zero,sub_zero]
      exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],h.right⟩
  have hc : ContinuousOn (test m v) (Icc L R) :=
    fun x _ => (test_deriv m v x).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc h.lr.le hc (show (0:ℝ) ∈ _ from ⟨hl,hr⟩)
  exact ⟨z,⟨hz,he⟩,fun _ hx => h.increasing.injOn hx.1 hz (hx.2.trans he.symm)⟩
end Shared

end

noncomputable section
open Real Set Filter Topology
namespace Shared
variable {m v L R u z a : ℝ}

theorem Wave.decreasing (h : Wave m v L R) (hz : z ∈ Icc L R) (he : test m v z = 0) :
    StrictAntiOn (ratio m v) (Icc z R) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun _ hx => (ratio_cont h ⟨hz.1.trans hx.1,hx.2⟩).continuousWithinAt)
  rw [interior_Icc]
  intro x hx
  have hu : x ∈ Ioo L R := ⟨hz.1.trans_lt hx.1,hx.2⟩
  have hx0 := h.left.trans_lt hu.1
  have hs := (h.positive hu).1
  have ht := h.increasing hz (Ioo_subset_Icc_self hu) hx.1
  rw [he] at ht
  have hd := (flow_deriv m v x).div (hasDerivAt_sin x) hs.ne'
  have heq : ratio m v =ᶠ[𝓝 x] fun t => flow m v t / sin t :=
    (eventually_gt_nhds hx0).mono fun _ ht' => ratio_pos_arg h.base ht'
  rw [(hd.congr_of_eventuallyEq heq).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hs)
  unfold test at ht
  linarith

def Balance (m v a u : ℝ) : Prop :=
  2 * cos v * sin u = a * flow m v u ∧ m * a * tilt m v u < 2 * cos v * cos u

theorem Wave.stable (h : Wave m v L R) (hz : z ∈ Icc L R) (he : test m v z = 0)
    (ha : 0 < a) (hv : Acute v) (hu : u ∈ Ioo L R) :
    Balance m v a u ↔ z < u ∧ ratio m v u = 2 * cos v / a := by
  obtain ⟨hs,hf⟩ := h.positive hu
  have hc := cos_pos_of_mem_Ioo hv
  have hi : z < u ↔ 0 < test m v u := by
    rw [← he]
    exact (h.increasing.lt_iff_lt hz (Ioo_subset_Icc_self hu)).symm
  rw [hi,ratio_pos_arg h.base (h.left.trans_lt hu.1),div_eq_div_iff hs.ne' ha.ne']
  have aux (hb : 2 * cos v * sin u = a * flow m v u) :
      m * a * tilt m v u < 2 * cos v * cos u ↔ 0 < test m v u := by
    rw [← sub_pos]
    have eq : flow m v u * (2 * cos v * cos u - m * a * tilt m v u) =
        2 * cos v * test m v u := by
      unfold test
      linarith only [congrArg (fun t : ℝ => m * tilt m v u * t) hb]
    constructor
    · intro hh
      have hp := mul_pos hf hh
      rw [eq] at hp
      exact pos_of_mul_pos_right hp (by positivity)
    · intro hh
      have hp := mul_pos (show 0 < 2 * cos v by positivity) hh
      rw [← eq] at hp
      exact pos_of_mul_pos_right hp hf.le
  constructor
  · rintro ⟨hb,ht⟩
    exact ⟨(aux hb).mp ht,by linarith⟩
  · rintro ⟨ht,hb⟩
    have eq : 2 * cos v * sin u = a * flow m v u := by linarith
    exact ⟨eq,(aux eq).mpr ht⟩

theorem Wave.interval (h : Wave m v L R) (hz : z ∈ Icc L R) (he : test m v z = 0)
    (ha : 0 < a) (hv : Acute v) :
    (∃ u ∈ Ioo L R, Balance m v a u) ↔
    ratio m v R < 2 * cos v / a ∧ 2 * cos v / a < ratio m v z := by
  have hd := h.decreasing hz he
  constructor
  · rintro ⟨u,hu,hb⟩
    obtain ⟨hzu,hur⟩ := (h.stable hz he ha hv hu).mp hb
    have hu' : u ∈ Icc z R := ⟨hzu.le,hu.2.le⟩
    rw [← hur]
    exact ⟨hd hu' ⟨hz.2,le_rfl⟩ hu.2,hd ⟨le_rfl,hz.2⟩ hu' hzu⟩
  · intro hh
    have hc : ContinuousOn (ratio m v) (Icc z R) :=
      fun _ hx => (ratio_cont h ⟨hz.1.trans hx.1,hx.2⟩).continuousWithinAt
    obtain ⟨u,hu,hue⟩ := intermediate_value_Ioo' hz.2 hc hh
    have hu' : u ∈ Ioo L R := ⟨hz.1.trans_lt hu.1,hu.2⟩
    exact ⟨u,hu',(h.stable hz he ha hv hu').mpr ⟨hu.1,hue⟩⟩

theorem Wave.unique (h : Wave m v L R) (ha : 0 < a) (hv : Acute v)
    {w : ℝ} (hu : u ∈ Ioo L R) (hw : w ∈ Ioo L R)
    (bu : Balance m v a u) (bw : Balance m v a w) : u = w := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := h.root
  obtain ⟨hz1,he1⟩ := (h.stable hz he ha hv hu).mp bu
  obtain ⟨hz2,he2⟩ := (h.stable hz he ha hv hw).mp bw
  exact (h.decreasing hz he).injOn ⟨hz1.le,hu.2.le⟩ ⟨hz2.le,hw.2.le⟩ (he1.trans he2.symm)

end Shared

end

noncomputable section
open Real Set
namespace Shared
variable {m : ℕ} {a u v L R z : ℝ} {k j : ℤ}

lemma flat_iff (hm : 2 ≤ m) (x y : ℝ) :
    Locked a (flat m x) (flat m y) ↔ Pair m a x y := by
  rw [reduction hm]
  constructor
  · rintro ⟨s,t,hs,ht,hp⟩
    have es : x = s := congrFun hs ⟨0,by omega⟩
    have et : y = t := congrFun ht ⟨0,by omega⟩
    rwa [es,et]
  · exact fun hp => ⟨_,_,rfl,rfl,hp⟩

theorem sector (hm : 2 ≤ m) (hk : m * v = (k : ℝ) * π) :
    Locked a (flat m (u+v)) (flat m (u-v)) ↔
    |u| + |v| < π/2 ∧ Balance m v a u := by
  rw [flat_iff hm, Pair, Balance, flow, tilt, sin_add u v, sin_sub, cos_add u v, cos_sub]
  have ab : Acute (u + v) ∧ Acute (u - v) ↔ |u| + |v| < π/2 := by
    unfold Acute
    simp only [mem_Ioo]
    rcases le_total 0 u with hu|hu <;> rcases le_total 0 v with hv|hv
    all_goals
      first | rw [abs_of_nonneg hu] | rw [abs_of_nonpos hu]
      first | rw [abs_of_nonneg hv] | rw [abs_of_nonpos hv]
      constructor
      · rintro ⟨⟨h1,h2⟩,h3,h4⟩; linarith
      · intro he; constructor <;> constructor <;> linarith
  constructor
  · rintro ⟨hx,hy,_,hs,ht⟩
    exact ⟨ab.mp ⟨hx,hy⟩,by linarith,by linarith⟩
  · rintro ⟨hu,hs,ht⟩
    exact ⟨(ab.mpr hu).1,(ab.mpr hu).2,⟨k,by linarith⟩,by linarith,by linarith⟩

theorem centre (hm : 2 ≤ m) (hk : m * v = (k : ℝ) * π) :
    Locked a (flat m v) (flat m (-v)) ↔
    |v| < π/2 ∧ m * a * cos (k * π) < 2 * cos v := by
  simpa [Balance,flow,tilt,hk,sin_int_mul_pi] using
    (sector (u := 0) (a := a) hm hk)

theorem branch (hm : 2 ≤ m) (hk : m * v = (k : ℝ) * π) (ha : 0 < a)
    (h : Wave m v L R) (hr : R ≤ π/2 - |v|) :
    ∃ z ∈ Icc L R, test m v z = 0 ∧
      ((∃ u ∈ Ioo L R, Locked a (flat m (u+v)) (flat m (u-v))) ↔
        ratio m v R < 2 * cos v / a ∧ 2 * cos v / a < ratio m v z) ∧
      (∀ u ∈ Ioo L R, ∀ w ∈ Ioo L R,
        Locked a (flat m (u+v)) (flat m (u-v)) →
        Locked a (flat m (w+v)) (flat m (w-v)) → u = w) := by
  have hv : Acute v := abs_lt.mp (by linarith [h.lr,h.left] : |v| < π/2)
  have eq (x : ℝ) (hx : x ∈ Ioo L R) :
      Locked a (flat m (x+v)) (flat m (x-v)) ↔ Balance m v a x := by
    rw [sector hm hk,abs_of_pos (h.left.trans_lt hx.1)]
    exact and_iff_right (by linarith [hx.2])
  obtain ⟨z,⟨hz,he⟩,_⟩ := h.root
  refine ⟨z,hz,he,?_,?_⟩
  · rw [← h.interval hz he ha hv]
    exact exists_congr fun x => and_congr_right (eq x)
  · exact fun x hx y hy bx by' =>
      h.unique ha hv hx hy ((eq x hx).mp bx) ((eq y hy).mp by')

end Shared

namespace Shared
open Real Set
variable {m : ℕ} {k j : ℤ} {v L : ℝ}

/-- Integer labels produce admissible waves with either full or half width. -/
theorem numbered (hm : 2 ≤ m) (hk : m * v = (k : ℝ) * π)
    (hj : m * L = (j : ℝ) * π) (hj0 : 0 ≤ j) (hpar : Even (j + k))
    (hfit : 2 * (j + |k|) < (m : ℤ)) :
    Wave m v L (min (π/2 - |v|) (L + π/m)) ∧
    (min (π/2 - |v|) (L + π/m) = L + π/m ∨
      ((m : ℤ) = 2 * (j + |k|) + 1 ∧ (m : ℤ) % 4 = 1 ∧
        min (π/2 - |v|) (L + π/m) = π/2 - |v|)) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hav : (m : ℝ) * |v| = ((|k| : ℤ) : ℝ) * π := by
    rw [Int.cast_abs, ← abs_of_pos hm0, ← abs_mul, hk,
      abs_mul, abs_of_pos pi_pos]
  obtain ⟨t,ht⟩ := hpar
  have ht' : (j : ℝ) + k = (t : ℝ) + t := by exact_mod_cast ht
  have ho : (m : ℝ) * (L+v) = t * (2 * π) := by
    rw [mul_add,hj,hk,← add_mul,ht']; ring
  have hL : 0 ≤ L := by
    apply nonneg_of_mul_nonneg_right _ hm0
    rw [hj]
    exact mul_nonneg (by exact_mod_cast hj0) pi_pos.le
  have hw : (m : ℝ) * (L + π/m - L) = π := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hm0.ne']
  have tr : (m : ℝ) * (π/2 - |v| - L) = ((m : ℝ) - 2 * ((j : ℝ) + ((|k| : ℤ) : ℝ))) * π / 2 := by
    linarith
  have key : ((m : ℝ) * (min (π/2 - |v|) (L + π/m) - L) = π ∧
      min (π/2 - |v|) (L + π/m) = L + π/m) ∨
      ((m : ℝ) * (min (π/2 - |v|) (L + π/m) - L) = π/2 ∧
      (m : ℤ) = 2 * (j + |k|) + 1 ∧ (m : ℤ) % 4 = 1 ∧
        min (π/2 - |v|) (L + π/m) = π/2 - |v|) := by
    by_cases hc : (m : ℤ) = 2 * (j + |k|) + 1
    · have hc' : (m : ℝ) = 2 * ((j : ℝ) + ((|k| : ℤ) : ℝ)) + 1 := by exact_mod_cast hc
      have hhalf : (m : ℝ) * (π/2 - |v| - L) = π/2 := by rw [tr,hc']; ring
      have hl : π/2 - |v| ≤ L + π/m := by
        apply le_of_mul_le_mul_left _ hm0
        linarith [pi_pos]
      rw [min_eq_left hl]
      exact Or.inr ⟨hhalf,hc,by
        rcases le_total 0 k with hp|hp
        · rw [abs_of_nonneg hp] at hc; omega
        · rw [abs_of_nonpos hp] at hc; omega,rfl⟩
    · have hc' : 2 * ((j : ℝ) + ((|k| : ℤ) : ℝ)) + 2 ≤ (m : ℝ) := by
        exact_mod_cast (show 2 * (j + |k|) + 2 ≤ (m : ℤ) by omega)
      have hl : L + π/m ≤ π/2 - |v| := by
        apply le_of_mul_le_mul_left _ hm0
        linarith [mul_le_mul_of_nonneg_right hc' pi_pos.le]
      rw [min_eq_right hl]
      exact Or.inl ⟨hw,rfl⟩
  refine ⟨⟨hm1,by rw [hk,sin_int_mul_pi],hL,
      (min_le_left _ _).trans (sub_le_self _ (abs_nonneg _)),?_,?_,?_⟩,?_⟩
  · rw [flow,ho,show (t : ℝ) * (2 * π) = ((2*t : ℤ) : ℝ) * π by push_cast; ring,
      sin_int_mul_pi]
  · rw [tilt,ho,cos_int_mul_two_pi]
  · exact key.imp And.left And.left
  · exact key.imp And.right And.right

end Shared

namespace Shared
open Real
variable {m v L R a : ℝ}

theorem upper (h : Wave m v L R) (ha : 0 < a) (hv : Acute v) :
    (ratio m v R < 2 * cos v / a) ↔
      (m * (R - L) = π ∨ a < 2 * cos v * sin R) := by
  have hp := h.left.trans_lt h.lr
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [h.right,pi_pos])
  have hc := cos_pos_of_mem_Ioo hv
  rw [ratio_pos_arg h.base hp,(h.shift R).1,div_lt_div_iff₀ hs ha]
  rcases h.width with hw|hw
  · rw [hw,sin_pi,zero_mul]
    exact iff_of_true (by positivity) (Or.inl rfl)
  · rw [hw,sin_pi_div_two,one_mul,or_iff_right (by linarith [pi_pos] : π/2 ≠ π)]

theorem clipped_value (v : ℝ) : 2 * cos v * sin (π/2 - |v|) = 2 * cos v ^ 2 := by
  rw [sin_pi_div_two_sub,cos_abs]
  ring
end Shared

end
namespace Shared
open Real Set
variable {m : ℕ} {a u v : ℝ} {k : ℤ}

theorem coordinates (hm : 2 ≤ m) {p q : Path m} :
    Locked a p q ↔ ∃ (k : ℤ) (u v : ℝ),
      p = flat m (u+v) ∧ q = flat m (u-v) ∧ m * v = (k : ℝ) * π ∧
      |u| + |v| < π/2 ∧ Balance m v a u := by
  constructor
  · intro h
    obtain ⟨x,y,rfl,rfl,hp⟩ := (reduction hm).mp h
    obtain ⟨k,hk⟩ := hp.2.2.1
    let u := (x+y)/2
    let v := (x-y)/2
    have hv : (m : ℝ) * v = k * π := by unfold v; linarith
    have h1 : u+v = x := by unfold u v; ring
    have h2 : u-v = y := by unfold u v; ring
    exact ⟨k,u,v,by rw [h1],by rw [h2],hv,(sector hm hv).mp (by rwa [h1,h2])⟩
  · rintro ⟨k,u,v,rfl,rfl,hk,hu,hb⟩
    exact (sector hm hk).mpr ⟨hu,hb⟩

lemma reflect (hk : m * v = (k : ℝ) * π) :
    Balance m v a (-u) ↔ Balance m v a u := by
  have h : (m : ℝ) * (-u + v) = k * (2 * π) - m * (u + v) := by linarith
  unfold Balance flow tilt
  rw [sin_neg,cos_neg,h,sin_int_mul_two_pi_sub,cos_int_mul_two_pi_sub,mul_neg,mul_neg,
    neg_inj]

theorem covering (hm : 2 ≤ m) (ha : 0 ≤ a) (hk : m * v = (k : ℝ) * π)
    (hu : 0 < u) (h : Locked a (flat m (u+v)) (flat m (u-v))) :
    0 < a ∧ ∃ (j : ℤ) (L : ℝ), m * L = j * π ∧ 0 ≤ j ∧ Even (j+k) ∧
      2 * (j + |k|) < (m : ℤ) ∧ u ∈ Ioo L (min (π/2 - |v|) (L + π/m)) := by
  obtain ⟨hb,he,_⟩ := (sector hm hk).mp h
  rw [abs_of_pos hu] at hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv : Acute v := abs_lt.mp (by linarith : |v| < π/2)
  have hc := cos_pos_of_mem_Ioo hv
  have hs := sin_pos_of_pos_of_lt_pi hu (by linarith [abs_nonneg v,pi_pos])
  have hh : 0 < a * flow m v u := by rw [← he]; positivity
  have hf := pos_of_mul_pos_right hh ha
  refine ⟨pos_of_mul_pos_left hh hf.le,?_⟩
  let x := (m : ℝ) * (u+v)
  let t := ⌊x / (2 * π)⌋
  have hπ : 0 < 2 * π := by positivity
  have ht : 0 ≤ x - t * (2 * π) := Int.sub_floor_div_mul_nonneg x hπ
  have ht' : x - t * (2 * π) < 2 * π := Int.sub_floor_div_mul_lt x hπ
  have hsin : 0 < sin (x - t * (2 * π)) := by rwa [sin_sub_int_mul_two_pi]
  have ht0 : 0 < x - t * (2 * π) := ht.lt_of_ne (by
    intro heq; rw [← heq,sin_zero] at hsin; exact lt_irrefl _ hsin)
  have ht1 : x - t * (2 * π) < π := by
    by_contra! hge
    have hnp := sin_nonpos_of_nonnpos_of_neg_pi_le (x := x - t * (2 * π) - 2 * π)
      (by linarith) (by linarith)
    rw [sin_sub_two_pi] at hnp
    exact not_le_of_gt hsin hnp
  let j := 2 * t - k
  let L := (j : ℝ) * π / m
  have hL : (m : ℝ) * L = j * π := mul_div_cancel₀ _ hm0.ne'
  have hd : x - t * (2 * π) = m * u - m * L := by
    rw [hL]
    unfold x j
    push_cast
    linarith
  have hlow : L < u := by apply lt_of_mul_lt_mul_left _ hm0.le; linarith
  have hj : 0 ≤ j := by
    by_contra! hj'
    have hn : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn pi_pos.le,mul_pos hm0 hu]
  have hav : (m : ℝ) * |v| = ((|k| : ℤ) : ℝ) * π := by
    rw [Int.cast_abs, ← abs_of_pos hm0, ← abs_mul, hk, abs_mul, abs_of_pos pi_pos]
  have hfit : 2 * ((j : ℝ) + ((|k| : ℤ) : ℝ)) < (m : ℝ) := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith [mul_lt_mul_of_pos_left (show L + |v| < π/2 by linarith) hm0]
  refine ⟨j,L,hL,hj,⟨t,by unfold j; omega⟩,by exact_mod_cast hfit,hlow,lt_min (by linarith) ?_⟩
  apply lt_of_mul_lt_mul_left _ hm0.le
  rw [mul_add,mul_div_cancel₀ π hm0.ne']
  linarith
end Shared

#print axioms Shared.reduction
#print axioms Shared.threshold
#print axioms Shared.sector
#print axioms Shared.centre
#print axioms Shared.Wave.root
#print axioms Shared.branch
#print axioms Shared.numbered
#print axioms Shared.upper
#print axioms Shared.clipped_value
#print axioms Shared.coordinates
#print axioms Shared.reflect
#print axioms Shared.covering
