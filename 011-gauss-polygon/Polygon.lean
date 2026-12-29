import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Modes of a regular polygon of isotropic Gaussians

The main classifications are `Polygon.warm` and `Polygon.cold`.
`Polygon.radius_strict` compares physical radii at two positive roots.
All derivatives below are derivatives of explicit finite sums or quotients.
-/

noncomputable section
open Real Finset Set Filter Topology
namespace Polygon

def coef : ℕ → ℝ
  | 0 => 1
  | k+1 => coef k / (k+1 : ℝ)

lemma coef_pos (k : ℕ) : 0 < coef k := by
  induction k with
  | zero => simp [coef]
  | succ k ih => rw [coef]; positivity

def minor (k : ℕ) (B t : ℝ) := B * coef k * t^k * exp (-t)

lemma dminor (k : ℕ) (B t : ℝ) :
    HasDerivAt (minor (k+1) B) (minor k B t - minor (k+1) B t) t := by
  have h := ((((hasDerivAt_id' t).pow (k+1)).const_mul (B * coef (k+1))).mul
    (hasDerivAt_id' t).neg.exp)
  convert h using 1
  simp only [minor, coef, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

def poly (s : Finset ℕ) (x b : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ s, b i * exp (t * x i)

lemma dpoly (s : Finset ℕ) (x b : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (poly s x b) (poly s x (fun i => b i * x i) t) t := by
  unfold poly
  apply HasDerivAt.sum
  intro i _
  convert (((hasDerivAt_id' t).mul_const (x i)).exp.const_mul (b i)) using 1
  ring

/-- The signed sum of exponentials dominates its first surviving moment
times a universal factor. Nodes need not be distinct. Eliminate one node
by differentiating after multiplication by an integrating factor. -/
lemma exp_lower (k : ℕ) (s : Finset ℕ) (x b : ℕ → ℝ) (B : ℝ)
    (hc : s.card = k+1) (hx : ∀ i ∈ s, -1 ≤ x i) (hb : 0 ≤ B)
    (hz : ∀ j < k, ∑ i ∈ s, b i * x i ^ j = 0)
    (htop : ∑ i ∈ s, b i * x i ^ k = B) (t : ℝ) (ht : 0 ≤ t) :
    minor k B t ≤ poly s x b t := by
  induction k generalizing s b t with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    simp only [sum_singleton, pow_zero, mul_one] at htop
    simp only [minor, coef, poly, sum_singleton, pow_zero, mul_one, htop]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [hx i (mem_singleton_self i)])) hb
  | succ k ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    let w := fun j => b j * (x j - x i)
    have transform (z : ℕ → ℝ) :
        ∑ j ∈ s.erase i, w j * z j =
        (∑ j ∈ s, b j * (z j * x j)) - x i * ∑ j ∈ s, b j * z j := by
      have e := sum_erase_add _ (fun j => w j * z j) hi
      have he : w i = 0 := by simp [w]
      simp only [he,zero_mul,add_zero] at e
      rw [e, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold w
      ring
    have recL (u : ℝ) (hu : 0 ≤ u) : minor k B u ≤ poly (s.erase i) x w u := by
      apply ih (s.erase i) w (by rw [card_erase_of_mem hi, hc]; omega)
        (fun j hj => hx j (mem_of_mem_erase hj)) _ _ u hu
      · intro m hm
        rw [transform (fun j => x j ^ m)]
        simp only [← pow_succ, hz (m+1) (by omega), hz m (by omega), mul_zero, sub_zero]
      · rw [transform (fun j => x j ^ k)]
        simp only [← pow_succ, htop, hz k (by omega), mul_zero, sub_zero]
    let g := fun u => (poly s x b u - minor (k+1) B u) * exp (-(u*x i))
    have dg (u : ℝ) := ((dpoly s x b u).sub (dminor k B u)).mul
      ((hasDerivAt_id' u).mul_const (x i)).neg.exp
    have mg : MonotoneOn g (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun u _ => (dg u).continuousAt.continuousWithinAt)
        (fun u _ => (dg u).differentiableAt.differentiableWithinAt)
      intro u hu
      have hu' : 0 ≤ u := interior_subset hu
      rw [(dg u).deriv]
      have h := recL u hu'
      unfold poly at h ⊢
      rw [transform (fun j => exp (u*x j))] at h
      have hh : minor k B u ≤ (∑ j ∈ s, b j * x j * exp (u*x j)) -
          x i * ∑ j ∈ s, b j * exp (u*x j) := by
        simpa only [mul_left_comm,mul_comm,mul_assoc] using h
      have hp : 0 ≤ minor (k+1) B u := by
        unfold minor
        have := coef_pos (k+1)
        positivity
      have h1 := mul_nonneg (sub_nonneg.mpr hh) (exp_pos (-(u*x i))).le
      have h2 := mul_nonneg (mul_nonneg (show 0 ≤ 1+x i by linarith [hx i hi]) hp)
        (exp_pos (-(u*x i))).le
      linarith only [h1,h2]
    have h0 := hz 0 (by omega)
    simp only [pow_zero,mul_one] at h0
    have g0 : g 0 = 0 := by simp [g,poly,minor,h0]
    have h := mg (left_mem_Ici) ht ht
    rw [g0] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (exp_pos _))


def step (n : ℕ) := 2 * π / n

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  positivity

lemma turn {n : ℕ} (hn : 0 < n) : n * step n = 2 * π := by
  unfold step
  field_simp

lemma cycle (n : ℕ) (f : ℕ → ℝ) (h : f n = f 0) :
    ∑ j ∈ Finset.range n, f (j+1) = ∑ j ∈ Finset.range n, f j := by
  have hh := sum_range_succ' f n
  rw [sum_range_succ, h] at hh
  linarith

lemma cancel {n m : ℕ} (hm : 0 < m) (hmn : m < n) (a : ℝ) :
    ∑ j ∈ Finset.range n, sin (a + j * (m * step n)) = 0 := by
  let d := m * step n / 2
  have hd : 0 < sin d := by
    apply sin_pos_of_pos_of_lt_pi
    · have := step_pos (hm.trans hmn)
      unfold d
      positivity
    · have h := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn : (m:ℝ) < n)
        (step_pos (hm.trans hmn))
      rw [turn (hm.trans hmn)] at h
      unfold d
      linarith
  let f := fun j : ℕ => cos (a + j * (m * step n) - d)
  have hc : f n = f 0 := by
    dsimp [f]
    rw [show a + n * (m * step n) - d = a - d + m * (2 * π) by
      rw [← turn (hm.trans hmn)]; ring, cos_add_nat_mul_two_pi]
    simp
  apply (mul_eq_zero.mp (show (2 * sin d) * (∑ j ∈ Finset.range n, sin (a + j * (m * step n))) = 0 from ?_)).resolve_left (by positivity)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ Finset.range n, (f j - f (j+1)) := by
      apply sum_congr rfl
      intro j _
      dsimp [f]
      rw [show a + ((j+1:ℕ):ℝ)*(m*step n)-d = a+j*(m*step n)+d by
        unfold d; push_cast; ring, cos_add, cos_sub]
      ring
    _ = 0 := by rw [sum_sub_distrib, cycle n f hc, sub_self]

lemma cos_cancel {n m : ℕ} (hm : 0 < m) (hmn : m < n) :
    ∑ j ∈ Finset.range n, cos (m * (j * step n)) = 0 := by
  convert cancel hm hmn (π/2) using 1
  apply sum_congr rfl
  intro j _
  rw [add_comm, sin_add_pi_div_two, mul_left_comm]

def moment (n : ℕ) (a : ℝ) (k m : ℕ) :=
  ∑ j ∈ Finset.range n, sin (m * (a + j * step n)) * cos (a + j * step n) ^ k

lemma moment_zero (n k : ℕ) (a : ℝ) : moment n a k 0 = 0 := by simp [moment]

lemma moment_rec (n k m : ℕ) (a : ℝ) :
    2 * moment n a (k+1) (m+1) = moment n a k (m+2) + moment n a k m := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  generalize a + j * step n = z
  rw [show ((m+2:ℕ):ℝ)*z = ((m+1:ℕ):ℝ)*z + z by push_cast; ring,
    show (m:ℝ)*z = ((m+1:ℕ):ℝ)*z - z by push_cast; ring,
    sin_add, sin_sub, pow_succ]
  ring

/-- For a sine of frequency m times the k-th cosine power, only the
highest frequency can survive on the boundary k+m=n. -/
lemma moments {n : ℕ} (hn : 0 < n) (a : ℝ) (k m : ℕ) (h : k+m ≤ n) (hm0 : m = 0 → k < n) :
    2^k * moment n a k m = if k+m = n then n * sin (n*a) else 0 := by
  induction k generalizing m with
  | zero =>
    simp only [Nat.zero_add, pow_zero, one_mul] at *
    split
    next e =>
      subst m
      unfold moment
      have he (j : ℕ) : sin (n * (a + j * step n)) = sin (n*a) := by
        rw [mul_add, mul_left_comm (n:ℝ) (j:ℝ), turn hn, sin_add_nat_mul_two_pi]
      simp [he]
    next e =>
      by_cases hm : m = 0
      · rw [hm, moment_zero]
      unfold moment
      simp only [pow_zero, mul_one, mul_add, mul_left_comm (m:ℝ) (_:ℝ) (step n)]
      exact cancel (by omega : 0 < m) (by omega : m < n) (m*a)
  | succ k ih =>
    cases m with
    | zero =>
      simp [moment_zero, (hm0 rfl).ne]
    | succ m =>
      rw [pow_succ, mul_assoc, moment_rec, mul_add,
        ih (m+2) (by omega) (by omega), ih m (by omega) (by omega), if_neg (by omega : k+m ≠ n),
        add_zero, show k.succ + m.succ = k + (m+2) by omega]


def Z (n : ℕ) (t a : ℝ) := ∑ j ∈ Finset.range n, exp (t * cos (a+j*step n))

def S (n : ℕ) (t a : ℝ) := ∑ j ∈ Finset.range n, sin (a+j*step n) * exp (t * cos (a+j*step n))

lemma periodZ {n : ℕ} (hn : 0 < n) (t : ℝ) : Function.Periodic (Z n t) (step n) := by
  intro a
  unfold Z
  have e := cycle n (fun j => exp (t * cos (a+j*step n))) (by simp [turn hn])
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro j _
  push_cast
  ring_nf

lemma derivZ (n : ℕ) (t a : ℝ) : HasDerivAt (Z n t) (-t * S n t a) a := by
  unfold Z S
  rw [mul_sum]
  apply HasDerivAt.sum
  intro j _
  convert (((hasDerivAt_id' a).add_const (j*step n)).cos.const_mul t).exp using 1
  ring

def amp (n : ℕ) (t : ℝ) := (n:ℝ) / 2^(n-1) * coef (n-1) * t^(n-1) * exp (-t)

lemma amp_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) : 0 < amp n t := by
  unfold amp
  have := coef_pos (n-1)
  positivity

lemma angle_bound {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (a c : ℝ) (hc : 0 ≤ c * sin (n*a)) :
    c * sin (n*a) * amp n t ≤ c * S n t a := by
  let x := fun j : ℕ => cos (a+j*step n)
  let b := fun j : ℕ => c * sin (a+j*step n)
  have hm (k : ℕ) (hk : k < n) :
      ∑ j ∈ Finset.range n, b j * x j ^ k = c * (if k+1 = n then n * sin (n*a) else 0) / 2^k := by
    rw [← moments hn a k 1 (by omega) (by omega)]
    unfold moment
    simp only [Nat.cast_one, one_mul]
    rw [← mul_assoc, mul_comm c, mul_assoc, mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
    rw [mul_sum]
    simp only [b,x,mul_assoc]
  have p := exp_lower (n-1) (Finset.range n) x b (c * (n * sin (n*a)) / 2^(n-1))
    (by rw [card_range]; omega) (fun j _ => neg_one_le_cos _) (by
      rw [mul_left_comm]
      positivity) (by
      intro j hj
      rw [hm j (by omega), if_neg (by omega : j+1 ≠ n)]
      simp) (by rw [hm _ (by omega), if_pos (by omega)]) t ht.le
  unfold minor poly at p
  unfold S amp
  rw [mul_sum]
  convert p using 1
  · ring
  · simp only [b,x,mul_assoc]

lemma S_zero {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) : S n t 0 = 0 := by
  have h := angle_bound hn ht 0 1 (by simp)
  have h' := angle_bound hn ht 0 (-1) (by simp)
  simp at h h'
  linarith

def M (n k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, cos (j * step n)^k * exp (t * cos (j * step n))

lemma derivS (n : ℕ) (t : ℝ) :
    HasDerivAt (S n t) (M n 1 t - t * (M n 0 t - M n 2 t)) 0 := by
  unfold S M
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  apply HasDerivAt.sum
  intro j _
  have h := (hasDerivAt_id' (0:ℝ)).add_const (j*step n)
  convert h.sin.mul (h.cos.const_mul t).exp using 1
  simp only [zero_add, pow_zero, pow_one]
  linear_combination t * exp (t*cos (j*step n)) * (sin_sq_add_cos_sq (j*step n))

/-- Strict angular curvature on the vertex ray, divided by minus t.
Compare one-sided slopes to preserve strictness even for a square. -/
lemma curvature {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    0 < M n 1 t - t * (M n 0 t - M n 2 t) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).sin.mul_const (amp n t))
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), u < π / n :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  have cmp := le_of_tendsto_of_tendsto h.tendsto_slope_zero_right
    (derivS n t).tendsto_slope_zero_right (by
      filter_upwards [he, self_mem_nhdsWithin] with u hu hu'
      have hu0 : 0 < u := hu'
      have hp := sin_pos_of_pos_of_lt_pi (mul_pos hn' hu0)
        (by rw [mul_comm]; exact (lt_div_iff₀ hn').mp hu)
      simp only [zero_add, mul_zero, sin_zero, zero_mul, S_zero hn ht, sub_zero, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using angle_bound hn ht u 1 (by simpa using hp.le))
        (by positivity))
  simp only [mul_zero,cos_zero,one_mul,mul_one] at cmp
  exact lt_of_lt_of_le (mul_pos hn' (amp_pos hn ht)) cmp

lemma sector {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (Z n t) (Icc 0 (step n/2)) ∧
    StrictMonoOn (Z n t) (Icc (step n/2) (step n)) := by
  have cont : Continuous (Z n t) := continuous_iff_continuousAt.mpr fun a => (derivZ n t a).continuousAt
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : n * (step n/2) = π := by rw [← mul_div_assoc, turn hn]; ring
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    have hp := sin_pos_of_pos_of_lt_pi (mul_pos hn' ha.1)
      ((mul_lt_mul_of_pos_left ha.2 hn').trans_eq hh)
    have b := angle_bound hn ht a 1 (by simpa using hp.le)
    rw [one_mul,one_mul] at b
    rw [(derivZ n t a).deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) ((mul_pos hp (amp_pos hn ht)).trans_le b)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    have hp : sin (n*a) < 0 := by
      rw [← sin_sub_two_pi (n*a)]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith [turn hn, mul_lt_mul_of_pos_left ha.2 hn'])
        (by linarith [mul_lt_mul_of_pos_left ha.1 hn'])
    have b := angle_bound hn ht a (-1) (by simpa using hp.le)
    simp only [neg_one_mul] at b
    rw [(derivZ n t a).deriv, neg_mul, neg_pos]
    exact mul_neg_of_pos_of_neg ht (neg_pos.mp ((mul_pos (neg_pos.mpr hp) (amp_pos hn ht)).trans_le b))


lemma dM (n k : ℕ) (t : ℝ) : HasDerivAt (M n k) (M n (k+1) t) t := by
  unfold M
  apply HasDerivAt.sum
  intro j _
  convert (((hasDerivAt_id' t).mul_const (cos (j * step n))).exp.const_mul
    (cos (j * step n)^k)) using 1
  rw [pow_succ]
  ring

lemma Mpos {n : ℕ} (hn : 0 < n) (t : ℝ) : 0 < M n 0 t := by
  unfold M
  simp only [pow_zero, one_mul]
  exact sum_pos (fun i _ => exp_pos _) (nonempty_range_iff.mpr hn.ne')

lemma initial {n : ℕ} (hn : 4 ≤ n) :
    M n 1 0 = 0 ∧ 2 * M n 2 0 = M n 0 0 ∧ M n 3 0 = 0 := by
  have h1 := cos_cancel (by decide : 0 < 1) (by omega : 1 < n)
  have h2 := cos_cancel (by decide : 0 < 2) (by omega : 2 < n)
  have h3 := cos_cancel (by decide : 0 < 3) (by omega : 3 < n)
  simp only [Nat.cast_one, one_mul] at h1
  simp only [Nat.cast_ofNat, cos_two_mul, sum_sub_distrib, ← mul_sum] at h2
  simp only [Nat.cast_ofNat, cos_three_mul, sum_sub_distrib, ← mul_sum] at h3
  simp only [M,zero_mul,exp_zero,mul_one,pow_one,pow_zero]
  exact ⟨h1, by linarith, by linarith⟩

lemma skew {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    M n 3 t ≤ M n 1 t := by
  obtain ⟨h1,_,h3⟩ := initial hn
  suffices M n 3 t - M n 3 0 ≤ M n 1 t - M n 1 0 by linarith
  unfold M
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  simp only [zero_mul, exp_zero, mul_one, pow_one]
  set c := cos (j*step n)
  have hv : 0 ≤ 1 - c^2 := by nlinarith [sin_sq_add_cos_sq (j*step n)]
  have h : 0 ≤ c * (exp (t*c)-1) := by
    rcases le_total 0 c with h|h
    · exact mul_nonneg h (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht h)))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht h)))
  linarith only [mul_nonneg h hv]

/-- The unnormalized difference between the transverse and radial
variances. Its derivative only needs the first and third moments. -/
def H (n : ℕ) (t : ℝ) := M n 1 t ^ 2 - 2 * M n 0 t * M n 2 t + M n 0 t ^ 2

lemma dH (n : ℕ) (t : ℝ) : HasDerivAt (H n) (2 * M n 0 t * (M n 1 t - M n 3 t)) t := by
  convert (((dM n 1 t).pow 2).sub (((dM n 0 t).const_mul 2).mul (dM n 2 t))).add
    ((dM n 0 t).pow 2) using 1
  norm_num
  ring

lemma turan {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H n t := by
  have hm : MonotoneOn (H n) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u _ => (dH n u).continuousAt.continuousWithinAt)
      (fun u _ => (dH n u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(dH n u).deriv]
    exact mul_nonneg (mul_nonneg (by norm_num) (Mpos (by omega : 0 < n) u).le)
      (sub_nonneg.mpr (skew hn (interior_subset hu)))
  obtain ⟨h1,h2,_⟩ := initial hn
  have h0 : H n 0 = 0 := by unfold H; rw [h1, ← h2]; ring
  rw [← h0]
  exact hm (left_mem_Ici) ht ht

def mean (n : ℕ) (t : ℝ) := M n 1 t / M n 0 t
def ratio (n : ℕ) (t : ℝ) := mean n t / t

lemma dmean {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (mean n) ((M n 2 t * M n 0 t - M n 1 t * M n 1 t) / M n 0 t ^ 2) t :=
  (dM n 1 t).div (dM n 0 t) (Mpos hn t).ne'

/-- Angular curvature and the moment inequality imply the radial test. -/
lemma ratio_deriv {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    deriv (ratio n) t < 0 := by
  have hn' : 0 < n := by omega
  have a := Mpos hn' t
  have h := turan hn ht.le
  unfold H at h
  have dd := (dmean hn' t).div (hasDerivAt_id' t) ht.ne'
  unfold ratio
  rw [dd.deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  unfold mean
  rw [mul_one, div_mul_eq_mul_div,sub_neg, div_lt_div_iff₀ (by positivity) a]
  have key : (M n 2 t * M n 0 t - M n 1 t * M n 1 t) * t < M n 1 t * M n 0 t := by
    linarith only [mul_pos (curvature hn' ht) a, mul_nonneg ht.le h]
  linarith only [mul_lt_mul_of_pos_right key a]

lemma ratio_cont {n : ℕ} (hn : 0 < n) : ContinuousOn (ratio n) (Ioi 0) :=
  fun u hu => ((dmean hn u).div (hasDerivAt_id' u) (ne_of_gt hu)).continuousAt.continuousWithinAt

lemma decreasing {n : ℕ} (hn : 4 ≤ n) : StrictAntiOn (ratio n) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (ratio_cont (by omega))
  exact fun _ hu => ratio_deriv hn (interior_subset hu)

lemma atZero {n : ℕ} (hn : 4 ≤ n) :
    Tendsto (ratio n) (𝓝[>] 0) (𝓝 (1/2)) := by
  obtain ⟨h1,h2,_⟩ := initial hn
  have a := Mpos (by omega : 0 < n) 0
  have dm : HasDerivAt (mean n) (1/2) 0 := by
    convert dmean (by omega : 0 < n) 0 using 1
    rw [h1]
    field_simp
    nlinarith
  have hz : mean n 0 = 0 := by simp [mean,h1]
  unfold ratio
  simpa only [zero_add,hz,sub_zero,smul_eq_mul,ratio,div_eq_inv_mul] using dm.tendsto_slope_zero_right

lemma below {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) : ratio n t < 1/2 := by
  have hp : 0 < t/2 := by positivity
  apply lt_of_lt_of_le (decreasing hn hp ht (by linarith))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (atZero hn)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)]
    with u hu h
  exact (decreasing hn hu hp h).le

lemma root {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv : 0 < v) (hc : v < 1/2) :
    ∃ t : ℝ, 0 < t ∧ ratio n t = v := by
  have hv' : 0 < 1/v := by positivity
  obtain ⟨u,hu,h,h'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and (((atZero hn).eventually
    (lt_mem_nhds hc)).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hv')))).exists
  have hle : ratio n (1/v) ≤ v := by
    unfold ratio mean
    rw [div_le_iff₀ hv', mul_one_div, div_self hv.ne', div_le_iff₀ (Mpos (by omega) _), one_mul]
    unfold M
    apply sum_le_sum
    intro j _
    simp only [pow_one,pow_zero]
    exact mul_le_mul_of_nonneg_right (cos_le_one _) (exp_pos _).le
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (le_of_lt h')
    ((ratio_cont (by omega : 0 < n)).mono (fun _ hy => lt_of_lt_of_le hu hy.1)) (show v ∈ Set.Icc (ratio n (1/v)) (ratio n u) from ⟨hle,le_of_lt h⟩)
  exact ⟨t,lt_of_lt_of_le hu ht.1,he⟩


def G (n : ℕ) (v t : ℝ) := exp (-v * t^2 / 2) * M n 0 t

lemma gcont (n : ℕ) (v : ℝ) : Continuous (G n v) := by
  have hm : Continuous (M n 0) := continuous_iff_continuousAt.mpr fun t => (dM n 0 t).continuousAt
  unfold G
  exact (continuous_exp.comp ((continuous_const.mul (continuous_id.pow 2)).div_const 2)).mul hm

lemma gpos {n : ℕ} (hn : 0 < n) (v t : ℝ) : 0 < G n v t :=
  mul_pos (exp_pos _) (Mpos hn _)

lemma dG {n : ℕ} (hn : 0 < n) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (G n v) (G n v t * t * (ratio n t - v)) t := by
  have h := ((((hasDerivAt_id' t).pow 2).const_mul (-v)).div_const 2).exp.mul (dM n 0 t)
  convert h using 1
  have a := Mpos hn t
  unfold G ratio mean
  norm_num
  field_simp
  ring

def PeakRadius (n : ℕ) (v t : ℝ) :=
  (t = 0 ∧ 1/2 ≤ v) ∨ (0 < t ∧ ratio n t = v)

lemma sides {n : ℕ} (hn : 4 ≤ n) {v t : ℝ} (h : PeakRadius n v t) :
    StrictMonoOn (G n v) (Icc 0 t) ∧ StrictAntiOn (G n v) (Ici t) := by
  have hn' : 0 < n := by omega
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (gcont n v).continuousOn
    rw [interior_Icc]
    intro u hu
    rw [(dG hn' v hu.1).deriv]
    apply mul_pos (mul_pos (gpos hn' _ _) hu.1)
    rcases h with ⟨rfl,_⟩|⟨ht,rfl⟩
    · exact (lt_asymm hu.1 hu.2).elim
    · exact sub_pos.mpr (decreasing hn hu.1 ht hu.2)
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) (gcont n v).continuousOn
    rw [interior_Ici]
    intro u hu
    have hu' : t < u := hu
    have hp : 0 < u := lt_of_le_of_lt (h.elim (fun e => e.1.ge) (fun e => e.1.le)) hu'
    rw [(dG hn' v hp).deriv]
    apply mul_neg_of_pos_of_neg (mul_pos (gpos hn' _ _) hp)
    rcases h with ⟨rfl,hv⟩|⟨ht,rfl⟩
    · exact sub_neg.mpr ((below hn hp).trans_le hv)
    · exact sub_neg.mpr (decreasing hn ht hp hu')

lemma radial_max {n : ℕ} (hn : 4 ≤ n) {v t : ℝ} (h : PeakRadius n v t)
    {u : ℝ} (hu : 0 ≤ u) : G n v u ≤ G n v t := by
  rcases le_total u t with he|he
  · exact (sides hn h).1.monotoneOn ⟨hu,he⟩ ⟨hu.trans he,le_rfl⟩ he
  · exact (sides hn h).2.antitoneOn left_mem_Ici he he

lemma radial_necessary {n : ℕ} (hn : 4 ≤ n) {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hl : IsLocalMax (G n v) t) : PeakRadius n v t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    left
    refine ⟨rfl,le_of_not_gt fun hc => ?_⟩
    obtain ⟨u,hu,hr⟩ := root hn hv hc
    have hm := (sides hn (Or.inr ⟨hu,hr⟩ : PeakRadius n v u)).1
    have hloc : ∀ᶠ x in 𝓝[>] (0:ℝ), G n v x ≤ G n v 0 :=
      (show ∀ᶠ x in 𝓝 (0:ℝ), G n v x ≤ G n v 0 from hl).filter_mono nhdsWithin_le_nhds
    obtain ⟨x,hx,hlx,hxu⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
      (hloc.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)))).exists
    exact not_le_of_gt (hm ⟨le_rfl,hu.le⟩ ⟨le_of_lt hx,hxu.le⟩ hx) hlx
  · have hz := hl.hasDerivAt_eq_zero (dG (by omega : 0 < n) v he)
    exact Or.inr ⟨he,sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_pos (gpos (by omega : 0 < n) v t) he).ne')⟩


/-- Equal-weight Gaussian density with a positive scale factor removed. -/
def density (n : ℕ) (v : ℝ) (x : ℝ × ℝ) :=
  ∑ j ∈ Finset.range n, exp ((1 - ((x.1 - cos (j * step n))^2 +
    (x.2 + sin (j * step n))^2)) / (2*v))

def pt (v t a : ℝ) : ℝ × ℝ := (v*t*cos a,v*t*sin a)

lemma polar {v : ℝ} (hv : 0 < v) (n : ℕ) (t a : ℝ) :
    density n v (pt v t a) = exp (-v*t^2/2) * Z n t a := by
  unfold density Z
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← exp_add,cos_add]
  congr 1
  dsimp only [pt]
  field_simp
  nlinarith only [sin_sq_add_cos_sq (j*step n),
    congrArg (fun y : ℝ => v^2*t^2*y) (sin_sq_add_cos_sq a)]

lemma ray {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 0 < n) (t : ℝ) (j : ℕ) :
    density n v (pt v t (j*step n)) = G n v t := by
  rw [polar hv, (periodZ hn t).nat_mul_eq j]
  simp [G,M,Z]

lemma chart {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 0 < n) (x : ℝ × ℝ) :
    ∃ (t a : ℝ) (j : ℕ), 0 ≤ t ∧ 0 ≤ a ∧ a < step n ∧ j < n ∧
      x = pt v t (a+j*step n) := by
  let z : ℂ := ⟨x.1,x.2⟩
  by_cases hz : z = 0
  · refine ⟨0,0,0,le_rfl,le_rfl,step_pos hn,hn,?_⟩
    have h1 : x.1 = 0 := congrArg Complex.re hz
    have h2 : x.2 = 0 := congrArg Complex.im hz
    exact Prod.ext (by simp [pt,h1]) (by simp [pt,h2])
  let a := if 0 ≤ z.arg then z.arg else z.arg + 2*π
  have ha : 0 ≤ a ∧ a < 2*π ∧ cos a = cos z.arg ∧ sin a = sin z.arg := by
    dsimp [a]
    split
    next h => exact ⟨h,by linarith [Complex.arg_le_pi z,pi_pos],rfl,rfl⟩
    next h => exact ⟨by linarith [Complex.neg_pi_lt_arg z,pi_pos],by linarith,
      cos_add_two_pi _,sin_add_two_pi _⟩
  have hp := step_pos hn
  let j := ⌊a / step n⌋₊
  have hu := div_nonneg ha.1 hp.le
  have hj : j < n := (Nat.floor_lt hu).mpr ((div_lt_iff₀ hp).mpr ((turn hn).symm ▸ ha.2.1))
  refine ⟨‖z‖/v,a-j*step n,j,by positivity,sub_nonneg.mpr ((le_div_iff₀ hp).mp
    (Nat.floor_le hu)),?_,hj,?_⟩
  · have h : a < ((j:ℝ)+1)*step n := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    linarith
  · rw [sub_add_cancel]
    unfold pt
    rw [ha.2.2.1,ha.2.2.2,Complex.cos_arg hz,Complex.sin_arg]
    have hpz := norm_pos_iff.mpr hz
    apply Prod.ext
    · change z.re = v * (‖z‖/v) * (z.re / ‖z‖)
      field_simp
    · change z.im = v * (‖z‖/v) * (z.im / ‖z‖)
      field_simp

lemma angular_max {n : ℕ} (hn : 0 < n) {t a : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : a < step n) (j : ℕ) : Z n t (a+j*step n) ≤ Z n t 0 := by
  rw [(periodZ hn t).nat_mul j a]
  rcases ht.eq_or_lt with he|he
  · subst t; simp [Z]
  rcases le_total a (step n/2) with h|h
  · exact (sector hn he).1.antitoneOn ⟨le_rfl,ha.trans h⟩ ⟨ha,h⟩ ha
  · have hi := (sector hn he).2 ⟨h,hb.le⟩ ⟨h.trans hb.le,le_rfl⟩ hb
    rw [(periodZ hn t).eq] at hi
    exact hi.le

lemma on_axis {n : ℕ} (hn : 0 < n) {v t a : ℝ} (hv : 0 < v) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : a < step n) (j : ℕ)
    (h : IsLocalMax (density n v) (pt v t (a+j*step n))) : a = 0 := by
  let f := fun b : ℝ => pt v t (b+j*step n)
  have cf : Continuous f := by
    unfold f pt
    exact (continuous_const.mul (continuous_cos.comp (continuous_id.add continuous_const))).prodMk
      (continuous_const.mul (continuous_sin.comp (continuous_id.add continuous_const)))
  have hm : ∀ᶠ b in 𝓝 a, Z n t b ≤ Z n t a := by
    have h' : ∀ᶠ b in 𝓝 a, density n v (f b) ≤ density n v (f a) := IsLocalMax.comp_continuous (g := f) (b := a) h
      (show ContinuousAt f a from cf.continuousAt)
    filter_upwards [h'] with b hba
    unfold f at hba
    rw [polar hv,polar hv,(periodZ hn t).nat_mul j b,(periodZ hn t).nat_mul j a] at hba
    exact le_of_mul_le_mul_left hba (exp_pos _)
  apply Classical.byContradiction
  intro hne
  have ha' := lt_of_le_of_ne ha (Ne.symm hne)
  rcases le_total a (step n/2) with hh|hh
  · obtain ⟨b,hb',hl,hh'⟩ := ((eventually_mem_nhdsWithin (a := a) (s := Iio a)).and
      ((hm.and (lt_mem_nhds ha')).filter_mono nhdsWithin_le_nhds)).exists
    have hlb : b < a := hb'
    exact not_le_of_gt ((sector hn ht).1 ⟨hh'.le,hlb.le.trans hh⟩ ⟨ha,hh⟩ hlb) hl
  · obtain ⟨b,hb',hl,hh'⟩ := ((eventually_mem_nhdsWithin (a := a) (s := Ioi a)).and
      ((hm.and (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds)).exists
    have hlb : a < b := hb'
    exact not_le_of_gt ((sector hn ht).2 ⟨hh,hb.le⟩ ⟨hh.trans hlb.le,hh'.le⟩ hlb) hl


/-- Every local maximum lies on a vertex ray at a peak radius.
The converse uses global comparison in angle and radius. -/
theorem characterize {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv : 0 < v) (x : ℝ × ℝ) :
    IsLocalMax (density n v) x ↔
      ∃ t : ℝ, PeakRadius n v t ∧ ∃ j : ℕ, j < n ∧ x = pt v t (j*step n) := by
  have hn' : 0 < n := by omega
  constructor
  · intro h
    obtain ⟨t,a,j,ht,ha,hb,hj,rfl⟩ := chart hv hn' x
    have hpt : pt v t (a+j*step n) = pt v t (j*step n) := by
      rcases ht.eq_or_lt with he|he
      · simp [← he,pt]
      · rw [on_axis hn' hv he ha hb j h,zero_add]
    refine ⟨t,radial_necessary hn hv ht ?_,j,hj,hpt⟩
    rw [hpt] at h
    let f := fun s => pt v s (j*step n)
    have c : Continuous f := by
      unfold f pt
      exact ((continuous_const.mul continuous_id).mul continuous_const).prodMk
        ((continuous_const.mul continuous_id).mul continuous_const)
    have e : density n v ∘ f = G n v := funext fun s => ray hv hn' s j
    rw [← e]
    exact IsLocalMax.comp_continuous (g := f) (b := t) h c.continuousAt
  · rintro ⟨t,h,j,_,rfl⟩
    apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
    intro y _
    obtain ⟨u,a,k,hu,ha,hb,_,rfl⟩ := chart hv hn' y
    change density n v (pt v u (a+k*step n)) ≤ density n v (pt v t (j*step n))
    rw [ray hv hn' t j,polar hv]
    apply le_trans _ (radial_max hn h hu)
    have he : M n 0 u = Z n u 0 := by simp [M,Z]
    rw [G,he]
    exact mul_le_mul_of_nonneg_left (angular_max hn' hu ha hb k) (exp_pos _).le

lemma vertices_injective {n : ℕ} (hn : 0 < n) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    Function.Injective (fun j : Fin n => pt v t (j.val * step n)) := by
  intro i j h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [pt] at h1 h2
  have cp := mul_left_cancel₀ (mul_pos hv ht).ne' h1
  have sp := mul_left_cancel₀ (mul_pos hv ht).ne' h2
  have a := step_pos hn
  have b (k : Fin n) : 0 ≤ (k.val:ℝ)*step n ∧ (k.val:ℝ)*step n < 2*π :=
    ⟨by positivity,(mul_lt_mul_of_pos_right (Nat.cast_lt.mpr k.isLt) a).trans_eq (turn hn)⟩
  have hcos : cos (i.val*step n - j.val*step n) = 1 := by
    rw [cos_sub,cp,sp]
    nlinarith [sin_sq_add_cos_sq (j.val*step n)]
  have he := (cos_eq_one_iff_of_lt_of_lt (by linarith [(b i).1,(b j).2])
    (by linarith [(b i).2,(b j).1])).mp hcos
  exact Fin.ext (Nat.cast_injective (R := ℝ) (mul_right_cancel₀ a.ne' (sub_eq_zero.mp he)))

/-- The center is the unique mode, including at the threshold. -/
theorem warm {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv : 1/2 ≤ v) (x : ℝ × ℝ) :
    IsLocalMax (density n v) x ↔ x = 0 := by
  rw [characterize hn (by linarith : 0 < v)]
  constructor
  · rintro ⟨t,ht,j,_,rfl⟩
    rcases ht with ⟨rfl,_⟩|⟨hp,he⟩
    · simp [pt]
    · linarith [below hn hp]
  · rintro rfl
    exact ⟨0,Or.inl ⟨rfl,hv⟩,0,by omega,by simp [pt]⟩

/-- Below threshold there is one orbit of n distinct modes. -/
theorem cold {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (hv : 0 < v) (hc : v < 1/2) :
    ∃ t : ℝ, 0 < t ∧ ratio n t = v ∧
      Function.Injective (fun j : Fin n => pt v t (j.val * step n)) ∧
      ¬ IsLocalMax (density n v) 0 ∧
      ∀ x, IsLocalMax (density n v) x ↔ ∃ j : Fin n, x = pt v t (j.val * step n) := by
  obtain ⟨t,ht,he⟩ := root hn hv hc
  have hs : ∀ x, IsLocalMax (density n v) x ↔ ∃ j : Fin n, x = pt v t (j.val * step n) := by
    intro x
    rw [characterize hn hv]
    constructor
    · rintro ⟨u,hu,j,hj,rfl⟩
      rcases hu with ⟨_,ha⟩|⟨hp,hr⟩
      · exact (not_le_of_gt hc ha).elim
      have eu : u = t := (decreasing hn).injOn hp ht (hr.trans he.symm)
      exact ⟨⟨j,hj⟩,by rw [eu]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨t,Or.inr ⟨ht,he⟩,j.val,j.isLt,rfl⟩
  refine ⟨t,ht,he,vertices_injective (by omega) hv ht,?_,hs⟩
  rw [hs]
  rintro ⟨j,hj⟩
  have h1 := congrArg Prod.fst hj
  have h2 := congrArg Prod.snd hj
  simp only [Prod.fst_zero,Prod.snd_zero,pt] at h1 h2
  have cp := (mul_eq_zero.mp h1.symm).resolve_left (mul_pos hv ht).ne'
  have sp := (mul_eq_zero.mp h2.symm).resolve_left (mul_pos hv ht).ne'
  have h := sin_sq_add_cos_sq (j.val*step n)
  rw [cp,sp] at h
  norm_num at h

#print axioms characterize
#print axioms warm
#print axioms cold


lemma mean_lt_one {n : ℕ} (hn : 4 ≤ n) (t : ℝ) : mean n t < 1 := by
  have hp := step_pos (by omega : 0 < n)
  have h2 : step n < 2 * π := by
    have := mul_lt_mul_of_pos_right (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n)) hp
    rw [one_mul,turn (by omega : 0 < n)] at this
    exact this
  have hcos : cos (step n) < 1 := lt_of_le_of_ne (cos_le_one _) fun he =>
    hp.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h2).mp he)
  unfold mean
  rw [div_lt_iff₀ (Mpos (by omega : 0 < n) _),one_mul]
  unfold M
  simp only [pow_zero,pow_one]
  apply sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (cos_le_one _) (exp_pos _).le
  · refine ⟨1,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_one,one_mul]
    exact mul_lt_mul_of_pos_right hcos (exp_pos _)

lemma mean_strict {n : ℕ} (hn : 4 ≤ n) : StrictMono (mean n) := by
  have hn' : 0 < n := by omega
  apply strictMono_of_deriv_pos
  intro t
  have hp := Mpos hn' t
  have h := mean_lt_one hn t
  have hs : 0 < M n 2 t - 2 * mean n t * M n 1 t + mean n t ^ 2 * M n 0 t := by
    unfold M
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    have ident (c : ℝ) :
        c^2*exp (t*c) - 2*mean n t*(c^1*exp (t*c)) + mean n t^2*(c^0*exp (t*c)) =
          (c-mean n t)^2*exp (t*c) := by ring
    simp only [ident]
    apply sum_pos'
    · intro i _
      exact mul_nonneg (sq_nonneg _) (exp_pos _).le
    · refine ⟨0,mem_range.mpr hn',?_⟩
      simp only [Nat.cast_zero,zero_mul,cos_zero]
      exact mul_pos (pow_pos (sub_pos.mpr h) _) (exp_pos _)
  rw [(dmean hn' t).deriv]
  apply div_pos _ (by positivity)
  have eq : M n 2 t * M n 0 t - M n 1 t * M n 1 t =
      (M n 2 t - 2 * mean n t * M n 1 t + mean n t ^ 2 * M n 0 t) * M n 0 t := by
    unfold mean
    field_simp
    ring
  rw [eq]
  exact mul_pos hs hp

theorem radius_strict {n : ℕ} (hn : 4 ≤ n) {v w s t : ℝ} (hvw : v < w)
    (hs : 0 < s) (ht : 0 < t) (hv : ratio n s = v) (hw : ratio n t = w) :
    w*t < v*s ∧ v*s < 1 := by
  have hst : t < s := by
    by_contra! h
    have hle := (decreasing hn).antitoneOn hs ht h
    rw [hv,hw] at hle
    exact not_le_of_gt hvw hle
  subst v
  subst w
  unfold ratio
  rw [div_mul_cancel₀ _ ht.ne',div_mul_cancel₀ _ hs.ne']
  exact ⟨mean_strict hn hst,mean_lt_one hn s⟩

#print axioms radius_strict
end Polygon
