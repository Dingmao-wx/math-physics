import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Two positive sources on a circle. The kernel is normalized at the antipode.
The main results are phase, finite_positive, separation, balance and expansion.
-/
noncomputable section


open Real Set Filter Topology
namespace Heat

def pole (t : ℝ) (n : ℕ) := cosh ((2 * n + 1) * t)
def w (t z : ℝ) (n : ℕ) := 1 / (pole t n + z)
def S (t z : ℝ) := ∑' n, w t z n
def P (t z : ℝ) := ∑' n, w t z n ^ 2
def B (t z : ℝ) := S t z - P t z / S t z

variable {t u z y : ℝ}

lemma pole_gt (ht : 0 < t) (n : ℕ) : 1 < pole t n :=
  one_lt_cosh.mpr (ne_of_gt (by positivity))

lemma pole_le (ht : 0 < t) (n : ℕ) : pole t 0 ≤ pole t n := by
  unfold pole
  rw [cosh_le_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma pole_lt (ht : 0 < t) (h : t < u) (n : ℕ) : pole t n < pole u n := by
  have hu := ht.trans h
  unfold pole
  rw [cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  exact mul_lt_mul_of_pos_left h (by positivity)

lemma den (ht : 0 < t) (hz : -1 ≤ z) (n : ℕ) : 0 < pole t n + z := by
  linarith [pole_gt ht n]

lemma wp (ht : 0 < t) (hz : -1 ≤ z) (n : ℕ) : 0 < w t z n :=
  one_div_pos.mpr (den ht hz n)

lemma wmax (ht : 0 < t) (hz : -1 ≤ z) (n : ℕ) : w t z n ≤ w t z 0 :=
  one_div_le_one_div_of_le (den ht hz 0) (add_le_add_right (pole_le ht n) _)

lemma ws (ht : 0 < t) (hz : -1 ≤ z) : Summable (w t z) := by
  have hc : 0 < cosh t - 1 := sub_pos.mpr (one_lt_cosh.mpr ht.ne')
  apply Summable.of_nonneg_of_le (fun n => (wp ht hz n).le) _
    ((Real.summable_exp_nat_mul_iff.mpr (show -2*t < 0 by linarith)).mul_left
      (2 / (cosh t - 1)))
  intro n
  have hn : 0 ≤ 2 * (n : ℝ) * t := by positivity
  have hh : (cosh t - 1) * exp (2*n*t) ≤ 2 * (pole t n + z) := by
    unfold pole
    rw [add_mul, one_mul, cosh_add]
    have h1 := Real.one_le_cosh (2*n*t)
    have h2 : exp (2*n*t) ≤ 2 * cosh (2*n*t) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(2*n*t))]
    nlinarith [mul_nonneg (sinh_nonneg_iff.mpr hn) (sinh_nonneg_iff.mpr ht.le)]
  rw [show (n : ℝ) * (-2*t) = -(2*n*t) by ring, Real.exp_neg]
  unfold w
  have := den ht hz n
  rw [← div_eq_mul_inv]
  rw [le_div_iff₀ (exp_pos _), div_mul_eq_mul_div, div_le_div_iff₀ this hc]
  linarith

lemma ps (ht : 0 < t) (hz : -1 ≤ z) : Summable (fun n => w t z n ^ 2) := by
  apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ ((ws ht hz).mul_left (w t z 0))
  intro n
  rw [sq]
  exact mul_le_mul_of_nonneg_right (wmax ht hz n) (wp ht hz n).le

lemma sp (ht : 0 < t) (hz : -1 ≤ z) : 0 < S t z :=
  (ws ht hz).tsum_pos (fun n => (wp ht hz n).le) 0 (wp ht hz 0)

lemma top_lt (ht : 0 < t) (hz : -1 ≤ z) : w t z 0 < S t z := by
  have h := (ws ht hz).sum_le_tsum (s := {0,1}) (fun n _ => (wp ht hz n).le)
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (wp ht hz 1)) h

lemma BP (ht : 0 < t) (hz : -1 ≤ z) : S t z - w t z 0 ≤ B t z := by
  apply sub_le_sub_left
  apply (div_le_iff₀ (sp ht hz)).mpr
  unfold P S
  rw [← tsum_mul_left]
  apply (ps ht hz).tsum_le_tsum _ ((ws ht hz).mul_left _)
  intro n
  rw [sq]
  exact mul_le_mul_of_nonneg_right (wmax ht hz n) (wp ht hz n).le

lemma bp (ht : 0 < t) (hz : -1 ≤ z) : 0 < B t z :=
  (sub_pos.mpr (top_lt ht hz)).trans_le (BP ht hz)

end Heat

open Real Set Filter Topology
namespace Heat
variable {t u z y : ℝ}

/-! ## Time and spatial comparisons for the logarithmic derivative -/
lemma B_strict (ht : 0 < t) (hu : 0 < u) (hz : -1 ≤ z) (hy : -1 ≤ y)
    (h : ∀ n, w t z n < w u y n) : B t z < B u y := by
  have hx := sp ht hz
  have hv := sp hu hy
  have hd : S t z < S u y := (ws ht hz).tsum_lt_tsum (fun i => (h i).le) (h 0) (ws hu hy)
  have he : w t z 0 ^ 2 ≤ P t z :=
    (ps ht hz).le_tsum 0 (fun i _ => sq_nonneg _)
  have hm : 2 * w t z 0 < S t z + P t z / S t z := by
    rw [add_comm (S t z), ← sub_lt_iff_lt_add, lt_div_iff₀ hx]
    nlinarith [sq_pos_of_pos (sub_pos.mpr (top_lt ht hz))]
  have hs := (ws hu hy).sub (ws ht hz)
  have hd0 : w u y 0 - w t z 0 ≤ S u y - S t z := by
    unfold S
    rw [← (ws hu hy).tsum_sub (ws ht hz)]
    exact hs.le_tsum 0 (fun n _ => (sub_pos.mpr (h n)).le)
  have hcap : P u y - P t z ≤ (w u y 0 + w t z 0) * (S u y - S t z) := by
    unfold S P
    rw [← (ps hu hy).tsum_sub (ps ht hz), ← (ws hu hy).tsum_sub (ws ht hz),
        ← tsum_mul_left]
    apply ((ps hu hy).sub (ps ht hz)).tsum_le_tsum _ (hs.mul_left _)
    intro n
    rw [sq_sub_sq]
    exact mul_le_mul_of_nonneg_right (add_le_add (wmax hu hy n) (wmax ht hz n))
      (sub_pos.mpr (h n)).le
  have hlt := hcap.trans_lt (mul_lt_mul_of_pos_right
    (show w u y 0 + w t z 0 < S u y + P t z / S t z by linarith) (sub_pos.mpr hd))
  unfold B
  rw [lt_sub_comm, div_lt_iff₀ hv]
  nlinarith [div_mul_cancel₀ (P t z) hx.ne']

lemma B_time (ht : 0 < t) (hz : -1 ≤ z) (h : t < u) : B u z < B t z :=
  B_strict (ht.trans h) ht hz hz fun n =>
    one_div_lt_one_div_of_lt (den ht hz n) (add_lt_add_right (pole_lt ht h n) _)

lemma B_space (ht : 0 < t) (hz : -1 ≤ z) (h : z < y) : B t y < B t z :=
  B_strict ht ht (hz.trans h.le) hz fun n =>
    one_div_lt_one_div_of_lt (den ht hz n) (add_lt_add_left h _)

end Heat

open Real Set Filter Topology
namespace Heat
variable {t u z y : ℝ}

/-- Log of the Jacobi product normalized at the antipode. -/
def A (t z : ℝ) : ℝ := ∑' n, (log (pole t n + z) - log (pole t n + -1))
def F (t z : ℝ) := exp (A t z)
def H (t z : ℝ) := F t z * S t z
def K (t x : ℝ) := F t (cos x)
def g (t x : ℝ) := sin x * H t (cos x)
def J (t z : ℝ) := log (H t z)
def leftBd (t : ℝ) := (-1 - pole t 0) / 2

lemma left_lt (ht : 0 < t) (hz : -1 ≤ z) : leftBd t < z := by
  unfold leftBd
  linarith [pole_gt ht 0]

lemma den_b (ht : 0 < t) (hz : leftBd t < z) (n : ℕ) :
    0 < pole t n + z ∧ w t z n ≤ 2 * w t (-1) n := by
  unfold leftBd at hz
  have h := den ht (le_refl (-1)) n
  have h' := pole_le ht n
  have d : 0 < pole t n + z := by linarith
  refine ⟨d, ?_⟩
  unfold w
  rw [← mul_div_assoc, div_le_div_iff₀ d h]
  linarith

lemma dA (ht : 0 < t) (hz : -1 ≤ z) : HasDerivAt (A t) (S t z) z := by
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n v => log (pole t n + v) - log (pole t n + -1))
    (g' := fun n v => w t v n)
    ((ws ht (le_refl (-1))).mul_left 2) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (left_lt ht (le_refl (-1))) ?_ (left_lt ht hz)
  · intro n v hv
    exact (((hasDerivAt_id' v).const_add (pole t n)).log
      (den_b ht hv n).1.ne').sub_const _
  · intro n v hv
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < w t v n from one_div_pos.mpr (den_b ht hv n).1)]
    exact (den_b ht hv n).2
  · simp only [sub_self]; exact summable_zero

lemma dS (ht : 0 < t) (hz : -1 ≤ z) : HasDerivAt (S t) (-P t z) z := by
  unfold P
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n v => w t v n) (g' := fun n v => -w t v n ^ 2)
    ((ps ht (le_refl (-1))).mul_left 4) isOpen_Ioi isPreconnected_Ioi ?_ ?_
    (left_lt ht (le_refl (-1))) (ws ht le_rfl) (left_lt ht hz)
  · intro n v hv
    simp only [w, one_div]
    convert ((hasDerivAt_id' v).const_add (pole t n)).inv (den_b ht hv n).1.ne' using 1
    simp [div_eq_mul_inv]
  · intro n v hv
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h : 0 < w t v n := one_div_pos.mpr (den_b ht hv n).1
    nlinarith [sq_le_sq' (show -(2 * w t (-1) n) ≤ w t v n by
      linarith [(den_b ht hv n).2]) (den_b ht hv n).2]

lemma hp (ht : 0 < t) (hz : -1 ≤ z) : 0 < H t z := mul_pos (exp_pos _) (sp ht hz)

lemma dF (ht : 0 < t) (hz : -1 ≤ z) : HasDerivAt (F t) (H t z) z :=
  (dA ht hz).exp

lemma dK (ht : 0 < t) (x : ℝ) : HasDerivAt (K t) (-g t x) x := by
  convert (dF ht (neg_one_le_cos x)).comp x (hasDerivAt_cos x) using 1
  unfold g
  ring

lemma dJ (ht : 0 < t) (hz : -1 ≤ z) : HasDerivAt (J t) (B t z) z := by
  have hs := sp ht hz
  have hf : 0 < F t z := exp_pos _
  convert ((dF ht hz).mul (dS ht hz)).log (hp ht hz).ne' using 1
  unfold H B
  field_simp
  ring

lemma J_mono (ht : 0 < t) : StrictMonoOn (J t) (Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun z hz => (dJ ht hz).continuousAt.continuousWithinAt
  · intro z hz
    have h : -1 ≤ z := interior_subset hz
    rw [(dJ ht h).deriv]
    exact bp ht h

lemma gap_time (ht : 0 < t) (htu : t < u) (hz : -1 ≤ z) (h : z < y) :
    J u y - J u z < J t y - J t z := by
  have hu := ht.trans htu
  have hd (v : ℝ) (hv : -1 ≤ v) := (dJ ht hv).sub (dJ hu hv)
  have hmono : StrictMonoOn (fun v => J t v - J u v) (Ici (-1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun v hv => (hd v hv).continuousAt.continuousWithinAt
    · intro v hv
      have h' : -1 ≤ v := interior_subset hv
      rw [(hd v h').deriv]
      exact sub_pos.mpr (B_time ht h' htu)
  linarith [show J t z - J u z < J t y - J u y from hmono hz (hz.trans h.le) h]

end Heat

open Real Set Filter Topology Polynomial
namespace Heat

/-! ## Finite products and real roots of their derivatives -/
def prodP (s : Multiset ℝ) : ℝ[X] := (s.map fun r => X - C r).prod
def recip (s : Multiset ℝ) (x : ℝ) := (s.map fun r => 1 / (x - r)).sum
def recip2 (s : Multiset ℝ) (x : ℝ) := (s.map fun r => (1 / (x - r)) ^ 2).sum
def below (s : Multiset ℝ) (x : ℝ) := ∀ r ∈ s, r < x

lemma prod_diff (s : Multiset ℝ) (x : ℝ) (h : below s x) :
    (prodP s).derivative.eval x = (prodP s).eval x * recip s x := by
  induction s using Multiset.induction_on with
  | empty => simp [prodP, recip]
  | @cons r s ih =>
    have hr : 0 < x - r := sub_pos.mpr (h r (by simp))
    have hs : below s x := fun a ha => h a (by simp [ha])
    rw [show prodP (r ::ₘ s) = (X - C r) * prodP s by simp [prodP],
      show recip (r ::ₘ s) x = 1 / (x-r) + recip s x by simp [recip]]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, ih hs]
    field_simp [hr.ne']
    ring

lemma recip_diff (s : Multiset ℝ) (x : ℝ) (h : below s x) :
    HasDerivAt (recip s) (-recip2 s x) x := by
  induction s using Multiset.induction_on with
  | empty => simpa [recip,recip2] using (hasDerivAt_const x (0 : ℝ))
  | @cons r s ih =>
    have hr : 0 < x - r := sub_pos.mpr (h r (by simp))
    have hs : below s x := fun a ha => h a (by simp [ha])
    have hh : HasDerivAt (fun v => 1 / (v-r)) (-(1/(x-r))^2) x := by
      simp only [one_div]
      convert ((hasDerivAt_id' x).sub_const r).inv hr.ne' using 1
      simp [div_eq_mul_inv]
    convert hh.add (ih hs) using 1
    · ext v
      simp [recip]
    · simp [recip2, neg_add, add_comm]

lemma prod_nz (s : Multiset ℝ) (x : ℝ) (h : below s x) : (prodP s).eval x ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [prodP]
  | @cons r s ih =>
    rw [show prodP (r ::ₘ s) = (X - C r) * prodP s by simp [prodP],
        eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_pos.mpr (h r (by simp))).ne' (ih (fun a ha => h a (by simp [ha])))

lemma recip_pos (s : Multiset ℝ) (x : ℝ) (h : below s x) (hs : s ≠ 0) : 0 < recip s x := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons r s ih =>
    have hr := one_div_pos.mpr (sub_pos.mpr (h r (by simp)))
    rw [show recip (r ::ₘ s) x = 1 / (x-r) + recip s x by simp [recip]]
    by_cases h0 : s = 0
    · simpa [h0,recip] using hr
    exact add_pos hr (ih (fun a ha => h a (by simp [ha])) h0)

lemma interlace (s : Multiset ℝ) (hs : s ≠ 0) (h : below s (-1)) :
    below (prodP s).derivative.roots (-1) := by
  intro r hr
  by_contra! hl
  have hh : below s r := fun v hv => (h v hv).trans_le hl
  have he := Polynomial.isRoot_of_mem_roots hr
  rw [IsRoot, prod_diff s r hh] at he
  exact mul_ne_zero (prod_nz s r hh) (recip_pos s r hh hs).ne' he

lemma split_diff (s : Multiset ℝ) :
    (prodP s).derivative = C (prodP s).derivative.leadingCoeff *
      prodP (prodP s).derivative.roots := by
  apply Eq.symm
  apply C_leadingCoeff_mul_prod_multiset_X_sub_C
  apply le_antisymm (card_roots' _)
  have h := (prodP s).card_roots_le_derivative
  have hd := natDegree_derivative_le (prodP s)
  rw [prodP, roots_multiset_prod_X_sub_C] at h
  rw [prodP, natDegree_multiset_prod_X_sub_C_eq_card] at hd
  unfold prodP
  omega

end Heat

namespace Heat

lemma as_recip (s : Multiset ℝ) (hs : s ≠ 0) (h : below s (-1)) (x : ℝ) (hx : -1 ≤ x) :
    recip s x - recip2 s x / recip s x = recip (prodP s).derivative.roots x := by
  have hh : below s x := fun v hv => (h v hv).trans_le hx
  have hh' : below (prodP s).derivative.roots x :=
    fun v hv => (interlace s hs h v hv).trans_le hx
  have ev : ∀ᶠ y in 𝓝 x, (prodP s).derivative.eval y = (prodP s).eval y * recip s y := by
    have hh0 : ∀ᶠ y in 𝓝 x, ∀ r ∈ s.toFinset, r < y := by
      rw [Filter.eventually_all_finset s.toFinset]
      exact fun r hr => lt_mem_nhds (hh r (Multiset.mem_toFinset.mp hr))
    filter_upwards [hh0] with y hy
    exact prod_diff s y (fun r hr => hy r (Multiset.mem_toFinset.mpr hr))
  have hd := (((prodP s).hasDerivAt x).mul (recip_diff s x hh)).congr_of_eventuallyEq
    (show (fun v => (prodP s).derivative.eval v) =ᶠ[𝓝 x]
      (fun v => (prodP s).eval v * recip s v) from ev)
  have he := hd.unique ((prodP s).derivative.hasDerivAt x)
  have h2 : (prodP s).derivative.derivative.eval x =
      (prodP s).derivative.eval x * recip (prodP s).derivative.roots x := by
    have hf := split_diff s
    generalize ha : (prodP s).derivative = a at hh' hf ⊢
    calc
      _ = (C a.leadingCoeff * prodP a.roots).derivative.eval x := by rw [← hf]
      _ = (C a.leadingCoeff * prodP a.roots).eval x * recip a.roots x := by
        rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_mul,
          prod_diff _ _ hh', mul_assoc]
      _ = _ := by rw [← hf]
  rw [h2, prod_diff s x hh] at he
  have hr := recip_pos s x hh hs
  have hn := prod_nz s x hh
  field_simp [hr.ne']
  apply mul_left_cancel₀ hn
  linarith

end Heat


open Real Set Filter Topology
namespace Heat

/-! ## Passage to the limit and the short arc inequality -/
def sec (t : ℝ) (n : ℕ) := (Finset.range (n+1)).val.map (fun i => -pole t i)

lemma sec_ok {t : ℝ} (ht : 0 < t) (n : ℕ) : below (sec t n) (-1) := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
  exact neg_lt_neg (pole_gt ht i)

lemma sec_ne (t : ℝ) (n : ℕ) : sec t n ≠ 0 := by
  simp [sec]

lemma sec_limit {t z : ℝ} (ht : 0 < t) (hz : -1 ≤ z) :
    Tendsto (fun n => recip (prodP (sec t n)).derivative.roots z) atTop (𝓝 (B t z)) := by
  have hs : Tendsto (fun n => recip (sec t n) z) atTop (𝓝 (S t z)) := by
    have h := (ws ht hz).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa [S, recip, sec, Function.comp_def, Finset.sum, w, add_comm] using h
  have hp' : Tendsto (fun n => recip2 (sec t n) z) atTop (𝓝 (P t z)) := by
    have h := (ps ht hz).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa [P, recip2, sec, Function.comp_def, Finset.sum, w, add_comm] using h
  exact (hs.sub (hp'.div hs (sp ht hz).ne')).congr'
    (Eventually.of_forall fun n => as_recip _ (sec_ne t n) (sec_ok ht n) z hz)

def W (b : ℝ → ℝ) (m d : ℝ) :=
  sin (m-d) * sin (m+d) *
    (sin (m-d) * b (cos (m-d)) + sin (m+d) * b (cos (m+d)))

def rat (c u x : ℝ) :=
  (x-u) * (c*x+u) / ((x-u)^2 + 2*u*(c+1)*(x-u) + (2*u^2*(c+1) + (c^2-1)))

lemma rat_mono {c u x y : ℝ} (hc : 1 < c) (hu : 0 < u) (hx : u ≤ x) (hy : x ≤ y) :
    rat c u x ≤ rat c u y := by
  have hc' : 0 < c := by linarith
  have hv : 0 < c^2-1 := by nlinarith
  have h1 := sub_nonneg.mpr hx
  have h2 := sub_nonneg.mpr (hx.trans hy)
  have h3 : 0 < 2*c-1 := by linarith
  unfold rat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  have hh := sub_nonneg.mpr hy
  convert (show 0 ≤ (y-x) * ((2*u^2*(c+1)+(c^2-1)) *
      (u*(c+1)+c*((x-u)+(y-u))) + (x-u)*(y-u)*u*(c+1)*(2*c-1)) by positivity) using 1
  ring

lemma W_rat {m d c : ℝ} (hc : 1 < c) :
    W (fun z => 1 / (z - -c)) m d =
    (cos d + cos m) * (2 * sin m) * rat c (cos m) (cos d) := by
  have h1 : 0 < cos (m-d) - -c := by linarith [neg_one_le_cos (m-d)]
  have h2 : 0 < cos (m+d) - -c := by linarith [neg_one_le_cos (m+d)]
  have hs : sin (m-d) * sin (m+d) = (cos d - cos m) * (cos d + cos m) := by
    rw [sin_sub, sin_add]
    linear_combination cos d ^ 2 * (sin_sq_add_cos_sq m) - cos m ^ 2 * (sin_sq_add_cos_sq d)
  have hd : (cos d - cos m)^2 + 2*cos m*(c+1)*(cos d-cos m) +
      (2*cos m^2*(c+1)+(c^2-1)) = (cos (m-d) - -c) * (cos (m+d) - -c) := by
    rw [cos_sub, cos_add]
    linear_combination (sin d)^2 * (sin_sq_add_cos_sq m) + (1-cos m^2)*(sin_sq_add_cos_sq d)
  have hn : sin (m-d) * (cos (m+d) - -c) + sin (m+d) * (cos (m-d) - -c) =
      2 * sin m * (c * cos d + cos m) := by
    rw [sin_sub, sin_add, cos_sub, cos_add]
    linear_combination 2 * sin m * cos m * (sin_sq_add_cos_sq d)
  unfold W rat
  rw [hs, hd, mul_one_div, mul_one_div, div_add_div _ _ h1.ne' h2.ne']
  rw [mul_comm (cos (m-d) - -c) (sin (m+d)), hn]
  ring

end Heat

namespace Heat
variable {m d e t : ℝ}
lemma W_scaled (s : Multiset ℝ) (hs : below s (-1)) (hm : 0 < m) (hm' : m < π/2)
    (hd : 0 ≤ d) (he : e ≤ m) (hde : d < e) :
    W (recip s) m e * (cos d + cos m) ≤ W (recip s) m d * (cos e + cos m) := by
  have h1 := cos_pos_of_mem_Ioo (x := m) ⟨by linarith,hm'⟩
  have h2 := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have h3 := cos_lt_cos_of_nonneg_of_le_pi hd (by linarith : e ≤ π) hde
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ e) (by linarith : m ≤ π) he
  have h5 := h1.trans_le h4
  have h6 := h5.trans h3
  induction s using Multiset.induction_on with
  | empty => simp [W,recip]
  | @cons r s ih =>
    have hr : 1 < -r := by linarith [hs r (by simp)]
    have hr' (v : ℝ) : W (recip (r ::ₘ s)) m v =
        W (recip s) m v + (cos v + cos m) * (2 * sin m) * rat (-r) (cos m) (cos v) := by
      rw [← W_rat (m := m) (d := v) hr]
      simp only [W, recip, Multiset.map_cons, Multiset.sum_cons, neg_neg]
      ring
    rw [hr',hr',add_mul,add_mul (W (recip s) m d)]
    refine add_le_add (ih (fun x hx => hs x (by simp [hx]))) ?_
    convert mul_le_mul_of_nonneg_left (rat_mono hr h1 h4 h3.le)
      (show 0 ≤ (cos d + cos m) * (cos e + cos m) * (2 * sin m) by positivity) using 1 <;> ring

lemma W_limit (ht : 0 < t) (m d : ℝ) :
    Tendsto (fun n => W (recip (prodP (sec t n)).derivative.roots) m d)
      atTop (𝓝 (W (B t) m d)) :=
  (((sec_limit ht (neg_one_le_cos (m-d))).const_mul (sin (m-d))).add
    ((sec_limit ht (neg_one_le_cos (m+d))).const_mul (sin (m+d)))).const_mul _

lemma W_anti (ht : 0 < t) (hm : 0 < m) (hm' : m < π/2)
    (hd : 0 ≤ d) (he : e ≤ m) (hde : d < e) :
    W (B t) m e < W (B t) m d := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi hd (by linarith : e ≤ π) hde
  have h1 := cos_pos_of_mem_Ioo (x := m) ⟨by linarith,hm'⟩
  have h2 := cos_pos_of_mem_Ioo (x := d) ⟨by linarith,by linarith⟩
  have h3 : 0 < W (B t) m d := by
    have := sin_pos_of_pos_of_lt_pi (by linarith : 0 < m-d) (by linarith)
    have h' := sin_pos_of_pos_of_lt_pi (by linarith : 0 < m+d) (by linarith)
    have h4 := bp ht (neg_one_le_cos (m-d))
    have h5 := bp ht (neg_one_le_cos (m+d))
    unfold W
    positivity
  have h := le_of_tendsto_of_tendsto
    ((W_limit ht m e).mul_const (cos d + cos m))
    ((W_limit ht m d).mul_const (cos e + cos m))
    (Eventually.of_forall fun n => W_scaled _ (interlace _ (sec_ne t n) (sec_ok ht n))
      hm hm' hd he hde)
  exact lt_of_mul_lt_mul_right (h.trans_lt
    (mul_lt_mul_of_pos_left (add_lt_add_right hc _) h3)) (by positivity)

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m d e u x y z : ℝ}

/-! ## Crossing structure of the log ratio -/
def R (t m d : ℝ) := log (g t (m+d)) - log (g t (m-d))
def L (t x : ℝ) := cos x / sin x - sin x * B t (cos x)
def D (t m d : ℝ) := (sin (2*m) - W (B t) m d) / (sin (m-d) * sin (m+d))

lemma gp (ht : 0 < t) (hx : 0 < x) (hx' : x < π) : 0 < g t x :=
  mul_pos (sin_pos_of_pos_of_lt_pi hx hx') (hp ht (neg_one_le_cos x))

lemma logg (ht : 0 < t) (hx : 0 < x) (hx' : x < π) :
    log (g t x) = log (sin x) + J t (cos x) :=
  Real.log_mul (sin_pos_of_pos_of_lt_pi hx hx').ne' (hp ht (neg_one_le_cos x)).ne'

lemma dlogg (ht : 0 < t) (hx : 0 < x) (hx' : x < π) :
    HasDerivAt (fun v => log (g t v)) (L t x) x := by
  have h := ((hasDerivAt_sin x).log (sin_pos_of_pos_of_lt_pi hx hx').ne').add
    ((dJ ht (neg_one_le_cos x)).comp x (hasDerivAt_cos x))
  rw [show L t x = cos x / sin x + B t (cos x) * -sin x by unfold L; ring]
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx, gt_mem_nhds hx'] with v hv hv'
  exact logg ht hv hv'

lemma dR (ht : 0 < t) (hd : 0 ≤ d) (hd' : d < m) (ha : m+d < π) :
    HasDerivAt (R t m) (D t m d) d := by
  have hx : 0 < m-d := by linarith
  have hy : 0 < m+d := by linarith
  have hx' : m-d < π := by linarith
  have h1 := sin_pos_of_pos_of_lt_pi hx hx'
  have h2 := sin_pos_of_pos_of_lt_pi hy ha
  convert ((dlogg ht hy ha).comp d ((hasDerivAt_id' d).const_add m)).sub
    ((dlogg ht hx hx').comp d ((hasDerivAt_id' d).const_sub m)) using 1
  unfold L D W
  rw [show sin (2*m) = sin (m-d) * cos (m+d) + cos (m-d) * sin (m+d) by
    rw [← sin_add]; congr 1; ring]
  field_simp [h1.ne',h2.ne']
  ring

lemma R_time (ht : 0 < t) (htu : t < u) (hd : 0 < d) (hd' : d < m) (ha : m+d < π) :
    R t m d < R u m d := by
  have hu := ht.trans htu
  have hx : 0 < m-d := by linarith
  have hy : 0 < m+d := by linarith
  have hx' : m-d < π := by linarith
  have hc := cos_lt_cos_of_nonneg_of_le_pi hx.le ha.le (show m-d < m+d by linarith)
  unfold R
  rw [logg ht hx hx', logg ht hy ha, logg hu hx hx', logg hu hy ha]
  linarith [gap_time ht htu (neg_one_le_cos _) hc]

lemma R_slope (ht : 0 < t) (hx : 0 ≤ x) (hxy : x < y) (hy : y < m)
    (ha : m+y < π) :
    ∃ c ∈ Ioo x y, (sin (2*m) - W (B t) m c) * (y-x) =
      (R t m y - R t m x) * (sin (m-c)*sin (m+c)) := by
  have h (v : ℝ) (hv : v ∈ Icc x y) := dR (m := m) ht (hx.trans hv.1)
    (hv.2.trans_lt hy) (show m+v < π by linarith [hv.2])
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (R t m) (D t m) hxy
    (fun v hv => (h v hv).continuousAt.continuousWithinAt)
    (fun v hv => h v (Ioo_subset_Icc_self hv))
  have h1 := sin_pos_of_pos_of_lt_pi (show 0 < m-c by linarith [hc.2])
    (by linarith [hc.1])
  have h2 := sin_pos_of_pos_of_lt_pi (show 0 < m+c by linarith [hc.1]) (by linarith [hc.2])
  exact ⟨c,hc,(div_eq_div_iff (mul_pos h1 h2).ne' (sub_pos.mpr hxy).ne').mp he⟩

lemma R_turn (ht : 0 < t) (hm : m < π/2) (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
    (hz : z < m) (h : R t m x ≤ R t m y) : R t m y < R t m z := by
  obtain ⟨a,ha,ha'⟩ := R_slope ht hx hxy (by linarith : y < m) (by linarith)
  obtain ⟨b,hb,hb'⟩ := R_slope ht (hx.trans hxy.le) hyz hz (by linarith)
  have pos (v : ℝ) (hv : 0 ≤ v) (hv' : v < m) : 0 < sin (m-v) * sin (m+v) :=
    mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hp' := pos a (hx.trans ha.1.le) (by linarith [ha.2])
  have hq := pos b (by linarith [hb.1]) (by linarith [hb.2])
  have hw : W (B t) m a ≤ sin (2*m) := by
    by_contra! hh
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hh) (sub_pos.mpr hxy)).not_le
      (by rw [ha']; exact mul_nonneg (sub_nonneg.mpr h) hp'.le)
  have hw' := W_anti ht (by linarith : 0 < m) hm (hx.trans ha.1.le)
    (hb.2.le.trans hz.le) (ha.2.trans hb.1)
  have hh := mul_pos (sub_pos.mpr (hw'.trans_le hw)) (sub_pos.mpr hyz)
  rw [hb'] at hh
  exact sub_pos.mp (pos_of_mul_pos_left hh hq.le)

end Heat


open Real Set Filter Topology
namespace Heat
variable {t u x z : ℝ}

lemma wbound (hu : 0 < u) (ht : u < t) (hz : -1 ≤ z) (n : ℕ) :
    w t z n ≤ w u (-1) n :=
  one_div_le_one_div_of_le (den hu le_rfl n) (add_le_add (pole_lt hu ht n).le hz)

lemma Abound (hu : 0 < u) (ht : u < t) (hz : -1 ≤ z) (hz' : z ≤ 1) (n : ℕ) :
    ‖log (pole t n + z) - log (pole t n + -1)‖ ≤ 2 * w u (-1) n := by
  have h0 := hu.trans ht
  have h1 := den h0 hz n
  have h2 := den h0 (le_refl (-1)) n
  have h3 := wbound hu ht (le_refl (-1)) n
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
    (Real.log_le_log h2 (add_le_add_left hz _))), ← Real.log_div h1.ne' h2.ne']
  refine (log_le_sub_one_of_pos (div_pos h1 h2)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)))
  unfold w
  rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ h2, add_mul,
    div_mul_cancel₀ _ h2.ne']
  linarith

variable {α : Type*} {l : Filter α} {f k : α → ℝ}

lemma pole_lim (hf : Tendsto f l (𝓝 t)) (n : ℕ) :
    Tendsto (fun i => pole (f i) n) l (𝓝 (pole t n)) :=
  (continuous_cosh.tendsto _).comp (hf.const_mul _)

lemma w_lim (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hk : Tendsto k l (𝓝 x)) (n : ℕ) :
    Tendsto (fun i => w (f i) (cos (k i)) n) l (𝓝 (w t (cos x) n)) :=
  tendsto_const_nhds.div ((pole_lim hf n).add ((Real.continuous_cos.tendsto x).comp hk)) (den ht (neg_one_le_cos _) n).ne'

lemma S_lim (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hk : Tendsto k l (𝓝 x)) :
    Tendsto (fun i => S (f i) (cos (k i))) l (𝓝 (S t (cos x))) := by
  have h := half_pos ht
  apply tendsto_tsum_of_dominated_convergence (f := fun i n => w (f i) (cos (k i)) n)
    (ws h (le_refl (-1))) (w_lim ht hf hk)
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self ht))] with i hi
  intro n
  rw [Real.norm_eq_abs, abs_of_pos (wp (h.trans hi) (neg_one_le_cos _) n)]
  exact wbound h hi (neg_one_le_cos _) n

lemma B_lim (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hk : Tendsto k l (𝓝 x)) :
    Tendsto (fun i => B (f i) (cos (k i))) l (𝓝 (B t (cos x))) := by
  have h := half_pos ht
  have hs := S_lim ht hf hk
  refine hs.sub (Tendsto.div ?_ hs (sp ht (neg_one_le_cos _)).ne')
  apply tendsto_tsum_of_dominated_convergence (f := fun i n => w (f i) (cos (k i)) n ^ 2)
    (ps h (le_refl (-1))) (fun n => (w_lim ht hf hk n).pow 2)
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self ht))] with i hi
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (wp (h.trans hi) (neg_one_le_cos _) n).le
    (wbound h hi (neg_one_le_cos _) n) _

lemma H_lim (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hk : Tendsto k l (𝓝 x)) :
    Tendsto (fun i => H (f i) (cos (k i))) l (𝓝 (H t (cos x))) := by
  have h := half_pos ht
  refine Tendsto.mul ((Real.continuous_exp.tendsto (A t (cos x))).comp (f := fun i => A (f i) (cos (k i))) ?_) (S_lim ht hf hk)
  apply tendsto_tsum_of_dominated_convergence
    (f := fun i n => log (pole (f i) n + cos (k i)) - log (pole (f i) n + -1))
    ((ws h (le_refl (-1))).mul_left 2)
  · intro n
    exact (((pole_lim hf n).add ((Real.continuous_cos.tendsto x).comp hk)).log (den ht (neg_one_le_cos _) n).ne').sub
      (((pole_lim hf n).add_const (-1)).log (den ht le_rfl n).ne')
  filter_upwards [hf.eventually (lt_mem_nhds (half_lt_self ht))] with i hi
  exact Abound h hi (neg_one_le_cos _) (cos_le_one _)

lemma g_lim (ht : 0 < t) (hf : Tendsto f l (𝓝 t)) (hk : Tendsto k l (𝓝 x)) :
    Tendsto (fun i => g (f i) (k i)) l (𝓝 (g t x)) :=
  ((Real.continuous_sin.tendsto x).comp hk).mul (H_lim ht hf hk)

end Heat

open Real Set Filter Topology
namespace Heat
variable {t m d e p x y z : ℝ}

/-- Distance parameter increases towards the source of relative weight p. -/
def U (t m p d : ℝ) := p * K t (m-d) + K t (m+d)
def V (t m p d : ℝ) := p * g t (m-d) - g t (m+d)
def Two (t m p : ℝ) := ∃ d, 0 < d ∧ d < m ∧ R t m d < log p

lemma dU (ht : 0 < t) (m p d : ℝ) :
    HasDerivAt (U t m p) (V t m p d) d := by
  convert (((dK ht (m-d)).comp d ((hasDerivAt_id' d).const_sub m)).const_mul p).add
    ((dK ht (m+d)).comp d ((hasDerivAt_id' d).const_add m)) using 1
  unfold V
  ring

lemma V_sign (ht : 0 < t) (hp' : 0 < p) (hd : 0 ≤ d) (hd' : d < m) (ha : m+d < π) :
    (0 < V t m p d ↔ R t m d < log p) ∧
    (V t m p d < 0 ↔ log p < R t m d) := by
  have h1 := gp ht (show 0 < m-d by linarith) (by linarith)
  have h2 := gp ht (show 0 < m+d by linarith) ha
  unfold V R
  rw [sub_pos, sub_neg, sub_lt_iff_lt_add, lt_sub_iff_add_lt, ← Real.log_mul hp'.ne' h1.ne',
    Real.log_lt_log_iff h2 (mul_pos hp' h1), Real.log_lt_log_iff (mul_pos hp' h1) h2]
  simp

lemma V_eq (ht : 0 < t) (hp' : 0 < p) (hd : 0 ≤ d) (hd' : d < m) (ha : m+d < π) :
    V t m p d = 0 ↔ R t m d = log p := by
  obtain ⟨h1,h2⟩ := V_sign ht hp' hd hd' ha
  exact ⟨fun h => le_antisymm (not_lt.mp (h2.not.mp (by linarith)))
    (not_lt.mp (h1.not.mp (by linarith))),
    fun h => le_antisymm (not_lt.mp (h1.not.mpr (by linarith)))
    (not_lt.mp (h2.not.mpr (by linarith)))⟩

lemma V_cont (ht : 0 < t) (m p : ℝ) : Continuous (V t m p) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  exact ((g_lim ht tendsto_const_nhds (tendsto_const_nhds.sub
    (tendsto_id (α := ℝ) (x := 𝓝 v)))).const_mul p).sub
      (g_lim ht tendsto_const_nhds (tendsto_const_nhds.add tendsto_id))

lemma U_up (ht : 0 < t) (h : ∀ v ∈ Ioo x y, 0 < V t m p v) :
    StrictMonoOn (U t m p) (Icc x y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun v _ => (dU ht _ _ _).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro v hv
  rw [(dU ht _ _ _).deriv]
  exact h v hv

lemma U_down (ht : 0 < t) (h : ∀ v ∈ Ioo x y, V t m p v < 0) :
    StrictAntiOn (U t m p) (Icc x y) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun v _ => (dU ht _ _ _).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro v hv
  rw [(dU ht _ _ _).deriv]
  exact h v hv

def Peak (f : ℝ → ℝ) (v : ℝ) := ∀ᶠ u in 𝓝[≠] v, f u < f v

lemma peak_stationary (ht : 0 < t) (h : Peak (U t m p) d) : V t m p d = 0 := by
  have hl : IsLocalMax (U t m p) d := by
    rw [Peak, eventually_nhdsWithin_iff] at h
    filter_upwards [h] with v hv
    by_cases h' : v = d
    · exact le_of_eq (congrArg _ h')
    exact (hv h').le
  rw [← (dU ht m p d).deriv]
  exact hl.deriv_eq_zero

lemma peak_test (ht : 0 < t) (hx : x < d) (hy : d < y)
    (h : ∀ v ∈ Ioo x d, 0 < V t m p v) (h' : ∀ v ∈ Ioo d y, V t m p v < 0) :
    Peak (U t m p) d := by
  rw [Peak, eventually_nhdsWithin_iff]
  filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with v hv hv' hne
  rcases lt_or_gt_of_ne (show v ≠ d from hne) with hlt|hlt
  · exact U_up ht h ⟨hv.le,hlt.le⟩ ⟨hx.le,le_rfl⟩ hlt
  · exact U_down ht h' ⟨le_rfl,hy.le⟩ ⟨hlt.le,hv'.le⟩ hlt

lemma peak_left (ht : 0 < t) (hx : x < d) (h : Peak (U t m p) d) :
    ∃ v ∈ Ioo x d, 0 < V t m p v := by
  rw [Peak, eventually_nhdsWithin_iff] at h
  obtain ⟨v,hv,hv',hlt⟩ := ((show ∀ᶠ v in 𝓝[<] d, v < d from self_mem_nhdsWithin).and
    (((lt_mem_nhds hx).filter_mono nhdsWithin_le_nhds).and
      (h.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (U t m p) (V t m p) hv
    (fun w _ => (dU ht _ _ w).continuousAt.continuousWithinAt) (fun w _ => dU ht _ _ w)
  exact ⟨c,⟨hv'.trans hc.1,hc.2⟩,he.symm ▸ div_pos (sub_pos.mpr (hlt hv.ne)) (sub_pos.mpr hv)⟩

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m d e p x y z : ℝ}

lemma peak_half (ht : 0 < t) (hp' : 0 < p) (_hm : 0 < m) (ha : m < π/2) :
    (∃! d, d ∈ Ioo 0 m ∧ Peak (U t m p) d) ↔ Two t m p := by
  constructor
  · rintro ⟨d,⟨⟨hd,hd'⟩,h⟩,_⟩
    obtain ⟨x,⟨hx,hxd⟩,hv⟩ := peak_left ht hd h
    exact ⟨x,hx,hxd.trans hd',(V_sign ht hp' hx.le (hxd.trans hd') (by linarith)).1.mp hv⟩
  · rintro ⟨x,hx,hx',hr⟩
    have hv := (V_sign ht hp' hx.le hx' (by linarith)).1.mpr hr
    have hvm : V t m p m < 0 := by
      have hg := gp ht (show 0 < m+m by linarith) (by linarith)
      simpa [V, g] using hg
    obtain ⟨d,⟨hxd,hd⟩,he⟩ := intermediate_value_Ioo' hx'.le
      (V_cont ht m p).continuousOn (show (0:ℝ) ∈ Ioo (V t m p m) (V t m p x) from ⟨hvm,hv⟩)
    have hd0 := hx.trans hxd
    have hrd := (V_eq ht hp' hd0.le hd (by linarith)).mp he
    have hu (v : ℝ) (h1 : d < v) (h2 : v < m) : log p < R t m v :=
      hrd ▸ R_turn ht ha hx.le hxd h1 h2 (hr.le.trans hrd.ge)
    have hl (v : ℝ) (h1 : x < v) (h2 : v < d) : R t m v < log p := by
      by_contra! hv'
      exact (R_turn ht ha hx.le h1 h2 hd (hr.le.trans hv')).not_le (hrd.le.trans hv')
    refine ⟨d,⟨⟨hd0,hd⟩,peak_test ht hxd hd ?_ ?_⟩,?_⟩
    · intro v hv'
      exact (V_sign ht hp' (hx.trans hv'.1).le (hv'.2.trans hd)
        (by linarith [hv'.2])).1.mpr (hl _ hv'.1 hv'.2)
    · intro v hv'
      exact (V_sign ht hp' (hd0.trans hv'.1).le hv'.2
        (by linarith [hv'.2])).2.mpr (hu _ hv'.1 hv'.2)
    · rintro v ⟨⟨hv0,hv1⟩,hpk⟩
      have hr' := (V_eq ht hp' hv0.le hv1 (by linarith)).mp (peak_stationary ht hpk)
      rcases lt_trichotomy v d with h|h|h
      · obtain ⟨w,⟨hw,hw'⟩,hwv⟩ := peak_left ht hv0 hpk
        have hw'' := (V_sign ht hp' hw.le (hw'.trans hv1) (by linarith)).1.mp hwv
        exact False.elim ((R_turn ht ha hw.le hw' h hd (hw''.le.trans hr'.ge)).not_le
          (hrd.le.trans hr'.ge))
      · exact h
      · exact False.elim ((hu _ h hv1).ne hr'.symm)

lemma peak_reflect (hp' : 0 < p) (t m d : ℝ) :
    Peak (U t m p) (-d) ↔ Peak (U t m p⁻¹) d := by
  have he (v : ℝ) : U t m p (-v) = p * U t m p⁻¹ v := by
    unfold U
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    field_simp [hp'.ne']
    ring
  rw [Peak,Peak,eventually_nhdsWithin_iff,eventually_nhdsWithin_iff]
  constructor
  · intro h
    filter_upwards [(continuous_neg.tendsto d).eventually h] with v hv hne
    have h' := hv (show -v ≠ -d from fun h0 => hne (neg_injective h0))
    rw [he, he] at h'
    exact lt_of_mul_lt_mul_left h' hp'.le
  · intro h
    have hn : Tendsto (fun v : ℝ => -v) (𝓝 (-d)) (𝓝 d) := by
      simpa using (continuous_neg.tendsto (-d))
    filter_upwards [hn.eventually h] with v hv hne
    have h' := mul_lt_mul_of_pos_left (hv (show -v ≠ d from
      fun h0 => hne (by linarith : v = -d))) hp'
    rw [← he,neg_neg,← he] at h'
    exact h'

lemma R_zero (t m : ℝ) : R t m 0 = 0 := by simp [R]

lemma two_above (ht : 0 < t) (hp' : 1 < p) (hm : 0 < m) (ha : m < π/2) :
    Two t m p := by
  have hh := (dR (m := m) ht le_rfl hm (by linarith)).continuousAt
  have hv : R t m 0 < log p := by rw [R_zero]; exact Real.log_pos hp'
  have h : ∀ᶠ v in 𝓝[>] (0:ℝ), v < m ∧ R t m v < log p :=
    ((gt_mem_nhds hm).and (hh.eventually (gt_mem_nhds hv))).filter_mono nhdsWithin_le_nhds
  obtain ⟨v,hv',hv''⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from self_mem_nhdsWithin).and h).exists
  exact ⟨v,hv',hv''⟩

lemma middle (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) :
    Peak (U t m p) 0 ↔ p = 1 ∧ ¬ Two t m 1 := by
  constructor
  · intro h
    have h0 := peak_stationary ht h
    simp only [V,sub_zero,add_zero,sub_eq_zero] at h0
    have h1 : p = 1 := mul_right_cancel₀ (gp ht hm (by linarith)).ne'
      (h0.trans (one_mul _).symm)
    subst p
    refine ⟨rfl,?_⟩
    rintro ⟨d,hd,hd',hr⟩
    obtain ⟨x,hx,hv⟩ := peak_left ht (neg_lt_zero.mpr hd) h
    have hz : V t m 1 (-x) < 0 := by
      simp only [V,one_mul,sub_neg_eq_add,← sub_eq_add_neg] at hv ⊢
      linarith
    have hx0 : 0 < -x := by linarith [hx.2]
    have hx' : -x < d := by linarith [hx.1]
    have hv' := (V_sign ht zero_lt_one hx0.le (hx'.trans hd') (by linarith)).2.mp hz
    rw [Real.log_one] at hr hv'
    exact (R_turn ht ha le_rfl hx0 hx' hd' (by rw [R_zero];exact hv'.le)).not_le
      (hr.le.trans hv'.le)
  · rintro ⟨rfl,h⟩
    have h1 (x : ℝ) (hx : 0 < x) (hx' : x < m) : V t m 1 x < 0 := by
      apply (V_sign ht zero_lt_one hx.le hx' (by linarith)).2.mpr
      obtain ⟨v,hv,hv'⟩ := exists_between hx
      have hv'' : log 1 ≤ R t m v := not_lt.mp fun he => h ⟨v,hv,hv'.trans hx',he⟩
      exact hv''.trans_lt (R_turn ht ha le_rfl hv hv' hx' (by simpa [R_zero] using hv''))
    apply peak_test ht (neg_lt_zero.mpr hm) hm _ (fun v hv => h1 v hv.1 hv.2)
    intro v hv
    have hh := h1 (-v) (by linarith [hv.2]) (by linarith [hv.1])
    simp only [V,one_mul,sub_neg_eq_add,← sub_eq_add_neg] at hh ⊢
    linarith

end Heat

namespace Heat
variable {t m d e p x y z : ℝ}

lemma long_R (ht : 0 < t) (ha : π/2 ≤ m) (hx : 0 ≤ x) (hy : x < y) (hy' : m+y < π) :
    R t m y < R t m x := by
  obtain ⟨c,hc,he⟩ := R_slope ht hx hy (by linarith : y < m) hy'
  have h1 := sin_pos_of_pos_of_lt_pi (show 0 < m-c by linarith [hc.2])
    (by linarith [hc.1])
  have h2 := sin_pos_of_pos_of_lt_pi (show 0 < m+c by linarith [hc.1]) (by linarith [hc.2])
  have hw : 0 < W (B t) m c :=
    mul_pos (mul_pos h1 h2) (add_pos (mul_pos h1 (bp ht (neg_one_le_cos _)))
      (mul_pos h2 (bp ht (neg_one_le_cos _))))
  have hh : sin (2*m) ≤ 0 := by
    rw [show 2*m = (2*m-π)+π by ring, sin_add_pi]
    exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr (hh.trans_lt hw)) (sub_pos.mpr hy)
  rw [he] at hn
  exact sub_neg.mp (neg_of_mul_neg_left hn (mul_pos h1 h2).le)

lemma no_long_pos (ht : 0 < t) (hp' : 0 < p) (ha : π/2 ≤ m) (hm : m < π)
    (hd : 0 < d) (hd' : d < m) : ¬ Peak (U t m p) d := by
  intro h
  have hv := peak_stationary ht h
  by_cases hπ : m+d < π
  · have hr := (V_eq ht hp' hd.le hd' hπ).mp hv
    obtain ⟨x,hx,hx'⟩ := peak_left ht hd h
    have hh := (V_sign ht hp' hx.1.le (hx.2.trans hd') (by linarith [hx.2])).1.mp hx'
    exact (long_R ht ha hx.1.le hx.2 hπ).not_le (hh.le.trans hr.ge)
  · have hs : sin (m+d) ≤ 0 := by
      rw [show m+d = (m+d-π)+π by ring, sin_add_pi]
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    have hh : g t (m+d) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (hp ht (neg_one_le_cos _)).le
    exact (sub_pos.mpr (hh.trans_lt (mul_pos hp'
      (gp ht (show 0 < m-d by linarith) (by linarith))))).ne' hv

lemma no_long (ht : 0 < t) (hp' : 0 < p) (ha : π/2 ≤ m) (hm : m < π)
    (hd : d ∈ Ioo (-m) m) : ¬ Peak (U t m p) d := by
  rcases lt_trichotomy 0 d with h|h|h
  · exact no_long_pos ht hp' ha hm h hd.2
  · subst d
    intro h
    have hv := peak_stationary ht h
    have hm' : 0 < m := by linarith [Real.pi_pos]
    have he := (V_eq ht hp' le_rfl hm' (by linarith)).mp hv
    obtain ⟨x,hx,hx'⟩ := peak_left ht (show m-π < 0 by linarith) h
    have hs : 0 < -x := by linarith [hx.2]
    have hh : m + -x < π := by linarith [hx.1]
    have hr := long_R ht ha le_rfl hs hh
    rw [R_zero] at he hr
    have hq : p = 1 := by
      have h0 := congrArg Real.exp he
      rwa [Real.exp_zero,Real.exp_log hp',eq_comm] at h0
    subst p
    have hn := (V_sign ht zero_lt_one hs.le (by linarith) hh).1.mpr (hr.trans_eq he)
    simp only [V,one_mul,sub_neg_eq_add,← sub_eq_add_neg] at hn hx'
    linarith
  · intro he
    apply no_long_pos ht (inv_pos.mpr hp') ha hm (neg_pos.mpr h)
      (show -d < m by linarith [hd.1])
    exact (peak_reflect hp' _ _ _).mp (by simpa using he)

end Heat

open Real Set Filter Topology
namespace Heat
variable {t u z y : ℝ}

/-! ## A telescoping estimate -/
def primitive (x : ℝ) := (1 - exp (-x)) / (1 + exp (-x))

lemma primitive_diff (x : ℝ) :
    HasDerivAt primitive (1 / (cosh x + 1)) x := by
  have h := (hasDerivAt_id' x).neg.exp
  have hp' := exp_pos (-x)
  convert ((h.const_sub 1).div (h.const_add 1) (by dsimp; positivity)) using 1
  simp only [Real.cosh_eq, Real.exp_neg]
  have := exp_pos x
  field_simp
  ring

lemma step (ht : 0 < t) (n : ℕ) :
    2*t*w t 1 (n+1) ≤ primitive ((2*((n+1:ℕ):ℝ)+1)*t) - primitive ((2*n+1)*t) ∧
    primitive ((2*((n+1:ℕ):ℝ)+1)*t) - primitive ((2*n+1)*t) ≤ 2*t*w t 1 n := by
  let a := (2*(n:ℝ)+1)*t
  let b := (2*((n+1:ℕ):ℝ)+1)*t
  have he : b-a = 2*t := by dsimp [a,b]; push_cast; ring
  have ha : 0 < a := by unfold a; positivity
  have hab : a < b := by linarith
  obtain ⟨v,⟨hav,hvb⟩,hv⟩ := exists_hasDerivAt_eq_slope primitive
    (fun x => 1/(cosh x+1)) hab (fun x _ => (primitive_diff x).continuousAt.continuousWithinAt)
    (fun x _ => primitive_diff x)
  have h1 : cosh a < cosh v := by
    rwa [cosh_lt_cosh,abs_of_pos ha,abs_of_pos (ha.trans hav)]
  have h2 : cosh v < cosh b := by
    rwa [cosh_lt_cosh,abs_of_pos (ha.trans hav),abs_of_pos (ha.trans hab)]
  have hm : primitive b - primitive a = 2*t*(1/(cosh v + 1)) := by
    rw [hv,← he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
  change 2*t*(1/(cosh b+1)) ≤ primitive b - primitive a ∧
    primitive b - primitive a ≤ 2*t*(1/(cosh a+1))
  rw [hm]
  constructor
  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith [cosh_pos v])
      (add_le_add_right h2.le _)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith [cosh_pos a])
      (add_le_add_right h1.le _)) (by positivity)

lemma primitive_lim (ht : 0 < t) :
    Tendsto (fun n : ℕ => primitive ((2*n+1)*t)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)*t) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)*t)
    · intro n
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have he := tendsto_exp_neg_atTop_nhds_zero.comp h
  simpa [Function.comp_def,primitive] using
    ((tendsto_const_nhds (x := (1:ℝ))).sub he).div
      ((tendsto_const_nhds (x := (1:ℝ))).add he) (by norm_num)

lemma S_bounds (ht : 0 < t) :
    1 - t ≤ 2*t*S t 1 ∧ 2*t*(S t 1 - w t 1 0) ≤ 1 := by
  have hs := ws ht (show (-1:ℝ) ≤ 1 by norm_num)
  have hu : Tendsto (fun n => 2*t*∑ i ∈ Finset.range n, w t 1 i) atTop
      (𝓝 (2*t*S t 1)) := hs.hasSum.tendsto_sum_nat.const_mul _
  have hv : Tendsto (fun n => 2*t*∑ i ∈ Finset.range n, w t 1 (i+1)) atTop
      (𝓝 (2*t*(S t 1 - w t 1 0))) := by
    have h := hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,Finset.sum_range_succ'] at h
    simpa [S] using (h.sub_const (w t 1 0)).const_mul (2*t)
  have hl := (primitive_lim ht).sub_const (primitive t)
  have hi : 0 ≤ primitive t ∧ primitive t ≤ t := by
    have h : exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have he := Real.exp_pos (-t)
    unfold primitive
    refine ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith [Real.add_one_le_exp (-t)]
  have htel (n : ℕ) :
      ∑ i ∈ Finset.range n, (primitive ((2*((i+1:ℕ):ℝ)+1)*t) - primitive ((2*i+1)*t)) =
        primitive ((2*n+1)*t) - primitive t := by
    simpa using Finset.sum_range_sub (fun i : ℕ => primitive ((2*i+1)*t)) n
  constructor
  · apply (sub_le_sub_left hi.2 1).trans
    apply le_of_tendsto_of_tendsto hl hu
    filter_upwards with n
    rw [← htel,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (step ht i).2
  · apply le_trans _ (sub_le_self 1 hi.1)
    apply le_of_tendsto_of_tendsto hv hl
    filter_upwards with n
    rw [← htel,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (step ht i).1

lemma B_lower (ht : 0 < t) (hz : -1 ≤ z) (hz' : z ≤ 1) :
    1 - 2*t ≤ 2*t * B t z := by
  have hw : w t 1 0 ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [pole_gt ht 0]
  have hb : B t 1 ≤ B t z := by
    rcases hz'.eq_or_lt with h|h
    · rw [h]
    exact (B_space ht hz h).le
  have hg := (BP ht (by norm_num : (-1:ℝ) ≤ 1)).trans hb
  nlinarith [(S_bounds ht).1]

lemma B_upper (ht : 0 < t) (hz : -1 < z) (hz' : z ≤ 1) :
    (1+z) * (2*t*B t z) ≤ 2 * (1+t) := by
  have h1 : (-1:ℝ) ≤ 1 := by norm_num
  have hs : (1+z) * S t z ≤ 2 * S t 1 := by
    unfold S
    rw [← tsum_mul_left,← tsum_mul_left]
    apply ((ws ht hz.le).mul_left _).tsum_le_tsum _ ((ws ht h1).mul_left _)
    intro n
    unfold w
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (den ht hz.le n) (den ht h1 n)]
    nlinarith [pole_gt ht n]
  have hw : w t 1 0 ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [pole_gt ht 0]
  have hb : B t z ≤ S t z := sub_le_self _ (div_nonneg
    (tsum_nonneg fun n => sq_nonneg _) (sp ht hz.le).le)
  have hh := (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1+z)).trans hs
  nlinarith [(S_bounds ht).2,mul_le_mul_of_nonneg_left hh ht.le]

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m p d e q z y u : ℝ}

lemma S_zero : Tendsto (fun t => S t (-1)) atTop (𝓝 0) := by
  have hh : (∑' _n : ℕ, (0:ℝ)) = 0 := tsum_zero
  rw [← hh]
  apply tendsto_tsum_of_dominated_convergence (f := fun t n => w t (-1) n)
    (ws zero_lt_one (le_refl (-1)))
  · intro n
    have h : Tendsto (fun t : ℝ => pole t n + -1) atTop atTop := by
      have he := Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (show 0 < 2*(n:ℝ)+1 by positivity))
      apply tendsto_atTop.2
      intro r
      filter_upwards [he.eventually (eventually_ge_atTop (2*r+2))] with v hv
      simp only [pole,Real.cosh_eq,Function.comp_apply,id_eq] at hv ⊢
      linarith [exp_pos (-((2*(n:ℝ)+1)*v))]
    exact tendsto_const_nhds.div_atTop h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with v hv n
  rw [Real.norm_eq_abs,abs_of_pos (wp (zero_lt_one.trans hv) le_rfl n)]
  exact wbound zero_lt_one hv le_rfl n

lemma J_between (ht : 0 < t) (hz : -1 ≤ z) (_hy : y ≤ 1) (hzy : z < y) :
    ∃ c ∈ Ioo z y, J t y - J t z = B t c * (y-z) := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (J t) (B t) hzy
    (fun x hx => (dJ ht (hz.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => dJ ht (hz.trans hx.1.le))
  exact ⟨v,hv,((eq_div_iff (sub_pos.mpr hzy).ne').mp he).symm⟩

lemma J_large (hz : -1 ≤ z) (hy : y ≤ 1) (hzy : z < y) (r : ℝ) :
    ∃ t > 0, r < J t y - J t z := by
  have h0 : 0 < y-z := sub_pos.mpr hzy
  have h : Tendsto (fun t : ℝ => 2*t*r + 2*t*(y-z)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul 2).mul_const r).add
      (((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul 2).mul_const (y-z))).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨v,hv,hh⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds h0))).exists
  obtain ⟨c,hc,he⟩ := J_between hv hz hy hzy
  refine ⟨v,hv,?_⟩
  rw [he]
  have h1 := B_lower hv (hz.trans hc.1.le) (hc.2.le.trans hy)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*v)
  linarith [mul_le_mul_of_nonneg_right h1 h0.le]

lemma B_global (ht : 0 < t) (hz : -1 ≤ z) : B t z ≤ S t (-1) := by
  have hb : B t z ≤ S t z := sub_le_self _ (div_nonneg
    (tsum_nonneg fun n => sq_nonneg _) (sp ht hz).le)
  exact hb.trans ((ws ht hz).tsum_le_tsum (fun n =>
    one_div_le_one_div_of_le (den ht le_rfl n) (add_le_add_left hz _)) (ws ht le_rfl))

lemma Two_small (hm : 0 < m) (ha : m ≤ π/2) (p : ℝ) :
    ∃ t > 0, Two t m p := by
  obtain ⟨d,hd,hd'⟩ := exists_between hm
  have hx : 0 < m-d := by linarith
  have hy : m+d < π := by linarith
  have hc := cos_lt_cos_of_nonneg_of_le_pi hx.le hy.le (show m-d < m+d by linarith)
  obtain ⟨v,hv,he⟩ := J_large (neg_one_le_cos _) (cos_le_one _) hc
    (log (sin (m+d)) - log (sin (m-d)) - log p)
  refine ⟨v,hv,d,hd,hd',?_⟩
  unfold R
  rw [logg hv hx (by linarith),logg hv (by linarith : 0 < m+d) hy]
  linarith

lemma Two_equal (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) :
    Two t m 1 ↔ sin (2*m) < W (B t) m 0 := by
  constructor
  · rintro ⟨d,hd,hd',he⟩
    obtain ⟨c,hc,hc'⟩ := R_slope ht le_rfl hd hd' (by linarith)
    rw [R_zero,sub_zero, sub_zero] at hc'
    rw [Real.log_one] at he
    have hs := mul_pos
      (sin_pos_of_pos_of_lt_pi (show 0 < m-c by linarith [hc.2]) (by linarith [hc.1]))
      (sin_pos_of_pos_of_lt_pi (show 0 < m+c by linarith [hc.1]) (by linarith [hc.2]))
    have hw : sin (2*m) < W (B t) m c := by
      by_contra! hh
      exact (mul_neg_of_neg_of_pos he hs).not_le
        (by rw [← hc']; exact mul_nonneg (sub_nonneg.mpr hh) hd.le)
    exact hw.trans (W_anti ht hm ha le_rfl (hc.2.trans hd').le hc.1)
  · intro hw
    have h : D t m 0 < 0 := by
      have hs := sin_pos_of_pos_of_lt_pi hm (by linarith)
      unfold D
      rw [sub_zero,add_zero]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hw) (mul_pos hs hs)
    have hl := (dR (m := m) ht le_rfl hm (by linarith)).tendsto_slope_zero_right
    obtain ⟨d,hd,hd',he⟩ := ((show ∀ᶠ v in 𝓝[>] (0:ℝ), 0 < v from self_mem_nhdsWithin).and
      (((gt_mem_nhds hm).filter_mono nhdsWithin_le_nhds).and
        (hl.eventually (gt_mem_nhds h)))).exists
    simp only [zero_add,R_zero,sub_zero,smul_eq_mul] at he
    exact ⟨d,hd,hd',by rw [Real.log_one];exact neg_of_mul_neg_right he (inv_pos.mpr hd).le⟩

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m p d e q z y u : ℝ}

/-! ## Critical times -/
def T (m p : ℝ) := sSup {t | 0 < t ∧ Two t m p}
def FiniteCase (m p : ℝ) := m < π/2 ∨ p < 1

lemma Two_mono (hp' : 0 < p) (hpq : p ≤ q) (h : Two t m p) : Two t m q := by
  obtain ⟨x,hx,hx',he⟩ := h
  exact ⟨x,hx,hx',he.trans_le (log_le_log hp' hpq)⟩

lemma Two_before (ht : 0 < t) (ha : m ≤ π/2) (htu : t < u) (h : Two u m p) :
    Two t m p := by
  obtain ⟨x,hx,hx',he⟩ := h
  exact ⟨x,hx,hx',(R_time ht htu hx hx' (by linarith)).trans he⟩

lemma Two_after (ht : 0 < t) (ha : m ≤ π/2) (hp' : 0 < p) (h : Two t m p) :
    ∃ u > t, Two u m p := by
  obtain ⟨d,hd,hd',he⟩ := h
  have hx := (V_sign ht hp' hd.le hd' (by linarith)).1.mpr he
  have hc : ContinuousAt (fun s => V s m p d) t :=
    ((g_lim ht tendsto_id tendsto_const_nhds).const_mul p).sub
      (g_lim ht tendsto_id tendsto_const_nhds)
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ v in 𝓝[>] t, t < v from self_mem_nhdsWithin).and
    ((hc.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,hu,d,hd,hd',(V_sign (ht.trans hu) hp' hd.le hd' (by linarith)).1.mp hu'⟩

lemma R_anti (ht : 0 < t) (hd : 0 < d) (hd' : d < π/2) :
    R t (π/2) d = J t (-sin d) - J t (sin d) := by
  unfold R
  rw [logg ht (show 0 < π/2 + d by linarith) (by linarith),
    logg ht (show 0 < π/2 - d by linarith) (by linarith),sin_pi_div_two_sub,
    cos_pi_div_two_sub,sin_add,cos_add,sin_pi_div_two,cos_pi_div_two]
  simp only [one_mul,zero_mul,zero_add,add_zero,zero_sub]
  ring

lemma anti_test (ht : 0 < t) :
    Two t (π/2) p ↔ J t (-1) - J t 1 < log p := by
  constructor
  · rintro ⟨d,hd,hd',he⟩
    rw [R_anti ht hd hd'] at he
    have h1 := sin_le_one d
    have h2 := sin_pos_of_pos_of_lt_pi hd (by linarith)
    have ha := (J_mono ht).monotoneOn (show (-1:ℝ) ∈ Ici (-1) by simp) (show -sin d ∈ Ici (-1) from
      neg_le_neg h1) (neg_le_neg h1)
    have hb := (J_mono ht).monotoneOn (show sin d ∈ Ici (-1) by rw [mem_Ici]; linarith)
      (show (1:ℝ) ∈ Ici (-1) by norm_num) h1
    linarith
  · intro h
    have hd (v : ℝ) (hv : -1 ≤ v) := (dJ ht hv).continuousAt
    have hl : Tendsto (fun d => J t (-sin d) - J t (sin d)) (𝓝 (π/2))
        (𝓝 (J t (-1) - J t 1)) := by
      have hs : Tendsto sin (𝓝 (π/2)) (𝓝 1) := by
        simpa using (continuous_sin.tendsto (π/2))
      exact ((hd _ le_rfl).tendsto.comp hs.neg).sub
        ((hd _ (show (-1:ℝ) ≤ 1 by norm_num)).tendsto.comp hs)
    obtain ⟨d,hd',h0,hr⟩ := ((show ∀ᶠ v in 𝓝[<] (π/2), v < π/2 from self_mem_nhdsWithin).and
      (((lt_mem_nhds pi_div_two_pos).and
        (hl.eventually (gt_mem_nhds h))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨d,h0,hd',by rw [R_anti ht h0 hd'];exact hr⟩

lemma Two_late (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) (hp1 : p ≤ 1)
    (hf : FiniteCase m p) : ∃ t > 0, ¬ Two t m p := by
  rcases ha.eq_or_lt with h|h
  · subst m
    have hl := log_neg hp' (hf.resolve_left (lt_irrefl _))
    obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (S_zero.eventually (gt_mem_nhds (show 0 < -log p / 2 by linarith)))).exists
    refine ⟨u,hu,fun h2 => ?_⟩
    obtain ⟨c,hc,hc'⟩ := J_between hu (le_refl (-1)) (le_refl 1) (by norm_num)
    linarith [B_global hu hc.1.le, (anti_test hu).mp h2]
  have hs := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi (show 0 < 2*m by linarith) (by linarith)
  obtain ⟨u,hu,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (S_zero.eventually (gt_mem_nhds (show 0 < sin (2*m) / (2*sin m^3) by positivity)))).exists
  refine ⟨u,hu,fun h3 => ?_⟩
  have hw := (Two_equal hu hm h).mp (Two_mono hp' hp1 h3)
  simp only [W,sub_zero,add_zero] at hw
  have hh := (lt_div_iff₀ (show 0 < 2*sin m^3 by positivity)).mp
    ((B_global hu (neg_one_le_cos m)).trans_lt he)
  linarith

lemma time_iff (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) (hp1 : p ≤ 1)
    (hf : FiniteCase m p) (ht : 0 < t) :
    Two t m p ↔ t < T m p := by
  have hn : {t | 0 < t ∧ Two t m p}.Nonempty := Two_small hm ha p
  obtain ⟨v,hv,hv'⟩ := Two_late hm ha hp' hp1 hf
  have hb : BddAbove {t | 0 < t ∧ Two t m p} :=
    ⟨v,fun u hu => not_lt.mp (fun he => hv' (Two_before hv ha he hu.2))⟩
  rw [T,lt_csSup_iff hb hn]
  constructor
  · intro h
    obtain ⟨u,hu,h2⟩ := Two_after ht ha hp' h
    exact ⟨u,⟨ht.trans hu,h2⟩,hu⟩
  · rintro ⟨u,⟨_,hu⟩,he⟩
    exact Two_before ht ha he hu

lemma time_pos (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) (hp1 : p ≤ 1)
    (hf : FiniteCase m p) : 0 < T m p := by
  obtain ⟨v,hv,he⟩ := Two_small hm ha p
  exact hv.trans ((time_iff hm ha hp' hp1 hf hv).mp he)

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m p d e q z y u : ℝ}

lemma contact (hm : 0 < m) (ha : m < π/2) (hp' : 0 < p) (hp1 : p < 1) :
    ∃ d, 0 < d ∧ d < m ∧ log p = R (T m p) m d := by
  have ht := time_pos hm ha.le hp' hp1.le (.inl ha)
  let t := T m p
  have ht' : 0 < t := ht
  have hc : ∃ d ∈ Icc 0 m, 0 ≤ V t m p d := by
    by_contra! h
    let A : Set (ℝ × ℝ) := {s | 0 < s.1 ∧ V s.1 m p s.2 < 0}
    have ho : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro a ha'
      have hv : ContinuousAt (fun s : ℝ × ℝ => V s.1 m p s.2) a :=
        ((g_lim ha'.1 continuousAt_fst (tendsto_const_nhds.sub continuousAt_snd)).const_mul p).sub
          (g_lim ha'.1 continuousAt_fst (tendsto_const_nhds.add continuousAt_snd))
      exact (continuousAt_fst.eventually (lt_mem_nhds ha'.1)).and
        (hv.eventually (gt_mem_nhds ha'.2))
    have hi : {t} ×ˢ Icc 0 m ⊆ A := by
      rintro ⟨v,x⟩ ⟨(rfl : v = t),hx⟩
      exact ⟨ht',h x hx⟩
    obtain ⟨s,v,hs,_,hs',hv',hsv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_Icc ho hi
    have hn : ∀ᶠ u in 𝓝 t, 0 < u ∧ u ∈ s := (lt_mem_nhds ht').and
      (hs.mem_nhds (hs' (mem_singleton t)))
    obtain ⟨u,hu,hu',hus⟩ := ((show ∀ᶠ u in 𝓝[<] t, u < t from self_mem_nhdsWithin).and
      (hn.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨d,hd,hd',he⟩ := (time_iff hm ha.le hp' hp1.le (.inl ha) hu').mpr hu
    exact ((hsv (show (u,d) ∈ s ×ˢ v from ⟨hus,hv' ⟨hd.le,hd'.le⟩⟩)).2).not_le
      ((V_sign hu' hp' hd.le hd' (by linarith)).1.mpr he).le
  obtain ⟨d,⟨hd,hd'⟩,hv⟩ := hc
  have hd0 : 0 < d := by
    rcases hd.eq_or_lt with h|h
    · subst d
      simp only [V,sub_zero,add_zero] at hv
      nlinarith [gp ht' hm (by linarith)]
    exact h
  have hdm : d < m := by
    rcases hd'.eq_or_lt with h|h
    · subst d
      have hh := gp ht' (show 0 < m+m by linarith) (by linarith)
      simp [V,g] at hv hh
      linarith
    exact h
  have hn : ¬ Two t m p := fun h =>
    (lt_irrefl t) ((time_iff hm ha.le hp' hp1.le (.inl ha) ht').mp h)
  exact ⟨d,hd0,hdm,le_antisymm (not_lt.mp fun he => hn ⟨d,hd0,hdm,he⟩)
    (not_lt.mp fun he => ((V_sign ht' hp' hd0.le hdm (by linarith)).2.mpr he).not_le hv)⟩

lemma time_strict_p (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) (hpq : p < q)
    (hq1 : q ≤ 1) (hf : FiniteCase m q) : T m p < T m q := by
  have hp1 := hpq.trans_le hq1
  have ht := time_pos hm ha hp' hp1.le (.inr hp1)
  apply (time_iff hm ha (hp'.trans hpq) hq1 hf ht).mp
  rcases ha.eq_or_lt with h|h
  · subst m
    apply (anti_test ht).mpr
    have hJ (x : ℝ) : ContinuousAt (fun v => J v (cos x)) (T (π/2) p) :=
      (H_lim ht tendsto_id tendsto_const_nhds).log (hp ht (neg_one_le_cos x)).ne'
    have hj := (hJ π).sub (hJ 0)
    rw [Real.cos_pi,Real.cos_zero] at hj
    apply lt_of_le_of_lt _ (log_lt_log hp' hpq)
    by_contra! hh
    have hn := (lt_mem_nhds ht).and (hj.eventually (lt_mem_nhds hh))
    obtain ⟨v,hv,hv',he⟩ := ((show ∀ᶠ v in 𝓝[<] (T (π/2) p), v < T (π/2) p from
      self_mem_nhdsWithin).and (hn.filter_mono nhdsWithin_le_nhds)).exists
    exact he.not_le ((anti_test hv').mp
      ((time_iff hm le_rfl hp' hp1.le (.inr hp1) hv').mpr hv)).le
  obtain ⟨d,hd,hd',he⟩ := contact hm h hp' hp1
  exact ⟨d,hd,hd',he.symm.trans_lt (log_lt_log hp' hpq)⟩

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m p d e q z y u : ℝ}

def Cmp (t m : ℝ) := cos m - sin m ^ 2 * B t (cos m)

lemma Two_cmp (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) :
    Two t m 1 ↔ Cmp t m < 0 := by
  rw [Two_equal ht hm ha]
  have hs := sin_pos_of_pos_of_lt_pi hm (by linarith)
  have hh : W (B t) m 0 - sin (2*m) = 2 * sin m * (-Cmp t m) := by
    simp only [W,sub_zero,add_zero,Real.sin_two_mul,Cmp]
    ring
  rw [← sub_pos, hh,mul_pos_iff_of_pos_left (by positivity : 0 < 2*sin m),neg_pos]

lemma cmp_right (ht : 0 < t) (hm : 0 < m) (hy : m < y) (hy' : y < π)
    (hc : Cmp t m ≤ 0) : Cmp t y < 0 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi hm.le hy'.le hy
  have h1 := bp ht (neg_one_le_cos y)
  have hs := sin_pos_of_pos_of_lt_pi (hm.trans hy) hy'
  unfold Cmp at *
  rcases le_total (π/2) y with h2|h2
  · exact sub_neg.mpr ((cos_nonpos_of_pi_div_two_le_of_le h2
      (by linarith)).trans_lt (by positivity))
  have hb := B_space ht (neg_one_le_cos _) h
  have he := sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2 hy.le
  have hm' := sin_pos_of_pos_of_lt_pi hm (hy.trans hy')
  have hw := mul_le_mul (pow_le_pow_left₀ hm'.le he 2)
    hb.le (bp ht (neg_one_le_cos _)).le (sq_nonneg _)
  linarith

lemma beyond (ht : 0 < t) (hm : 0 < m) (hc : Cmp t m ≤ 0) (hy : m < y) (hyz : y < z)
    (hz : z < π) : log (g t z) < log (g t y) := by
  have hu (v : ℝ) (hv : v ∈ Icc y z) :=
    dlogg ht ((hm.trans hy).trans_le hv.1) (hv.2.trans_lt hz)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun x => log (g t x)) (L t) hyz
    (fun x hx => (hu x hx).continuousAt.continuousWithinAt)
    (fun x hx => hu x (Ioo_subset_Icc_self hx))
  have hs := sin_pos_of_pos_of_lt_pi ((hm.trans hy).trans hv.1) (hv.2.trans hz)
  have h : L t v < 0 := by
    have hh := cmp_right ht hm (hy.trans hv.1) (hv.2.trans hz) hc
    unfold Cmp at hh
    unfold L
    rw [sub_neg, div_lt_iff₀ hs]
    linarith
  rw [he] at h
  exact sub_neg.mp (neg_of_div_neg_left h (sub_pos.mpr hyz).le)

lemma cmp_critical (hm : 0 < m) (ha : m < π/2) :
    Cmp (T m 1) m ≤ 0 := by
  have ht := time_pos hm ha.le zero_lt_one le_rfl (.inl ha)
  have h : ContinuousAt (fun t => Cmp t m) (T m 1) :=
    tendsto_const_nhds.sub ((B_lim ht tendsto_id tendsto_const_nhds).const_mul _)
  by_contra! hh
  obtain ⟨v,hv,hv',he⟩ := ((show ∀ᶠ v in 𝓝[<] (T m 1), v < T m 1 from
    self_mem_nhdsWithin).and (((lt_mem_nhds ht).and
      (h.eventually (lt_mem_nhds hh))).filter_mono nhdsWithin_le_nhds)).exists
  exact he.not_le ((Two_cmp hv' hm ha).mp
    ((time_iff hm ha.le zero_lt_one le_rfl (.inl ha) hv').mpr hv)).le

lemma time_strict_angle (hm : 0 < m) (hu : m < u) (ha : u ≤ π/2)
    (hp' : 0 < p) (hp1 : p ≤ 1) (hf : FiniteCase u p) : T m p < T u p := by
  have h := hu.trans_le ha
  have ht := time_pos hm h.le hp' hp1 (.inl h)
  apply (time_iff (hm.trans hu) ha hp' hp1 hf ht).mp
  rcases hp1.eq_or_lt with he|he
  · subst p
    have h1 := hf.resolve_right (lt_irrefl _)
    exact (Two_cmp ht (hm.trans hu) h1).mpr (cmp_right ht hm hu (by linarith)
      (cmp_critical hm h))
  obtain ⟨d,hd,hd',hdp⟩ := contact hm h hp' he
  have hh : Two (T m p) m 1 :=
    ⟨d,hd,hd',hdp.symm.trans_lt (log_lt_log hp' he)⟩
  have hc := (Two_cmp ht hm h).mp hh
  let v := u-m+d
  have hv : 0 < v := by unfold v; linarith
  have hv' : v < u := by unfold v; linarith
  have hl := beyond ht hm hc.le (show m < m+d by linarith)
    (show m+d < u+v by unfold v; linarith) (by linarith)
  refine ⟨v,hv,hv',?_⟩
  rw [hdp]
  unfold R
  rw [show u-v = m-d by unfold v;ring]
  exact sub_lt_sub_right hl _

end Heat
open Real Set Filter Topology
namespace Heat
variable {t m p d x y : ℝ}

/-- Coordinates d range over [-m,2π-m). Both chart interiors and the endpoints
of the short arc are included, without duplication. -/
def Peaks (t m p : ℝ) : Set ℝ :=
  {d | d ∈ Icc (-m) m ∧ Peak (U t m p) d} ∪
  (fun v => π-v) '' {v | v ∈ Ioo (-(π-m)) (π-m) ∧ Peak (U t (π-m) p) v}

def Chart (s : Set ℝ) (b : Prop) :=
  (b → ∃ x y, x ≠ y ∧ s = {x,y}) ∧ (¬ b → ∃ x, s = {x})

lemma Peaks_short (ht : 0 < t) (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) :
    Peaks t m p = {d | d ∈ Icc (-m) m ∧ Peak (U t m p) d} := by
  apply union_eq_self_of_subset_right
  rintro d ⟨v,⟨hv,h⟩,rfl⟩
  exact False.elim (no_long ht hp' (by linarith) (by linarith) hv h)

lemma peak_half_ne (ht : 0 < t) (hp' : 0 < p) (ha : m < π/2)
    (hd : d ∈ Ioo 0 m) (h : Peak (U t m p) d) : Two t m p := by
  obtain ⟨x,⟨hx,hxd⟩,hv⟩ := peak_left ht hd.1 h
  exact ⟨x,hx,hxd.trans hd.2,(V_sign ht hp' hx.le (hxd.trans hd.2)
    (by linarith [hd.2])).1.mp hv⟩

lemma endpoint (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) (p : ℝ) :
    ¬ Peak (U t m p) m := by
  intro h
  have hh := peak_stationary ht h
  have hg := gp ht (show 0 < m+m by linarith) (by linarith)
  simp only [V, sub_self, show g t 0 = 0 by simp [g], mul_zero,zero_sub,neg_eq_zero] at hh
  exact hg.ne' hh

lemma short_open (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) (hp' : 0 < p) :
    d ∈ Peaks t m p ↔ d ∈ Ioo (-m) m ∧ Peak (U t m p) d := by
  rw [Peaks_short ht hm ha.le hp']
  constructor
  · rintro ⟨⟨hl,hr⟩,h⟩
    refine ⟨⟨hl.lt_of_ne ?_,hr.lt_of_ne ?_⟩,h⟩
    · rintro rfl
      exact endpoint ht hm ha _ ((peak_reflect hp' _ _ _).mp h)
    · rintro rfl
      exact endpoint ht hm ha _ h
  · exact fun h => ⟨Ioo_subset_Icc_self h.1,h.2⟩

lemma strong_unique (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) (hp' : 0 < p) (hp1 : p ≤ 1)
    (h : p < 1 ∨ Two t m p) : ∃! d, d < 0 ∧ d ∈ Peaks t m p := by
  have h2 : Two t m p⁻¹ := by
    rcases hp1.eq_or_lt with he|he
    · subst p
      rw [inv_one]
      exact h.resolve_left (lt_irrefl _)
    exact two_above ht (one_lt_inv₀ hp' |>.mpr he) hm ha
  obtain ⟨d,⟨⟨hd,hd'⟩,hdp⟩,hu⟩ := (peak_half ht (inv_pos.mpr hp') hm ha).mpr h2
  refine ⟨-d,⟨by linarith,(short_open ht hm ha hp').mpr
    ⟨⟨by linarith,by linarith⟩,(peak_reflect hp' _ _ _).mpr hdp⟩⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  obtain ⟨⟨hl,hr⟩,hpv⟩ := (short_open ht hm ha hp').mp hv'
  have he := hu (-v) ⟨⟨by linarith,by linarith⟩,(peak_reflect hp' _ _ _).mp
    (by simpa using hpv)⟩
  linarith

lemma short_chart (ht : 0 < t) (hm : 0 < m) (ha : m < π/2) (hp' : 0 < p) (hp1 : p ≤ 1) :
    Chart (Peaks t m p) (Two t m p) := by
  constructor
  · intro h
    obtain ⟨x,⟨hx,hx'⟩,hu⟩ := strong_unique ht hm ha hp' hp1 (.inr h)
    obtain ⟨y,⟨⟨hy,hy'⟩,hpy⟩,hv⟩ := (peak_half ht hp' hm ha).mpr h
    refine ⟨x,y,by linarith,?_⟩
    ext v
    simp only [mem_insert_iff,mem_singleton_iff]
    constructor
    · intro hv'
      obtain ⟨⟨hl,hr⟩,hpv⟩ := (short_open ht hm ha hp').mp hv'
      rcases lt_trichotomy v 0 with h0|h0|h0
      · exact .inl (hu v ⟨h0,hv'⟩)
      · subst v
        obtain ⟨rfl,hnot⟩ := (middle ht hm ha).mp hpv
        exact False.elim (hnot h)
      exact .inr (hv v ⟨⟨h0,hr⟩,hpv⟩)
    · rintro (rfl|rfl)
      · exact hx'
      exact (short_open ht hm ha hp').mpr ⟨⟨by linarith,hy'⟩,hpy⟩
  · intro h
    rcases hp1.eq_or_lt with he|he
    · subst p
      refine ⟨0,?_⟩
      ext v
      rw [short_open ht hm ha hp',mem_singleton_iff]
      constructor
      · rintro ⟨⟨hl,hr⟩,hpv⟩
        rcases lt_trichotomy v 0 with h0|h0|h0
        · have hv : Peak (U t m 1) (-v) := (peak_reflect zero_lt_one _ _ _).mpr
            (by simpa using hpv)
          exact False.elim (h (peak_half_ne ht hp' ha ⟨by linarith,by linarith⟩ hv))
        · exact h0
        exact False.elim (h (peak_half_ne ht hp' ha ⟨h0,hr⟩ hpv))
      · rintro rfl
        exact ⟨⟨by linarith,hm⟩,(middle ht hm ha).mpr ⟨rfl,h⟩⟩
    obtain ⟨x,⟨_,hx⟩,hu⟩ := strong_unique ht hm ha hp' hp1 (.inl he)
    refine ⟨x,?_⟩
    ext v
    rw [mem_singleton_iff]
    constructor
    · intro hv
      obtain ⟨⟨_,hr⟩,hpv⟩ := (short_open ht hm ha hp').mp hv
      rcases lt_trichotomy v 0 with h0|h0|h0
      · exact hu v ⟨h0,hv⟩
      · subst v
        exact False.elim (he.ne ((middle ht hm ha).mp hpv).1)
      exact False.elim (h (peak_half_ne ht hp' ha ⟨h0,hr⟩ hpv))
    · rintro rfl
      exact hx

end Heat

namespace Heat
variable {t m p d x y : ℝ}

lemma V_mirror (t p x : ℝ) :
    V t (π/2) p (π-x) = -V t (π/2) p x := by
  unfold V g
  rw [show π/2-(π-x) = -(π/2-x) by ring, show π/2+(π-x) = 2*π-(π/2+x) by ring,
    sin_neg,cos_neg,Real.sin_two_pi_sub,Real.cos_two_pi_sub]
  ring

lemma peak_anti (ht : 0 < t) (hp' : 0 < p) :
    Peak (U t (π/2) p) (π/2) ↔ Two t (π/2) p := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := peak_left ht pi_div_two_pos h
    exact ⟨d,hd.1,hd.2,(V_sign ht hp' hd.1.le hd.2 (by linarith [hd.2])).1.mp he⟩
  · rintro ⟨d,hd,hd',he⟩
    have hv (v : ℝ) (h : v ∈ Ioo d (π/2)) : 0 < V t (π/2) p v :=
      (V_sign ht hp' (hd.trans h.1).le h.2 (by linarith [h.2])).1.mpr
        ((long_R ht le_rfl hd.le h.1 (by linarith [h.2])).trans he)
    apply peak_test ht hd' (show π/2 < π-d by linarith) hv
    intro v h
    have h1 := V_mirror t p (π-v)
    rw [show π-(π-v) = v by ring] at h1
    rw [h1]
    exact neg_neg_of_pos (hv _ ⟨by linarith [h.2],by linarith [h.1]⟩)

lemma anti_always (ht : 0 < t) (hp1 : 1 ≤ p) : Two t (π/2) p := by
  rw [anti_test ht]
  have h : J t (-1) < J t 1 := J_mono ht (by simp) (by norm_num) (by norm_num)
  exact (sub_neg.mpr h).trans_le (Real.log_nonneg hp1)

lemma anti_chart (ht : 0 < t) (hp' : 0 < p) (hp1 : p ≤ 1) :
    Chart (Peaks t (π/2) p) (Two t (π/2) p) := by
  rw [Peaks_short ht pi_div_two_pos le_rfl hp']
  have hs : Peak (U t (π/2) p) (-(π/2)) :=
    (peak_reflect hp' _ _ _).mpr ((peak_anti ht (inv_pos.mpr hp')).mpr
      (anti_always ht ((one_le_inv₀ hp').mpr hp1)))
  have hl : -(π/2) < π/2 := by linarith [pi_pos]
  have hh (v : ℝ) (hv : v ∈ Icc (-(π/2)) (π/2)) (he : Peak (U t (π/2) p) v) :
      v = -(π/2) ∨ v = π/2 := by
    rcases hv.1.eq_or_lt with h|h
    · exact .inl h.symm
    rcases hv.2.eq_or_lt with h'|h'
    · exact .inr h'
    exact False.elim (no_long ht hp' le_rfl (by linarith) ⟨h,h'⟩ he)
  constructor
  · intro h
    refine ⟨_,_,hl.ne,?_⟩
    ext v
    simp only [mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · exact fun hv => hh v hv.1 hv.2
    rintro (rfl|rfl)
    · exact ⟨⟨le_rfl,hl.le⟩,hs⟩
    exact ⟨⟨hl.le,le_rfl⟩,(peak_anti ht hp').mpr h⟩
  · intro h
    refine ⟨-(π/2),?_⟩
    ext v
    simp only [mem_setOf_eq,mem_singleton_iff]
    constructor
    · rintro ⟨hv,he⟩
      rcases hh v hv he with h0|h0
      · exact h0
      rw [h0] at he
      exact False.elim (h ((peak_anti ht hp').mp he))
    rintro rfl
    exact ⟨⟨le_rfl,hl.le⟩,hs⟩

theorem heat_circle (ht : 0 < t) (hm : 0 < m) (ha : m ≤ π/2) (hp' : 0 < p) (hp1 : p ≤ 1) :
    Chart (Peaks t m p) (m = π/2 ∧ p = 1 ∨ t < T m p) := by
  have h : Chart (Peaks t m p) (Two t m p) := by
    rcases ha.eq_or_lt with he|he
    · subst m; exact anti_chart ht hp' hp1
    exact short_chart ht hm he hp' hp1
  suffices he : Two t m p ↔ m = π/2 ∧ p = 1 ∨ t < T m p by rwa [← he]
  by_cases hf : FiniteCase m p
  · rw [time_iff hm ha hp' hp1 hf ht]
    unfold FiniteCase at hf
    rcases hf with hf|hf
    · simp [hf.ne]
    · simp [hf.ne]
  unfold FiniteCase at hf
  push_neg at hf
  have hm' := ha.antisymm hf.1
  have hp'' := hp1.antisymm hf.2
  subst m p
  simp [anti_always ht (le_refl 1)]

end Heat

open Real Set Filter Topology
namespace Heat
variable {t m p d x y : ℝ}

/-! ## Uniform small-angle bounds -/
lemma small_slope (hm : 0 < m) (hm' : m ≤ 1/8) (ht : 0 < t) (ht' : t ≤ m^2)
    (hx : 0 < x) (hx' : x ≤ 2*m) :
    1/x - (1+8*m^2)*x/(2*t) ≤ L t x ∧ L t x ≤ 1/x - (1-8*m^2)*x/(2*t) := by
  have hm2 : m^2 ≤ 1/64 := by nlinarith
  have hxx : x^2 ≤ 4*m^2 := by nlinarith
  have hs := sin_pos_of_pos_of_lt_pi hx (by linarith [Real.two_le_pi])
  have h1 := sin_le hx.le
  have h2 := Real.sin_gt_sub_cube hx (by linarith)
  have h3 := Real.one_sub_sq_div_two_le_cos (x := x)
  have hc := cos_le_one x
  have h4 : 0 < cos x := by linarith
  have h5 : x*(1-m^2) ≤ sin x := by nlinarith [mul_le_mul_of_nonneg_left hxx hx.le]
  have hlo : 1/x - x ≤ cos x / sin x := by
    rw [le_div_iff₀ hs,sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ hx]
    have hf : x/2 ≤ sin x := by nlinarith [mul_le_mul_of_nonneg_left hm2 hx.le]
    nlinarith [mul_le_mul_of_nonneg_left h3 hx.le, mul_le_mul_of_nonneg_left hf (sq_nonneg x)]
  have hhi : cos x / sin x ≤ 1/x + x := by
    rw [div_le_iff₀ hs,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left hc hx.le,
      mul_le_mul_of_nonneg_left (show x/2 ≤ sin x by nlinarith [mul_le_mul_of_nonneg_left hm2 hx.le]) (sq_nonneg x)]
  have hbu : 2*t*B t (cos x) ≤ 1+4*m^2 := by
    have hb := B_upper ht (show -1 < cos x by linarith) hc
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+cos x)
    apply hb.trans
    have hq : 2 - 2*m^2 ≤ 1+cos x := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ 1+4*m^2 by positivity),
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg m)]
  have hbl := B_lower ht (neg_one_le_cos x) hc
  have hb := bp ht (neg_one_le_cos x)
  have hu : sin x * B t (cos x) ≤ (1+4*m^2)*x/(2*t) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*t)]
    linarith [mul_le_mul h1 hbu (by positivity) hx.le]
  have hl : (1-4*m^2)*x/(2*t) ≤ sin x * B t (cos x) := by
    rw [div_le_iff₀ (by positivity : 0 < 2*t)]
    have he : 1-4*m^2 ≤ (1-m^2)*(1-2*t) := by nlinarith [mul_pos (sq_pos_of_pos hm) ht]
    have h := mul_le_mul h5 hbl (by linarith) hs.le
    linarith [mul_le_mul_of_nonneg_left he hx.le]
  have hr : x ≤ 4*m^2*x/(2*t) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*t)]
    nlinarith
  unfold L
  constructor <;> linarith [show (1+8*m^2)*x/(2*t) = (1+4*m^2)*x/(2*t)+4*m^2*x/(2*t) by ring,
    show (1-8*m^2)*x/(2*t) = (1-4*m^2)*x/(2*t)-4*m^2*x/(2*t) by ring]

def modelLog (t k x : ℝ) := log x - k*x^2/(4*t)
lemma compare_slope (k : ℝ) (ht : 0 < t) (hx : 0 < x) (hy : y < π) (hxy : x < y) :
    ∃ v ∈ Ioo x y, log (g t y) - log (g t x) - (modelLog t k y - modelLog t k x) =
      (L t v - (1/v-k*v/(2*t))) * (y-x) := by
  have hd (v : ℝ) (hv : v ∈ Icc x y) :
      HasDerivAt (fun z => log (g t z) - modelLog t k z)
        (L t v - (1/v-k*v/(2*t))) v := by
    have h := hx.trans_le hv.1
    apply (dlogg ht h (hv.2.trans_lt hy)).sub
    convert ((hasDerivAt_id' v).log h.ne').sub
      ((((hasDerivAt_id' v).pow 2).const_mul k).div_const (4*t)) using 1
    push_cast
    ring
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun z => log (g t z)-modelLog t k z)
    (fun v => L t v - (1/v-k*v/(2*t))) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  exact ⟨v,hv,by linarith [(eq_div_iff (sub_pos.mpr hxy).ne').mp he]⟩

def cost (r : ℝ) := log (1+r) - log (1-r)

lemma compare (hm : 0 < m) (hm' : m ≤ 1/8) (ht : 0 < t) (ht' : t ≤ m^2)
    (hd : 0 < d) (hd' : d < m) :
    cost (d/m) - (1+8*m^2)*m*d/t ≤ R t m d ∧
    R t m d ≤ cost (d/m) - (1-8*m^2)*m*d/t := by
  have hx : 0 < m-d := by linarith
  have hy : m+d < π := by linarith [Real.two_le_pi]
  have hxy : m-d < m+d := by linarith
  have he (k : ℝ) : modelLog t k (m+d) - modelLog t k (m-d) = cost (d/m) - k*m*d/t := by
    unfold cost modelLog
    rw [show 1+d/m=(m+d)/m by field_simp, show 1-d/m=(m-d)/m by field_simp,
      log_div (by positivity) hm.ne', log_div hx.ne' hm.ne']
    ring
  obtain ⟨u,hu,hu'⟩ := compare_slope (1+8*m^2) ht hx hy hxy
  obtain ⟨v,hv,hv'⟩ := compare_slope (1-8*m^2) ht hx hy hxy
  have hu1 := (small_slope hm hm' ht ht' (hx.trans hu.1) (by linarith [hu.2])).1
  have hv1 := (small_slope hm hm' ht ht' (hx.trans hv.1) (by linarith [hv.2])).2
  rw [he] at hu' hv'
  unfold R
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_pos.mpr hxy).le]
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv1) (sub_pos.mpr hxy).le]

end Heat
open Real Set Filter Topology
namespace Heat
variable {m t p r x y : ℝ}

def odds (r : ℝ) := cost r - 2*r/(1-r^2)
def mainTerm (m r : ℝ) := m^2*(1-r^2)/2
def Param (p r : ℝ) := 0 ≤ r ∧ r < 1 ∧ log p = odds r

lemma cost_diff (hx : 0 ≤ x) (hx' : x < 1) : HasDerivAt cost (2/(1-x^2)) x := by
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 1-x := by linarith
  have h3 : 0 < 1-x^2 := by nlinarith
  convert (((hasDerivAt_id' x).const_add 1).log h1.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log h2.ne') using 1
  field_simp [h1.ne',h2.ne',h3.ne']
  ring

lemma odds_diff (hx : 0 ≤ x) (hx' : x < 1) :
    HasDerivAt odds (-(4*x^2)/(1-x^2)^2) x := by
  have h3 : 0 < 1-x^2 := by nlinarith
  convert (cost_diff hx hx').sub (((hasDerivAt_id' x).const_mul 2).div
    (((hasDerivAt_id' x).pow 2).const_sub 1) h3.ne') using 1
  push_cast
  field_simp [h3.ne']
  ring

lemma odds_anti : StrictAntiOn odds (Ico 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
  · exact fun x hx => (odds_diff hx.1 hx.2).continuousAt.continuousWithinAt
  rw [interior_Ico]
  intro x hx
  have h : 0 < x := hx.1
  have h' : 0 < 1-x^2 := by nlinarith [hx.2]
  rw [(odds_diff hx.1.le hx.2).deriv]
  exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)

lemma odds_top (z : ℝ) : ∃ x ∈ Ioo (1/2:ℝ) 1, odds x < z := by
  let N := 4 * (|log 2| + |log 4| + |z| + 2)
  have hN : 2 < N := by
    unfold N
    linarith [abs_nonneg (log 2),abs_nonneg (log 4),abs_nonneg z]
  have hn : 0 < N := by linarith
  let x := 1-1/N
  have hx : 1/2 < x := by
    have h : 1/N < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hN
    unfold x
    linarith
  have hy : x < 1 := sub_lt_self _ (by positivity)
  have he : 1/(1-x) = N := by
    unfold x
    rw [sub_sub_cancel,one_div,one_div,inv_inv]
  have hx0 : 0 < x := lt_trans (by norm_num : (0:ℝ) < 1/2) hx
  have hx2 : x^2 < 1 := by simpa using pow_lt_one₀ hx0.le hy (by decide : (2:ℕ) ≠ 0)
  have hh : 1/2*N ≤ 2*x/(1-x^2) := by
    rw [← he,← mul_div_assoc,div_le_div_iff₀ (by linarith : 0 < 1-x)
      (sub_pos.mpr hx2)]
    nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < x-1/2 by linarith)]
  have hl := log_le_sub_one_of_pos (show 0 < N/4 by positivity)
  rw [Real.log_div hn.ne' (by norm_num)] at hl
  have hq : -log (1-x) = log N := by rw [← he,one_div,Real.log_inv]
  refine ⟨x,⟨hx,hy⟩,?_⟩
  unfold odds cost
  have h1 := Real.log_le_log (show 0 < 1+x by positivity) (show 1+x ≤ 2 by linarith)
  have h2 : log 2 + log 4 - N/4 < z := by
    unfold N
    linarith [le_abs_self (log 2),le_abs_self (log 4),neg_le_abs z]
  linarith

lemma parameter (hp : 0 < p) (hp1 : p ≤ 1) : ∃! r, Param p r := by
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := odds_top (log p)
  have hc : ContinuousOn odds (Icc 0 x) :=
    fun v hv => (odds_diff hv.1 (hv.2.trans_lt hx')).continuousAt.continuousWithinAt
  have h0 : log p ≤ odds 0 := by simpa [odds,cost] using Real.log_nonpos hp.le hp1
  obtain ⟨r,⟨hr,hr'⟩,he'⟩ := intermediate_value_Icc' (by linarith : 0 ≤ x) hc
    (show log p ∈ Icc (odds x) (odds 0) from ⟨he.le,h0⟩)
  have hr1 := hr'.trans_lt hx'
  refine ⟨r,⟨hr,hr1,he'.symm⟩,?_⟩
  rintro y ⟨hy,hy',hy''⟩
  exact odds_anti.injOn ⟨hy,hy'⟩ ⟨hr,hr1⟩ (hy''.symm.trans he'.symm)

lemma cost_support (h : Param p r) (hx : 0 < x) (hx' : x < 1) :
    2*x/(1-r^2) ≤ cost x - log p := by
  obtain ⟨hr,hr',he⟩ := h
  rw [he,odds]
  have h0 : 0 < 1-r^2 := by nlinarith
  have secant (a b : ℝ) (ha : 0 ≤ a) (hb : b < 1) (hab : a < b) :
      ∃ c ∈ Ioo a b, cost b - cost a = 2/(1-c^2) * (b-a) := by
    obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope cost (fun v => 2/(1-v^2)) hab
      (fun v hv => (cost_diff (ha.trans hv.1) (hv.2.trans_lt hb)).continuousAt.continuousWithinAt)
      (fun v hv => cost_diff (ha.trans hv.1.le) (hv.2.trans hb))
    exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hab).ne').mp hc').symm⟩
  have hmul : 2/(1-r^2) * (x-r) = 2*x/(1-r^2) - 2*r/(1-r^2) := by ring
  rcases lt_trichotomy x r with ha|ha|ha
  · obtain ⟨c,hc,hc'⟩ := secant x r hx.le hr' ha
    have hh : 2/(1-c^2) ≤ 2/(1-r^2) :=
      div_le_div_of_nonneg_left (by norm_num) h0 (by nlinarith [hc.1,hc.2])
    linarith [mul_le_mul_of_nonneg_right hh (sub_pos.mpr ha).le]
  · subst x; linarith
  obtain ⟨c,hc,hc'⟩ := secant r x hr hx' ha
  have hh : 2/(1-r^2) ≤ 2/(1-c^2) :=
    div_le_div_of_nonneg_left (by norm_num) (by nlinarith [hc.1,hc.2]) (by nlinarith [hc.1])
  linarith [mul_le_mul_of_nonneg_right hh (sub_pos.mpr ha).le]

end Heat

namespace Heat
variable {m t p r x y : ℝ}

lemma leading_pos (hm : 0 < m) (h : Param p r) : 0 < mainTerm m r := by
  obtain ⟨hr,hr',_⟩ := h
  have : 0 < 1-r^2 := by nlinarith
  unfold mainTerm
  positivity

lemma upper_time (hm : 0 < m) (hm' : m ≤ 1/8) (hp' : 0 < p) (hp1 : p ≤ 1)
    (h : Param p r) : T m p ≤ (1+8*m^2) * mainTerm m r := by
  let u := (1+8*m^2)*mainTerm m r
  have hu : 0 < u := mul_pos (by positivity) (leading_pos hm h)
  have hu' : u ≤ m^2 := by
    have hh : 1+8*m^2 ≤ 2 := by nlinarith
    have hh' : mainTerm m r ≤ m^2/2 := by
      unfold mainTerm
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg r)]
    exact (mul_le_mul hh hh' (leading_pos hm h).le (by norm_num)).trans (by linarith)
  have ha : m < π/2 := by linarith [two_le_pi]
  by_contra! h0
  obtain ⟨d,hd,hd',he⟩ := (time_iff hm ha.le hp' hp1 (.inl ha) hu).mpr h0
  have h1 := (compare hm hm' hu hu' hd hd').1
  have h2 := cost_support h (div_pos hd hm) ((div_lt_one hm).mpr hd')
  have h3 : (1+8*m^2)*m*d/u = 2*(d/m)/(1-r^2) := by
    have hr : 0 < 1-r^2 := by nlinarith [h.1,h.2.1]
    unfold u mainTerm
    field_simp [hr.ne',hm.ne',(show 1+8*m^2 ≠ 0 by positivity)]
    ring
  linarith

lemma lower_time (hm : 0 < m) (hm' : m ≤ 1/8) (hp' : 0 < p) (hp1 : p ≤ 1)
    (h : Param p r) : (1-8*m^2)*mainTerm m r ≤ T m p := by
  have ha : m < π/2 := by linarith [two_le_pi]
  have ht := time_pos hm ha.le hp' hp1 (.inl ha)
  have h0 : 0 < 1-8*m^2 := by nlinarith
  by_contra! hh
  have hu : T m p ≤ m^2 := by
    have he : mainTerm m r ≤ m^2/2 := by
      unfold mainTerm
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg r)]
    nlinarith [mul_nonneg (sq_nonneg m) (leading_pos hm h).le]
  have hn : ¬ Two (T m p) m p := fun he =>
    (lt_irrefl _) ((time_iff hm ha.le hp' hp1 (.inl ha) ht).mp he)
  apply hn
  rcases h.1.eq_or_lt with hr|hr
  · subst r
    have he := h.2.2
    have he0 : odds 0 = 0 := by simp [odds,cost]
    rw [he0] at he
    have hp0 := congrArg Real.exp he
    rw [Real.exp_log hp',Real.exp_zero] at hp0
    subst p
    have h1 := (small_slope hm hm' ht hu hm (by linarith)).2
    have h2 : L (T m 1) m < 0 := by
      apply h1.trans_lt
      rw [sub_neg,div_lt_div_iff₀ hm (by positivity)]
      simp [mainTerm] at hh
      linarith
    apply (Two_cmp ht hm ha).mpr
    unfold L at h2
    rw [sub_neg,div_lt_iff₀ (sin_pos_of_pos_of_lt_pi hm (by linarith))] at h2
    unfold Cmp
    linarith
  · have hd := mul_pos hm hr
    have hd' := mul_lt_of_lt_one_right hm h.2.1
    have hl := (compare hm hm' ht hu hd hd').2
    rw [mul_div_cancel_left₀ _ hm.ne'] at hl
    refine ⟨m*r,hd,hd',hl.trans_lt ?_⟩
    rw [h.2.2,odds,sub_lt_sub_iff_left]
    have hr' : 0 < 1-r^2 := by nlinarith [h.2.1]
    rw [div_lt_div_iff₀ hr' ht]
    unfold mainTerm at hh
    linarith [mul_lt_mul_of_pos_right hh hr]

theorem small_angle (hm : 0 < m) (hm' : m ≤ 1/8) (hp' : 0 < p) (hp1 : p ≤ 1)
    (h : Param p r) : |T m p / mainTerm m r - 1| ≤ 8*m^2 := by
  have h0 := leading_pos hm h
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ h0,div_le_iff₀ h0]
  constructor <;> linarith [lower_time hm hm' hp' hp1 h,upper_time hm hm' hp' hp1 h]

end Heat
open Real Set Filter Topology
namespace Heat
variable {t a b p q m : ℝ}

/-! ## Statements in the original angle and a single coordinate chart -/
lemma complementary (t m p v : ℝ) : U t (π-m) p v = U t m p (π-v) := by
  unfold U K
  rw [show m-(π-v) = -(π-m-v) by ring,cos_neg,
      show m+(π-v) = 2*π-(π-m+v) by ring,cos_two_pi_sub]

lemma complementary_peak (t m p v : ℝ) :
    Peak (U t (π-m) p) v ↔ Peak (U t m p) (π-v) := by
  rw [Peak,Peak,eventually_nhdsWithin_iff,eventually_nhdsWithin_iff]
  constructor
  · intro h
    have hn : Tendsto (fun d => π-d) (𝓝 (π-v)) (𝓝 v) := by
      simpa using ((continuous_const.sub continuous_id : Continuous (fun d : ℝ => π-d)).tendsto (π-v))
    filter_upwards [hn.eventually h] with d hd hne
    have he := hd (show π-d ≠ v from fun e => hne (by linarith : d = π-v))
    rw [complementary,complementary,sub_sub_cancel] at he
    exact he
  · intro h
    have hn : Tendsto (fun d => π-d) (𝓝 v) (𝓝 (π-v)) :=
      tendsto_const_nhds.sub tendsto_id
    filter_upwards [hn.eventually h] with d hd hne
    rw [complementary,complementary]
    exact hd (show π-d ≠ π-v from fun e => hne (by linarith : d = v))

def circlePeaks (a p t : ℝ) :=
  {d | d ∈ Ico (-(a/2)) (2*π-a/2) ∧ Peak (U t (a/2) p) d}

lemma charts_eq (ha : 0 < a) (ha' : a ≤ π) (p t : ℝ) :
    circlePeaks a p t = Peaks t (a/2) p := by
  ext d
  constructor
  · rintro ⟨⟨hl,hr⟩,h⟩
    rcases le_or_gt d (a/2) with hd|hd
    · exact Or.inl ⟨⟨hl,hd⟩,h⟩
    refine Or.inr ⟨π-d,⟨⟨by linarith,by linarith⟩,(complementary_peak _ _ _ _).mpr ?_⟩,
      sub_sub_cancel _ _⟩
    rwa [sub_sub_cancel]
  · rintro (⟨⟨hl,hr⟩,h⟩|⟨v,⟨⟨hl,hr⟩,h⟩,rfl⟩)
    · exact ⟨⟨hl,by linarith⟩,h⟩
    exact ⟨⟨by linarith,by linarith⟩,(complementary_peak _ _ _ _).mp h⟩

/-- Angle a and ratio p of the weaker amplitude to the stronger amplitude. -/
def critical (a p : ℝ) : WithTop ℝ :=
  if a = π ∧ p = 1 then ⊤ else ↑(T (a/2) p)

theorem phase (ha : 0 < a) (ha' : a ≤ π) (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 < t) :
    Chart (circlePeaks a p t) ((t : WithTop ℝ) < critical a p) := by
  rw [charts_eq ha ha']
  have h := heat_circle ht (half_pos ha) (by linarith) hp hp'
  rw [show a/2 = π/2 ↔ a = π by constructor <;> intro he <;> linarith] at h
  unfold critical
  split_ifs with he <;> simpa [he] using h

theorem separation (ha : 0 < a) (hab : a < b) (hb : b ≤ π) (hp : 0 < p) (hp' : p ≤ 1) :
    critical a p < critical b p := by
  unfold critical
  rw [if_neg (show ¬ (a = π ∧ p = 1) from fun h => (hab.trans_le hb).ne h.1)]
  split_ifs with he
  · exact WithTop.coe_lt_top _
  apply WithTop.coe_lt_coe.mpr
  apply time_strict_angle (half_pos ha) (by linarith) (by linarith) hp hp'
  rcases hb.eq_or_lt with h|h
  · exact .inr (hp'.lt_of_ne fun h' => he ⟨h,h'⟩)
  exact .inl (by linarith)

theorem balance (ha : 0 < a) (ha' : a ≤ π) (hp : 0 < p) (hpq : p < q) (hq : q ≤ 1) :
    critical a p < critical a q := by
  unfold critical
  rw [if_neg (show ¬ (a = π ∧ p = 1) from fun h => (hpq.trans_le hq).ne h.2)]
  split_ifs with he
  · exact WithTop.coe_lt_top _
  apply WithTop.coe_lt_coe.mpr
  apply time_strict_p (half_pos ha) (by linarith) hp hpq hq
  rcases ha'.eq_or_lt with h|h
  · exact .inr (hq.lt_of_ne fun h' => he ⟨h,h'⟩)
  exact .inl (by linarith)

theorem expansion (ha : 0 < a) (ha' : a ≤ 1/4) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃! r, Param p r ∧ ∃ t : ℝ, critical a p = ↑t ∧ 0 < t ∧
      |t / (a^2*(1-r^2)/8) - 1| ≤ 2*a^2 := by
  have h : a < π := by linarith [Real.two_le_pi]
  obtain ⟨r,hr,hu⟩ := parameter hp hp'
  have he := small_angle (half_pos ha) (by linarith) hp hp' hr
  rw [show mainTerm (a/2) r = a^2*(1-r^2)/8 by unfold mainTerm; ring,
      show 8*(a/2)^2 = 2*a^2 by ring] at he
  exact ⟨r,⟨hr,T (a/2) p,by simp [critical,h.ne],
    time_pos (half_pos ha) (by linarith) hp hp' (.inl (by linarith)),he⟩,
    fun y hy => hu y hy.1⟩

#print axioms phase
#print axioms separation
#print axioms balance
#print axioms expansion
end Heat
open Real Set Filter Topology
namespace Heat

/-- The normalized theta product, stated as convergence of its partial products. -/
theorem jacobi (t x : ℝ) (ht : 0 < t) :
    HasProd (fun n : ℕ => (cosh ((2*n+1)*t) + cos x) /
      (cosh ((2*n+1)*t) - 1)) (K t x) := by
  have hs : Summable (fun n => log (pole t n + cos x) - log (pole t n + -1)) :=
    Summable.of_norm_bounded _ ((ws (half_pos ht) (le_refl (-1))).mul_left 2)
      (Abound (half_pos ht) (half_lt_self ht) (neg_one_le_cos _) (cos_le_one _))
  have h := (Real.continuous_exp.tendsto _).comp hs.hasSum
  apply Tendsto.congr' _ h
  filter_upwards with s
  simp only [Function.comp_apply,Real.exp_sum,Real.exp_sub]
  apply Finset.prod_congr rfl
  intro n _
  rw [Real.exp_log (den ht (neg_one_le_cos x) n),Real.exp_log (den ht le_rfl n)]
  simp only [pole,sub_eq_add_neg]

theorem finite_positive {a p : ℝ} (ha : 0 < a) (ha' : a ≤ π)
    (hp : 0 < p) (hp' : p ≤ 1) (hne : ¬ (a = π ∧ p = 1)) :
    ∃ v : ℝ, critical a p = ↑v ∧ 0 < v := by
  refine ⟨T (a/2) p,if_neg hne,time_pos (half_pos ha) (by linarith) hp hp' ?_⟩
  rcases ha'.eq_or_lt with h|h
  · exact .inr (hp'.lt_of_ne fun he => hne ⟨h,he⟩)
  exact .inl (by linarith)

#print axioms finite_positive
#print axioms jacobi
end Heat
