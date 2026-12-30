import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Real Finset Filter Set
open scoped Topology
namespace Cycle
set_option maxHeartbeats 600000

/-! ## Cosine modes and localization of the filtered point mass -/
def θ (n k : ℕ) : ℝ := k * π / n
def a (n k : ℕ) : ℝ := 2 * (n:ℝ)^2 * (1 - cos (θ n k))
def w (n k : ℕ) : ℝ := if k = n then 1/2 else 1
def z (k : ℕ) : ℝ := (-1)^k
def mode (n k : ℕ) (x : ℝ) := cos (x * θ n k)
def grid (n : ℕ) (u : ℕ → ℝ) (x : ℝ) :=
  (∑ k ∈ range (n+1), w n k * u k * mode n k x) - u 0/2

@[simp] lemma a0 (n : ℕ) : a n 0 = 0 := by simp [a, θ]
lemma wp (n k : ℕ) : 0 < w n k := by unfold w; split <;> norm_num
lemma inc {n i j : ℕ} (ij : i < j) (jn : j ≤ n) : a n i < a n j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < 2 * (n:ℝ)^2)
  apply sub_lt_sub_left
  apply cos_lt_cos_of_nonneg_of_le_pi (by unfold θ; positivity)
  · rw [θ, div_le_iff₀ hn, mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast jn) pi_pos.le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast ij) pi_pos) hn

lemma angle_end {n : ℕ} (hn : 0 < n) (k : ℕ) : (n:ℝ) * θ n k = k * π := by
  unfold θ
  field_simp
lemma mirror {n : ℕ} (hn : 0 < n) (k : ℕ) (x : ℝ) :
    mode n k (n-x) = z k * mode n k x := by
  unfold mode z
  rw [sub_mul, angle_end hn, cos_nat_mul_pi_sub]

lemma trap {n : ℕ} (_hn : 0 < n) (f : ℕ → ℝ) :
    2 * ((∑ k ∈ range (n+1), w n k * f k) - f 0 / 2) =
    ∑ k ∈ range n, (f k + f (k+1)) := by
  rw [sum_range_succ, sum_congr (rfl : range n = range n)
    (show ∀ k ∈ range n, w n k * f k = f k from fun k hk => by
      simp [w, (mem_range.mp hk).ne]), sum_add_distrib]
  have h := sum_range_succ' f n
  rw [sum_range_succ] at h
  rw [w, if_pos rfl]
  linarith

lemma grid_one {n j : ℕ} (hj : 0 < j) (h : j < 2*n) :
    grid n (fun _ => 1) j = 0 := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  let x := θ n j
  have hp : 0 < sin (x/2) := by
    apply sin_pos_of_pos_of_lt_pi (by unfold x θ; positivity)
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
    unfold x θ
    rw [div_lt_iff₀ hn']
    have hh : (j:ℝ) < 2*n := by exact_mod_cast h
    nlinarith [mul_lt_mul_of_pos_right hh pi_pos]
  have ht : ∀ k : ℕ, mode n k j = cos (k*x) := by
    intro k
    unfold mode x θ
    congr 1
    ring
  have e : 2 * grid n (fun _ => 1) j =
      ∑ k ∈ range n, (cos (k*x) + cos (((k+1:ℕ):ℝ)*x)) := by
    simpa [grid, ht] using trap hn (fun k => cos (k*x))
  suffices hh : 2 * grid n (fun _ => 1) j * sin (x/2) = 0 by
    exact (mul_eq_zero.mp (mul_eq_zero.mp hh |>.resolve_right hp.ne')).resolve_left (by norm_num)
  rw [e, sum_mul]
  calc
    _ = ∑ k ∈ range n, (sin (((k+1:ℕ):ℝ)*x) * cos (x/2) - sin (k*x) * cos (x/2)) := by
      refine sum_congr rfl fun k _ => ?_
      have e' := sin_sub (((k+1:ℕ):ℝ)*x) (x/2)
      rw [show ((k+1:ℕ):ℝ)*x - x/2 = k*x + x/2 by push_cast; ring, sin_add] at e'
      linarith
    _ = 0 := by
      rw [sum_range_sub (fun k : ℕ => sin (k*x)*cos (x/2)) n]
      simp [show (n:ℝ)*x = j*π from angle_end hn j, sin_nat_mul_pi]

lemma eig (n k : ℕ) (x : ℝ) :
    -a n k * mode n k x = (n:ℝ)^2 * (mode n k (x-1) + mode n k (x+1) - 2*mode n k x) := by
  unfold a mode
  rw [sub_mul, add_mul, one_mul, cos_sub, cos_add]
  ring


lemma move_grid (n : ℕ) (u : ℕ → ℝ) (x c : ℝ) :
    grid n (fun k => u k * (c-a n k)) x =
      c * grid n u x + (n:ℝ)^2 * (grid n u (x-1) + grid n u (x+1) - 2*grid n u x) := by
  unfold grid
  simp only [a0]
  have he : (∑ k ∈ range (n+1), w n k * (u k * (c-a n k)) * mode n k x) =
      c * (∑ k ∈ range (n+1), w n k * u k * mode n k x) + (n:ℝ)^2 *
      ((∑ k ∈ range (n+1), w n k * u k * mode n k (x-1)) +
      (∑ k ∈ range (n+1), w n k * u k * mode n k (x+1)) -
      2 * (∑ k ∈ range (n+1), w n k * u k * mode n k x)) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    linear_combination w n k * u k * eig n k x
  rw [he]
  ring

def coef (n r k : ℕ) := a n k * ∏ i ∈ range r, (a n (i+1)-a n k)
lemma next_coef (n r k : ℕ) : coef n (r+1) k = coef n r k * (a n (r+1)-a n k) := by
  simp [coef, prod_range_succ, mul_assoc]
lemma vanish {n r j : ℕ} (lo : r+1 < j) (hi : j+r+1 < 2*n) :
    grid n (coef n r) j = 0 := by
  induction r generalizing j with
  | zero =>
    have h := move_grid n (fun _ => -1) j 0
    have h0 (i : ℕ) (hi1 : 0 < i) (hi2 : i < 2*n) : grid n (fun _ => -1) i = 0 := by
      simpa [grid, neg_div, sub_eq_neg_add, add_comm] using congrArg Neg.neg (grid_one hi1 hi2)
    rw [show (j:ℝ)-1 = ↑(j-1) by rw [Nat.cast_sub (by omega : 1 ≤ j)]; norm_num,
        show (j:ℝ)+1 = ↑(j+1) by simp,
        h0 j (by omega) (by omega), h0 (j-1) (by omega) (by omega), h0 (j+1) (by omega) (by omega)] at h
    rw [show coef n 0 = fun k => a n k by funext k; simp [coef]]
    simpa using h
  | succ r ih =>
    rw [show coef n (r+1) = fun k => coef n r k * (a n (r+1)-a n k) from funext (next_coef n r),
      move_grid, show (j:ℝ)-1 = ↑(j-1) by rw [Nat.cast_sub (by omega : 1 ≤ j)]; norm_num,
      show (j:ℝ)+1 = ↑(j+1) by simp, ih (j:=j) (by omega) (by omega),
      ih (j:=j-1) (by omega) (by omega), ih (j:=j+1) (by omega) (by omega)]
    ring

set_option maxHeartbeats 600000

/-! ## Successive elimination of the slowest remaining mode -/
def wave (n : ℕ) (u : ℕ → ℝ) (c t : ℝ) :=
  ∑ k ∈ range (n+1), w n k * u k * exp ((c-a n k)*t)
lemma tilt (n : ℕ) (u : ℕ → ℝ) (c t : ℝ) :
    wave n u c t = exp (c*t) * wave n u 0 t := by
  unfold wave
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show (c-a n k)*t = c*t + (0-a n k)*t by ring, exp_add]
  ring

lemma waveDiff (n : ℕ) (u : ℕ → ℝ) (c t : ℝ) :
    HasDerivAt (wave n u c) (wave n (fun k => u k * (c-a n k)) c t) t := by
  unfold wave
  refine HasDerivAt.sum fun k _ => ?_
  convert (((hasDerivAt_id' t).const_mul (c-a n k)).exp.const_mul (w n k * u k)) using 1
  ring

def v (n r k : ℕ) := -z k * coef n r k
lemma v_step (n r : ℕ) (t : ℝ) :
    HasDerivAt (wave n (v n r) (a n (r+1)))
      (wave n (v n (r+1)) (a n (r+1)) t) t := by
  rw [show v n (r+1) = fun k => v n r k * (a n (r+1) - a n k) by
    funext k; simp [v, next_coef, mul_assoc]]
  exact waveDiff _ _ _ _

lemma v_zero {n r : ℕ} (hr : r+1 < n) (c : ℝ) : wave n (v n r) c 0 = 0 := by
  have h := vanish (n:=n) (j:=n) (r:=r) hr (by omega)
  have hm (k : ℕ) : mode n k n = z k := by
    simpa [mode] using mirror (show 0<n by omega) k 0
  simp only [grid, hm, show coef n r 0 = 0 by simp [coef], zero_div, sub_zero] at h
  unfold wave
  conv_rhs => rw [← neg_zero, ← h, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [v, mul_zero, exp_zero]
  ring

lemma v_last {n r : ℕ} (hr : r+1 = n) (t : ℝ) : 0 < wave n (v n r) 0 t := by
  unfold wave
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · apply mul_pos _ (exp_pos _)
    apply mul_pos (wp _ _)
    have ha := inc (show 0<n by omega) (le_refl n)
    rw [a0] at ha
    have he : v n r n = a n n * ∏ i ∈ range r, (a n n - a n (i+1)) := by
      unfold v coef z
      rw [show (∏ i ∈ range r, (a n (i+1) - a n n)) =
          ∏ i ∈ range r, -(a n n - a n (i+1)) by simp, prod_neg, card_range]
      rw [← hr, pow_succ]
      have hs : ((-1:ℝ)^r)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      linear_combination (a (r+1) (r+1) * ∏ i ∈ range r, (a (r+1) (r+1)-a (r+1) (i+1))) * hs
    rw [he]
    exact mul_pos ha (prod_pos fun i hi => sub_pos.mpr (inc (by have := mem_range.mp hi; omega) le_rfl))
  · intro k hk hkn
    by_cases h : k = 0
    · simp [v, coef, h]
    have hz : (∏ i ∈ range r, (a n (i+1)-a n k)) = 0 := by
      apply prod_eq_zero (mem_range.mpr (show k-1 < r by have := mem_range.mp hk; omega))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k), sub_self]
    simp [v, coef, hz]

lemma climbing {n r : ℕ} (_hr : r+1 < n)
    (hp : ∀ t : ℝ, 0 < t → 0 < wave n (v n (r+1)) 0 t) :
    StrictMonoOn (wave n (v n r) (a n (r+1))) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_iff_continuousAt.mpr fun t => (v_step n r t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    rw [(v_step n r t).deriv, tilt]
    exact mul_pos (exp_pos _) (hp t ht)

lemma v_pos {n r : ℕ} (hr : r < n) (t : ℝ) (ht : 0 < t) :
    0 < wave n (v n r) 0 t := by
  by_cases h : r+1 = n
  · exact v_last h t
  have hl : r+1 < n := by omega
  have hv := climbing hl (fun s hs => v_pos hl s hs) (left_mem_Ici) (mem_Ici.mpr ht.le) ht
  rw [v_zero hl, tilt] at hv
  exact pos_of_mul_pos_right hv (exp_pos _).le
termination_by n-r


def mix (n : ℕ) (q : ℝ) (k : ℕ) := (q+z k)*a n k
def F (n : ℕ) (q t : ℝ) := wave n (mix n q) 0 t

lemma splitF (n : ℕ) (q t c : ℝ) :
    exp (c*t) * F n q t = q * wave n (a n) c t - wave n (v n 0) c t := by
  unfold F
  rw [← tilt]
  unfold wave
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [mix, v, coef]
  ring

lemma positive_a {n k : ℕ} (hk : 0<k) (h : k ≤ n) : 0 < a n k := by
  simpa using inc hk h

lemma falls {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0 ≤ q) :
    StrictAntiOn (fun t => exp (a n 1*t) * F n q t) (Ici 0) := by
  intro t ht s hs hts
  simp only [splitF]
  refine lt_of_le_of_lt (sub_le_sub_right ?_ _) (sub_lt_sub_left (climbing (n:=n) (r:=0) hn (fun u hu => v_pos hn u hu) ht hs hts) _)
  apply mul_le_mul_of_nonneg_left _ hq
  refine sum_le_sum fun k hk => ?_
  by_cases h : k = 0
  · simp [h]
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have ha : a n 1 ≤ a n k := by
    rcases (show 1 ≤ k by omega).eq_or_lt with e|e
    · rw [e]
    exact (inc e hkn).le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hts.le (sub_nonpos.mpr ha)))
    (mul_pos (wp _ _) (positive_a (by omega) hkn)).le

lemma decay {x : ℝ} (hx : x < 0) :
    Tendsto (fun t : ℝ => exp (x*t)) atTop (𝓝 0) := by
  exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hx)

lemma far {n : ℕ} (hn : 2 ≤ n) (q : ℝ) :
    Tendsto (fun t => exp (a n 1*t) * F n q t) atTop (𝓝 ((q-1)*a n 1)) := by
  simp only [F, ← tilt]
  unfold wave
  have e : (q-1)*a n 1 = ∑ k ∈ range (n+1), if k = 1 then (q-1)*a n 1 else 0 := by
    simp [show 1 < n+1 by omega]
  rw [e]
  refine tendsto_finset_sum _ fun k hk => ?_
  by_cases h : k = 1
  · simp [h, mix, z, w, show 1 ≠ n by omega, sub_eq_add_neg]
  by_cases h0 : k = 0
  · simp [h0, mix]
  rw [if_neg h]
  have hkn := mem_range.mp hk
  simpa using (decay (sub_neg.mpr (inc (show 1<k by omega) (show k≤n by omega)))).const_mul
    (w n k * mix n q k)

lemma finiteRoot {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 0<q) (hq' : q<1) :
    ∃! t : ℝ, 0 < t ∧ F n q t = 0 := by
  let f := fun t => exp (a n 1*t)*F n q t
  have h0 : 0 < f 0 := by
    unfold f
    rw [splitF, v_zero hn, sub_zero]
    apply mul_pos hq
    apply sum_pos' _ ⟨1, mem_range.mpr (by omega), mul_pos
      (mul_pos (wp _ _) (positive_a (by decide) (by omega))) (exp_pos _)⟩
    intro i hi
    by_cases h : i = 0
    · simp [h]
    exact (mul_pos (mul_pos (wp _ _) (positive_a (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi)))) (exp_pos _)).le
  obtain ⟨T,hT,hf⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((far hn q).eventually (gt_mem_nhds (mul_neg_of_neg_of_pos (sub_neg.mpr hq')
      (positive_a (by decide) (by omega)))))).exists
  have hc : Continuous f := by
    apply Continuous.mul (by fun_prop)
    exact continuous_iff_continuousAt.mpr fun t => (waveDiff n (mix n q) 0 t).continuousAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hT.le hc.continuousOn (show 0 ∈ Icc (f T) (f 0) from ⟨hf.le,h0.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 (by intro e; exact (ne_of_gt h0) ((congrArg f e).trans he)),
    (mul_eq_zero.mp he).resolve_left (exp_pos _).ne'⟩, ?_⟩
  rintro t ⟨ht,ht'⟩
  apply (falls hn hq.le).injOn (mem_Ici.mpr ht.le) (mem_Ici.mpr hs.1)
  exact (by unfold f; rw [ht', mul_zero] : f t = 0).trans he.symm

set_option maxHeartbeats 600000

/-! ## Second-order dispersion of the cycle eigenvalues -/
def u (k : ℕ) := (k:ℝ)*π/2
def b (k : ℕ) := 4 * (u k)^2
def d (n k : ℕ) := (n:ℝ) * sin (u k/n)
def loss (n k : ℕ) := (n:ℝ)^2 * (b k-a n k)

lemma up (k : ℕ) : 0 ≤ u k := by unfold u; positivity
lemma bp (k : ℕ) : 0 ≤ b k := by unfold b; positivity
lemma b_eq (k : ℕ) : b k = π^2 * (k:ℝ)^2 := by unfold b u; ring
lemma a_eq (n k : ℕ) : a n k = 4 * (d n k)^2 := by
  unfold d
  rw [mul_pow, sin_sq_eq_half_sub, show 2 * (u k/n) = θ n k by unfold u θ; ring]
  unfold a
  ring

lemma bounds {n k : ℕ} (hn : 0<n) (hk : k ≤ n) :
    4*(k:ℝ)^2 ≤ a n k ∧ a n k ≤ b k ∧ 0 ≤ loss n k ∧ loss n k ≤ (b k)^2 := by
  have h : 0 < (n:ℝ) := by positivity
  have hu := up k
  have h1 : (k:ℝ) ≤ d n k := by
    have hl := le_sin_mul (show (0:ℝ) ≤ k/n by positivity)
      ((div_le_one h).mpr (by exact_mod_cast hk))
    rw [show π/2*((k:ℝ)/n) = u k/n by unfold u; ring] at hl
    exact (div_le_iff₀' h).mp hl
  have h2 : d n k ≤ u k := (le_div_iff₀' h).mp (sin_le (by positivity))
  have h3 : 0 ≤ d n k := le_trans (by positivity) h1
  have hab : a n k ≤ b k := by rw [a_eq,b]; gcongr
  refine ⟨by rw [a_eq]; gcongr, hab, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hab), ?_⟩
  have h4 : (n:ℝ)^2 * (u k - d n k) ≤ (u k)^3 := by
    rcases le_or_gt (u k) n with hh|hh
    · have he : u k/n - sin (u k/n) ≤ (u k/n)^3 := by
        have he := neg_le_of_abs_le (sin_bound (x:=u k/n) (by
          rw [abs_of_nonneg (by positivity : 0 ≤ u k/n)]
          exact (div_le_one h).mpr hh))
        rw [abs_of_nonneg (by positivity : 0 ≤ u k/n)] at he
        have hle := pow_le_pow_of_le_one (show 0 ≤ u k/n by positivity)
          ((div_le_one h).mpr hh) (show 3 ≤ 4 by decide)
        linarith [show 0 ≤ (u k/n)^3 by positivity]
      calc
        _ = (n:ℝ)^3 * (u k/n - sin (u k/n)) := by unfold d; field_simp; ring
        _ ≤ (n:ℝ)^3 * (u k/n)^3 := mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by field_simp
    · calc
        _ ≤ (u k)^2 * u k := by gcongr <;> linarith
        _ = _ := by ring
  rw [loss,a_eq,b]
  calc
    _ = 4*((n:ℝ)^2*(u k-d n k))*(u k+d n k) := by ring
    _ ≤ 4*(u k)^3*(u k+u k) := by gcongr
    _ ≤ _ := by nlinarith [show 0 ≤ u k ^ 4 by positivity]

lemma small (x : ℝ) : Tendsto (fun n : ℕ => x / (n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
lemma small2 (x : ℝ) : Tendsto (fun n : ℕ => x / (n:ℝ)^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show 2 ≠ 0 by decide)).comp tendsto_natCast_atTop_atTop)

lemma unscale {f : ℕ → ℝ} {x : ℝ} (h : Tendsto (fun n : ℕ => (n:ℝ)^2 * f n) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 0) := by
  apply (show Tendsto (fun n : ℕ => (n:ℝ)^2 * f n * (1/(n:ℝ)^2)) atTop (𝓝 0) by
    simpa only [mul_zero] using h.mul (small2 1)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp

lemma disp (k : ℕ) : Tendsto (fun n => loss n k) atTop (𝓝 (b k^2/12)) := by
  have hu := up k
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2*(u k - d n k)) atTop (𝓝 (u k^3/6)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g:=fun n : ℕ =>
      u k^4 * (5/96) / (n:ℝ)) ?_ (small _)
    filter_upwards [eventually_gt_atTop 0, (small (u k)).eventually (gt_mem_nhds zero_lt_one)] with n hn hx
    have he := sin_bound (x:=u k/n) (by rw [abs_of_nonneg (by positivity : 0 ≤ u k/n)]; exact hx.le)
    rw [abs_of_nonneg (by positivity : 0 ≤ u k/n)] at he
    rw [Real.norm_eq_abs, show (n:ℝ)^2*(u k-d n k) - u k^3/6 =
      -(n:ℝ)^3*(sin (u k/n)-(u k/n-(u k/n)^3/6)) by unfold d; field_simp; ring,
      abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq (by field_simp; ring)
  have hd : Tendsto (fun n => d n k) atTop (𝓝 (u k)) := by
    simpa using (tendsto_const_nhds (x:=u k)).sub (unscale (f:=fun n => u k-d n k) ht)
  convert (ht.const_mul 4).mul (hd.const_add (u k)) using 1
  · funext n; unfold loss; rw [a_eq,b]; ring
  · rw [b]; ring
lemma alim (k : ℕ) : Tendsto (fun n => a n k) atTop (𝓝 (b k)) := by
  simpa using (tendsto_const_nhds (x:=b k)).sub (unscale (f:=fun n => b k-a n k) (disp k))

set_option maxHeartbeats 600000

/-! ## Dominated convergence at moving test times -/
lemma low (k : ℕ) : 4*(k:ℝ)^2 ≤ b k :=
  let h := bounds (Nat.succ_pos k) (Nat.le_succ k)
  h.1.trans h.2.1
lemma kn (k : ℕ) : (k:ℝ) ≤ (k:ℝ)^2 := by
  exact_mod_cast (show k ≤ k^2 by simpa [sq] using Nat.le_mul_self k)
lemma kb (k : ℕ) : (k:ℝ) ≤ b k := by linarith [kn k, low k, sq_nonneg (k:ℝ)]
lemma zabs (k : ℕ) : |z k| = 1 := by simp [z,abs_pow]
lemma cabs (q : ℝ) (k : ℕ) : |q+z k| ≤ |q|+1 := by simpa [zabs] using abs_add_le q (z k)
def P (q s : ℝ) (k : ℕ) := (q+z k)*b k*exp (-b k*s)
def L (q s : ℝ) := ∑' k, P q s k
def J (q s c : ℝ) (k : ℕ) :=
  (q+z k)*(-(b k^2/12) * exp (-b k*s) + b k*((b k^2/12*s-b k*c)*exp (-b k*s)))
def R (q s c : ℝ) := ∑' k, J q s c k
def term (q s : ℝ) (n k : ℕ) :=
  if k ≤ n then (q+z k)*(w n k*a n k*exp (-a n k*s)) else 0

lemma sum_term (q s : ℝ) (n : ℕ) :
    HasSum (term q s n) (F n q s) := by
  have h : HasSum (term q s n) (∑ k ∈ range (n+1), term q s n k) := hasSum_sum_of_ne_finset_zero
    (by intro k hk; simp [term, show ¬ k ≤ n by simp at hk; omega])
  convert h using 1
  unfold F wave
  refine sum_congr rfl fun k hk => ?_
  rw [term, if_pos (Nat.lt_succ_iff.mp (mem_range.mp hk)),mix]
  ring

lemma gauss (p : ℕ) {r : ℝ} (hr : 0<r) :
    Summable (fun k => b k^p * exp (-r*k)) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul (2*p) hr).mul_left ((π^2)^p)
  simpa only [b_eq,mul_pow,pow_mul,mul_assoc] using h

lemma pbound {s r : ℝ} (hr : 0 < r) (hs : r ≤ s) (q : ℝ) (k : ℕ) :
    ‖P q s k‖ ≤ (|q|+1)*(b k^1*exp (-r*k)) := by
  have hb := bp k
  rw [P, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_pos (exp_pos _), pow_one, ← mul_assoc]
  have h : -b k*s ≤ -r*k := by nlinarith [mul_le_mul (kb k) hs hr.le hb]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (cabs _ _) hb) (exp_le_exp.mpr h) (exp_pos _).le (by positivity)
lemma psum (q : ℝ) {s : ℝ} (hs : 0<s) : Summable (P q s) :=
  Summable.of_norm_bounded _ ((gauss 1 hs).mul_left (|q|+1)) (pbound hs le_rfl q)

def trial (s c : ℝ) (n : ℕ) := s + c/(n:ℝ)^2
lemma trialLim (s c : ℝ) : Tendsto (trial s c) atTop (𝓝 s) := by
  simpa only [add_zero] using (small2 c).const_add s

def err (q s c : ℝ) (n k : ℕ) :=
  (n:ℝ)^2*(term q (trial s c n) n k - P q s k)
lemma exptan (x y : ℝ) : (y-x)*exp x ≤ exp y - exp x := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, sub_add_cancel] at h
  linarith
lemma expstep (s c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(exp (-a n k*trial s c n)-exp (-b k*s)))
      atTop (𝓝 ((b k^2/12*s-b k*c)*exp (-b k*s))) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^2*((-a n k*trial s c n)-(-b k*s)))
      atTop (𝓝 (b k^2/12*s-b k*c)) := by
    apply (((disp k).mul_const s).sub ((alim k).mul_const c)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold trial loss
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ht.mul_const _) (ht.mul
    (((alim k).neg.mul (trialLim s c)).rexp)) (fun n => ?_) (fun n => ?_)
  · simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exptan _ _) (sq_nonneg _)
  · simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [exptan (-a n k*trial s c n) (-b k*s)]

lemma errLim (q s c : ℝ) (k : ℕ) :
    Tendsto (fun n => err q s c n k) atTop (𝓝 (J q s c k)) := by
  apply ((((disp k).neg.mul (((alim k).neg.mul (trialLim s c)).rexp)).add
      ((expstep s c k).const_mul (b k))).const_mul (q+z k)).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp only [err,term,if_pos hn.le,w,if_neg hn.ne,P,loss]
  ring

lemma expdiff {x y D E : ℝ} (hx : exp x ≤ E) (hy : exp y ≤ E)
    (hd : |y-x| ≤ D) : |exp y - exp x| ≤ D*E := by
  have hp : 0 ≤ D := (abs_nonneg _).trans hd
  have h1 := mul_le_mul (abs_le.mp hd).2 hy (exp_pos _).le hp
  have h2 := mul_le_mul (show x-y ≤ D by linarith [(abs_le.mp hd).1]) hx (exp_pos _).le hp
  exact abs_le.mpr ⟨by linarith [exptan x y],by linarith [exptan y x]⟩


def major (q s c : ℝ) (k : ℕ) :=
  (|q|+1)*((2+|c|)*(b k^2*exp (-(s/2)*k)) + s*(b k^3*exp (-(s/2)*k)))
lemma summMajor (q c : ℝ) {s : ℝ} (hs : 0<s) : Summable (major q s c) :=
  (((gauss 2 (half_pos hs)).mul_left (2+|c|)).add
    ((gauss 3 (half_pos hs)).mul_left s)).mul_left (|q|+1)

lemma expScaled {x y N D E : ℝ} (hn : 0<N) (hx : exp x ≤ E) (hy : exp y ≤ E)
    (hd : |N*(y-x)| ≤ D) : |N*(exp y-exp x)| ≤ D*E := by
  rw [abs_mul, abs_of_pos hn] at hd ⊢
  have h := expdiff hx hy ((le_div_iff₀' hn).mpr hd)
  exact (mul_le_mul_of_nonneg_left h hn.le).trans_eq (by field_simp)

lemma majorized (q c : ℝ) {s : ℝ} (hs : 0<s) {n : ℕ} (hn : 0<n)
    (ht : s/2 ≤ trial s c n) (k : ℕ) : ‖err q s c n k‖ ≤ major q s c k := by
  have hb := bp k
  have hn' : 0 < (n:ℝ)^2 := by positivity
  let E := exp (-(s/2)*k)
  have he : 0 < E := exp_pos _
  have hx : exp (-b k*s) ≤ E := exp_le_exp.mpr (by
    nlinarith [mul_le_mul (kb k) (show s/2 ≤ s by linarith) (half_pos hs).le hb])
  let A := if k ≤ n then w n k * a n k else 0
  let Y := if k ≤ n then -a n k*trial s c n else -b k*s
  have hy : exp Y ≤ E := by
    unfold Y
    split
    · rename_i h
      have ha : (k:ℝ) ≤ a n k := by linarith [(bounds hn h).1,kn k,sq_nonneg (k:ℝ)]
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul ha ht (half_pos hs).le (le_trans (by positivity) ha)]
    · exact hx
  have e : err q s c n k = (q+z k)*((n:ℝ)^2*(A*exp Y-b k*exp (-b k*s))) := by
    unfold err term P A Y
    split <;> ring
  rw [Real.norm_eq_abs,e,abs_mul,major]
  refine mul_le_mul (cabs _ _) ?_ (abs_nonneg _) (by positivity)
  change _ ≤ (2+|c|)*(b k^2*E) + s*(b k^3*E)
  by_cases hk : k<n
  · have ha := bounds hn hk.le
    have hnn : 0 ≤ a n k := le_trans (by positivity) ha.1
    have hd : |(n:ℝ)^2*(Y- -b k*s)| ≤ b k^2*s + b k*|c| := by
      rw [show (n:ℝ)^2*(Y- -b k*s) = loss n k*s - a n k*c by
            unfold Y loss trial; rw [if_pos hk.le]; field_simp; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha.2.2.1,abs_of_pos hs,abs_of_nonneg hnn]
      exact add_le_add (mul_le_mul_of_nonneg_right ha.2.2.2 hs.le)
        (mul_le_mul_of_nonneg_right ha.2.1 (abs_nonneg _))
    rw [show (n:ℝ)^2*(A*exp Y-b k*exp (-b k*s)) =
       -(loss n k)*exp Y + b k*((n:ℝ)^2*(exp Y-exp (-b k*s))) by
        simp only [A,if_pos hk.le,w,if_neg hk.ne,loss]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg ha.2.2.1,abs_of_pos (exp_pos _),abs_of_nonneg hb]
    refine (add_le_add (mul_le_mul ha.2.2.2 hy (exp_pos _).le (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (expScaled hn' hx hy hd) hb)).trans ?_
    linarith [show 0 ≤ b k^2*E by positivity]
  · have hn2 : (n:ℝ)^2 ≤ b k := by
      have h : (n:ℝ)^2 ≤ (k:ℝ)^2 := by gcongr; omega
      linarith [low k,sq_nonneg (k:ℝ)]
    have hA : 0 ≤ A ∧ A ≤ b k := by
      unfold A
      split
      · rename_i h
        have h' := bounds hn h
        have hw : w n k ≤ 1 := by unfold w; split <;> norm_num
        have ha : 0 ≤ a n k := le_trans (by positivity) h'.1
        exact ⟨mul_nonneg (wp _ _).le ha,(mul_le_of_le_one_left ha hw).trans h'.2.1⟩
      · exact ⟨le_rfl,hb⟩
    rw [abs_mul,abs_of_pos hn']
    have hl := abs_sub (A*exp Y) (b k*exp (-b k*s))
    rw [abs_of_nonneg (mul_nonneg hA.1 (exp_pos _).le),
        abs_of_nonneg (mul_nonneg hb (exp_pos _).le)] at hl
    refine (mul_le_mul hn2 (hl.trans (add_le_add (mul_le_mul hA.2 hy (exp_pos _).le hb)
      (mul_le_mul_of_nonneg_left hx hb))) (abs_nonneg _) hb).trans ?_
    linarith [show 0 ≤ |c| *(b k^2*E) by positivity,show 0 ≤ s*(b k^3*E) by positivity]

lemma corrected (q c : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * (F n q (trial s c n)-L q s)) atTop (𝓝 (R q s c)) := by
  have h : Tendsto (fun n => ∑' k, err q s c n k) atTop (𝓝 (R q s c)) := by
    apply tendsto_tsum_of_dominated_convergence (summMajor q c hs) (errLim q s c)
    filter_upwards [eventually_gt_atTop 0, (trialLim s c).eventually (lt_mem_nhds (half_lt_self hs))] with n hn ht
    exact majorized q c hs hn ht.le
  exact h.congr fun n => (((sum_term q (trial s c n) n).sub (psum q hs).hasSum).mul_left ((n:ℝ)^2)).tsum_eq

lemma converges (q : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun n => F n q s) atTop (𝓝 (L q s)) := by
  have h := unscale (f:=fun n => F n q (trial s 0 n)-L q s) (corrected q 0 hs)
  simpa [trial] using h.add_const (L q s)

set_option maxHeartbeats 600000

def P' (q s : ℝ) (k : ℕ) := -b k*P q s k
def D (q s : ℝ) := ∑' k, P' q s k
def H (q s : ℝ) := exp (b 1*s)*L q s
lemma dbound {s r : ℝ} (hr : 0<r) (hs : r≤s) (q : ℝ) (k : ℕ) :
    ‖P' q s k‖ ≤ (|q|+1)*(b k^2*exp (-r*k)) := by
  rw [P',norm_mul,norm_neg,Real.norm_of_nonneg (bp k)]
  exact (mul_le_mul_of_nonneg_left (pbound hr hs q k) (bp k)).trans_eq (by ring)
lemma dsum (q : ℝ) {s : ℝ} (hs : 0<s) : Summable (P' q s) :=
  Summable.of_norm_bounded _ ((gauss 2 hs).mul_left (|q|+1)) (dbound hs le_rfl q)
lemma Ldiff (q : ℝ) {s : ℝ} (hs : 0<s) : HasDerivAt (L q) (D q s) s := by
  have hm : s ∈ Ioi (s/2) := half_lt_self hs
  refine hasDerivAt_tsum_of_isPreconnected (g:=fun k t => P q t k) (g':=fun k t => P' q t k)
    ((gauss 2 (half_pos hs)).mul_left (|q|+1)) isOpen_Ioi (convex_Ioi _).isPreconnected
    ?_ (fun k t ht => dbound (half_pos hs) (le_of_lt ht) q k) hm (psum q hs) hm
  intro k t _
  convert (((hasDerivAt_id' t).const_mul (-b k)).exp.const_mul ((q+z k)*b k)) using 1
  unfold P' P
  ring
lemma Hdiff (q : ℝ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (H q) (exp (b 1*s)*(b 1*L q s+D q s)) s := by
  convert (((hasDerivAt_id' s).const_mul (b 1)).exp.mul (Ldiff q hs)) using 1
  ring
lemma noninc : AntitoneOn (H 0) (Ioi 0) := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto
    ((((alim 1).mul_const y).rexp).mul (converges 0 hy))
    ((((alim 1).mul_const x).rexp).mul (converges 0 hx))
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (falls hn (le_refl (0:ℝ))).antitoneOn (mem_Ici.mpr (mem_Ioi.mp hx).le) (mem_Ici.mpr (mem_Ioi.mp hy).le) hxy

lemma strict_b {k : ℕ} (hk : 1<k) : b 1 < b k := by
  rw [b_eq,b_eq]
  gcongr
lemma b1 : 0 < b 1 := by rw [b_eq]; norm_num; positivity
lemma baseD {s : ℝ} (hs : 0<s) : b 1*L 0 s+D 0 s ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (exp_pos (b 1*s))
  apply le_of_tendsto (Hdiff 0 hs).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
    (sub_nonpos.mpr (noninc hs (show 0 < s+t by positivity) (by linarith)))

lemma negative {s q : ℝ} (hs : 0<s) (hq : 0<q) : b 1*L q s+D q s < 0 := by
  let f := fun p k => b 1*P p s k + P' p s k
  have hf (p : ℝ) : HasSum (f p) (b 1*L p s+D p s) :=
    ((psum p hs).hasSum.mul_left _).add (dsum p hs).hasSum
  have hd (k : ℕ) : f q k - f 0 k = (b 1-b k)*q*b k*exp (-b k*s) := by
    unfold f P' P
    ring
  refine lt_of_lt_of_le (hasSum_lt (i:=2) ?_ ?_ (hf q) (hf 0)) (baseD hs)
  · intro k
    rw [← sub_nonpos,hd]
    by_cases hk : k=0
    · simp [hk,b_eq]
    have h : b 1 ≤ b k := by
      rcases (show 1≤k by omega).eq_or_lt with e|e
      · rw [e]
      exact (strict_b e).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hq.le) (bp _)) (exp_pos _).le
  · rw [← sub_neg,hd]
    have ht := strict_b (show 1<2 by decide)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hq) (b1.trans ht)) (exp_pos _)
lemma Hfalls {q : ℝ} (hq : 0<q) : StrictAntiOn (H q) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun s hs => (Hdiff q hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ioi] at hs
  rw [(Hdiff q hs).deriv]
  exact mul_neg_of_pos_of_neg (exp_pos _) (negative hs hq)


def Q (q s : ℝ) (k : ℕ) := (q+z k)*b k*exp ((b 1-b k)*s)
lemma qsum (q : ℝ) {s : ℝ} (hs : 0<s) : HasSum (Q q s) (H q s) := by
  have he : Q q s = fun k => exp (b 1*s)*P q s k := by
    funext k
    unfold Q P
    rw [show (b 1-b k)*s = b 1*s + -b k*s by ring,exp_add]
    ring
  rw [he]; exact (psum q hs).hasSum.mul_left _
lemma late (q : ℝ) : Tendsto (H q) atTop (𝓝 ((q-1)*b 1)) := by
  let g := fun k : ℕ => if k = 1 then (q-1)*b 1 else 0
  have ht : Tendsto (fun t => ∑' k, Q q t k) atTop (𝓝 (∑' k, g k)) := by
    refine tendsto_tsum_of_dominated_convergence (qsum q zero_lt_one).summable.abs ?_ ?_
    · intro k
      rcases lt_trichotomy k 1 with h|h|h
      · simp [show k=0 by omega,Q,g,b_eq]
      · simp [h,Q,z,g,sub_eq_add_neg]
      · simpa [Q,g,h.ne'] using (decay (sub_neg.mpr (strict_b h))).const_mul ((q+z k)*b k)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht k
      by_cases h : k=0
      · simp [Q,h,b_eq]
      have hk : b 1 ≤ b k := by
        rcases (show 1 ≤ k by omega).eq_or_lt with e|e
        · rw [e]
        exact (strict_b e).le
      simp only [Q,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht (sub_nonpos.mpr hk))) (by positivity)
  rw [show (∑' k, g k) = (q-1)*b 1 by simp [g]] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact (qsum q hs).tsum_eq
lemma early {q : ℝ} (hq : 0<q) : ∃ s : ℝ, 0<s ∧ 0 < H q s := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-H 0 1/q)
  have h0 : -H 0 1 < q*b k*exp ((b 1-b k)*0) := by
    rw [mul_zero, exp_zero, mul_one]
    exact ((div_lt_iff₀' hq).mp hk).trans_le (mul_le_mul_of_nonneg_left (kb _) hq.le)
  have hcont : Continuous (fun s => q*b k*exp ((b 1-b k)*s)) := by fun_prop
  have hh' : ∀ᶠ s in 𝓝 (0:ℝ), -H 0 1 < q*b k*exp ((b 1-b k)*s) :=
    hcont.continuousAt.tendsto.eventually (lt_mem_nhds h0)
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < 1 ∧ -H 0 1 < q*b k*exp ((b 1-b k)*s) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds hh'] with s hs ht hu
    exact ⟨hs,ht,hu⟩
  obtain ⟨s,hs,hs1,hh⟩ := he.exists
  refine ⟨s,hs,?_⟩
  have hd := (qsum q hs).sub (qsum 0 hs)
  have e (i : ℕ) : Q q s i - Q 0 s i = q*b i*exp ((b 1-b i)*s) := by unfold Q; ring
  have hl : Q q s k - Q 0 s k ≤ H q s - H 0 s := by
    rw [← hd.tsum_eq]
    apply hd.summable.le_tsum k
    intro i _
    rw [e]
    exact mul_nonneg (mul_nonneg hq.le (bp i)) (exp_pos _).le
  rw [e] at hl
  linarith [noninc (mem_Ioi.mpr hs) (mem_Ioi.mpr (zero_lt_one : (0:ℝ)<1)) hs1.le]

lemma limitRoot {q : ℝ} (hq : 0<q) (hq' : q<1) :
    ∃! t, 0<t ∧ L q t = 0 := by
  obtain ⟨x,hx,h0⟩ := early hq
  obtain ⟨y,hy,h1⟩ := ((eventually_gt_atTop x).and ((late q).eventually
    (gt_mem_nhds (mul_neg_of_neg_of_pos (sub_neg.mpr hq') b1)))).exists
  have hc : ContinuousOn (H q) (Icc x y) :=
    fun _ ht => (Hdiff q (hx.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hy.le hc (show 0 ∈ Icc (H q y) (H q x) from ⟨h1.le,h0.le⟩)
  have hp := hx.trans_le hs.1
  refine ⟨s, ⟨hp,(mul_eq_zero.mp he).resolve_left (exp_pos _).ne'⟩, ?_⟩
  rintro t ⟨ht,ht'⟩
  apply (Hfalls hq).injOn ht hp
  rw [he,H,ht',mul_zero]

set_option maxHeartbeats 600000

/-- Fold the cycle by distance from the weak point. Time is divided by n². -/
def heat (n : ℕ) (q t x : ℝ) :=
  grid n (fun k => (q+z k)*exp (-a n k*t)) x / n

lemma origin {n : ℕ} (hn : 0<n) : grid n (fun _ => 1) 0 = n := by
  have h := trap hn (fun _ => 1)
  simp [grid, mode]
  simp at h
  linarith
theorem initial {n j : ℕ} (hn : 0<n) (hj : j≤n) (q : ℝ) :
    heat n q 0 j = (if j=0 then q else 0) + (if j=n then 1 else 0) := by
  have e : grid n (fun k => (q+z k)*exp (-a n k*0)) j =
      q * grid n (fun _ => 1) j + grid n (fun _ => 1) (n-j) := by
    simp only [grid, mirror hn, mul_zero, exp_zero, mul_one]
    have h : (∑ k ∈ range (n+1), w n k * (q+z k) * mode n k j) =
        q * (∑ k ∈ range (n+1), w n k * mode n k j) +
        ∑ k ∈ range (n+1), w n k * (z k * mode n k j) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h,show z 0 = 1 by simp [z]]
    ring
  have h1 (i : ℕ) (hi : i ≤ n) : grid n (fun _ => 1) i = if i=0 then (n:ℝ) else 0 := by
    split
    · subst i; simpa using origin hn
    exact grid_one (by omega) (by omega)
  unfold heat
  rw [e,← Nat.cast_sub hj,h1 j hj,h1 (n-j) (by omega)]
  simp only [show n-j=0 ↔ j=n by omega]
  field_simp
  split_ifs <;> ring

theorem heatODE (n : ℕ) (q t x : ℝ) :
    HasDerivAt (fun s => heat n q s x)
      ((n:ℝ)^2 * (heat n q t (x-1) + heat n q t (x+1) - 2*heat n q t x)) t := by
  let U := fun k => (q+z k)*exp (-a n k*t)
  have h : HasDerivAt (fun s => ∑ k ∈ range (n+1), w n k *
        ((q+z k)*exp (-a n k*s)) * mode n k x)
      (∑ k ∈ range (n+1), w n k * (U k * (0-a n k)) * mode n k x) t := by
    refine HasDerivAt.sum fun k _ => ?_
    convert ((((hasDerivAt_id' t).const_mul (-a n k)).exp.const_mul (q+z k)).const_mul
      (w n k)).mul_const (mode n k x) using 1
    unfold U
    ring
  have hd : HasDerivAt (fun s => heat n q s x)
      (grid n (fun k => U k * (0-a n k)) x / n) t := by
    simpa only [heat,grid,a0,neg_zero,zero_mul,exp_zero,mul_one,sub_zero,mul_zero,zero_div] using
      (h.sub_const ((q+z 0)/2)).div_const (n:ℝ)
  rw [move_grid] at hd
  change HasDerivAt _ ((n:ℝ)^2*(grid n U (x-1)/n + grid n U (x+1)/n - 2*(grid n U x/n))) _
  convert hd using 1
  ring

lemma evenHeat (n : ℕ) (q t : ℝ) : heat n q t (-1) = heat n q t 1 := by
  simp [heat,grid,mode]
lemma reflectEnd {n : ℕ} (hn : 0<n) (q t : ℝ) :
    heat n q t (n+1) = heat n q t (n-1) := by
  have h (k : ℕ) : mode n k (n+1) = mode n k (n-1) := by
    rw [← sub_neg_eq_add,mirror hn,mirror hn]
    simp [mode]
  simp only [heat,grid,h]

theorem weakGap (n : ℕ) (q t : ℝ) :
    2*(n:ℝ)^3*(heat n q t 0 - heat n q t 1) = F n q t := by
  by_cases hn : n = 0
  · simp [hn,F,wave,mix]
  unfold heat grid
  rw [show ∀ x y z : ℝ, 2*(n:ℝ)^3*((x-z)/n-(y-z)/n) = 2*(n:ℝ)^2*(x-y) by
        intros; field_simp; ring,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mode,zero_mul,cos_zero,one_mul,mix,a]
  ring


def root (n : ℕ) (q : ℝ) := Classical.epsilon (fun t : ℝ => 0<t ∧ F n q t=0)
lemma root_spec {n : ℕ} (hn : 2≤n) {q : ℝ} (hq : 0<q) (hq' : q<1) :
    0<root n q ∧ F n q (root n q)=0 :=
  Classical.epsilon_spec (finiteRoot hn hq hq').exists

lemma mul_neg_iff_of_pos_left {x y : ℝ} (hx : 0<x) : x*y<0 ↔ y<0 :=
  ⟨fun h => Left.neg_of_mul_neg_right h hx.le, mul_neg_of_pos_of_neg hx⟩
lemma before {n : ℕ} (hn : 2≤n) {q : ℝ} (hq : 0<q) (hq' : q<1)
    {t : ℝ} (ht : 0≤t) : 0 < F n q t ↔ t < root n q := by
  obtain ⟨hp,he⟩ := root_spec hn hq hq'
  have h := (falls hn hq.le).lt_iff_lt (Set.mem_Ici.mpr hp.le) (mem_Ici.mpr ht)
  simpa only [he,mul_zero,mul_pos_iff_of_pos_left (exp_pos _),gt_iff_lt] using h
lemma after {n : ℕ} (hn : 2≤n) {q : ℝ} (hq : 0<q) (hq' : q<1)
    {t : ℝ} (ht : 0≤t) : F n q t < 0 ↔ root n q < t := by
  obtain ⟨hp,he⟩ := root_spec hn hq hq'
  have h := (falls hn hq.le).lt_iff_lt (Set.mem_Ici.mpr ht) (mem_Ici.mpr hp.le)
  simpa only [he,mul_zero,mul_neg_iff_of_pos_left (exp_pos _),gt_iff_lt] using h

theorem disappearance {n : ℕ} (hn : 2≤n) {q : ℝ} (hq : 0<q) (hq' : q<1) :
    0 < root n q ∧ (∃! t : ℝ, 0<t ∧ heat n q t 0 = heat n q t 1) ∧
    heat n q (root n q) 0 = heat n q (root n q) 1 ∧
    ∀ t : ℝ, 0≤t →
      (heat n q t 1 < heat n q t 0 ↔ t < root n q) ∧
      (heat n q t 0 < heat n q t 1 ↔ root n q < t) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0 < 2*(n:ℝ)^3 := by positivity
  have he (t : ℝ) : F n q t = 0 ↔ heat n q t 0 = heat n q t 1 := by
    rw [← weakGap, mul_eq_zero,or_iff_right hp.ne', sub_eq_zero]
  refine ⟨(root_spec hn hq hq').1,?_,(he _).mp (root_spec hn hq hq').2,?_⟩
  · simpa only [he] using finiteRoot hn hq hq'
  intro t ht
  rw [← before hn hq hq' ht, ← after hn hq hq' ht, ← weakGap,
    mul_pos_iff_of_pos_left hp, mul_neg_iff_of_pos_left hp,sub_pos,sub_neg]
  exact ⟨Iff.rfl,Iff.rfl⟩

lemma jsum (q c : ℝ) {s : ℝ} (hs : 0<s) : Summable (J q s c) := by
  apply Summable.of_norm_bounded _ (summMajor q c hs)
  intro k
  apply le_of_tendsto (errLim q s c k).norm
  filter_upwards [eventually_gt_atTop 0, (trialLim s c).eventually (lt_mem_nhds (half_lt_self hs))] with n hn ht
  exact majorized q c hs hn ht.le k

lemma affine (q c : ℝ) {s : ℝ} (hs : 0<s) :
    R q s c = R q s 0 + D q s*c := by
  have h := (jsum q 0 hs).hasSum.add ((dsum q hs).hasSum.mul_right c)
  have he : J q s c = fun k => J q s 0 k + P' q s k * c := by
    funext k
    unfold J P' P
    ring
  rw [R,he]; exact h.tsum_eq

def correction (q s : ℝ) := -R q s 0 / D q s
lemma residual {q s : ℝ} (hq : 0<q) (hs : 0<s) (he : L q s=0) (c : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * F n q (trial s c n))
      atTop (𝓝 (D q s*(c-correction q s))) := by
  have hd := negative hs hq
  rw [he,mul_zero,zero_add] at hd
  have eq : R q s c = D q s*(c-correction q s) := by
    rw [affine q c hs,correction]
    have := hd.ne
    field_simp
    ring
  simpa only [he,sub_zero,eq] using corrected q c hs

theorem expansion {q s : ℝ} (hq : 0<q) (hq' : q<1) (hs : 0<s) (he : L q s=0) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(root n q - s)) atTop (𝓝 (correction q s)) := by
  have hd := negative hs hq
  rw [he,mul_zero,zero_add] at hd
  rw [tendsto_order]
  constructor
  · intro c hc
    filter_upwards [eventually_ge_atTop 2, (trialLim s c).eventually (lt_mem_nhds hs),
      (residual hq hs he c).eventually (lt_mem_nhds (mul_pos_of_neg_of_neg hd (sub_neg.mpr hc)))]
      with n hn ht hf
    have hn' : 0 < (n:ℝ)^2 := by
      have h : 0<n := by omega
      positivity
    have hl := (before hn hq hq' ht.le).mp (pos_of_mul_pos_right hf hn'.le)
    rw [← div_lt_iff₀' hn']
    unfold trial at hl
    linarith
  · intro c hc
    filter_upwards [eventually_ge_atTop 2, (trialLim s c).eventually (lt_mem_nhds hs),
      (residual hq hs he c).eventually (gt_mem_nhds (mul_neg_of_neg_of_pos hd (sub_pos.mpr hc)))]
      with n hn ht hf
    have hn' : 0 < (n:ℝ)^2 := by
      have h : 0<n := by omega
      positivity
    have hl := (after hn hq hq' ht.le).mp ((mul_neg_iff_of_pos_left hn').mp hf)
    rw [← lt_div_iff₀' hn']
    unfold trial at hl
    linarith

theorem firstCorrection {q : ℝ} (hq : 0<q) (hq' : q<1) :
    ∃! s : ℝ, 0<s ∧ L q s=0 ∧ D q s<0 ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2*(root n q-s)) atTop (𝓝 (correction q s)) := by
  obtain ⟨s,⟨hs,he⟩,hu⟩ := limitRoot hq hq'
  have hd := negative hs hq
  rw [he,mul_zero,zero_add] at hd
  exact ⟨s,⟨hs,he,hd,expansion hq hq' hs he⟩,fun t h => hu t ⟨h.1,h.2.1⟩⟩

#print axioms initial
#print axioms heatODE
#print axioms reflectEnd
#print axioms evenHeat
#print axioms weakGap
#print axioms finiteRoot
#print axioms disappearance
#print axioms limitRoot
#print axioms Ldiff
#print axioms corrected
#print axioms expansion
#print axioms firstCorrection

end Cycle

