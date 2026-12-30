import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Delayed resetting in a disk

The primary statements are Reset.optimal and Reset.boundary below.
The input model Reset.duration sums the average costs of successive rounds
using the disk exit transform. The paper derives that transform separately.
-/

open Filter Set Topology
noncomputable section
namespace Reset

def val (a : ℕ → ℝ) (x : ℝ) := ∑' n, a n * x ^ n

def Converges (a : ℕ → ℝ) := ∀ x : ℝ, 0 ≤ x → Summable (fun n => a n * x ^ n)

variable {a : ℕ → ℝ}

lemma val_zero (a : ℕ → ℝ) : val a 0 = a 0 := by
  unfold val
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

lemma Converges.shift (ha : Converges a) : Converges (fun n => a (n+1)) := by
  intro x hx
  rcases hx.eq_or_lt with rfl | hp
  · exact summable_of_ne_finset_zero (s := {0}) (by
      intro n hn
      simp only [Finset.mem_singleton] at hn
      simp [zero_pow hn])
  have H := ((summable_nat_add_iff 1).2 (ha x hp.le)).div_const x
  refine H.congr fun n => ?_
  dsimp
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']

lemma unfold_val (ha : Converges a) {x : ℝ} (hx : 0 ≤ x) :
    val a x = a 0 + x * val (fun n => a (n+1)) x := by
  unfold val
  rw [(ha x hx).tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

lemma cont (ha : Converges a) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn (val a) (Icc 0 R) := by
  refine continuousOn_tsum (f := fun n x => a n * x ^ n)
    (fun i => (continuous_const.mul (continuous_id.pow i)).continuousOn)
    (ha R hR).abs ?_
  intro n x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1, abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) (abs_nonneg _)

lemma starts_neg (ha : Converges a) (h₀ : a 0 = 0) (h₁ : a 1 < 0) :
    ∃ x : ℝ, 0 < x ∧ val a x < 0 := by
  have H := cont ha.shift (R := 1) zero_le_one 0 (left_mem_Icc.mpr zero_le_one)
  rw [ContinuousWithinAt, val_zero] at H
  have H' : ∀ᶠ x in 𝓝[>] (0 : ℝ), val (fun n => a (n+1)) x < 0 :=
    (H.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))).eventually
      (gt_mem_nhds h₁)
  obtain ⟨x, hn, hx⟩ := (H'.and self_mem_nhdsWithin).exists
  change 0 < x at hx
  refine ⟨x, hx, ?_⟩
  rw [unfold_val ha hx.le, h₀, zero_add]
  exact mul_neg_of_pos_of_neg hx hn

lemma ends_pos (ha : Converges a) (N : ℕ) (hp : ∀ n ≥ N, 0 < a n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c ≤ val a x := by
  induction N generalizing a with
  | zero =>
    refine ⟨a 0, hp 0 le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [unfold_val ha hx]
    exact le_add_of_nonneg_right (mul_nonneg hx (tsum_nonneg fun n =>
      mul_nonneg (hp (n+1) (Nat.zero_le _)).le (pow_nonneg hx _)))
  | succ N ih =>
    obtain ⟨c,hc,he⟩ := ih ha.shift (fun n hn => hp _ (Nat.succ_le_succ hn))
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [he, eventually_ge_atTop (0 : ℝ), eventually_ge_atTop ((1-a 0)/c)]
      with x hx hx0 hxc
    rw [unfold_val ha hx0]
    exact sub_le_iff_le_add'.mp (((div_le_iff₀ hc).mp hxc).trans
      (mul_le_mul_of_nonneg_left hx hx0))

/-- A single block of negative coefficients excludes two positive contacts with zero. -/
lemma two_roots (ha : Converges a) (h₀ : 0 < a 0)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ val a x)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i ≤ j)
    (hs : ∀ n, a n < 0 ↔ i ≤ n ∧ n ≤ j)
    {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h1 : val a u = 0) (h2 : val a v = 0) : False := by
  let s := Real.sqrt (v/u)
  have h : 1 < s := by
    dsimp [s]
    rw [Real.lt_sqrt (by norm_num)]
    simpa using (one_lt_div hu).2 huv
  have sp : 0 < s := zero_lt_one.trans h
  have hv : v = s^2*u := by
    dsimp [s]
    rw [Real.sq_sqrt (div_nonneg (hu.trans huv).le hu.le), div_mul_cancel₀ _ hu.ne']
  let A := s^i
  let B := s^j
  have ht : HasSum (fun n => a n * u^n * (s^n-A) * (s^n-B))
      (val a v - (A+B)*val a (s*u) + A*B*val a u) := by
    have H := ((ha v (hu.trans huv).le).hasSum.sub
      ((ha (s*u) (by positivity)).hasSum.mul_left (A+B))).add
      ((ha u hu.le).hasSum.mul_left (A*B))
    refine H.congr_fun fun n => ?_
    dsimp
    rw [hv, mul_pow, mul_pow, pow_right_comm s 2 n]
    ring
  have hn : ∀ n, 0 ≤ a n * u^n * (s^n-A) * (s^n-B) := by
    intro n
    have mono := pow_right_strictMono₀ h
    by_cases hn : i ≤ n ∧ n ≤ j
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          ((hs n).2 hn).le (pow_nonneg hu.le _)) (sub_nonneg.mpr (mono.monotone hn.1)))
        (sub_nonpos.mpr (mono.monotone hn.2))
    have an := le_of_not_gt (mt (hs n).1 hn)
    have un := mul_nonneg an (pow_nonneg hu.le n)
    by_cases hni : n < i
    · have hnj : n < j := hni.trans_le hij
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos un (sub_nonpos.mpr (mono hni).le))
        (sub_nonpos.mpr (mono hnj).le)
    have hnj : j < n := lt_of_not_ge fun k => hn ⟨le_of_not_gt hni,k⟩
    exact mul_nonneg (mul_nonneg un (sub_nonneg.mpr (mono.monotone (le_of_not_gt hni))))
      (sub_nonneg.mpr (mono hnj).le)
  have hi' : 1 < A := one_lt_pow₀ h hi.ne'
  have hj' : 1 < B := one_lt_pow₀ h hj.ne'
  have H := ht.summable.tsum_pos hn 0 (by
    simp only [pow_zero, mul_one]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h₀ (sub_neg.mpr hi')) (sub_neg.mpr hj'))
  rw [ht.tsum_eq, h1, h2, mul_zero, add_zero, zero_sub] at H
  exact (not_lt_of_ge (neg_nonpos.mpr (mul_nonneg (by positivity)
    (hpos (s*u) (by positivity))))) H

end Reset
end

open Filter Set Topology
noncomputable section
namespace Reset

/-- Coefficient of the numerator minus L times the denominator, scaled by (n!)². -/
def gap (q h L : ℝ) (n : ℕ) : ℝ :=
  (1-q^(n+1))/((n:ℝ)+1)^2 + h*(1-q^n) - L*q^n

def slope (q h : ℝ) (n : ℕ) : ℝ :=
  (1-q)*(1+h*((n:ℝ)+2)^2) -
    (2+1/((n:ℝ)+1))*q*((1-q^(n+1))/((n:ℝ)+1))

variable {q h L : ℝ}

lemma gap_step (q h L : ℝ) (n : ℕ) :
    (gap q h L (n+1)-q*gap q h L n)*((n:ℝ)+2)^2 = slope q h n := by
  unfold gap slope
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring, pow_succ q (n+1), pow_succ q n]
  field_simp
  ring

lemma geom_bound (hq : 0 ≤ q) (n : ℕ) :
    ((n:ℝ)+1)*q^(n+1)*(1-q) ≤ 1-q^(n+1) := by
  induction n with
  | zero =>
    simp
    nlinarith [sq_nonneg (1-q)]
  | succ n ih =>
    push_cast
    rw [pow_succ q (n+1)]
    have u := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (pow_nonneg hq (n+1))) (sq_nonneg (1-q))
    have v := mul_nonneg (pow_nonneg hq (n+1)) (sq_nonneg (1-q))
    linarith

lemma slope_mono (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h) :
    StrictMono (slope q h) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hn' : 0 < (n:ℝ)+1+1 := by positivity
  unfold slope
  push_cast
  rw [sub_eq_add_neg, sub_eq_add_neg (a := (1-q)*(1+h*((n:ℝ)+1+2)^2))]
  refine add_lt_add_of_le_of_lt ?_ (neg_lt_neg ?_)
  · gcongr <;> linarith
  · have hav : (1-q^(n+1+1))/((n:ℝ)+1+1) ≤ (1-q^(n+1))/((n:ℝ)+1) := by
      rw [div_le_div_iff₀ hn' hn, pow_succ q (n+1)]
      linarith [geom_bound hq.le n]
    have u : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero n))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hav (by positivity))
    apply mul_lt_mul_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_right _ hq
    linarith [one_div_lt_one_div_of_lt hn (show (n:ℝ)+1 < n+1+1 by linarith)]

lemma slope_zero (q h : ℝ) : slope q h 0 = (1-q)*(1+4*h-3*q) := by
  norm_num [slope]
  ring

lemma gap_zero (q h L : ℝ) : gap q h L 0 = 1-q-L := by simp [gap]


lemma gap_tail (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h) (L : ℝ) :
    ∀ᶠ n in atTop, 0 < gap q h L n := by
  have H : Tendsto (fun n : ℕ => q^(n+1) + L * (((n:ℝ)+1)^2*q^n)) atTop (𝓝 0) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
    have u := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq'
    have v := tendsto_self_mul_const_pow_of_lt_one hq hq'
    have w := (t.mul_const q).add (((u.add (v.const_mul 2)).add t).const_mul L)
    simp only [zero_mul, mul_zero, add_zero] at w
    refine w.congr' (Eventually.of_forall fun n => ?_)
    rw [pow_succ]
    ring
  filter_upwards [H.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hn' : L*q^n < (1-q^(n+1))/((n:ℝ)+1)^2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hm := mul_nonneg hh (sub_nonneg.mpr (pow_le_one₀ hq hq'.le (n := n)))
  unfold gap
  linarith

lemma stay (hq : 0 ≤ q) {n : ℕ} (hg : 0 ≤ gap q h L n) (hs : 0 ≤ slope q h n) :
    0 ≤ gap q h L (n+1) := by
  rw [← gap_step q h L n] at hs
  have u := nonneg_of_mul_nonneg_left hs (show 0 < ((n:ℝ)+2)^2 by positivity)
  exact (mul_nonneg hq hg).trans (sub_nonneg.mp u)

lemma no_gain (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h) (hb : 3*q ≤ 1+4*h) :
    (∀ n, 0 ≤ gap q h (1-q) n) ∧ 0 < gap q h (1-q) 2 := by
  rcases hq.eq_or_lt with rfl|hp
  · constructor
    · rintro (_|n)
      · simp [gap_zero]
      · simp [gap]
        positivity
    · norm_num [gap]
      positivity
  have h0 : 0 ≤ slope q h 0 := by
    rw [slope_zero]
    exact mul_nonneg (by linarith) (by linarith)
  have hm := slope_mono hp hq' hh
  have h1 : ∀ n, 0 ≤ gap q h (1-q) n := by
    intro n
    induction n with
    | zero => simp [gap_zero]
    | succ n ih => exact stay hp.le ih (h0.trans (hm.monotone (Nat.zero_le _)))
  refine ⟨h1, ?_⟩
  have hs := h0.trans_lt (hm (show 0 < (1:ℕ) from Nat.zero_lt_succ _))
  rw [← gap_step q h (1-q) 1] at hs
  have u := pos_of_mul_pos_left hs (by positivity)
  exact (mul_nonneg hp.le (h1 1)).trans_lt (sub_pos.mp u)

lemma block_neg (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h)
    (h0 : 0 < gap q h L 0) (hex : ∃ n, gap q h L n < 0) :
    ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ ∀ n, gap q h L n < 0 ↔ i ≤ n ∧ n ≤ j := by
  classical
  let i := Nat.find hex
  have hi : gap q h L i < 0 := Nat.find_spec hex
  have ip : 0 < i := Nat.pos_of_ne_zero (fun e => by rw [e] at hi; linarith)
  have hb : ∃ k : ℕ, i ≤ k ∧ 0 ≤ gap q h L (k+1) := by
    obtain ⟨k,hk⟩ := eventually_atTop.1 (gap_tail hq.le hq' hh L)
    exact ⟨max k i, le_max_right _ _, (hk _ (by omega)).le⟩
  let j := Nat.find hb
  obtain ⟨hij,hj⟩ : i ≤ j ∧ 0 ≤ gap q h L (j+1) := Nat.find_spec hb
  have inside : ∀ n, i ≤ n → n ≤ j → gap q h L n < 0 := by
    intro n hni hnj
    by_cases he : n = i
    · rwa [he]
    by_contra! hn
    have ht : j ≤ n-1 := Nat.find_min' hb ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    omega
  have hs : 0 < slope q h j := by
    rw [← gap_step q h L j]
    exact mul_pos (sub_pos.mpr ((mul_neg_of_pos_of_neg hq (inside j hij le_rfl)).trans_le hj))
      (by positivity)
  have outside : ∀ n ≥ j+1, 0 ≤ gap q h L n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hj
    | succ n hn ih =>
      exact stay hq.le ih (hs.le.trans ((slope_mono hq hq' hh).monotone (by omega)))
  refine ⟨i,j,ip,hij,fun n => ⟨fun hn => ⟨Nat.find_min' hex hn, ?_⟩,
    fun hn => inside n hn.1 hn.2⟩⟩
  exact le_of_not_gt (fun hnj => (not_le.mpr hn) (outside n hnj))

end Reset
end


open Filter Set Topology
noncomputable section
namespace Reset

def coef (q h L : ℝ) (n : ℕ) : ℝ := gap q h L n / (n.factorial : ℝ)^2
def den (q : ℝ) (n : ℕ) : ℝ := q^n / (n.factorial : ℝ)^2
def mean (q h x : ℝ) := val (coef q h 0) x / val (den q) x

variable {q h x : ℝ}

lemma facpos (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos

lemma conv_aux {a : ℕ → ℝ} {K : ℝ} (ha : ∀ n, |a n| ≤ K) :
    Converges (fun n => a n / (n.factorial : ℝ)^2) := by
  intro t ht
  refine Summable.of_norm_bounded (fun n : ℕ => K*(t^n/(n.factorial:ℝ)))
    ((Real.summable_pow_div_factorial t).mul_left K) ?_
  intro n
  have hf : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast (show 1 ≤ n.factorial from n.factorial_pos)
  have hp := facpos n
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hp),
    abs_of_nonneg (pow_nonneg ht _), div_mul_eq_mul_div, ← mul_div_assoc]
  have hk := (abs_nonneg _).trans (ha n)
  exact div_le_div₀ (mul_nonneg hk (pow_nonneg ht n))
    (mul_le_mul_of_nonneg_right (ha n) (pow_nonneg ht _)) hp (by nlinarith)

lemma cv_den (hq : 0 ≤ q) (hq' : q ≤ 1) : Converges (den q) := by
  apply conv_aux (K := 1)
  intro n
  rw [abs_of_nonneg (pow_nonneg hq n)]
  exact pow_le_one₀ hq hq'

lemma cv_coef (hq : 0 ≤ q) (hq' : q ≤ 1) (hh : 0 ≤ h) (L : ℝ) :
    Converges (coef q h L) := by
  apply conv_aux (K := 1+h+|L|)
  intro n
  have h1 : q^n ≤ 1 := pow_le_one₀ hq hq'
  have h2 : q^(n+1) ≤ 1 := pow_le_one₀ hq hq'
  have ht : 0 ≤ (1-q^(n+1))/((n:ℝ)+1)^2 :=
    div_nonneg (sub_nonneg.mpr h2) (by positivity)
  have hu : (1-q^(n+1))/((n:ℝ)+1)^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_nonneg hq (n+1), Nat.cast_nonneg (α := ℝ) n]
  unfold gap
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (add_nonneg ht (mul_nonneg hh (sub_nonneg.mpr h1)))]
    exact add_le_add hu (mul_le_of_le_one_right hh (by linarith [pow_nonneg hq n]))
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hq _)]
    exact mul_le_of_le_one_right (abs_nonneg L) h1

lemma den_pos (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) :
    0 < val (den q) x := by
  apply (cv_den hq hq' x hx).tsum_pos _ 0
  · simp [den]
  · intro n
    unfold den
    positivity

lemma mean_zero (q h : ℝ) : mean q h 0 = 1-q := by
  simp [mean, val_zero, den, coef, gap_zero]

lemma residual (hq : 0 ≤ q) (hq' : q ≤ 1) (hh : 0 ≤ h) (hx : 0 ≤ x) (L : ℝ) :
    val (coef q h L) x = (mean q h x - L) * val (den q) x := by
  unfold mean
  rw [sub_mul, div_mul_cancel₀ _ (den_pos hq hq' hx).ne']
  unfold val
  rw [← tsum_mul_left, ← ((cv_coef hq hq' hh 0) x hx).tsum_sub
    ((cv_den hq hq' x hx).mul_left L)]
  apply tsum_congr
  intro n
  unfold coef gap den
  ring


/-- Global minimum on the full half-line of admissible rates. -/
def Best (f : ℝ → ℝ) (x : ℝ) := 0 ≤ x ∧ ∀ y : ℝ, 0 ≤ y → f x ≤ f y

lemma exists_best (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h) :
    ∃ u, Best (mean q h) u := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (gap_tail hq hq' hh (1-q))
  obtain ⟨c,hc,he⟩ := ends_pos (cv_coef hq hq'.le hh (1-q)) N
    (fun n hn => div_pos (hN n hn) (sq_pos_of_pos (facpos n)))
  obtain ⟨R,hR⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop (0:ℝ)))
  have hr := (hR R le_rfl).2
  have hcont : ContinuousOn (mean q h) (Icc 0 R) :=
    (cont (cv_coef hq hq'.le hh 0) hr).div (cont (cv_den hq hq'.le) hr)
      (fun _ hx => (den_pos hq hq'.le hx.1).ne')
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hr) hcont
  refine ⟨u,hu.1,fun y hy => ?_⟩
  rcases le_total y R with hle | hge
  · exact hm ⟨hy,hle⟩
  have ht := hc.trans_le (hR y hge).1
  rw [residual hq hq'.le hh hy] at ht
  refine le_trans (hm (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl,hr⟩)) ?_
  rw [mean_zero]
  exact (sub_pos.mp (pos_of_mul_pos_left ht (den_pos hq hq'.le hy).le)).le

lemma strict_loss (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h)
    (hb : 3*q ≤ 1+4*h) (hx : 0 < x) : mean q h 0 < mean q h x := by
  obtain ⟨hn,h2⟩ := no_gain hq hq' hh hb
  have ht : 0 < val (coef q h (1-q)) x :=
    (cv_coef hq hq'.le hh (1-q) x hx.le).tsum_pos
      (fun n => mul_nonneg (div_nonneg (hn n) (sq_nonneg _)) (pow_nonneg hx.le n))
      2 (mul_pos (div_pos h2 (sq_pos_of_pos (facpos 2))) (pow_pos hx 2))
  rw [residual hq hq'.le hh hx.le] at ht
  rw [mean_zero]
  exact sub_pos.mp (pos_of_mul_pos_left ht (den_pos hq hq'.le hx.le).le)

lemma gain (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h)
    (hb : 1+4*h < 3*q) : ∃ y, 0 < y ∧ mean q h y < 1-q := by
  have hs : slope q h 0 < 0 := by
    rw [slope_zero]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [← gap_step q h (1-q) 0, gap_zero, sub_self, mul_zero, sub_zero] at hs
  have hc : coef q h (1-q) 1 < 0 :=
    div_neg_of_neg_of_pos (neg_of_mul_neg_left hs (by positivity)) (sq_pos_of_pos (facpos 1))
  obtain ⟨y,hy,ht⟩ := starts_neg (cv_coef hq hq'.le hh (1-q))
    (by simp [coef, gap_zero]) hc
  rw [residual hq hq'.le hh hy.le] at ht
  exact ⟨y,hy,sub_neg.mp (neg_of_mul_neg_left ht (den_pos hq hq'.le hy.le).le)⟩

lemma forbid_pair (hq : 0 < q) (hq' : q < 1) (hh : 0 ≤ h)
    {u v : ℝ} (hu : Best (mean q h) u) (hv : Best (mean q h) v)
    (hlt : mean q h u < 1-q) (huv : u < v) : False := by
  let L := mean q h u
  have hp : 0 < u := hu.1.lt_of_ne (fun e => by rw [← e,mean_zero] at hlt; exact hlt.false)
  have hs := cv_coef hq.le hq'.le hh L
  have hz : 0 < gap q h L 0 := by rw [gap_zero]; exact sub_pos.mpr hlt
  have hc : 0 < coef q h L 0 := div_pos hz (sq_pos_of_pos (facpos 0))
  have ha : val (coef q h L) u = 0 := by
    rw [residual hq.le hq'.le hh hu.1, show mean q h u = L from rfl, sub_self, zero_mul]
  have hb : val (coef q h L) v = 0 := by
    rw [residual hq.le hq'.le hh hv.1, show mean q h v = L from
      le_antisymm (hv.2 u hu.1) (hu.2 v hv.1), sub_self, zero_mul]
  have hex : ∃ n, gap q h L n < 0 := by
    by_contra! hn
    have ht : 0 < val (coef q h L) u := (hs u hu.1).tsum_pos
      (fun n => mul_nonneg (div_nonneg (hn n) (sq_nonneg _)) (pow_nonneg hu.1 n))
      0 (by simpa using hc)
    exact ht.ne ha.symm
  obtain ⟨i,j,hi,hij,hn⟩ := block_neg hq hq' hh hz hex
  refine two_roots hs hc ?_ i j hi (hi.trans_le hij) hij ?_ hp huv ha hb
  · intro y hy
    rw [residual hq.le hq'.le hh hy]
    exact mul_nonneg (sub_nonneg.mpr (hu.2 y hy)) (den_pos hq.le hq'.le hy).le
  · intro n
    unfold coef
    rw [div_lt_iff₀ (sq_pos_of_pos (facpos n)), zero_mul]
    exact hn n

theorem disk (hq : 0 ≤ q) (hq' : q < 1) (hh : 0 ≤ h) :
    ∃ u, Best (mean q h) u ∧ (∀ v, Best (mean q h) v → v = u) ∧
      (0 < u ↔ 1+4*h < 3*q) := by
  obtain ⟨u,hu⟩ := exists_best hq hq' hh
  rcases lt_or_ge (1+4*h) (3*q) with hb|hb
  · have hp : 0 < q := by linarith
    obtain ⟨y,hy,hg⟩ := gain hq hq' hh hb
    have ht := (hu.2 y hy.le).trans_lt hg
    refine ⟨u,hu,?_,iff_of_true (hu.1.lt_of_ne ?_) hb⟩
    · intro v hv
      exact le_antisymm (le_of_not_gt (forbid_pair hp hq' hh hu hv ht))
        (le_of_not_gt (forbid_pair hp hq' hh hv hu ((hv.2 y hy.le).trans_lt hg)))
    · intro e
      rw [← e,mean_zero] at ht
      exact ht.false
  · have only : ∀ v, Best (mean q h) v → v = 0 := by
      intro v hv
      exact le_antisymm (le_of_not_gt fun hv' =>
        (not_le.mpr (strict_loss hq hq' hh hb hv')) (hv.2 0 le_rfl)) hv.1
    exact ⟨u,hu,fun v hv => (only v hv).trans (only u hu).symm,
      iff_of_false (by rw [only u hu]; exact lt_irrefl _) (not_lt.mpr hb)⟩

end Reset
end



open Filter Set Topology
noncomputable section
namespace Reset

/-- F(t) is I_0(2 sqrt t) for nonnegative t. -/
def F (t : ℝ) := val (den 1) t

lemma den_eq (q x : ℝ) : val (den q) x = F (q*x) := by
  unfold F val
  apply tsum_congr
  intro n
  simp only [den, mul_pow, one_pow]
  ring

variable {q h x : ℝ}

lemma diff_eq (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) :
    F x - F (q*x) = x * val (coef q 0 0) x := by
  rw [← den_eq, F, unfold_val (cv_den zero_le_one le_rfl) hx,
    unfold_val (cv_den hq hq') hx]
  have he : den 1 0 = den q 0 := by simp [den]
  rw [he, add_sub_add_left_eq_sub, ← mul_sub]
  congr 1
  unfold val
  rw [← ((cv_den zero_le_one le_rfl).shift x hx).tsum_sub ((cv_den hq hq').shift x hx)]
  apply tsum_congr
  intro n
  simp only [den, coef, gap, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    one_pow, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma split_eq (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) (h : ℝ) :
    val (coef q h 0) x = val (coef q 0 0) x + h*(F x - F (q*x)) := by
  rw [← den_eq, F]
  unfold val
  have ha := cv_den zero_le_one le_rfl x hx
  have hb := cv_den hq hq' x hx
  rw [← ha.tsum_sub hb, ← tsum_mul_left, ← (cv_coef hq hq' le_rfl 0 x hx).tsum_add
    ((ha.sub hb).mul_left h)]
  apply tsum_congr
  intro n
  simp only [coef, gap, den, one_pow]
  ring

lemma mean_eq (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 < x) (h : ℝ) :
    mean q h x = (1/x+h)*(F x / F (q*x) - 1) := by
  have hd := den_pos hq hq' hx.le
  rw [den_eq] at hd
  unfold mean
  rw [split_eq hq hq' hx.le, den_eq, div_sub_one hd.ne',
    ← mul_div_assoc, diff_eq hq hq' hx.le]
  congr 1
  field_simp
  ring

/-- Expected total time, expressed as the sum of costs over reached rounds. -/
def duration (D r τ rate : ℝ) : ℝ :=
  if rate = 0 then (1-r^2)/(4*D)
  else
    let x := rate/(4*D)
    let p := F (r^2*x)/F x
    ∑' k : ℕ, (1-p)^k * ((1-p)*(1/rate+τ))

lemma F_pos (hx : 0 ≤ x) : 0 < F x := den_pos zero_le_one le_rfl hx

lemma F_bound (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 ≤ x) :
    F (q*x) ≤ F x := by
  rw [← den_eq]
  exact (cv_den hq hq' x hx).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by rw [one_pow]; exact pow_le_one₀ hq hq') (sq_nonneg _))
    (pow_nonneg hx n)) (cv_den zero_le_one le_rfl x hx)

variable {D r τ rate : ℝ}

lemma duration_eq (hD : 0 < D) (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : 0 ≤ rate) (τ : ℝ) :
    duration D r τ rate = mean (r^2) (4*D*τ) (rate/(4*D)) / (4*D) := by
  unfold duration
  split_ifs with he
  · rw [he, zero_div, mean_zero]
  have ht := lt_of_le_of_ne hx (Ne.symm he)
  have hu : 0 < rate/(4*D) := by positivity
  have hq := sq_nonneg r
  have hq' : r^2 ≤ 1 := pow_le_one₀ hr hr'
  let t := rate/(4*D)
  have hf := F_pos hu.le
  have hg := F_pos (mul_nonneg hq hu.le)
  have hp : 0 < F (r^2*t)/F t := div_pos hg hf
  have hp' : F (r^2*t)/F t ≤ 1 := (div_le_one hf).mpr (F_bound hq hq' hu.le)
  dsimp only
  rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr hp') (sub_lt_self _ hp),
    mean_eq hq hq' hu]
  rw [sub_sub_cancel]
  unfold t
  generalize F (rate/(4*D)) = A at hf ⊢
  generalize F (r^2*(rate/(4*D))) = B at hg ⊢
  field_simp
  ring


/-- Exact threshold and uniqueness, including the critical line and the centre. -/
theorem optimal (hD : 0 < D) (hr : 0 ≤ r) (hr' : r < 1) (hτ : 0 ≤ τ) :
    ∃ u, Best (duration D r τ) u ∧ (∀ v, Best (duration D r τ) v → v = u) ∧
      (0 < u ↔ 1 + 16*D*τ < 3*r^2) := by
  have hp : 0 < 4*D := by positivity
  obtain ⟨u,hu,hunique,hcrit⟩ := disk (sq_nonneg r)
    (pow_lt_one₀ hr hr' (by decide : (2:ℕ) ≠ 0)) (show 0 ≤ 4*D*τ by positivity)
  refine ⟨u*(4*D),⟨mul_nonneg hu.1 hp.le,?_⟩,?_,?_⟩
  · intro y hy
    rw [duration_eq hD hr hr'.le (mul_nonneg hu.1 hp.le), duration_eq hD hr hr'.le hy,
      mul_div_cancel_right₀ _ hp.ne']
    exact div_le_div_of_nonneg_right (hu.2 _ (div_nonneg hy hp.le)) hp.le
  · intro v hv
    apply (div_eq_iff hp.ne').mp
    apply hunique
    refine ⟨div_nonneg hv.1 hp.le,fun y hy => ?_⟩
    have ht := hv.2 (y*(4*D)) (mul_nonneg hy hp.le)
    rw [duration_eq hD hr hr'.le hv.1, duration_eq hD hr hr'.le (mul_nonneg hy hp.le),
      mul_div_cancel_right₀ _ hp.ne', div_le_div_iff_of_pos_right hp] at ht
    exact ht
  · rw [mul_pos_iff_of_pos_right hp,hcrit]
    ring_nf

theorem boundary (hD : 0 < D) (τ : ℝ) (hx : 0 ≤ rate) : duration D 1 τ rate = 0 := by
  rw [duration_eq hD zero_le_one le_rfl hx, one_pow]
  rcases hx.eq_or_lt with he|he
  · rw [← he, zero_div, mean_zero, sub_self, zero_div]
  · rw [mean_eq zero_le_one le_rfl (by positivity), one_mul,
      div_self (F_pos (by positivity)).ne', sub_self, mul_zero, zero_div]

end Reset
end

#print axioms Reset.duration_eq
#print axioms Reset.disk
#print axioms Reset.optimal
#print axioms Reset.boundary
