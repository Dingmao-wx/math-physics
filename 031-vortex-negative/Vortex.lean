import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set
namespace RingFlow
def A (n : ℕ) (g : ℝ) := ((n : ℝ) - 1)/2 + g
def B (n : ℕ) (g r : ℝ) := A n g * r^2 - g
def F (n : ℕ) (g s r : ℝ) := B n g r - n * r^n / (r^n - s)
def J (n : ℕ) (g s r : ℝ) := 2*A n g*r + s*(n:ℝ)^2 * r^n / (r*(r^n-s)^2)
def Root (n : ℕ) (g s r : ℝ) := 0 < r ∧ r^n ≠ s ∧ F n g s r = 0
def P (n : ℕ) (g s r : ℝ) := B n g r * (r^n-s) - n*r^n
def H (n : ℕ) (g r : ℝ) := B n g r + B n g r / r^n - n
def K (n : ℕ) (g r : ℝ) :=
  2*A n g*r^2 - ((n:ℝ)-2)*A n g/r^(n-2) + n*g/r^n

variable {n : ℕ} {g r s x y : ℝ}
lemma cast2 (hn : 2 ≤ n) : (2:ℝ) ≤ n := by exact_mod_cast hn
lemma np (hn : 2 ≤ n) : 0 < (n:ℝ) := by linarith [cast2 hn]
lemma b_deriv (n : ℕ) (g r : ℝ) : HasDerivAt (B n g) (2*A n g*r) r := by
  convert ((hasDerivAt_pow 2 r).const_mul (A n g)).sub_const g using 1
  norm_num
  ring

lemma p_deriv (hn : 2 ≤ n) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*r^n/r) r := by
  convert hasDerivAt_pow n r using 1
  rw [div_eq_iff hr.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

lemma f_deriv (hn : 2 ≤ n) (g : ℝ) (hr : 0 < r) (hs : r^n ≠ s) :
    HasDerivAt (F n g s) (J n g s r) r := by
  have h := p_deriv hn hr
  convert (b_deriv n g r).sub ((h.const_mul (n:ℝ)).div (h.sub_const s)
    (sub_ne_zero.mpr hs)) using 1
  unfold J
  have hd := sub_ne_zero.mpr hs
  field_simp
  ring

lemma k_alt (hn : 2 ≤ n) (g : ℝ) (hr : 0 < r) :
    K n g r = 2*A n g*r^2 + (2*A n g*r^2 - n*B n g r)/r^n := by
  have e : r^(n-2) = r^n / r^2 := by
    rw [eq_div_iff (by positivity : r^2 ≠ 0), ← pow_add, Nat.sub_add_cancel hn]
  unfold K B
  rw [e]
  field_simp
  ring

lemma h_deriv (hn : 2 ≤ n) (g : ℝ) (hr : 0 < r) :
    HasDerivAt (H n g) (K n g r/r) r := by
  have h := b_deriv n g r
  convert (h.add (h.div (p_deriv hn hr) (pow_pos hr n).ne')).sub_const (n:ℝ) using 1
  rw [k_alt hn g hr]
  field_simp
  ring

lemma k_inc (hn : 2 ≤ n) (hg : g < 0) (ha : 0 < A n g)
    (hx : 0 < x) (hxy : x < y) : K n g x < K n g y := by
  have hy := hx.trans hxy
  have h₁ : 2*A n g*x^2 < 2*A n g*y^2 :=
    mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  have h₂ : ((n:ℝ)-2)*A n g/y^(n-2) ≤ ((n:ℝ)-2)*A n g/x^(n-2) :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (cast2 hn)) ha.le)
      (by positivity) (pow_le_pow_left₀ hx.le hxy.le _)
  have h₃ : (n:ℝ)*(-g)/y^n ≤ n*(-g)/x^n :=
    div_le_div_of_nonneg_left (mul_nonneg (np hn).le (neg_pos.mpr hg).le) (by positivity)
      (pow_le_pow_left₀ hx.le hxy.le _)
  simp only [mul_neg, neg_div] at h₃
  unfold K
  linarith

lemma mid_ne (n : ℕ) (hr : 0 < r) : r^n ≠ -1 := by linarith [pow_pos hr n]
lemma hf (n : ℕ) (g : ℝ) (hr : 0 < r) :
    H n g r = (1+1/r^n)*F n g (-1) r := by
  unfold H F
  have := sub_ne_zero.mpr (mid_ne n hr)
  field_simp
  ring
lemma kj (hn : 2 ≤ n) (h : Root n g (-1) r) :
    K n g r/r = (1+1/r^n)*J n g (-1) r := by
  have hr := h.1
  have hd := ((hasDerivAt_const r (1:ℝ)).add
    ((hasDerivAt_const r (1:ℝ)).div (p_deriv hn hr) (pow_pos hr n).ne')).mul
      (f_deriv hn g hr h.2.1)
  have he : H n g =ᶠ[nhds r] fun t => (1+1/t^n)*F n g (-1) t :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun t ht => hf n g ht
  have eq := (h_deriv hn g hr).unique (hd.congr_of_eventuallyEq he)
  simpa [h.2.2] using eq

lemma h_mvt (hn : 2 ≤ n) (g : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ c ∈ Ioo x y, K n g c/c = (H n g y - H n g x)/(y-x) :=
  exists_hasDerivAt_eq_slope (H n g) (fun c => K n g c/c) hxy
    (fun _ hz => (h_deriv hn g (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => h_deriv hn g (hx.trans hz.1))

lemma h_one (n : ℕ) (g : ℝ) : H n g 1 = -1 := by
  simp [H, B, A]
lemma h_zero (h : Root n g (-1) r) : H n g r = 0 := by
  rw [hf n g h.1, h.2.2, mul_zero]

lemma k_inner (hn : 2 ≤ n) (hg : g < 0) (ha : 0 < A n g)
    (h : Root n g (-1) r) (hr : r < 1) : K n g r < 0 := by
  obtain ⟨c,hc,e⟩ := h_mvt hn g h.1 hr
  rw [h_one, h_zero h, sub_zero] at e
  have he : K n g c/c < 0 := by
    rw [e]; exact div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hr)
  exact (k_inc hn hg ha h.1 hc.1).trans
    (by simpa using (div_lt_iff₀ (h.1.trans hc.1)).mp he)

lemma k_outer (hn : 2 ≤ n) (hg : g < 0) (ha : 0 < A n g)
    (h : Root n g (-1) r) (hr : 1 < r) : 0 < K n g r := by
  obtain ⟨c,hc,e⟩ := h_mvt hn g zero_lt_one hr
  rw [h_one, h_zero h] at e
  have hc0 := zero_lt_one.trans hc.1
  have he : 0 < K n g c/c := by
    rw [e]; exact div_pos (by norm_num) (sub_pos.mpr hr)
  exact lt_trans (by simpa using (lt_div_iff₀ hc0).mp he) (k_inc hn hg ha hc0 hc.2)

end RingFlow

noncomputable section
open Set
namespace RingFlow
variable {n : ℕ} {g r s x y : ℝ}

lemma p_cont (n : ℕ) (g s : ℝ) : Continuous (P n g s) :=
  (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const).mul
    ((continuous_id.pow n).sub continuous_const)).sub (continuous_const.mul (continuous_id.pow n))
lemma p_root (hr : 0 < r) (hd : r^n ≠ s) :
    Root n g s r ↔ P n g s r = 0 := by
  rw [Root, and_iff_right hr, and_iff_right hd, F, P, sub_eq_zero, sub_eq_zero, eq_div_iff (sub_ne_zero.mpr hd)]

lemma inner_exists (hn : 2 ≤ n) (hg : g < 0) :
    ∃ r, r < 1 ∧ Root n g (-1) r := by
  have h0 : 0 < P n g (-1) 0 := by
    simpa [P, B, zero_pow (by omega : n ≠ 0)] using hg
  have h1 : P n g (-1) 1 < 0 := by
    simp [P, B, A]; linarith
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' zero_le_one (p_cont n g (-1)).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1.le,h0.le⟩)
  have hp : 0 < r := hr.1.lt_of_ne (by intro e; rw [← e] at he; exact h0.ne' he)
  exact ⟨r, hr.2.lt_of_ne (by intro e; rw [e] at he; exact h1.ne he),
    (p_root hp (mid_ne n hp)).mpr he⟩

lemma above (hn : 2 ≤ n) (hr : 1 < r) : 1 < r^n :=
  one_lt_pow₀ hr (by omega)

lemma outer_exists (hn : 2 ≤ n) (hg : g < 0) (ha : 0 < A n g)
    (hs : s = 1 ∨ s = -1) : ∃ r, 1 < r ∧ Root n g s r := by
  have hn' := np hn
  have h1 : P n g s 1 < 0 := by
    rcases hs with h|h <;> rw [h] <;> simp [P, B, A] <;> linarith
  let R := 2 + 2*n / A n g
  have hR : 2 < R := lt_add_of_pos_right _ (by positivity)
  have hR1 : 1 < R := by linarith
  have hX : 2 < R^n := hR.trans_le (le_self_pow₀ hR1.le (by omega : n ≠ 0))
  have hB : 2*n < B n g R := by
    have ht : 2*n < R*A n g := (div_lt_iff₀ ha).mp (by unfold R; linarith)
    have hu := mul_le_mul_of_nonneg_left (show R ≤ R^2 by nlinarith) ha.le
    unfold B
    linarith
  have h2 : 0 < P n g s R := by
    have he : 2*(R^n-s) > R^n := by rcases hs with e|e <;> linarith
    have hp : 0 < R^n-s := by linarith
    unfold P
    nlinarith [mul_lt_mul_of_pos_right hB hp, mul_lt_mul_of_pos_left he hn']
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hR1.le (p_cont n g s).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h1.le,h2.le⟩)
  have hp : 1 < r := hr.1.lt_of_ne (by intro e; rw [← e] at he; exact h1.ne he)
  have hd : r^n ≠ s := by rcases hs with h|h <;> linarith [above hn hp]
  exact ⟨r,hp,(p_root (zero_lt_one.trans hp) hd).mpr he⟩

lemma no_pair (hn : 2 ≤ n) (hx : Root n g s x) (hy : Root n g s y)
    (hxy : x < y) (hd : ∀ z ∈ Icc x y, z^n ≠ s)
    (hj : ∀ z ∈ Ioo x y, J n g s z ≠ 0) : False := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (F n g s) (J n g s) hxy
    (fun t ht => (f_deriv hn g (hx.1.trans_le ht.1) (hd t ht)).continuousAt.continuousWithinAt)
    (fun t ht => f_deriv hn g (hx.1.trans ht.1) (hd t ⟨ht.1.le,ht.2.le⟩))
  exact hj z hz (by simpa [hx.2.2,hy.2.2] using e)

lemma j_neg (hn : 2 ≤ n) (ha : A n g ≤ 0) (hr : 0 < r) :
    J n g (-1) r < 0 := by
  have := np hn
  have hd := sub_ne_zero.mpr (mid_ne n hr)
  have ht : 0 < (n:ℝ)^2 * r^n / (r*(r^n- -1)^2) := by positivity
  have hu := mul_nonpos_of_nonpos_of_nonneg ha hr.le
  unfold J
  rw [neg_one_mul, neg_mul, neg_div]
  linarith

lemma vertex_j (hn : 2 ≤ n) (ha : 0 < A n g) (hr : 1 < r) :
    0 < J n g 1 r := by
  have := np hn
  have hr0 := zero_lt_one.trans hr
  have hd := sub_pos.mpr (above hn hr)
  unfold J
  positivity

lemma vertex_only (hn : 2 ≤ n) (hg : g < 0) (h : Root n g 1 r) :
    1 < r ∧ 0 < A n g := by
  have hp := h.1
  have hn' := np hn
  have e := (p_root hp h.2.1).mp h
  unfold P at e
  have ho : 1 < r := by
    by_contra! hi
    have hx : r^n < 1 := lt_of_le_of_ne (pow_le_one₀ hp.le hi) h.2.1
    have hb : 0 < B n g r := by
      unfold B
      rcases le_total 0 (A n g) with ha|ha
      · exact sub_pos.mpr (hg.trans_le (mul_nonneg ha (sq_nonneg _)))
      have := mul_le_mul_of_nonpos_left (show r^2 ≤ 1 by nlinarith) ha
      unfold A at *
      linarith [cast2 hn]
    exact (sub_neg.mpr ((mul_neg_of_pos_of_neg hb (sub_neg.mpr hx)).trans
      (mul_pos hn' (pow_pos hp n)))).ne e
  refine ⟨ho, ?_⟩
  by_contra! ha
  have hb : B n g r < n := by
    have := mul_le_mul_of_nonpos_left (show 1 ≤ r^2 by nlinarith) ha
    unfold B A
    unfold A at this
    linarith
  nlinarith [mul_lt_mul_of_pos_right hb (sub_pos.mpr (above hn ho))]

lemma vertex_unique (hn : 2 ≤ n) (hg : g < 0) (hx : Root n g 1 x)
    (hy : Root n g 1 y) : x = y := by
  suffices ∀ u v, Root n g 1 u → Root n g 1 v → u < v → False by
    exact le_antisymm (le_of_not_gt (this y x hy hx)) (le_of_not_gt (this x y hx hy))
  intro u v hu hv huv
  obtain ⟨ho,ha⟩ := vertex_only hn hg hu
  exact no_pair hn hu hv huv (fun _ hz => (above hn (ho.trans_le hz.1)).ne')
    (fun _ hz => (vertex_j hn ha (ho.trans hz.1)).ne')

lemma mid_ne_one (h : Root n g (-1) r) : r ≠ 1 := by
  intro e
  have := h_zero h
  rw [e,h_one] at this
  norm_num at this

lemma mid_unique (hn : 2 ≤ n) (hg : g < 0) (hx : Root n g (-1) x)
    (hy : Root n g (-1) y) (side : x < 1 ↔ y < 1) : x = y := by
  suffices ∀ u v, Root n g (-1) u → Root n g (-1) v →
      (u < 1 ↔ v < 1) → u < v → False by
    exact le_antisymm (le_of_not_gt (this y x hy hx side.symm)) (le_of_not_gt (this x y hx hy side))
  intro u v hu hv hs huv
  rcases le_or_gt (A n g) 0 with ha|ha
  · exact no_pair hn hu hv huv (fun _ hz => mid_ne n (hu.1.trans_le hz.1))
      (fun _ hz => (j_neg hn ha (hu.1.trans hz.1)).ne)
  obtain ⟨c,hc,e⟩ := h_mvt hn g hu.1 huv
  have hc0 := hu.1.trans hc.1
  have hk : K n g c = 0 := by
    rw [h_zero hu,h_zero hv,sub_zero,zero_div,div_eq_zero_iff] at e
    exact e.resolve_right hc0.ne'
  rcases lt_or_gt_of_ne (mid_ne_one hu) with h|h
  · exact ((k_inc hn hg ha hc0 hc.2).trans (k_inner hn hg ha hv (hs.mp h))).ne hk
  exact ((k_outer hn hg ha hu h).trans (k_inc hn hg ha hu.1 hc.1)).ne' hk

end RingFlow
namespace RingFlow
variable {n : ℕ} {g r s x y : ℝ}

lemma escape (hn : 2 ≤ n) (h : Root n g s r) (hs : s = 1 ∨ s = -1) (ho : 1 < r) :
    1/2 < A n g*(r^2-1) ∧
    (A n g*(r^2-1) - ((n:ℝ)+1)/2)*(r^n-s) = n*s := by
  have e := (p_root h.1 h.2.1).mp h
  unfold P B at e
  have h₀ := above hn ho
  have h₁ : 0 < r^n-s := by rcases hs with h'|h' <;> linarith
  have h₂ : (n:ℝ)/2 < B n g r := by
    apply lt_of_mul_lt_mul_right _ h₁.le
    have hp : 0 < r^n+s := by rcases hs with h'|h' <;> linarith
    unfold B
    nlinarith [mul_pos (np hn) hp]
  unfold B at h₂
  unfold A at *
  constructor
  · linarith
  · linear_combination e

lemma outer_pos (hn : 2 ≤ n) (h : Root n g (-1) r) (ho : 1 < r) : 0 < A n g := by
  have := (escape hn h (Or.inr rfl) ho).1
  by_contra! ha
  linarith [mul_nonpos_of_nonpos_of_nonneg ha (show 0 ≤ r^2-1 by nlinarith)]

lemma inner_j (hn : 2 ≤ n) (hg : g < 0) (h : Root n g (-1) r) (hi : r < 1) :
    J n g (-1) r < 0 := by
  rcases le_or_gt (A n g) 0 with ha|ha
  · exact j_neg hn ha h.1
  have ht := div_neg_of_neg_of_pos (k_inner hn hg ha h hi) h.1
  rw [kj hn h] at ht
  have hr := h.1
  by_contra! he
  exact (not_lt_of_ge (mul_nonneg (by positivity) he)) ht

lemma outer_j (hn : 2 ≤ n) (hg : g < 0) (h : Root n g (-1) r) (ho : 1 < r) :
    0 < J n g (-1) r := by
  have ht := div_pos (k_outer hn hg (outer_pos hn h ho) h ho) h.1
  rw [kj hn h] at ht
  have hr := h.1
  by_contra! he
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)) ht

lemma still (ha : A n g = 0) (h : Root n g (-1) r) :
    r^n = ((n:ℝ)-1)/((n:ℝ)+1) := by
  have e := (p_root h.1 h.2.1).mp h
  unfold P B at e
  rw [ha] at e
  unfold A at ha
  rw [eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)]
  linear_combination -2*e - 2*(r^n+1)*ha

lemma ordered (hn : 2 ≤ n) (hx : Root n g (-1) x) (hy : Root n g 1 y)
    (ho : 1 < x) (hv : 1 < y) : x < y := by
  have h₁ := (escape hn hx (Or.inr rfl) ho).2
  have h₂ := (escape hn hy (Or.inl rfl) hv).2
  have h₃ : A n g*(x^2-1) - ((n:ℝ)+1)/2 < 0 := by
    by_contra! he
    linarith [np hn, mul_nonneg he (show 0 ≤ x^n- -1 by linarith [above hn ho])]
  have h₄ : 0 < A n g*(y^2-1) - ((n:ℝ)+1)/2 := by
    by_contra! he
    linarith [np hn, mul_nonpos_of_nonpos_of_nonneg he (sub_nonneg.mpr (above hn hv).le)]
  by_contra! he
  have ht := mul_le_mul_of_nonneg_left (show y^2-1 ≤ x^2-1 by nlinarith)
    (outer_pos hn hx ho).le
  linarith

end RingFlow

noncomputable section
open Set Real
namespace RingFlow
/- The rescaled angle t ranges over (-π,π] in each of the n sectors. -/
def D (n : ℕ) (r t : ℝ) := (r^n)^2 + 1 - 2*r^n*cos t
def U (n : ℕ) (r t : ℝ) := (-(n:ℝ)*r^n)*sin t / D n r t / r
def V (n : ℕ) (g r t : ℝ) :=
  -(B n g r - n*r^n*(r^n-cos t)/D n r t)/r
def Stop (n : ℕ) (g r t : ℝ) :=
  0 < r ∧ t ∈ Ioc (-π) π ∧ 0 < D n r t ∧ U n r t = 0 ∧ V n g r t = 0
def Trace (n : ℕ) (g r t : ℝ) :=
  deriv (fun x => U n x t) r + (n:ℝ)/r * deriv (V n g r) t
def Mu (n : ℕ) (g r t : ℝ) :=
  (n:ℝ)/r * (deriv (U n r) t * deriv (fun x => V n g x t) r -
    deriv (fun x => U n x t) r * deriv (V n g r) t)
variable {n : ℕ} {g r t s : ℝ}

lemma denom (n : ℕ) (r : ℝ) (ht : sin t = 0) :
    D n r t = (r^n-cos t)^2 := by
  have e := sin_sq_add_cos_sq t
  rw [ht] at e
  unfold D
  nlinarith

lemma v_axis (n : ℕ) (g : ℝ) (ht : sin t = 0) :
    (fun x => V n g x t) = fun x => -F n g (cos t) x / x := by
  funext x
  unfold V F
  rw [denom n x ht]
  by_cases h : x^n-cos t = 0
  · simp [h]
  have e : (n:ℝ)*x^n*(x^n-cos t)/(x^n-cos t)^2 = n*x^n/(x^n-cos t) := by
    field_simp
    ring
  rw [e]

lemma axis_iff (n : ℕ) (g r : ℝ) (ht : sin t = 0) (hi : t ∈ Ioc (-π) π) :
    Stop n g r t ↔ Root n g (cos t) r := by
  have he : V n g r t = -F n g (cos t) r / r := congrFun (v_axis n g ht) r
  unfold Stop Root
  rw [he,denom n r ht]
  have hu : U n r t = 0 := by simp [U,ht]
  constructor
  · rintro ⟨hr,_,hd,_,hv⟩
    have hs : r^n ≠ cos t := fun e => by simp [e] at hd
    exact ⟨hr,hs,neg_eq_zero.mp ((div_eq_zero_iff.mp hv).resolve_right hr.ne')⟩
  rintro ⟨hr,hs,hf⟩
  exact ⟨hr,hi,sq_pos_of_ne_zero (sub_ne_zero.mpr hs),hu,by simp [hf]⟩

theorem reduction (hn : 2 ≤ n) (g r t : ℝ) :
    Stop n g r t ↔ (t = 0 ∧ Root n g 1 r) ∨ (t = π ∧ Root n g (-1) r) := by
  have hv : Stop n g r 0 ↔ Root n g 1 r := by
    simpa using axis_iff n g r sin_zero (show (0:ℝ) ∈ Ioc (-π) π from
      ⟨neg_neg_of_pos pi_pos, pi_pos.le⟩)
  have hm : Stop n g r π ↔ Root n g (-1) r := by
    simpa using axis_iff n g r sin_pi (show π ∈ Ioc (-π) π from
      ⟨by linarith [pi_pos], le_rfl⟩)
  constructor
  · intro h
    have hr := h.1
    have hi := h.2.1
    have hd := h.2.2.1
    have hu := h.2.2.2.1
    have ht : sin t = 0 := by
      unfold U at hu
      have he := (div_eq_zero_iff.mp ((div_eq_zero_iff.mp hu).resolve_right hr.ne')).resolve_right hd.ne'
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (neg_ne_zero.mpr (np hn).ne')
        (pow_pos hr n).ne')
    rcases hi.2.eq_or_lt with e|e
    · subst t; exact Or.inr ⟨rfl,hm.mp h⟩
    have e₀ := (sin_eq_zero_iff_of_lt_of_lt hi.1 e).mp ht
    subst t
    exact Or.inl ⟨rfl,hv.mp h⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · exact hv.mpr h
  exact hm.mpr h

lemma axis_derivatives (hn : 2 ≤ n) (ht : sin t = 0) (h : Root n g (cos t) r) :
    deriv (fun x => U n x t) r = 0 ∧ deriv (V n g r) t = 0 ∧
    deriv (U n r) t = (-(n:ℝ)*r^n)*cos t / (r^n-cos t)^2 / r ∧
    deriv (fun x => V n g x t) r = -J n g (cos t) r/r := by
  have hr := h.1
  have hd : D n r t ≠ 0 := by
    rw [denom n r ht]
    exact pow_ne_zero _ (sub_ne_zero.mpr h.2.1)
  have dc := Real.hasDerivAt_cos t
  have dd : HasDerivAt (D n r) 0 t := by
    simpa [D, ht] using ((dc.const_mul (2*r^n)).const_sub ((r^n)^2+1))
  refine ⟨?_,?_,?_,?_⟩
  · simp [U,ht]
  · have hv := (((((dc.const_sub (r^n)).const_mul ((n:ℝ)*r^n)).div dd hd).const_sub
      (B n g r)).neg.div_const r).deriv
    change deriv (V n g r) t = _ at hv
    rw [hv]; simp [ht]
  · have hu := ((((Real.hasDerivAt_sin t).const_mul (-(n:ℝ)*r^n)).div dd hd).div_const r).deriv
    change deriv (U n r) t = _ at hu
    rw [hu, denom n r ht]
    have hd' := sub_ne_zero.mpr h.2.1
    field_simp
    ring
  · rw [v_axis n g ht]
    have hv := ((f_deriv hn g hr h.2.1).neg.div (hasDerivAt_id' r) hr.ne').deriv
    rw [hv,h.2.2]
    field_simp
    ring

theorem linearization (hn : 2 ≤ n) (ht : sin t = 0) (h : Root n g (cos t) r) :
    Trace n g r t = 0 ∧ Mu n g r t =
      ((n:ℝ)^2 * r^n / (r^3*(r^n-cos t)^2)) * (cos t*J n g (cos t) r) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := axis_derivatives hn ht h
  unfold Trace Mu
  rw [h₁,h₂,h₃,h₄]
  have hr := h.1
  have hd := sub_ne_zero.mpr h.2.1
  constructor
  · simp
  field_simp
  ring

lemma mid_type (hn : 2 ≤ n) (hg : g < 0) (h : Root n g (-1) r) :
    Trace n g r π = 0 ∧ (r < 1 → 0 < Mu n g r π) ∧ (1 < r → Mu n g r π < 0) := by
  have hl := linearization hn sin_pi (show Root n g (cos π) r by rwa [cos_pi])
  rw [cos_pi,neg_one_mul] at hl
  have hr := h.1
  have hd := sub_ne_zero.mpr h.2.1
  have := np hn
  rw [hl.2]
  exact ⟨hl.1, fun hi => mul_pos (by positivity) (neg_pos.mpr (inner_j hn hg h hi)),
    fun ho => mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (outer_j hn hg h ho))⟩

lemma vertex_type (hn : 2 ≤ n) (hg : g < 0) (h : Root n g 1 r) :
    Trace n g r 0 = 0 ∧ 0 < Mu n g r 0 := by
  have hl := linearization hn sin_zero (show Root n g (cos 0) r by rwa [cos_zero])
  rw [cos_zero,one_mul] at hl
  obtain ⟨ho,ha⟩ := vertex_only hn hg h
  have hr := h.1
  have hd := sub_ne_zero.mpr h.2.1
  have := np hn
  rw [hl.2]
  exact ⟨hl.1,mul_pos (by positivity) (vertex_j hn ha ho)⟩
end RingFlow
noncomputable section
open Set Real
namespace RingFlow

/-- One copy of the fundamental sector for every vertex. -/
abbrev Point (n : ℕ) := Fin n × ℝ × ℝ
def stationary (n : ℕ) (g : ℝ) (p : Point n) := Stop n g p.2.1 p.2.2
def saddle (n : ℕ) (g : ℝ) (p : Point n) :=
  Trace n g p.2.1 p.2.2 = 0 ∧ 0 < Mu n g p.2.1 p.2.2
def elliptic (n : ℕ) (g : ℝ) (p : Point n) :=
  Trace n g p.2.1 p.2.2 = 0 ∧ Mu n g p.2.1 p.2.2 < 0

variable {n : ℕ} {g : ℝ}
theorem positive (hn : 2 ≤ n) (hg : g < 0) (ha : 0 < A n g) :
    ∃ i c v : ℝ, 0 < i ∧ i < 1 ∧ 1 < c ∧ c < v ∧
      (∀ r t, Stop n g r t ↔
        (r,t) = (i,π) ∨ (r,t) = (c,π) ∨ (r,t) = (v,0)) ∧
      (Trace n g i π = 0 ∧ 0 < Mu n g i π) ∧
      (Trace n g c π = 0 ∧ Mu n g c π < 0) ∧
      (Trace n g v 0 = 0 ∧ 0 < Mu n g v 0) := by
  obtain ⟨i,hi,ri⟩ := inner_exists hn hg
  obtain ⟨c,hc,rc⟩ := outer_exists (s := -1) hn hg ha (Or.inr rfl)
  obtain ⟨v,hv,rv⟩ := outer_exists (s := 1) hn hg ha (Or.inl rfl)
  have ti := mid_type hn hg ri
  have tc := mid_type hn hg rc
  refine ⟨i,c,v,ri.1,hi,hc,ordered hn rc rv hc hv,?_,⟨ti.1,ti.2.1 hi⟩,
    ⟨tc.1,tc.2.2 hc⟩,vertex_type hn hg rv⟩
  intro r t
  rw [reduction hn]
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨ht,h⟩|⟨ht,h⟩)
    · exact Or.inr (Or.inr ⟨vertex_unique hn hg h rv,ht⟩)
    rcases lt_or_gt_of_ne (mid_ne_one h) with h'|h'
    · exact Or.inl ⟨mid_unique hn hg h ri (iff_of_true h' hi),ht⟩
    exact Or.inr (Or.inl ⟨mid_unique hn hg h rc (iff_of_false (not_lt_of_ge h'.le) (not_lt_of_ge hc.le)),ht⟩)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inr ⟨rfl,ri⟩
  · exact Or.inr ⟨rfl,rc⟩
  exact Or.inl ⟨rfl,rv⟩

theorem nonpositive (hn : 2 ≤ n) (hg : g < 0) (ha : A n g ≤ 0) :
    ∃ i : ℝ, 0 < i ∧ i < 1 ∧
      (∀ r t, Stop n g r t ↔ (r,t) = (i,π)) ∧
      (Trace n g i π = 0 ∧ 0 < Mu n g i π) ∧
      (A n g = 0 → i^n = ((n:ℝ)-1)/((n:ℝ)+1)) := by
  obtain ⟨i,hi,ri⟩ := inner_exists hn hg
  have ti := mid_type hn hg ri
  refine ⟨i,ri.1,hi,?_,⟨ti.1,ti.2.1 hi⟩,fun e => still e ri⟩
  intro r t
  rw [reduction hn,Prod.mk.injEq]
  constructor
  · rintro (⟨_,h⟩|⟨ht,h⟩)
    · exact False.elim (not_lt_of_ge ha (vertex_only hn hg h).2)
    have hr := lt_of_le_of_ne (le_of_not_gt (fun ho => not_lt_of_ge ha (outer_pos hn h ho)))
      (mid_ne_one h)
    exact ⟨mid_unique hn hg h ri (iff_of_true hr hi),ht⟩
  rintro ⟨rfl,rfl⟩
  exact Or.inr ⟨rfl,ri⟩

/-- Counts with a disjoint, exhaustive partition by linear type. -/
theorem classification (hn : 2 ≤ n) (hg : g < 0) :
    ∃ S E : Finset (Point n),
      (∀ p, stationary n g p ↔ p ∈ S ∨ p ∈ E) ∧
      (∀ p ∈ S, saddle n g p) ∧ (∀ p ∈ E, elliptic n g p) ∧
      Disjoint S E ∧
      (0 < A n g → S.card = 2*n ∧ E.card = n ∧ S.card + E.card = 3*n) ∧
      (A n g ≤ 0 → S.card = n ∧ E.card = 0 ∧ S.card + E.card = n) := by
  classical
  let U₀ : Finset (Fin n) := Finset.univ
  have hu : U₀.card = n := by simp [U₀]
  rcases lt_or_ge 0 (A n g) with ha|ha
  · obtain ⟨i,c,v,_,hi,hc,hv,h,ti,tc,tv⟩ := positive hn hg ha
    let s : Finset (ℝ × ℝ) := {(i,π),(v,0)}
    let e : Finset (ℝ × ℝ) := {(c,π)}
    have h₁ : (i,π) ≠ (v,(0:ℝ)) := by simp [pi_ne_zero]
    have hs : s.card = 2 := by simp [s,h₁]
    have he : e.card = 1 := by simp [e]
    refine ⟨U₀ ×ˢ s, U₀ ×ˢ e,?_,?_,?_,?_,?_,fun ha' => False.elim (not_lt_of_ge ha' ha)⟩
    · rintro ⟨k,r,t⟩
      simp [stationary,h,U₀,s,e,eq_comm,or_assoc,or_left_comm,or_comm]
    · rintro ⟨k,r,t⟩ hp
      simp [U₀,s] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ti
      exact tv
    · rintro ⟨k,r,t⟩ hp
      simp [U₀,e] at hp
      rcases hp with ⟨rfl,rfl⟩
      exact tc
    · apply Finset.disjoint_left.mpr
      rintro ⟨k,r,t⟩ hp hq
      simp [U₀,e] at hq
      rcases hq with ⟨rfl,rfl⟩
      have hci : c ≠ i := by linarith
      simp [U₀,s,hci,hv.ne] at hp
    · intro _
      rw [Finset.card_product,Finset.card_product,hu,hs,he]
      omega
  obtain ⟨i,_,_,h,ti,_⟩ := nonpositive hn hg ha
  refine ⟨U₀ ×ˢ ({(i,π)} : Finset (ℝ × ℝ)), ∅,?_,?_,by simp,by simp,
    fun h' => False.elim (not_lt_of_ge ha h'),?_⟩
  · rintro ⟨k,r,t⟩
    simp [stationary,h,U₀,eq_comm]
  · rintro ⟨k,r,t⟩ hp
    simp [U₀] at hp
    rcases hp with ⟨rfl,rfl⟩
    exact ti
  simp [U₀]
end RingFlow
namespace RingFlow
variable {n : ℕ} {g r s : ℝ}

/-- Tangential speed contributed at (1,0) by all other ring points.
Their ordering is immaterial. -/
theorem angular_speed (hn : 2 ≤ n) (g : ℝ) (x y : Fin (n-1) → ℝ)
    (circle : ∀ j, (x j)^2 + (y j)^2 = 1)
    (apart : ∀ j, 0 < (1-x j)^2 + (y j)^2) :
    g + (∑ j, (1-x j)/((1-x j)^2 + (y j)^2)) = A n g := by
  have he : ∀ j, (1-x j)/((1-x j)^2 + (y j)^2) = 1/2 := by
    intro j
    rw [div_eq_iff (apart j).ne']
    linarith [circle j]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, A]
  ring

/-- The rescaled radial offset from the common outer approximation
has a signed leading term and a uniform explicit error. -/
theorem offset (hn : 2 ≤ n) (h : Root n g s r) (hs : s = 1 ∨ s = -1)
    (ho : 1 < r) (hx : 2 ≤ r^n) :
    |(A n g*(r^2-1) - ((n:ℝ)+1)/2)*r^n - n*s| ≤ 2*n/r^n := by
  let d := A n g*(r^2-1) - ((n:ℝ)+1)/2
  have e : d*(r^n-s) = n*s := (escape hn h hs ho).2
  have h₁ : d*r^n - n*s = d*s := by linarith
  have h₂ : |s| = 1 := by rcases hs with h'|h' <;> simp [h']
  have h₃ : 0 < r^n-s := by rcases hs with h'|h' <;> linarith
  have h₄ : r^n ≤ 2*(r^n-s) := by rcases hs with h'|h' <;> linarith
  have h₅ := congrArg abs e
  rw [abs_mul,abs_of_pos h₃,abs_mul,h₂,mul_one,abs_of_pos (np hn)] at h₅
  change |d*r^n - n*s| ≤ _
  rw [h₁,abs_mul,h₂,mul_one,le_div_iff₀ (by linarith : 0 < r^n)]
  linarith [mul_le_mul_of_nonneg_left h₄ (abs_nonneg d)]
end RingFlow


#print axioms RingFlow.angular_speed
#print axioms RingFlow.reduction
#print axioms RingFlow.axis_derivatives
#print axioms RingFlow.linearization
#print axioms RingFlow.positive
#print axioms RingFlow.nonpositive
#print axioms RingFlow.classification
#print axioms RingFlow.escape
#print axioms RingFlow.offset
