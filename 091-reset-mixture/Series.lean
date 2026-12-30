import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
open Filter Set Topology
namespace Reset

/-- Entire real power series. D represents differentiation after multiplication by t. -/
abbrev Seq := ℕ → ℝ
def E (a : Seq) := ∀ x : ℝ, Summable fun n => a n * x^n
def S (a : Seq) (x : ℝ) := ∑' n, a n * x^n
def D (a : Seq) (n : ℕ) := a n * (n+1 : ℝ)
variable {a b : Seq}

theorem E.sub (ha : E a) (hb : E b) : E (fun n => a n - b n) := by
  intro x
  simp_rw [sub_mul]
  exact (ha x).sub (hb x)

theorem E.scale (ha : E a) (r : ℝ) : E (fun n => r * a n) := by
  intro x
  simp_rw [mul_assoc]
  exact (ha x).mul_left r

theorem E.idx (ha : E a) (k : ℝ) : E (fun n => (n+k) * a n) := by
  intro x
  have h : Summable (fun n : ℕ => (n:ℝ) * a n * x^n) := by
    refine .of_norm_bounded _ (ha (2*x)).abs ?_
    intro n
    simp only [Real.norm_eq_abs, mul_pow, abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_assoc, mul_left_comm (|a n|)]
    gcongr
    exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  simp_rw [add_mul]
  exact h.add (ha.scale k x)

theorem E.d (ha : E a) : E (D a) := by
  simpa only [D, mul_comm] using ha.idx 1

theorem E.split (ha : E a) (x : ℝ) :
    S a x = a 0 + x * S (fun n => a (n+1)) x := by
  unfold S
  rw [(ha x).tsum_eq_zero_add, pow_zero, mul_one, ← tsum_mul_left]
  simp_rw [pow_succ, mul_left_comm x, mul_comm x]

theorem E.tail (ha : E a) : E (fun n => a (n+1)) := by
  intro x
  by_cases h : x = 0
  · subst x
    exact summable_of_ne_finset_zero (s := {0}) (by simp_all)
  have u := ((summable_nat_add_iff 1).mpr (ha x)).div_const x
  simp only [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ h] at u
  exact u

theorem E.der (ha : E a) (x : ℝ) :
    HasDerivAt (fun y => y * S a y) (S (D a) x) x := by
  let r := |x|+1
  have hx : x ∈ Ioo (-r) r := abs_lt.mp (by unfold r; linarith)
  have he : (fun y => y * S a y) = fun y => ∑' n, a n * y^(n+1) := by
    ext y
    rw [S, ← tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_succ]; ring
  rw [he]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n (y : ℝ) => a n * y^(n+1))
    (g' := fun n y => D a n * y^n) (ha.d r).abs isOpen_Ioo isPreconnected_Ioo ?_ ?_ hx ?_ hx
  · intro n y _
    simpa [D, mul_assoc] using (hasDerivAt_pow (n+1) y).const_mul (a n)
  · intro n y hy
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    have hy' : |y| ≤ |r| := (abs_lt.mpr hy).le.trans (le_abs_self _)
    simp only [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy' n) (abs_nonneg _)
  · simp_rw [pow_succ, ← mul_assoc]
    exact (ha x).mul_right x

theorem E.derS (ha : E a) (x : ℝ) :
    HasDerivAt (S a) (S (D (fun n => a (n+1))) x) x := by
  convert (ha.tail.der x).const_add (a 0) using 1
  exact funext ha.split

theorem E.cont (ha : E a) : Continuous (S a) :=
  continuous_iff_continuousAt.mpr fun x => (ha.derS x).continuousAt

@[simp] theorem atZero (a : Seq) : S a 0 = a 0 := by
  rw [S, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

theorem E.positive (ha : E a) {x : ℝ} (hx : 0 < x) (h : ∀ n, 0 ≤ a n)
    {k : ℕ} (hk : 0 < a k) : 0 < S a x :=
  (ha x).tsum_pos (fun n => mul_nonneg (h n) (pow_nonneg hx.le _)) k
    (mul_pos hk (pow_pos hx _))




/-- The coefficients of t P' - i P. -/
def R (a : Seq) (i : ℕ) (n : ℕ) := D a n - (i+1 : ℝ) * a n

theorem Rform (a : Seq) (i n : ℕ) : R a i n = ((n:ℝ)-i)*a n := by
  unfold R D
  ring

variable {a : Seq}
theorem E.r (ha : E a) (i : ℕ) : E (R a i) := ha.d.sub (ha.scale _)

theorem E.slope (ha : E a) (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => (t * S a t) / t^(i+1)) (S (R a i) x / x^(i+1)) x := by
  have h : S (R a i) x = S (D a) x - (i+1 : ℝ)*S a x := by
    unfold S R
    simp_rw [sub_mul, mul_assoc ((i:ℝ)+1)]
    rw [Summable.tsum_sub (ha.d x) ((ha x).mul_left _), tsum_mul_left]
  rw [h]
  convert (ha.der x).div (hasDerivAt_pow (i+1) x) (by positivity) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem cross {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {n j : ℕ} (hn : n < j)
    (hxy : x < y) : x^j * y^n < y^j * x^n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn.le
  have hp : 0 < k := by omega
  rw [hk, pow_add, pow_add]
  have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.le hp.ne')
    (mul_pos (pow_pos hx n) (pow_pos hy n))
  linarith only [h]

theorem compare (ha : E a) (j : ℕ) (hl : ∀ n, n < j → a n ≤ 0)
    (hr : ∀ n, j < n → 0 ≤ a n) (he : ∀ᶠ n in atTop, 0 < a n)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) : y^j * S a x < x^j * S a y := by
  have hy := hx.trans hxy
  obtain ⟨k,hk,hp⟩ := (he.and (eventually_gt_atTop j)).exists
  unfold S
  rw [← tsum_mul_left, ← tsum_mul_left]
  have form (u v : ℝ) (n : ℕ) : u^j * (a n * v^n) = a n * (u^j * v^n) := by ring
  refine ((ha x).mul_left (y^j)).tsum_lt_tsum (i := k) ?_ ?_ ((ha y).mul_left (x^j))
  · intro n
    dsimp only
    rw [form, form]
    rcases lt_trichotomy n j with h|h|h
    · exact mul_le_mul_of_nonpos_left (cross hx hy h hxy).le (hl n h)
    · rw [h, mul_comm (y^j)]
    · apply mul_le_mul_of_nonneg_left _ (hr n h)
      simpa only [mul_comm] using (cross hx hy h hxy).le
  · rw [form, form]
    apply mul_lt_mul_of_pos_left _ hk
    simpa only [mul_comm] using cross hx hy hp hxy


def Valley (a : Seq) := ∀ i j k, i < j → j < k → a i < 0 → a k < 0 → a j < 0


/-- For an eventually positive series with a single block of negative coefficients,
two nonpositive values force strict negativity in between. -/
theorem dip (ha : E a) (hv : Valley a) (he : ∀ᶠ n in atTop, 0 < a n)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h1 : S a x ≤ 0) (h2 : S a z ≤ 0) : S a y < 0 := by
  classical
  have hex : ∃ n, a n < 0 := by
    by_contra! h
    obtain ⟨n,hn⟩ := he.exists
    exact not_le_of_gt (ha.positive hx h hn) h1
  let i := Nat.find hex
  have hi : a i < 0 := Nat.find_spec hex
  have hend : ∃ n, i < n ∧ 0 ≤ a n :=
    ((eventually_gt_atTop i).and (he.mono fun _ h => h.le)).exists
  let j := Nat.find hend
  have hj : i < j ∧ 0 ≤ a j := Nat.find_spec hend
  have hl : ∀ n, n < j → R a i n ≤ 0 := by
    intro n hn
    rw [Rform]
    rcases lt_trichotomy n i with h|h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h.le))
        (not_lt.mp (Nat.find_min hex h))
    · simp [h]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h.le))
        ((not_le.mp fun u => Nat.find_min hend hn ⟨h,u⟩).le)
  have hr : ∀ n, j < n → 0 ≤ R a i n := by
    intro n hn
    rw [Rform]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (hj.1.trans hn).le))
      (not_lt.mp fun u => not_le_of_gt (hv i j n hj.1 hn hi u) hj.2)
  have hp : ∀ᶠ n in atTop, 0 < R a i n := by
    filter_upwards [he,eventually_gt_atTop i] with n h hn
    rw [Rform]
    exact mul_pos (sub_pos.mpr (by exact_mod_cast hn)) h
  let f := fun t : ℝ => t * S a t / t^(i+1)
  have mvt (u v : ℝ) (hu : 0 < u) (huv : u < v) :
      ∃ t ∈ Ioo u v, S (R a i) t / t^(i+1) = (f v - f u)/(v-u) :=
    exists_hasDerivAt_eq_slope f (fun t => S (R a i) t / t^(i+1)) huv
      (fun t h => (ha.slope i (hu.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun t h => ha.slope i (hu.trans h.1))
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  obtain ⟨u,hu,gu⟩ := mvt x y hx hxy
  obtain ⟨v,hv',gv⟩ := mvt y z hy hyz
  have pu := hx.trans hu.1
  have pv := hy.trans hv'.1
  by_contra hh
  have h := not_lt.mp hh
  have fx : f x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le h1) (by positivity)
  have fy : 0 ≤ f y := by unfold f; positivity
  have fz : f z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz.le h2) (by positivity)
  have su : 0 ≤ S (R a i) u := by
    have g := div_nonneg (sub_nonneg.mpr (fx.trans fy)) (sub_nonneg.mpr hxy.le)
    rw [← gu, le_div_iff₀ (by positivity), zero_mul] at g
    exact g
  have sv : S (R a i) v ≤ 0 := by
    have g := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (fz.trans fy)) (sub_nonneg.mpr hyz.le)
    rw [← gv, div_le_iff₀ (by positivity), zero_mul] at g
    exact g
  exact not_le_of_gt (compare (ha.r i) j hl hr hp pu (hu.2.trans hv'.1))
    ((mul_nonpos_of_nonneg_of_nonpos (pow_nonneg pu.le _) sv).trans (by positivity))
end Reset
namespace Reset


/-- The index n here corresponds to k = n+2 in the paper. The two constant
terms of the numerator and denominator are kept separate. -/
def w (n : ℕ) : ℝ := 1 / (Nat.factorial (2*(n+2)) : ℝ)
def K (n : ℕ) : ℝ := (n:ℝ)+2
def W (n : ℕ) := K n * (2 * K n - 1) * w n
def U (c : ℝ) (n : ℕ) := c^(n+2) * w n
def A (c q : ℝ) (n : ℕ) := U c n - q * w n
def B (q : ℝ) (n : ℕ) := (2*q) * W n
def L (c q d : ℝ) (n : ℕ) := A c q n - d * W n
def v (c q d : ℝ) (n : ℕ) := (c^(n+2)-q)/K n - d*(2*K n - 1)
def num (c q t : ℝ) := (c-q)/2 + t * S (A c q) t
def den (q t : ℝ) := 1 + t * S (B q) t
def f (c q t : ℝ) := num c q t / den q t
def H (c q t : ℝ) := S (L c q (q*(c-q))) t
def F (c q : ℝ) := c^2-q-6*q*(c-q)
def G (c q : ℝ) := c^3-q-15*q*(c-q)

variable {c q d t : ℝ}

theorem wp (n : ℕ) : 0 < w n := by
  unfold w
  positivity
theorem kp (n : ℕ) : 0 < K n := by unfold K; positivity
theorem Wp (n : ℕ) : 0 < W n := by
  have h : 0 < 2*K n-1 := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_pos (mul_pos (kp n) h) (wp n)

theorem ew : E w := by
  intro x
  refine .of_norm_bounded _ (Real.summable_pow_div_factorial |x|) ?_
  intro n
  rw [norm_mul, Real.norm_of_nonneg (wp n).le, norm_pow, Real.norm_eq_abs, w, one_div,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show n ≤ 2*(n+2) by omega))

theorem eW : E W := by
  have h := (((ew.idx 2).scale 2).sub ew).idx 2
  convert h using 1
  ext n
  unfold W K
  ring

theorem eU (c : ℝ) : E (U c) := by
  intro x
  convert (ew (c*x)).mul_left (c^2) using 1
  ext n
  simp only [U, pow_add, mul_pow]
  ring

theorem eA (c q : ℝ) : E (A c q) := (eU c).sub (ew.scale q)
theorem eB (q : ℝ) : E (B q) := eW.scale _
theorem eL (c q d : ℝ) : E (L c q d) := (eA c q).sub (eW.scale _)

theorem Lform (c q d : ℝ) (n : ℕ) : L c q d n = v c q d n * (K n*w n) := by
  unfold L A U W v
  have h := kp n
  field_simp
  ring

theorem large (hc : 1 < c) (q d : ℝ) : ∀ᶠ n in atTop, 0 < L c q d n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 hc).const_mul (|q|+2*|d|)
  rw [mul_zero] at h
  have ht : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id
  filter_upwards [ht.eventually (h.eventually (gt_mem_nhds zero_lt_one))] with n hn
  change (|q|+2*|d|)*(((n+2:ℕ):ℝ)^2/c^(n+2)) < 1 at hn
  have pc : 0 < c := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  push_cast at hn
  have hK : 1 ≤ K n := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n := 2)) (abs_nonneg q)
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self d)
    (show 0 ≤ K n * (2*K n-1) from mul_nonneg (kp n).le (by linarith))
  have h3 := mul_nonneg (abs_nonneg d) (kp n).le
  change (|q|+2*|d|)*K n^2 < c^(n+2) at hn
  have hh : 0 < c^(n+2)-q-d*K n*(2*K n-1) := by
    linarith only [h1,h2,h3,hn,le_abs_self q]
  unfold L A U W
  convert mul_pos hh (wp n) using 1
  ring

def diff (a : Seq) (n : ℕ) := a (n+1) - a n
def aux (c q : ℝ) (k : ℕ) :=
  c^k*((k:ℝ)*(k+1)*c^2-2*k*(k+2)*c+(k+1)*(k+2))-2*q


/-- The scaled second difference is aux. Its forward difference factors exactly. -/
theorem convexV (hc : 1 < c) (hq : q ≤ 1) (d : ℝ) : StrictMono (diff (v c q d)) := by
  have hi : StrictMono (aux c q) := by
    apply strictMono_nat_of_lt_succ
    intro k
    apply sub_pos.mp
    have pc : 0 < c := by linarith
    have pc' : 0 < c-1 := by linarith
    have h : 0 < c^k*((k:ℝ)+1)*(k+2)*(c-1)^3 := by positivity
    convert h using 1
    unfold aux
    push_cast
    rw [pow_succ]
    ring
  apply strictMono_nat_of_lt_succ
  intro n
  have h0 : 0 ≤ aux c q 0 := by simp [aux]; linarith
  have h := h0.trans_lt (hi (show 0 < n+2 by omega))
  have p := mul_pos (mul_pos (kp n) (kp (n+1))) (kp (n+1+1))
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ p.le
  convert h using 1
  unfold diff v
  have p0 := kp n
  have p1 := kp (n+1)
  have p2 := kp (n+1+1)
  field_simp
  unfold K aux
  push_cast
  simp only [pow_add]
  ring
end Reset
namespace Reset

theorem valley_of_diff {a : Seq} (h : StrictMono (diff a)) : Valley a := by
  intro i j k hij hjk hi hk
  by_cases hu : diff a j ≤ 0
  · have hu' : ∀ n, i ≤ n → n ≤ j → a n ≤ a i := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hn ih =>
        intro hj
        exact (sub_nonpos.mp ((h (show n < j from hj)).le.trans hu)).trans (ih (by omega))
    exact (hu' j hij.le le_rfl).trans_lt hi
  · have hu' : ∀ n, j ≤ n → a j ≤ a n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        exact ih.trans (sub_nonneg.mp ((not_le.mp hu).le.trans (h.monotone hn)))
    exact (hu' k hjk.le).trans_lt hk

variable {c q x y z : ℝ}

theorem negProd {a b : ℝ} (hb : 0 < b) : a*b < 0 ↔ a < 0 := by
  constructor
  · exact fun h => lt_of_not_ge fun h' => not_lt_of_ge (mul_nonneg h' hb.le) h
  · exact fun h => mul_neg_of_neg_of_pos h hb

theorem valleyD (hc : 1 < c) (hq : q ≤ 1) (d : ℝ) : Valley (D (L c q d)) := by
  have iff (n : ℕ) : D (L c q d) n < 0 ↔ v c q d n < 0 := by
    rw [D, Lform, negProd (by positivity),
        negProd (mul_pos (kp n) (wp n))]
  intro i j k a b
  simp only [iff]
  exact valley_of_diff (convexV hc hq d) i j k a b

theorem denP (hq : 0 ≤ q) (hx : 0 ≤ x) : 0 < den q x := by
  have h : 0 ≤ S (B q) x := tsum_nonneg fun n =>
    mul_nonneg (mul_nonneg (by positivity) (Wp n).le) (pow_nonneg hx _)
  unfold den
  positivity

def gap (c q h t : ℝ) := num c q t - h*den q t

theorem gapDer (c q h x : ℝ) :
    HasDerivAt (gap c q h) (S (D (L c q (2*q*h))) x) x := by
  have hd := (((eA c q).der x).const_add ((c-q)/2)).sub
    ((((eB q).der x).const_add 1).const_mul h)
  convert hd using 1
  rw [S, S, S, ← tsum_mul_left, ← Summable.tsum_sub ((eA c q).d x)
    (((eB q).d x).mul_left h)]
  exact tsum_congr fun n => by unfold D L B; ring

theorem gapEq (hq : 0 ≤ q) (hx : 0 ≤ x) (c h : ℝ) :
    gap c q h x = (f c q x - h)*den q x := by
  rw [gap, sub_mul, f, div_mul_cancel₀ _ (denP hq hx).ne']

theorem localGap (hq : 0 ≤ q) (hx : 0 < x) (hm : IsLocalMin (f c q) x) :
    S (D (L c q (2*q*f c q x))) x = 0 := by
  apply IsLocalMin.hasDerivAt_eq_zero _ (gapDer c q (f c q x) x)
  filter_upwards [hm, lt_mem_nhds hx] with t ht ht'
  change f c q x ≤ f c q t at ht
  change 0 < t at ht'
  rw [gapEq hq hx.le, gapEq hq ht'.le, sub_self, zero_mul]
  exact mul_nonneg (sub_nonneg.mpr ht) (denP hq ht'.le).le

theorem localBound (hq : 0 ≤ q) (hx : 0 < x) (hm : IsLocalMin (f c q) x)
    {h : ℝ} (hh : f c q x ≤ h) : S (D (L c q (2*q*h))) x ≤ 0 := by
  rw [← localGap hq hx hm]
  apply ((eL c q _).d x).tsum_le_tsum _ ((eL c q _).d x)
  intro n
  dsimp only [D,L]
  have hw := Wp n
  gcongr


/-- Compare both minima to the higher of their two levels. -/
theorem noPair (hc : 1 < c) (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : 0 < x) (hxz : x < z)
    (hm : IsLocalMin (f c q) x) (hn : IsLocalMin (f c q) z) : False := by
  let h := max (f c q x) (f c q z)
  have hz := hx.trans hxz
  have hx' : f c q x ≤ h := le_max_left _ _
  have hz' : f c q z ≤ h := le_max_right _ _
  have he : ∀ᶠ n in atTop, 0 < D (L c q (2*q*h)) n := by
    filter_upwards [large hc q (2*q*h)] with n hn'
    exact mul_pos hn' (by positivity)
  have neg (t : ℝ) (ht : t ∈ Ioo x z) : S (D (L c q (2*q*h))) t < 0 :=
    dip (eL c q _).d (valleyD hc hq' _) he hx ht.1 ht.2
      (localBound hq hx hm hx') (localBound hq hz hn hz')
  have drop (t : ℝ) (ht : x < t) (ht' : t ≤ z) : gap c q h t < gap c q h x := by
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (gap c q h) _ ht
      (fun y _ => (gapDer c q h y).continuousAt.continuousWithinAt) (fun y _ => gapDer c q h y)
    have hu'' := neg u ⟨hu.1,hu.2.trans_le ht'⟩
    rw [hu', div_lt_iff₀ (sub_pos.mpr ht), zero_mul] at hu''
    exact sub_neg.mp hu''
  have low (t : ℝ) (ht : x < t) (ht' : t ≤ z) : f c q t < h := by
    have hd := drop t ht ht'
    rw [gapEq hq hx.le, gapEq hq (hx.trans ht).le] at hd
    exact sub_neg.mp ((negProd (denP hq (hx.trans ht).le)).mp
      (hd.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') (denP hq hx.le).le)))
  have heq : h = f c q x := max_eq_left (le_of_not_gt fun gt =>
    (low z hxz le_rfl).ne (max_eq_right gt.le).symm)
  have hl : ∀ᶠ t in 𝓝[>] x, f c q x ≤ f c q t := hm.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1, ht2⟩ := (hl.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hxz)))).exists
  exact not_lt_of_ge ht (heq ▸ low t ht1 ht2.le)

theorem unique (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1) (hx : 0 < x) (hz : 0 < z)
    (hm : IsLocalMin (f c q) x) (hn : IsLocalMin (f c q) z) : x = z := by
  rcases lt_trichotomy x z with h|h|h
  · exact (noPair hc hq.1 hq.2 hx h hm hn).elim
  · exact h
  · exact (noPair hc hq.1 hq.2 hz h hn hm).elim
end Reset
namespace Reset
variable {c q a b t x y : ℝ}

theorem E.coercive {s : Seq} (hs : E s) (hl : ∀ᶠ n in atTop, 0 < s n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in atTop, b ≤ S s t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  clear hl
  induction N generalizing s with
  | zero =>
    refine ⟨s 0,hN _ le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [hs.split]
    exact le_add_of_nonneg_right (mul_nonneg ht (tsum_nonneg fun n =>
      mul_nonneg (hN _ (Nat.zero_le _)).le (pow_nonneg ht _)))
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := ih hs.tail (fun i hi => hN _ (Nat.succ_le_succ hi))
    refine ⟨1,one_pos,?_⟩
    filter_upwards [h, eventually_ge_atTop ((1-s 0)/b),eventually_ge_atTop (0:ℝ)] with t ht ht' hp
    rw [hs.split]
    linarith only [(div_le_iff₀ hb).mp ht',mul_le_mul_of_nonneg_left ht hp]

theorem Ssub {u z : Seq} (hu : E u) (hz : E z) (r t : ℝ) :
    S (fun n => u n - r*z n) t = S u t - r*S z t := by
  unfold S
  simp_rw [sub_mul,mul_assoc r]
  rw [Summable.tsum_sub (hu t) ((hz t).mul_left r),tsum_mul_left]

theorem Hform (c q t : ℝ) :
    H c q t = S (U c) t - q*S w t - q*(c-q)*S W t := by
  unfold H
  change S (fun n => A c q n - q*(c-q)*W n) t = _
  rw [Ssub (eA c q) eW]
  exact congrArg (fun u => u - q*(c-q)*S W t) (Ssub (eU c) ew q t)

theorem Hcont (c : ℝ) : Continuous (fun p : ℝ × ℝ => H c p.1 p.2) := by
  simp_rw [Hform]
  exact (((eU c).cont.comp continuous_snd).sub (continuous_fst.mul
    (ew.cont.comp continuous_snd))).sub ((continuous_fst.mul
      (continuous_const.sub continuous_fst)).mul (eW.cont.comp continuous_snd))


/-- One compact search interval works for every weight at a fixed location. -/
theorem bound (hc : 1 < c) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ q ∈ Icc (0:ℝ) 1, 0 < H c q t := by
  obtain ⟨b,hb,h⟩ := (eL c 1 c).coercive (large hc 1 c)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨T,(hT T le_rfl).2,?_⟩
  intro t ht q hq
  have hp := (hT t ht).2
  have hqc : q*(c-q) ≤ c := by nlinarith [sq_nonneg q,mul_nonneg (sub_nonneg.mpr hq.2) (show 0 ≤ c by linarith)]
  refine (hb.trans_le (hT t ht).1).trans_le ?_
  apply ((eL c 1 c) t).tsum_le_tsum _ ((eL c q _) t)
  intro n
  dsimp only [L,A]
  have hw := wp n
  have hw' := Wp n
  gcongr
  exact hq.2

theorem Hzero (c q : ℝ) : H c q 0 = F c q / 24 := by
  rw [H, atZero]
  norm_num [L,A,U,W,w,K,F,Nat.factorial]
  ring

theorem Hanti (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ c/5) (ht : 0 ≤ t) :
    H c b t < H c a t := by
  have hp : 0 < S w t := by
    rcases ht.eq_or_lt with e|p
    · subst t; rw [atZero]; exact wp _
    · exact ew.positive p (fun n => (wp n).le) (wp 0)
  have hw : 0 ≤ S W t := tsum_nonneg fun n => mul_nonneg (Wp n).le (pow_nonneg ht _)
  rw [Hform,Hform]
  have h : a*(c-a) ≤ b*(c-b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ c-a-b by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h hw, mul_lt_mul_of_pos_right hab hp]

theorem Hinit (hc : 1 < c) (ht : 0 ≤ t) : 0 < H c 0 t := by
  rw [Hform]
  simp only [zero_mul, sub_zero]
  have pc : 0 < c := by linarith
  have h (n : ℕ) : 0 < U c n := mul_pos (pow_pos pc _) (wp _)
  rcases ht.eq_or_lt with e|p
  · subst t; rw [atZero]; exact h _
  · exact (eU c).positive p (fun n => (h n).le) (h 0)


theorem Hpos (hc : 1 < c) (hq : q ≤ 1) (hf : 0 ≤ F c q)
    (hg : 3*F c q ≤ 2*G c q) (ht : 0 < t) : 0 < H c q t := by
  let d := q*(c-q)
  have h0 : v c q d 0 = F c q / 2 := by norm_num [v,K,d,F]; ring
  have h1 : v c q d 1 = G c q / 3 := by norm_num [v,K,d,G]; ring
  have hv := convexV hc hq d
  have hi : 0 ≤ diff (v c q d) 0 := by
    rw [diff,h0,zero_add,h1]; linarith
  have hm : Monotone (v c q d) := monotone_nat_of_le_succ fun n =>
    sub_nonneg.mp (hi.trans (hv.monotone (Nat.zero_le n)))
  have hn (n : ℕ) : 0 ≤ v c q d n :=
    (show 0 ≤ v c q d 0 by rw [h0]; positivity).trans (hm (Nat.zero_le n))
  obtain ⟨k,hk⟩ := (large hc q d).exists
  apply (eL c q d).positive ht _ hk
  intro n
  rw [Lform]
  exact mul_nonneg (hn n) (mul_pos (kp n) (wp n)).le

theorem alpha (hc : 1 < c) (hc' : c < 5) :
    ∃ a ∈ Ioo (0:ℝ) (c/5), F c a = 0 := by
  have h1 : 0 < F c 0 := by unfold F; nlinarith
  have h2 : F c (c/5) < 0 := by unfold F; nlinarith
  have h : Continuous (F c) := by unfold F; fun_prop
  exact intermediate_value_Ioo' (show (0:ℝ) ≤ c/5 by linarith) h.continuousOn ⟨h2,h1⟩

theorem Fneg (hc : 1 < c) (hc' : c < 5) (ha : F c a = 0) (h : a < q) (hq : q ≤ 1) :
    F c q < 0 := by
  have h1 : F c 1 < 0 := by unfold F; nlinarith
  have h2 : 6*(1+a)-6*c-1 < 0 := by
    apply lt_of_not_ge
    intro hn
    have hv := mul_nonneg (show 0 ≤ 1-a by linarith) hn
    unfold F at *
    linarith
  have hv := mul_neg_of_pos_of_neg (sub_pos.mpr h)
    (show 6*(q+a)-6*c-1 < 0 by linarith)
  unfold F at *
  linarith

theorem Kfirst (c q : ℝ) : L c q (q*(c-q)) 1 = G c q / 720 := by
  norm_num [L,A,U,W,w,K,G,Nat.factorial]
  ring

theorem Hloss (ha : F c a = 0) (hg : G c a < 0) : ∃ t, 0 < t ∧ H c a t < 0 := by
  let s := L c a (a*(c-a))
  have hs : E s := eL _ _ _
  have hn : s 0 = 0 := by
    have h := Hzero c a
    rw [H,atZero,ha,zero_div] at h
    exact h
  have hp : S (fun n => s (n+1)) 0 < 0 := by
    rw [atZero,zero_add]
    unfold s
    rw [Kfirst]
    linarith
  have h := hs.tail.cont.continuousAt.eventually (gt_mem_nhds hp)
  obtain ⟨t,ht,ht'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  refine ⟨t,ht',?_⟩
  change S s t < 0
  rw [hs.split,hn,zero_add]
  exact mul_neg_of_pos_of_neg ht' ht

theorem big (hc : 5 ≤ c) (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t) : 0 < H c q t := by
  apply Hpos (by linarith) hq.2 _ _ ht
  · unfold F
    nlinarith [hq.2,mul_nonneg (sub_nonneg.mpr hq.2) (show 0 ≤ c-5 by linarith)]
  · unfold F G
    nlinarith [hq.1,hq.2,mul_nonneg (sub_nonneg.mpr hq.2) (show 0 ≤ c by linarith),
      mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc)]
end Reset
namespace Reset

variable {c q a Q t x : ℝ}


/-- A first contact need not occur at a positive rate. -/
def Contact (c Q : ℝ) :=
  (∀ t ≥ 0, 0 ≤ H c Q t) ∧ ∃ t ≥ 0, H c Q t = 0

theorem firstContact (hc : 1 < c) (hc' : c < 5) (ha : a ∈ Ioo (0:ℝ) (c/5))
    (hf : F c a = 0) : ∃ Q ∈ Ioc (0:ℝ) a, Contact c Q := by
  obtain ⟨T,hT,hb⟩ := bound hc
  let s := (Icc (0:ℝ) a ×ˢ Icc (0:ℝ) T) ∩ {p : ℝ × ℝ | H c p.1 p.2 ≤ 0}
  have hs : IsCompact s := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (Hcont c) continuous_const)
  have h0 : (a,(0:ℝ)) ∈ s :=
    ⟨⟨⟨ha.1.le,le_rfl⟩,⟨le_rfl,hT.le⟩⟩,by change H c a 0 ≤ 0; rw [Hzero,hf,zero_div]⟩
  obtain ⟨⟨Q,t⟩,⟨⟨hQ,ht⟩,hu⟩,hm⟩ := hs.exists_isMinOn ⟨_,h0⟩ continuous_fst.continuousOn
  change Q ∈ Icc (0:ℝ) a at hQ
  change t ∈ Icc (0:ℝ) T at ht
  change H c Q t ≤ 0 at hu
  have hp : 0 < Q := hQ.1.lt_of_ne (by
    intro e
    subst Q
    exact not_le_of_gt (Hinit hc ht.1) hu)
  have hu' : Q ≤ 1 := by linarith [ha.2,hQ.2]
  have lower : ∀ y ≥ 0, 0 ≤ H c Q y := by
    intro y hy
    by_cases h : T ≤ y
    · exact (hb y h Q ⟨hp.le,hu'⟩).le
    by_contra hneg
    have neg := not_le.mp hneg
    have ct : Continuous (fun r => H c r y) := (Hcont c).comp
      (continuous_id.prodMk continuous_const)
    have he : ∀ᶠ r in 𝓝 Q, H c r y < 0 := ct.continuousAt.eventually (gt_mem_nhds neg)
    obtain ⟨r,⟨hr,hrp⟩,hrq⟩ := (((he.and (lt_mem_nhds hp)).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio Q))).exists
    change r < Q at hrq
    change 0 < r at hrp
    have hr' : (r,y) ∈ s := ⟨⟨⟨hrp.le,hrq.le.trans hQ.2⟩,hy,(not_le.mp h).le⟩,hr.le⟩
    exact not_le_of_gt hrq (hm hr')
  exact ⟨Q,⟨hp,hQ.2⟩,lower,t,ht.1,hu.antisymm (lower t ht.1)⟩

theorem below (hQ : Q ∈ Ioc (0:ℝ) a) (ha : a ≤ c/5) (h : Contact c Q)
    (hq : 0 ≤ q) (hq' : q < Q) (ht : 0 ≤ t) : 0 < H c q t :=
  (h.1 t ht).trans_lt (Hanti hq hq' (hQ.2.trans ha) ht)

theorem witness (ht : 0 ≤ t) (h : H c q t < 0) : ∃ y, 0 < y ∧ H c q y < 0 := by
  rcases ht.eq_or_lt with rfl|p
  · have he : ∀ᶠ y in 𝓝 (0:ℝ), H c q y < 0 :=
      (eL c q _).cont.continuousAt.eventually (gt_mem_nhds h)
    obtain ⟨y,hy,hy'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    exact ⟨y,hy',hy⟩
  · exact ⟨t,p,h⟩

theorem above (hc : 1 < c) (hc' : c < 5) (ha : a ≤ c/5)
    (hf : F c a = 0) (hQ : Q ∈ Ioc (0:ℝ) a) (h : Contact c Q)
    (hq : Q < q) (hq' : q ≤ 1) : ∃ t, 0 < t ∧ H c q t < 0 := by
  rcases le_or_gt q a with hh|hh
  · obtain ⟨t,ht,he⟩ := h.2
    exact witness ht ((Hanti hQ.1.le hq (hh.trans ha) ht).trans_eq he)
  · apply witness (le_refl (0:ℝ))
    rw [Hzero]
    exact div_neg_of_neg_of_pos (Fneg hc hc' hf hh hq') (by norm_num)

theorem jumpTest (hc : 1 < c) (hc' : c < 5) (ha : a ∈ Ioo (0:ℝ) (c/5))
    (hf : F c a = 0) (hQ : Q ∈ Ioc (0:ℝ) a) (h : Contact c Q) :
    (Q < a ↔ G c a < 0) ∧ ((∃ t, 0 < t ∧ H c Q t = 0) ↔ G c a < 0) := by
  have hu : a ≤ 1 := by linarith [ha.2]
  have hp : 0 ≤ Q := hQ.1.le
  have crit : Q < a ↔ G c a < 0 := by
    constructor
    · intro l
      obtain ⟨t,ht,hn⟩ := above hc hc' ha.2.le hf hQ h l hu
      exact lt_of_not_ge fun pos => not_lt_of_ge
        (Hpos hc hu hf.ge (by linarith) ht).le hn
    · intro g
      obtain ⟨t,ht,hn⟩ := Hloss hf g
      exact hQ.2.lt_of_ne fun e => not_lt_of_ge (h.1 t ht.le) (e.symm ▸ hn)
  refine ⟨crit,?_,?_⟩
  · rintro ⟨t,ht,he⟩
    apply crit.mp
    apply hQ.2.lt_of_ne
    intro e
    subst Q
    by_cases u : G c a < 0
    · exact (lt_irrefl a) (crit.mpr u)
    exact (Hpos hc hu hf.ge (by linarith) ht).ne' he
  · intro g
    obtain ⟨t,ht,he⟩ := h.2
    have h0 := Hanti hp (crit.mpr g) ha.2.le (le_refl (0:ℝ))
    rw [Hzero c a,hf,zero_div] at h0
    exact ⟨t,ht.lt_of_ne (by intro e; subst t; exact h0.ne' he),he⟩
end Reset
