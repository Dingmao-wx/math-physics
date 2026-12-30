import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Stable states of a frustrated Kuramoto triangle

The parameter a is nonnegative. Frequencies are w, -w, 0.
The sign convention is velocity = frequency + sum Kij sin(theta_j - theta_i).
The chart consists of half-difference x and mean t relative to the third node.
For e = false the criterion is positive definiteness on the quotient.
For e = true it is strict local minimality on the lift.
-/

noncomputable section
open Real Set
namespace Triangle

abbrev b : ℝ := π / 2
def f (a x : ℝ) := sin x - a * sin (2*x)
def p (a z : ℝ) := z + 2*a - 4*a*z^2
def c (a : ℝ) := (1 + √(1 + 32*a^2))/(8*a)
/-- Half-width of the central decreasing interval, extended by zero. -/
def d (a : ℝ) := arccos (c (max a (1/2)))
def M (a : ℝ) := -f a (d a)

variable {a x : ℝ}
lemma df (a x : ℝ) : HasDerivAt (f a) (p a (cos x)) x := by
  have h := (Real.hasDerivAt_sin x).sub
    ((((hasDerivAt_id' x).const_mul (2:ℝ)).sin).const_mul a)
  convert h using 1
  simp only [p, Real.cos_two_mul]
  ring

lemma cf (a : ℝ) : Continuous (f a) :=
  continuous_iff_continuousAt.mpr fun x => (df a x).continuousAt

@[simp] lemma fzero (a : ℝ) : f a 0 = 0 := by simp [f]
@[simp] lemma fneg (a x : ℝ) : f a (-x) = - f a x := by
  simp only [f, mul_neg, sin_neg]
  ring
@[simp] lemma fb (a : ℝ) : f a b = 1 := by simp [f, b, sin_two_mul]

lemma small (ha : a ≤ 1/2) : d a = 0 := by
  rw [d, max_eq_right ha]
  have e : c (1/2) = 1 := by
    unfold c
    rw [show (1:ℝ) + 32*(1/2)^2 = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [e, arccos_one]

lemma c_info (ha : 1/2 < a) : 0 < c a ∧ c a < 1 ∧ p a (c a) = 0 := by
  have ap : 0 < a := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ 1+32*a^2 by positivity)
  refine ⟨by unfold c; positivity, ?_, ?_⟩
  · apply (div_lt_iff₀ (by positivity : 0 < 8*a)).2
    by_contra! hn
    nlinarith [mul_pos ap (show 0 < 2*a-1 by linarith),
      mul_self_le_mul_self (show 0 ≤ 8*a-1 by linarith)
        (show 8*a-1 ≤ √(1+32*a^2) by linarith)]
  · unfold p c
    field_simp
    nlinarith

lemma big (ha : 1/2 < a) : 0 < d a ∧ d a < b ∧ cos (d a) = c a := by
  obtain ⟨h,k,_⟩ := c_info ha
  rw [d, max_eq_left ha.le]
  exact ⟨arccos_pos.mpr k, arccos_lt_pi_div_two.mpr h, cos_arccos (by linarith) k.le⟩

lemma bounds (a : ℝ) : 0 ≤ d a ∧ d a < b := by
  rcases le_or_gt a (1/2) with ha | ha
  · rw [small ha]
    exact ⟨le_rfl, Real.pi_div_two_pos⟩
  exact ⟨(big ha).1.le, (big ha).2.1⟩

lemma signs (ha : 1/2 < a) {z : ℝ} (hz : 0 < z) :
    (0 < p a z ↔ z < c a) ∧ (p a z < 0 ↔ c a < z) := by
  have h := (c_info ha).2.2
  have ap : 0 < a := by linarith
  have cp := (c_info ha).1
  have eq : c a * p a z = (c a-z)*(2*a+4*a*c a*z) := by
    unfold p at *
    linear_combination z * h
  have hp : 0 < 2*a+4*a*c a*z := by positivity
  constructor
  · rw [← mul_pos_iff_of_pos_left cp (b := p a z), eq, mul_pos_iff_of_pos_right hp, sub_pos]
  rw [← mul_lt_mul_iff_of_pos_left cp, mul_zero, eq, ← zero_mul (2*a+4*a*c a*z),
    mul_lt_mul_iff_of_pos_right hp, sub_neg]

lemma small_pos (ha : 0 ≤ a) (hs : a ≤ 1/2) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 < p a z := by
  unfold p
  rcases ha.eq_or_lt with e | h
  · subst a; simpa
  nlinarith [mul_nonneg hz.le (show 0 ≤ 1-2*a by linarith),
    mul_pos h (mul_pos (show 0 < 1-z by linarith)
      (show 0 < 1+2*z by positivity))]

lemma outer (ha : 0 ≤ a) (hl : d a < x) (hr : x < b) : 0 < p a (cos x) := by
  have hx := lt_of_le_of_lt (bounds a).1 hl
  have hp := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos],hr⟩
  rcases le_or_gt a (1/2) with hs | hs
  · apply small_pos ha hs hp
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hr.le hx
  · apply (signs hs hp).1.mpr
    rw [← (big hs).2.2]
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two (bounds a).1 hr.le hl

lemma middle (hs : 1/2 < a) (hl : 0 ≤ x) (hr : x < d a) : p a (cos x) < 0 := by
  have hh := (bounds a).2
  apply (signs hs (cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos],hr.trans hh⟩)).2.mpr
  rw [← (big hs).2.2]
  exact cos_lt_cos_of_nonneg_of_le_pi_div_two hl hh.le hr

lemma rightMono (ha : 0 ≤ a) : StrictMonoOn (f a) (Icc (d a) b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cf a).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(df a x).deriv]
  exact outer ha hx.1 hx.2

lemma leftMono (ha : 0 ≤ a) : StrictMonoOn (f a) (Icc (-b) (-d a)) := by
  intro x hx y hy h
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨yl,yr⟩ := hy
  have k := rightMono ha (show -y ∈ Icc (d a) b from ⟨by linarith,by linarith⟩)
    (show -x ∈ Icc (d a) b from ⟨by linarith,by linarith⟩) (neg_lt_neg h)
  simpa using k

lemma innerAnti (hs : 1/2 < a) : StrictAntiOn (f a) (Icc (-d a) (d a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cf a).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(df a x).deriv]
  rcases le_total 0 x with h | h
  · exact middle hs h hx.2
  rw [← cos_neg]
  exact middle hs (neg_nonneg.mpr h) (by linarith [hx.1])

lemma Mpos (hs : 1/2 < a) : 0 < M a := by
  have h := (big hs).1
  have k := innerAnti hs (show (0:ℝ) ∈ Icc (-d a) (d a) from ⟨by linarith,h.le⟩)
    (right_mem_Icc.mpr (by linarith)) h
  simpa [M] using k

lemma Mformula (hs : 1/2 < a) : M a = (2*a*c a-1)*√(1-c a^2) := by
  unfold M f
  rw [sin_two_mul, (big hs).2.2, d, max_eq_left hs.le, sin_arccos]
  ring

/-- One representative per pair of relative angles. -/
def box (x t : ℝ) := x ∈ Ico (-b) b ∧ t ∈ Ioc (-π) π
def eqm (a w x t : ℝ) :=
  w - cos t * sin x + a * sin (2*x) = 0 ∧ -3 * sin t * cos x = 0
def Q (a x t u v : ℝ) :=
  (cos t * cos x - 2*a*cos (2*x))*u^2 -
    2*sin t*sin x*u*v + cos t * cos x*v^2
def PD (a x t : ℝ) := ∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 → 0 < Q a x t u v

def V (a w x t : ℝ) := -cos t * cos x + a/2 * cos (2*x) - w*x
def U (a w x : ℝ) := V a w x 0
/-- Strict minimum in an open rectangle on the lift, even at chart seams. -/
def Well (a w x t : ℝ) := ∃ l r i j : ℝ, x ∈ Ioo l r ∧ t ∈ Ioo i j ∧
  ∀ y ∈ Ioo l r, ∀ s ∈ Ioo i j, y ≠ x ∨ s ≠ t → V a w x t < V a w y s

/-- Node velocities at relative phases Y and Z (the reference node has phase zero). -/
def nodes (a w Y Z : ℝ) : Prop :=
  w - sin Y - a*sin (Z-Y) = 0 ∧
  -w - sin Z - a*sin (Y-Z) = 0 ∧
  sin Y + sin Z = 0

theorem node_model (a w x t : ℝ) :
    nodes a w (t+x) (t-x) ↔ eqm a w x t := by
  unfold nodes eqm
  rw [show t-x-(t+x) = -(2*x) by ring, show t+x-(t-x) = 2*x by ring,
    sin_neg,sin_add,sin_sub]
  constructor
  · rintro ⟨h,k,_⟩
    constructor <;> linarith
  rintro ⟨h,k⟩
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Edge quadratic form with the reference displacement fixed to zero. -/
theorem edge_form (a x t u v : ℝ) :
    cos (t+x)*(v+u)^2 + cos (t-x)*(v-u)^2 -
    a*cos ((t+x)-(t-x))*((v+u)-(v-u))^2 = 2*Q a x t u v := by
  rw [show t+x-(t-x) = 2*x by ring,cos_add,cos_sub]
  unfold Q
  ring

theorem node_energy (a w x t : ℝ) :
    -cos (t+x) - cos (t-x) + a*cos ((t+x)-(t-x)) - w*(t+x) + w*(t-x)
      = 2*V a w x t := by
  rw [show t+x-(t-x) = 2*x by ring,cos_add,cos_sub]
  unfold V
  ring

def states (energy : Bool) (a w : ℝ) : Set (ℝ × ℝ) :=
  {q | box q.1 q.2 ∧ eqm a w q.1 q.2 ∧
    (if energy then Well a w q.1 q.2 else PD a q.1 q.2)}

variable {a w x t : ℝ}
lemma pd_zero (hx : x ∈ Ioo (-b) b) : PD a x 0 ↔ 0 < p a (cos x) := by
  have eq (u v : ℝ) : Q a x 0 u v = p a (cos x)*u^2 + cos x*v^2 := by
    simp only [Q,p,cos_zero,sin_zero,cos_two_mul]
    ring
  constructor
  · intro h
    simpa [eq] using h 1 0 (Or.inl one_ne_zero)
  · intro h u v huv
    rw [eq]
    have hc := cos_pos_of_mem_Ioo hx
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h (sq_pos_of_ne_zero hu)) (by positivity)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hc (sq_pos_of_ne_zero hv))

lemma transverse {e : Bool} (h : (x,t) ∈ states e a w) :
    x ∈ Ioo (-b) b ∧ t = 0 ∧ f a x = w := by
  change box x t ∧ eqm a w x t ∧ (if e then Well a w x t else PD a x t) at h
  obtain ⟨⟨⟨xl,xr⟩,⟨tl,tr⟩⟩,⟨he,ht⟩,hs⟩ := h
  have hn := cos_nonneg_of_mem_Icc (x := x) ⟨xl,xr.le⟩
  have good : 0 < cos x ∧ t < π := by
    cases e
    · change PD a x t at hs
      have hq : 0 < cos t * cos x := by
        simpa [Q] using hs 0 1 (Or.inr one_ne_zero)
      constructor
      · exact lt_of_le_of_ne hn (fun hz => by rw [← hz, mul_zero] at hq; exact lt_irrefl _ hq)
      exact tr.lt_of_ne (fun ht' => by rw [ht',cos_pi] at hq; linarith)
    · change Well a w x t at hs
      obtain ⟨l,r,i,j,hx,⟨hi,hj⟩,hk⟩ := hs
      obtain ⟨s,h1,h2⟩ := exists_between hi
      have hh := hk x hx s ⟨h1,h2.trans hj⟩ (Or.inr h2.ne)
      unfold V at hh
      constructor
      · exact hn.lt_of_ne (fun hz => by rw [← hz] at hh; linarith)
      exact tr.lt_of_ne (fun ht' => by
        rw [ht',cos_pi] at hh
        nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_cos s) hn])
  have hx : x ∈ Ioo (-b) b := ⟨xl.lt_of_ne (fun h => by
    have hc := good.1
    rw [← h,cos_neg,cos_pi_div_two] at hc
    exact lt_irrefl _ hc),xr⟩
  have hsin : sin t = 0 := by
    have hh := (mul_eq_zero.mp ht).resolve_right good.1.ne'
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have et := (sin_eq_zero_iff_of_lt_of_lt tl good.2).mp hsin
  rw [et, cos_zero] at he
  exact ⟨hx,et,by unfold f; linarith⟩

lemma dU (a w x : ℝ) : HasDerivAt (U a w) (f a x - w) x := by
  have h := (((hasDerivAt_cos x).const_mul (-cos 0)).add
    (((hasDerivAt_id' x).const_mul (2:ℝ)).cos.const_mul (a/2))).sub
    ((hasDerivAt_id' x).const_mul w)
  convert h using 1
  simp only [f, cos_zero]
  ring

lemma cU (a w : ℝ) : Continuous (U a w) :=
  continuous_iff_continuousAt.mpr fun x => (dU a w x).continuousAt

lemma up {l r : ℝ} (h : ∀ y ∈ Ioo l r, w < f a y) : StrictMonoOn (U a w) (Icc l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cU a w).continuousOn
  rw [interior_Icc]
  intro y hy
  rw [(dU a w y).deriv]
  exact sub_pos.mpr (h y hy)

lemma down {l r : ℝ} (h : ∀ y ∈ Ioo l r, f a y < w) : StrictAntiOn (U a w) (Icc l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (cU a w).continuousOn
  rw [interior_Icc]
  intro y hy
  rw [(dU a w y).deriv]
  exact sub_neg.mpr (h y hy)

lemma well_of_rise {l r : ℝ} (hl : -b ≤ l) (hr : r ≤ b)
    (h : x ∈ Ioo l r) (hw : f a x = w)
    (hm : StrictMonoOn (f a) (Icc l x)) (hn : StrictMonoOn (f a) (Icc x r)) :
    Well a w x 0 := by
  subst w
  obtain ⟨xl,xr⟩ := h
  refine ⟨l,r,-π,π,⟨xl,xr⟩,⟨neg_lt_zero.mpr pi_pos, pi_pos⟩,?_⟩
  intro y hy s hs hne
  have hc := cos_pos_of_mem_Ioo (x := y) ⟨hl.trans_lt hy.1,hy.2.trans_le hr⟩
  have hle : U a (f a x) y ≤ V a (f a x) y s := by
    unfold U V
    rw [cos_zero]
    nlinarith [mul_le_mul_of_nonneg_right (cos_le_one s) hc.le]
  rcases lt_trichotomy y x with h | h | h
  · have dec : StrictAntiOn (U a (f a x)) (Icc l x) :=
      down fun z hz => hm ⟨hz.1.le,hz.2.le⟩ (right_mem_Icc.mpr xl.le) hz.2
    exact (dec ⟨hy.1.le,h.le⟩ (right_mem_Icc.mpr xl.le) h).trans_le hle
  · subst y
    have hs1 := (cos_le_one s).lt_of_ne (fun he =>
      hne.resolve_left (not_not.mpr rfl) ((cos_eq_one_iff_of_lt_of_lt
        (by linarith [hs.1,pi_pos]) (by linarith [hs.2,pi_pos])).mp he))
    unfold V
    rw [cos_zero]
    nlinarith [mul_lt_mul_of_pos_right hs1 hc]
  · have inc : StrictMonoOn (U a (f a x)) (Icc x r) :=
      up fun z hz => hn (left_mem_Icc.mpr xr.le) ⟨hz.1.le,hz.2.le⟩ hz.1
    exact (inc (left_mem_Icc.mpr xr.le) ⟨h.le,hy.2.le⟩ h).trans_le hle

lemma no_inner (hs : 1/2 < a) (hx : x ∈ Icc (-d a) (d a)) (hw : f a x = w) :
    ¬ Well a w x 0 := by
  subst w
  rintro ⟨l,r,i,j,⟨hl,hr⟩,ht,h⟩
  rcases hx.2.eq_or_lt with he | he
  · have hlx : -d a < x := by linarith [(big hs).1]
    obtain ⟨y,hy,hyx⟩ := exists_between (max_lt hl hlx)
    obtain ⟨yl,yd⟩ := max_lt_iff.mp hy
    have hu : StrictMonoOn (U a (f a x)) (Icc y x) :=
      up fun z hz => innerAnti hs ⟨(yd.trans hz.1).le,hz.2.le.trans hx.2⟩ hx hz.2
    exact not_le_of_gt (hu (left_mem_Icc.mpr hyx.le) (right_mem_Icc.mpr hyx.le) hyx)
      (h y ⟨yl,hyx.trans hr⟩ 0 ht (Or.inl hyx.ne)).le
  · obtain ⟨y,hxy,hy⟩ := exists_between (lt_min hr he)
    obtain ⟨yr,yd⟩ := lt_min_iff.mp hy
    have hu : StrictAntiOn (U a (f a x)) (Icc x y) :=
      down fun z hz => innerAnti hs hx ⟨hx.1.trans hz.1.le,(hz.2.trans yd).le⟩ hz.1
    exact not_le_of_gt (hu (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy)
      (h y ⟨hl.trans hxy,yr⟩ 0 ht (Or.inl hxy.ne')).le

def center (e : Bool) (a : ℝ) := a < 1/2 ∨ (e = true ∧ a = 1/2)
def rising (e : Bool) (a x : ℝ) :=
  x < -d a ∨ d a < x ∨ (x = 0 ∧ center e a)

lemma outerWell {l r : ℝ} (hl : -b ≤ l) (hr : r ≤ b)
    (h : x ∈ Ioo l r) (hw : f a x = w) (hm : StrictMonoOn (f a) (Icc l r)) :
    Well a w x 0 :=
  well_of_rise hl hr h hw (hm.mono (Icc_subset_Icc_right h.2.le))
    (hm.mono (Icc_subset_Icc_left h.1.le))

lemma stability (ha : 0 ≤ a) (e : Bool) (hx : x ∈ Ioo (-b) b) (hw : f a x = w) :
    (if e then Well a w x 0 else PD a x 0) ↔ rising e a x := by
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨hd,hdb⟩ := bounds a
  have bp := Real.pi_div_two_pos
  by_cases hl : x < -d a
  · refine iff_of_true ?_ (Or.inl hl)
    cases e
    · apply (pd_zero ⟨xl,xr⟩).mpr
      rw [← cos_neg]
      exact outer ha (by linarith) (by linarith)
    exact outerWell le_rfl (by linarith : -d a ≤ b) ⟨xl,hl⟩ hw (leftMono ha)
  by_cases hr : d a < x
  · refine iff_of_true ?_ (Or.inr (Or.inl hr))
    cases e
    · exact (pd_zero ⟨xl,xr⟩).mpr (outer ha hr xr)
    exact outerWell (by linarith : -b ≤ d a) le_rfl ⟨hr,xr⟩ hw (rightMono ha)
  simp only [rising,hl,hr,false_or]
  rcases le_or_gt a (1/2) with hs | hs
  · have h0 := small hs
    have ex : x = 0 := by linarith
    subst x
    cases e
    · simp [pd_zero (a := a) ⟨xl,xr⟩, center,p]
      constructor <;> intro h <;> linarith
    · have hm := leftMono ha
      have hn := rightMono ha
      rw [h0,neg_zero] at hm
      rw [h0] at hn
      exact iff_of_true (well_of_rise le_rfl le_rfl ⟨xl,xr⟩ hw hm hn)
        ⟨rfl,hs.lt_or_eq.imp_right (fun h => ⟨rfl,h⟩)⟩
  refine iff_of_false ?_ (by unfold center; rintro ⟨_,h|⟨_,h⟩⟩ <;> linarith)
  cases e
  · change ¬ PD a x 0
    rw [pd_zero ⟨xl,xr⟩, (signs hs (cos_pos_of_mem_Ioo ⟨xl,xr⟩)).1, ← (big hs).2.2]
    rcases le_total 0 x with h|h
    · exact not_lt.mpr (cos_le_cos_of_nonneg_of_le_pi h (by unfold b at hdb; linarith) (le_of_not_gt hr))
    rw [← cos_neg x]
    exact not_lt.mpr (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by unfold b at hdb; linarith) (by linarith))
  exact no_inner hs ⟨le_of_not_gt hl,le_of_not_gt hr⟩ hw

theorem reduction (ha : 0 ≤ a) (e : Bool) :
    (x,t) ∈ states e a w ↔ t = 0 ∧ f a x = w ∧ x ∈ Ioo (-b) b ∧ rising e a x := by
  constructor
  · intro h
    obtain ⟨hx,ht,hw⟩ := transverse h
    subst t
    exact ⟨rfl,hw,hx,(stability ha e hx hw).mp h.2.2⟩
  · rintro ⟨rfl,hw,hx,hs⟩
    refine ⟨⟨⟨hx.1.le,hx.2⟩,neg_lt_zero.mpr pi_pos,pi_pos.le⟩,?_,(stability ha e hx hw).mpr hs⟩
    unfold f at hw
    change eqm a w x 0
    simp [eqm]
    linarith

open scoped Classical
variable {a w : ℝ}

def bit (P : Prop) : ℕ := if P then 1 else 0
def fiber (a w l r : ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 = 0 ∧ f a q.1 = w ∧ q.1 ∈ Ioo l r}

lemma fiber_size {l r : ℝ} (h : l < r) (hm : StrictMonoOn (f a) (Icc l r)) (w : ℝ) :
    (fiber a w l r).Finite ∧ (fiber a w l r).ncard = bit (f a l < w ∧ w < f a r) := by
  by_cases hw : f a l < w ∧ w < f a r
  · obtain ⟨x,hx,hfx⟩ := intermediate_value_Ioo h.le (cf a).continuousOn hw
    have he : fiber a w l r = {(x,0)} := by
      ext ⟨y,s⟩
      change (s = 0 ∧ f a y = w ∧ y ∈ Ioo l r) ↔ (y,s) = (x,0)
      constructor
      · rintro ⟨rfl,hy,hy'⟩
        rw [hm.injOn (Ioo_subset_Icc_self hy') (Ioo_subset_Icc_self hx) (hy.trans hfx.symm)]
      intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl,hfx,hx⟩
    rw [he]
    exact ⟨finite_singleton _,by simp [bit,hw]⟩
  have he : fiber a w l r = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro ⟨y,s⟩ ⟨_,hy,hy'⟩
    change f a y = w at hy
    apply hw
    rw [← hy]
    exact ⟨hm (left_mem_Icc.mpr h.le) (Ioo_subset_Icc_self hy') hy'.1,
      hm (Ioo_subset_Icc_self hy') (right_mem_Icc.mpr h.le) hy'.2⟩
  rw [he]
  exact ⟨finite_empty,by simp [bit,hw]⟩

def origin (e : Bool) (a w : ℝ) : Set (ℝ × ℝ) :=
  {q | q = (0,0) ∧ w = 0 ∧ center e a}

lemma orig_size (e : Bool) (a w : ℝ) :
    (origin e a w).Finite ∧ (origin e a w).ncard = bit (w = 0 ∧ center e a) := by
  by_cases h : w = 0 ∧ center e a
  · have he : origin e a w = {(0,0)} := by ext q; exact and_iff_left h
    rw [he]
    exact ⟨finite_singleton _,by simp [bit,h]⟩
  have he : origin e a w = ∅ := Set.eq_empty_iff_forall_not_mem.mpr fun _ hm => h hm.2
  rw [he]
  exact ⟨finite_empty,by simp [bit,h]⟩

/-- Two open branches and a possible equilibrium at the origin. -/
theorem count (ha : 0 ≤ a) (e : Bool) (w : ℝ) :
    (states e a w).Finite ∧ (states e a w).ncard =
    bit (-1 < w ∧ w < M a) + bit (-M a < w ∧ w < 1) + bit (w = 0 ∧ center e a) := by
  have hd := (bounds a).1
  have hb := (bounds a).2
  have eq : states e a w =
      fiber a w (-b) (-d a) ∪ fiber a w (d a) b ∪ origin e a w := by
    ext ⟨x,t⟩
    rw [reduction ha]
    simp only [mem_union,fiber,origin,mem_setOf_eq,Prod.mk.injEq,mem_Ioo,rising]
    constructor
    · rintro ⟨ht,hw,⟨hl,hr⟩,h|h|⟨h,k⟩⟩
      · exact Or.inl (Or.inl ⟨ht,hw,hl,h⟩)
      · exact Or.inl (Or.inr ⟨ht,hw,h,hr⟩)
      · exact Or.inr ⟨⟨h,ht⟩,hw.symm.trans (by rw [h,fzero]),k⟩
    rintro ((⟨ht,hw,hl,hr⟩|⟨ht,hw,hl,hr⟩)|⟨⟨rfl,rfl⟩,rfl,h⟩)
    · exact ⟨ht,hw,⟨hl,by linarith⟩,Or.inl hr⟩
    · exact ⟨ht,hw,⟨by linarith,hr⟩,Or.inr (Or.inl hl)⟩
    exact ⟨rfl,fzero _,⟨by linarith,by linarith⟩,Or.inr (Or.inr ⟨rfl,h⟩)⟩
  have dis : Disjoint (fiber a w (-b) (-d a)) (fiber a w (d a) b) := by
    exact disjoint_left.mpr fun _ h k => by linarith [h.2.2.2,k.2.2.1]
  have dis' : Disjoint (fiber a w (-b) (-d a) ∪ fiber a w (d a) b) (origin e a w) := by
    apply disjoint_left.mpr
    rintro q h ⟨rfl,_⟩
    rcases h with h|h
    · have : (0:ℝ) < -d a := h.2.2.2
      linarith
    have : d a < 0 := h.2.2.1
    linarith
  obtain ⟨fl,cl⟩ := fiber_size (neg_lt_neg hb) (leftMono ha) w
  obtain ⟨fr,cr⟩ := fiber_size hb (rightMono ha) w
  obtain ⟨fo,co⟩ := orig_size e a w
  rw [eq,ncard_union_eq dis' (fl.union fr) fo,ncard_union_eq dis fl fr,cl,cr,co]
  simp only [M,fneg,fb,neg_neg,and_true,true_and,(fl.union fr).union fo]

lemma zeroM (hs : a ≤ 1/2) : M a = 0 := by simp [M,small hs]

theorem low_count (ha : 0 ≤ a) (hs : a ≤ 1/2) (e : Bool) (w : ℝ) :
    (states e a w).ncard = bit (|w| < 1 ∧ (w ≠ 0 ∨ center e a)) := by
  rw [(count ha e w).2,zeroM hs,neg_zero]
  rcases lt_trichotomy w 0 with h | h | h
  · simp [bit,abs_lt,h,h.ne,not_lt.mpr h.le,show w < 1 by linarith]
  · subst w; simp [bit]
  simp [bit,abs_lt,h,h.ne',not_lt.mpr h.le,show -1 < w by linarith]

theorem high_count (hs : 1/2 < a) (e : Bool) (w : ℝ) :
    (states e a w).ncard = bit (-1 < w ∧ w < M a) + bit (-M a < w ∧ w < 1) := by
  have h : ¬ center e a := by unfold center; rintro (h|⟨_,h⟩) <;> linarith
  rw [(count (by linarith : 0 ≤ a) e w).2]
  simp [h,bit]

def width (a : ℝ) := min 1 (M a)

theorem diagram (ha : 0 ≤ a) (e : Bool) (w : ℝ) :
    (states e a w).ncard ≤ 2 ∧
    ((states e a w).ncard = 2 ↔ 1/2 < a ∧ |w| < width a) := by
  rcases le_or_gt a (1/2) with hs|hs
  · rw [low_count ha hs]
    simp only [bit,not_lt.mpr hs,false_and,iff_false]
    split <;> decide
  rw [high_count hs]
  simp only [width,lt_min_iff,abs_lt,hs,true_and]
  constructor
  · unfold bit; split_ifs <;> decide
  have aux (P R : Prop) : bit P + bit R = 2 ↔ P ∧ R := by
    by_cases h : P <;> by_cases k : R <;> simp [bit,h,k]
  rw [aux]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1,h.1.2⟩⟩

lemma width_pos (hs : 1/2 < a) : 0 < width a := lt_min one_pos (Mpos hs)

theorem attained (hs : 1/2 < a) (e : Bool) : (states e a 0).ncard = 2 :=
  (diagram (by linarith : 0 ≤ a) e 0).2.mpr ⟨hs,by rw [abs_zero]; exact width_pos hs⟩

/-- A subset of the entire parameter plane, with the physical domain constraint. -/
def multi (e : Bool) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ (states e q.1 q.2).ncard = 2}

lemma mem_multi (e : Bool) (a w : ℝ) :
    (a,w) ∈ multi e ↔ 1/2 < a ∧ |w| < width a := by
  constructor
  · rintro ⟨h,k⟩
    exact (diagram h e w).2.mp k
  intro h
  have ha : 0 ≤ a := by linarith [h.1]
  exact ⟨ha,(diagram ha e w).2.mpr h⟩

lemma continuous_width : Continuous width := by
  have hc : Continuous (fun a : ℝ => c (max a (1/2))) := by
    unfold c
    apply Continuous.div
    · fun_prop
    · fun_prop
    intro a
    have : 0 < max a (1/2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  have hd : Continuous d := continuous_arccos.comp hc
  unfold width M f
  fun_prop

theorem boundary (e : Bool) :
    frontier (multi e) = {q : ℝ × ℝ | 1/2 ≤ q.1 ∧ |q.2| = width q.1} := by
  have m : multi e = {q : ℝ × ℝ | 1/2 < q.1} ∩ {q | |q.2| < width q.1} := by
    ext ⟨a,w⟩
    exact mem_multi e a w
  have ho : IsOpen (multi e) := by
    rw [m]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.abs (continuous_width.comp continuous_fst))
  have cl : closure (multi e) ⊆
      {q : ℝ × ℝ | 1/2 ≤ q.1} ∩ {q | |q.2| ≤ width q.1} := by
    apply closure_minimal _ ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_snd.abs (continuous_width.comp continuous_fst)))
    rintro ⟨a,w⟩ h
    exact ⟨((mem_multi e a w).mp h).1.le,((mem_multi e a w).mp h).2.le⟩
  rw [frontier,ho.interior_eq]
  ext ⟨a,w⟩
  change ((a,w) ∈ closure (multi e) ∧ (a,w) ∉ multi e) ↔ 1/2 ≤ a ∧ |w| = width a
  rw [mem_multi]
  constructor
  · rintro ⟨hc,hn⟩
    obtain ⟨ha,hw⟩ : 1/2 ≤ a ∧ |w| ≤ width a := cl hc
    refine ⟨ha,hw.eq_of_not_lt ?_⟩
    intro h
    rcases ha.eq_or_lt with he|hl
    · rw [width,zeroM he.ge,min_eq_right zero_le_one] at h
      exact not_lt_of_ge (abs_nonneg w) h
    exact hn ⟨hl,h⟩
  rintro ⟨ha,hw⟩
  refine ⟨?_,fun h => h.2.ne hw⟩
  rcases ha.eq_or_lt with he|hl
  · rw [width,zeroM he.ge,min_eq_right zero_le_one,abs_eq_zero] at hw
    subst w
    have h : MapsTo (fun y : ℝ => (y,(0:ℝ))) (Ioi (1/2)) (multi e) := by
      intro y hy
      exact (mem_multi e y 0).mpr ⟨hy,by rw [abs_zero]; exact width_pos hy⟩
    exact h.closure (continuous_id.prodMk continuous_const) (show a ∈ closure (Ioi (1/2)) by
      rw [closure_Ioi]; exact ha)
  have hp := width_pos hl
  have h : MapsTo (fun y : ℝ => (a,y)) (Ioo (-width a) (width a)) (multi e) := by
    intro y hy
    exact (mem_multi e a y).mpr ⟨hl,abs_lt.mpr hy⟩
  exact h.closure (continuous_const.prodMk continuous_id) (show w ∈ closure (Ioo (-width a) (width a)) by
    rw [closure_Ioo (by linarith : -width a ≠ width a)]; exact abs_le.mp hw.le)

/-- Algebraic test for the point where the two endpoints meet. -/
theorem crossover (hs : 1/2 < a) :
    M a = 1 ↔ c a ^ 2 = (√5 - 1)/2 := by
  obtain ⟨hc,hc1,hp⟩ := c_info hs
  have hr : 2*a*(2*c a^2-1) = c a := by unfold p at hp; linarith
  have ht : 0 < 2*c a^2-1 := by
    by_contra! ht
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a by linarith) ht]
  have he : (2*a*c a-1)*(2*c a^2-1) = 1-c a^2 := by
    linear_combination c a * hr
  have hid : (M a ^ 2 - 1)*(2*c a^2-1)^2 = c a^2*(1-c a^2-(c a^2)^2) := by
    rw [Mformula hs, mul_pow, Real.sq_sqrt (by nlinarith)]
    calc
      _ = ((2*a*c a-1)*(2*c a^2-1))^2*(1-c a^2) - (2*c a^2-1)^2 := by ring
      _ = _ := by rw [he]; ring
  have hz : M a = 1 ↔ 1-c a^2-(c a^2)^2 = 0 := by
    constructor
    · intro h
      rw [h] at hid
      exact (mul_eq_zero.mp (show c a^2*(1-c a^2-(c a^2)^2) = 0 by linarith)).resolve_left
        (by positivity)
    intro h
    rw [h,mul_zero] at hid
    have hh := (mul_eq_zero.mp hid).resolve_right (by positivity)
    nlinarith [Mpos hs]
  rw [hz]
  have hs5 := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  constructor
  · intro h
    have hsq : (2*c a^2+1)^2 = (√5)^2 := by nlinarith
    have heq := (sq_eq_sq₀ (show 0 ≤ 2*c a^2+1 by positivity) (Real.sqrt_nonneg 5)).mp hsq
    linarith
  intro h
  rw [h]
  nlinarith

#print axioms Triangle.node_model
#print axioms Triangle.edge_form
#print axioms Triangle.node_energy
#print axioms Triangle.crossover
#print axioms Triangle.reduction
#print axioms Triangle.count
#print axioms Triangle.low_count
#print axioms Triangle.high_count
#print axioms Triangle.Mformula
#print axioms Triangle.diagram
#print axioms Triangle.attained
#print axioms Triangle.boundary
end Triangle
