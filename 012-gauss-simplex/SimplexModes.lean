import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FirstDerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Modes of a regular simplex Gaussian mixture with one variable weight

The main results are Modes.simplex_modes and Modes.simplex_boundary.
They concern all local maxima on the full affine plane, including degenerate ones.
The physical definitions appear at the end. The proof first works with log weight
h and inverse temperature B, then states the phase diagram in q and σ.

The auxiliary scalar functions are total. All derivative and monotonicity lemmas
specify their domains. No choice of a numerical root is needed.
-/

noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {x y z : ℝ} {F : ℝ → ℝ}

lemma rise (h : x < y) (hc : ∀ t ∈ Icc x y, ContinuousAt F t)
    (hd : ∀ t ∈ Ioo x y, ∃ v, HasDerivAt F v t ∧ 0 < v) : F x < F y := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope F h
    (fun t ht => (hc t ht).continuousWithinAt) (fun t ht =>
      ((hd t ht).choose_spec.1.differentiableAt).differentiableWithinAt)
  obtain ⟨v,hv,hp⟩ := hd c hc'
  rw [hv.deriv] at he
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp (he ▸ hp))

lemma fall (h : x < y) (hc : ∀ t ∈ Icc x y, ContinuousAt F t)
    (hd : ∀ t ∈ Ioo x y, ∃ v, HasDerivAt F v t ∧ v < 0) : F y < F x := by
  apply neg_lt_neg_iff.mp
  apply rise (F := fun t => - F t) h (fun t ht => (hc t ht).neg)
  intro t ht
  obtain ⟨v,hv,hp⟩ := hd t ht
  exact ⟨_,hv.neg,neg_pos.mpr hp⟩

def g (x : ℝ) := log x - x
def f (x : ℝ) := x * exp (-x)
lemma dg (hx : 0 < x) : HasDerivAt g (1/x - 1) x := by
  simpa [g,one_div] using (hasDerivAt_log hx.ne').sub (hasDerivAt_id' x)
lemma df (x : ℝ) : HasDerivAt f ((1-x)*exp (-x)) x := by
  convert (hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp using 1
  ring
lemma cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
lemma fp (hx : 0 < x) : 0 < f x := mul_pos hx (exp_pos _)
lemma eg (hx : 0 < x) : exp (g x) = f x := by
  rw [g, sub_eq_add_neg, exp_add, exp_log hx, f]
lemma gup (hx : 0 < x) (h : x < y) (hy : y ≤ 1) : g x < g y := by
  apply rise h (fun t ht => (dg (hx.trans_le ht.1)).continuousAt)
  intro t ht
  have ht' := hx.trans ht.1
  exact ⟨_, dg ht', sub_pos.mpr ((lt_div_iff₀ ht').mpr (by simpa using ht.2.trans_le hy))⟩
lemma gdown (hx : 1 ≤ x) (h : x < y) : g y < g x := by
  apply fall h (fun t ht => (dg (by linarith [ht.1] : 0 < t)).continuousAt)
  intro t ht
  have ht' : 0 < t := by linarith [ht.1]
  exact ⟨_, dg ht', sub_neg.mpr ((div_lt_iff₀ ht').mpr (by simpa using hx.trans_lt ht.1))⟩
lemma fup : StrictMonoOn f (Icc 0 1) := by
  intro x hx y hy h
  apply rise h (fun _ _ => cf.continuousAt)
  exact fun t ht => ⟨_,df t,mul_pos (sub_pos.mpr (ht.2.trans_le hy.2)) (exp_pos _)⟩
lemma fdown (hx : 1 ≤ x) (h : x < y) : f y < f x := by
  rw [← eg (by linarith : 0 < x),← eg (by linarith : 0 < y)]
  exact exp_lt_exp.mpr (gdown hx h)


lemma smallExists {y : ℝ} (hy : y < g 1) : ∃ a ∈ Ioo 0 1, g a = y := by
  have h1 : exp y < f 1 := by rw [← eg zero_lt_one]; exact exp_lt_exp.mpr hy
  have h0 : f 0 < exp y := by simpa [f] using exp_pos y
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cf.continuousOn (show exp y ∈ Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  have hap : 0 < a := ha.1.lt_of_ne (by intro h; rw [← h] at he; exact h0.ne he)
  refine ⟨a,⟨hap,ha.2.lt_of_ne ?_⟩,exp_injective ((eg hap).trans he)⟩
  intro h
  rw [h] at he
  exact h1.ne he.symm

def small (y : ℝ) : ℝ := if h : y < g 1 then (smallExists h).choose else 1
lemma sm {y : ℝ} (h : y < g 1) : small y ∈ Ioo 0 1 ∧ g (small y) = y := by
  rw [small, dif_pos h]
  exact (smallExists h).choose_spec
lemma sm_eq {a : ℝ} (ha : a ∈ Ioo 0 1) : small (g a) = a := by
  obtain ⟨hx,he⟩ := sm (gup ha.1 ha.2 le_rfl)
  rcases lt_trichotomy (small (g a)) a with h|h|h
  · exact ((gup hx.1 h ha.2.le).ne he).elim
  · exact h
  · exact ((gup ha.1 h hx.2.le).ne he.symm).elim

lemma sm_mono : StrictMonoOn small (Iio (g 1)) := by
  intro x hx y hy h
  obtain ⟨h1,e1⟩ := sm hx
  obtain ⟨h2,e2⟩ := sm hy
  by_contra! hn
  rcases hn.eq_or_lt with h'|h'
  · rw [← e1,← e2,h'] at h
    exact lt_irrefl _ h
  · have := gup h2.1 h' h1.2.le
    linarith

lemma csmall {y : ℝ} (hy : y < g 1) : ContinuousAt small y := by
  obtain ⟨ha,he⟩ := sm hy
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hp : 0 < l
    · have hh := gup hp hl ha.2.le
      rw [he] at hh
      filter_upwards [Ioo_mem_nhds hh hy] with z hz
      simpa [sm_eq (show l ∈ Ioo 0 1 from ⟨hp,hl.trans ha.2⟩)] using
        sm_mono (show g l ∈ Iio (g 1) from hh.trans hy) hz.2 hz.1
    · filter_upwards [gt_mem_nhds hy] with z hz
      exact (le_of_not_gt hp).trans_lt (sm hz).1.1
  · intro u hu
    by_cases hp : u < 1
    · have hh := gup ha.1 hu hp.le
      rw [he] at hh
      have h1 := gup (ha.1.trans hu) hp le_rfl
      filter_upwards [gt_mem_nhds hh] with z hz
      simpa [sm_eq (show u ∈ Ioo 0 1 from ⟨ha.1.trans hu,hp⟩)] using
        sm_mono (show z ∈ Iio (g 1) from lt_trans hz h1) h1 hz
    · filter_upwards [gt_mem_nhds hy] with z hz
      exact (sm hz).1.2.trans_le (le_of_not_gt hp)

lemma dsmall (hy : y < g 1) : HasDerivAt small (small y / (1-small y)) y := by
  have ha := (sm hy).1
  have hne : 1/small y-1 ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ ha.1).mpr
    (by simpa using ha.2))).ne'
  have h := (dg ha.1).of_local_left_inverse (csmall hy) hne
    (by filter_upwards [gt_mem_nhds hy] with z hz using (sm hz).2)
  convert h using 1
  rw [div_sub_one ha.1.ne', inv_div]


section
variable {x y v : ℝ} {F : ℝ → ℝ}

lemma cross (hf : HasDerivAt F v x) (hv : 0 < v) :
    ∀ᶠ t in 𝓝 x, (t < x → F t < F x) ∧ (x < t → F x < F t) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (lt_mem_nhds hv)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with t ht
  constructor
  · intro htx
    have h1 : 0 < slope F x t := ht htx.ne
    rw [slope_def_field] at h1
    rcases div_pos_iff.mp h1 with hh|hh
    · linarith [hh.2]
    · exact sub_neg.mp hh.1
  · intro htx
    have h1 : 0 < slope F x t := ht htx.ne'
    rw [slope_def_field] at h1
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr htx)).mp h1)

lemma riseLeft (hc : ContinuousAt F x)
    (h : ∀ᶠ t in 𝓝 x, t < x → ∃ v, HasDerivAt F v t ∧ 0 < v) :
    ∀ᶠ t in 𝓝 x, t < x → F t < F x := by
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := h.exists_Ioo_subset
  filter_upwards [lt_mem_nhds hl] with t ht
  intro htx
  apply rise htx
  · intro s hs'
    rcases hs'.2.eq_or_lt with he|he
    · rwa [he]
    exact ((hs (show s ∈ Ioo l u from ⟨lt_of_lt_of_le ht hs'.1,he.trans hu⟩) he).choose_spec.1).continuousAt
  · exact fun s hs' => hs ⟨lt_trans ht hs'.1,hs'.2.trans hu⟩ hs'.2

lemma fallRight (hc : ContinuousAt F x)
    (h : ∀ᶠ t in 𝓝 x, x < t → ∃ v, HasDerivAt F v t ∧ v < 0) :
    ∀ᶠ t in 𝓝 x, x < t → F t < F x := by
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := h.exists_Ioo_subset
  filter_upwards [gt_mem_nhds hu] with t ht
  intro htx
  apply fall htx
  · intro s hs'
    rcases hs'.1.eq_or_lt with he|he
    · rwa [← he]
    exact ((hs (show s ∈ Ioo l u from ⟨hl.trans he,lt_of_le_of_lt hs'.2 ht⟩) he).choose_spec.1).continuousAt
  · exact fun s hs' => hs ⟨hl.trans hs'.1,lt_trans hs'.2 ht⟩ hs'.1

lemma noLeft (hm : IsLocalMin F x) (hc : ContinuousAt F x)
    (h : ∀ᶠ t in 𝓝 x, t < x → ∃ v, HasDerivAt F v t ∧ 0 < v) : False := by
  have h' : ∀ᶠ t in 𝓝 x, F x ≤ F t := hm
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := (h'.and (riseLeft hc h)).exists_Ioo_subset
  obtain ⟨t,ht,he⟩ := exists_between hl
  have hh := hs (show t ∈ Ioo l u from ⟨ht,he.trans hu⟩)
  exact not_le.mpr (hh.2 he) hh.1

lemma noRight (hm : IsLocalMin F x) (hc : ContinuousAt F x)
    (h : ∀ᶠ t in 𝓝 x, x < t → ∃ v, HasDerivAt F v t ∧ v < 0) : False := by
  have h' : ∀ᶠ t in 𝓝 x, F x ≤ F t := hm
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := (h'.and (fallRight hc h)).exists_Ioo_subset
  obtain ⟨t,ht,he⟩ := exists_between hu
  have hh := hs (show t ∈ Ioo l u from ⟨hl.trans ht,he⟩)
  exact not_le.mpr (hh.2 ht) hh.1

lemma yesMin (hc : ContinuousAt F x)
    (h : ∀ᶠ t in 𝓝 x, ∃ v, HasDerivAt F v t ∧ (t < x → v ≤ 0) ∧ (x < t → 0 ≤ v)) :
    IsLocalMin F x := by
  apply isLocalMin_of_deriv hc
  · exact (h.mono fun _ ht => ht.choose_spec.1.differentiableAt).filter_mono nhdsWithin_le_nhds
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht he
    rw [ht.choose_spec.1.deriv]
    exact ht.choose_spec.2.1 he
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht he
    rw [ht.choose_spec.1.deriv]
    exact ht.choose_spec.2.2 he


lemma keepPos {x y : ℝ} (hxy : x < y) (hp : 0 < F x)
    (hc : ∀ t ∈ Icc x y, ContinuousAt F t)
    (hd : ∀ t ∈ Icc x y, F t = 0 → ∃ v, HasDerivAt F v t ∧ 0 < v) : 0 < F y := by
  by_contra! h
  let s := { t ∈ Icc x y | F t ≤ 0 }
  have hs : IsClosed s := isClosed_Icc.isClosed_le
    (fun t ht => (hc t ht).continuousWithinAt) continuousOn_const
  have hco : IsCompact s := isCompact_Icc.of_isClosed_subset hs (fun _ ht => ht.1)
  obtain ⟨c,⟨hcm,hc0⟩,hmin⟩ := hco.exists_isMinOn
    (show s.Nonempty from ⟨y,⟨hxy.le,le_rfl⟩,h⟩) continuousOn_id
  have hxc : x < c := hcm.1.lt_of_ne (by intro e; rw [← e] at hc0; exact not_le.mpr hp hc0)
  have hleft : ∀ᶠ t in 𝓝 c, t < c → F t < 0 := by
    rcases hc0.eq_or_lt with e|e
    · obtain ⟨v,hv,hp'⟩ := hd c hcm e
      filter_upwards [cross hv hp'] with t ht
      exact fun htc => (ht.1 htc).trans_le hc0
    · filter_upwards [(hc c hcm).eventually (gt_mem_nhds e)] with t ht using fun _ => ht
  obtain ⟨l,u,⟨hl,hu⟩,he⟩ := hleft.exists_Ioo_subset
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hxc hl)
  have htm : t ∈ s := ⟨⟨(lt_of_le_of_lt (le_max_left _ _) ht).le, ht'.le.trans hcm.2⟩,
    (he ⟨lt_of_le_of_lt (le_max_right _ _) ht,ht'.trans hu⟩ ht').le⟩
  exact not_le.mpr ht' (hmin htm)


end
/-- The variables X, A and C used to control every turning point of the off-axis branch. -/
def big (b : ℝ) := b / (b-1)
def odds (a : ℝ) := a / (1-a)
def cube (x : ℝ) := x * (1+x)^2

lemma compareSmall {u : ℝ} (hu : 0 < u) (hu' : u < 2) :
    g ((2-u)/(2+u)) < g (1+u) := by
  let F := fun t : ℝ => g (1+t) - g ((2-t)/(2+t))
  have der : ∀ t ∈ Icc 0 u, HasDerivAt F
      ((1/(1+t)-1)*1 - (1/((2-t)/(2+t))-1)*((-1*(2+t)-(2-t)*1)/(2+t)^2)) t := by
    intro t ht
    have t1 : 0 < 1+t := by linarith [ht.1]
    have t2 : 0 < 2+t := by linarith [ht.1]
    have t3 : 0 < 2-t := by linarith [ht.2]
    have hdiv := (dg (div_pos t3 t2)).comp t (((hasDerivAt_id' t).const_sub 2).div
        ((hasDerivAt_id' t).const_add 2) t2.ne')
    exact ((dg t1).comp t ((hasDerivAt_id' t).const_add 1)).sub hdiv
  have h : F 0 < F u := by
    apply rise hu (fun t ht => (der t ht).continuousAt)
    intro t ht
    refine ⟨_, der t (Ioo_subset_Icc_self ht), ?_⟩
    have t0 := ht.1
    have t1 : 0 < 1+t := by linarith
    have t2 : 0 < 2+t := by linarith
    have t3 : 0 < 2-t := by linarith [ht.2]
    field_simp
    nlinarith [sq_pos_of_pos t0, pow_pos t0 3, pow_pos t0 4]
  have h0 : F 0 = 0 := by norm_num [F]
  exact sub_pos.mp (h0 ▸ h : 0 < F u)

lemma oddsBound {a b : ℝ} (ha : a ∈ Ioo 0 1) (hb : 1 < b)
    (he : g a = g b) : big b - 3/2 < odds a := by
  have hu : 0 < b-1 := sub_pos.mpr hb
  have hp := sub_pos.mpr ha.2
  have hlo := ha.1
  unfold big odds
  by_cases h : b-1 < 2
  · have hh := compareSmall hu h
    rw [show 1+(b-1)=b by ring, ← he] at hh
    have h2 : 0 < 2+(b-1) := by linarith
    have h3 : (2-(b-1))/(2+(b-1)) < a := by
      by_contra! hn
      rcases hn.eq_or_lt with hh'|hh'
      · exact hh.ne (congrArg g hh'.symm)
      · exact not_le.mpr (gup ha.1 hh' ((div_le_iff₀ h2).mpr (by linarith))) hh.le
    have h4 := (div_lt_iff₀ h2).mp h3
    field_simp
    rw [div_lt_div_iff₀ (by positivity) hp]
    linarith
  · have hs : b/(b-1) ≤ 3/2 := (div_le_iff₀ hu).mpr (by linarith)
    linarith [div_pos hlo hp]

lemma cubeTan {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    cube t + (1+4*t+3*t^2)*(x-t) ≤ cube x := by
  unfold cube
  nlinarith only [mul_nonneg (sq_nonneg (x-t)) (show 0 ≤ x+2*t+2 by linarith)]

/-- The tangent inequality for the cubic gives strict positivity at a zero of the balance. -/
lemma curvature {X A C m : ℝ} (hm : 2 ≤ m) (ha : 0 < A) (hc : 0 < C)
    (hh : X-3/2 < A) (he : X-m*A-C=0) :
    0 < -X*(X-1)^2 + m*cube A + cube C := by
  have mp : 0 < m := by linarith
  have xp : 0 < X := by linarith [mul_pos mp ha]
  have mx : m*X-3/2*m < X := by linarith [mul_lt_mul_of_pos_left hh mp]
  have hw : m*X < 2*m+2 := by
    have h1 := mul_lt_mul_of_pos_left mx mp
    have h2 := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m+2 by linarith)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m-1 by linarith)
    nlinarith
  let t := X/(m+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(m+1)=X := div_mul_cancel₀ _ (by linarith)
  have ht2 : X-1 < 1+t := by nlinarith
  have ht3 : (X-1)^2 < (1+t)^2 := by
    nlinarith [mul_pos (sub_pos.mpr ht2) (show 0 < (1+t)+(X-1) by linarith)]
  have hj : X*(1+t)^2 ≤ m*cube A + cube C := by
    have h1 := mul_le_mul_of_nonneg_left (cubeTan ha.le ht.le) mp.le
    have h2 := cubeTan hc.le ht.le
    calc
      X*(1+t)^2 = m*(cube t + (1+4*t+3*t^2)*(A-t)) +
          (cube t + (1+4*t+3*t^2)*(C-t)) := by
            unfold cube
            linear_combination -(1+4*t+3*t^2)*(-he) + (2*t+2*t^2)*ht'
      _ ≤ _ := add_le_add h1 h2
  linarith [mul_lt_mul_of_pos_left ht3 xp]


def valid (h b : ℝ) := 1 < b ∧ g b + h < g 1
def lo (b : ℝ) := small (g b)
def bias (h b : ℝ) := small (g b+h)
/-- At a stationary point the sum of the candidate coordinates is B. -/
def mass (m h b : ℝ) := b + m*lo b + bias h b
def balance (m h b : ℝ) := big b - m*odds (lo b) - odds (bias h b)
variable {b t h m B : ℝ}
lemma valid.right (hb : valid h b) (ht : b ≤ t) : valid h t := by
  rcases ht.eq_or_lt with e|e
  · rwa [← e]
  exact ⟨hb.1.trans e, (add_lt_add_right (gdown hb.1.le e) h).trans hb.2⟩

lemma valid.nb (hb : valid h b) : ∀ᶠ t in 𝓝 b, valid h t := by
  have hc := (dg (zero_lt_one.trans hb.1)).continuousAt.add (continuousAt_const (y := h))
  filter_upwards [lt_mem_nhds hb.1, hc.eventually (gt_mem_nhds hb.2)] with t ht ht'
  exact ⟨ht,ht'⟩

lemma lo_spec (hb : 1 < b) : lo b ∈ Ioo 0 1 ∧ g (lo b) = g b :=
  sm (gdown le_rfl hb)

lemma bias_spec (hb : valid h b) : bias h b ∈ Ioo 0 1 ∧ g (bias h b) = g b + h := sm hb.2

lemma big_pos (hb : 1 < b) : 0 < big b :=
  div_pos (zero_lt_one.trans hb) (sub_pos.mpr hb)

lemma odds_pos (ht : t ∈ Ioo 0 1) : 0 < odds t := div_pos ht.1 (sub_pos.mpr ht.2)

lemma dlo (hb : 1 < b) : HasDerivAt lo (-odds (lo b)/big b) b := by
  have hp := zero_lt_one.trans hb
  have h1 := sub_pos.mpr hb
  have he : -odds (lo b)/big b = odds (lo b)*(1/b-1) := by
    unfold big
    field_simp
    ring
  rw [he]
  exact (dsmall (gdown le_rfl hb)).comp b (dg hp)

lemma dbias (hb : valid h b) : HasDerivAt (bias h) (-odds (bias h b)/big b) b := by
  have hp := zero_lt_one.trans hb.1
  have h1 := sub_pos.mpr hb.1
  have he : -odds (bias h b)/big b = odds (bias h b)*(1/b-1) := by
    unfold big
    field_simp
    ring
  rw [he]
  exact (dsmall hb.2).comp b ((dg hp).add_const h)

lemma dmass (m : ℝ) (hb : valid h b) :
    HasDerivAt (mass m h) (balance m h b / big b) b := by
  have hp := big_pos hb.1
  convert ((hasDerivAt_id' b).add ((dlo hb.1).const_mul m)).add (dbias hb) using 1
  unfold balance
  field_simp
  ring

lemma dbig (hb : 1 < b) :
    HasDerivAt big (-(big b - 1)^2) b := by
  have hp := sub_pos.mpr hb
  convert (hasDerivAt_id' b).div ((hasDerivAt_id' b).sub_const 1) hp.ne' using 1
  unfold big
  field_simp

lemma dodds {r : ℝ → ℝ} (hr : r b ∈ Ioo 0 1)
    (hd : HasDerivAt r (-odds (r b)/big b) b) (hb : 1 < b) :
    HasDerivAt (fun t => odds (r t)) (-cube (odds (r b))/big b) b := by
  have hp := sub_pos.mpr hr.2
  have hx := big_pos hb
  convert hd.div (hd.const_sub 1) hp.ne' using 1
  unfold cube odds
  field_simp
  ring

lemma dbal (m : ℝ) (hb : valid h b) : HasDerivAt (balance m h)
    (-(big b - 1)^2 - m*(-cube (odds (lo b))/big b) - (-cube (odds (bias h b))/big b)) b :=
  ((dbig hb.1).sub ((dodds (lo_spec hb.1).1 (dlo hb.1) hb.1).const_mul m)).sub
    (dodds (bias_spec hb).1 (dbias hb) hb.1)

lemma bal_cross (hm : 2 ≤ m) (hb : valid h b) (he : balance m h b = 0) :
    ∃ v, HasDerivAt (balance m h) v b ∧ 0 < v := by
  refine ⟨_,dbal m hb,?_⟩
  have hx := big_pos hb.1
  obtain ⟨ha,ha'⟩ := lo_spec hb.1
  have hc := (bias_spec hb).1
  have hp := curvature hm (odds_pos ha) (odds_pos hc) (oddsBound ha hb.1 ha') he
  field_simp
  linarith



def offRoot (m h B b : ℝ) :=
  valid h b ∧ mass m h b = B ∧ 0 < balance m h b
def slack (m h B : ℝ) := ∃ t, valid h t ∧ mass m h t < B

lemma bal_keep (hm : 2 ≤ m) (hb : valid h b) (hp : 0 < balance m h b)
    (ht : b < t) : 0 < balance m h t :=
  keepPos ht hp (fun _ hx => (dbal m (hb.right hx.1)).continuousAt)
    (fun _ hx => bal_cross hm (hb.right hx.1))

lemma mass_rise (hm : 2 ≤ m) (hb : valid h b) (hp : 0 < balance m h b)
    (ht : b < t) : mass m h b < mass m h t := by
  apply rise ht (fun _ hx => (dmass m (hb.right hx.1)).continuousAt)
  intro x hx
  have hv := hb.right hx.1.le
  exact ⟨_, dmass m hv, div_pos (bal_keep hm hb hp hx.1) (big_pos hv.1)⟩

lemma root_unique (hm : 2 ≤ m) (hb : offRoot m h B b) (ht : offRoot m h B t) : b = t := by
  rcases lt_trichotomy b t with h'|h'|h'
  · exact ((mass_rise hm hb.1 hb.2.2 h').ne (hb.2.1.trans ht.2.1.symm)).elim
  · exact h'
  · exact ((mass_rise hm ht.1 ht.2.2 h').ne (ht.2.1.trans hb.2.1.symm)).elim

lemma root_slack (hb : offRoot m h B b) : slack m h B := by
  have he := cross (dmass m hb.1) (div_pos hb.2.2 (big_pos hb.1.1))
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := (hb.1.nb.and he).exists_Ioo_subset
  obtain ⟨t,ht,hb'⟩ := exists_between hl
  have ht' := hh (show t ∈ Ioo l u from ⟨ht,hb'.trans hu⟩)
  exact ⟨t,ht'.1,(ht'.2.1 hb').trans_eq hb.2.1⟩

lemma slack_root (hm : 2 ≤ m) (hs : slack m h B) : ∃ b, offRoot m h B b := by
  obtain ⟨t,ht,ht'⟩ := hs
  have hme : ∀ r, valid h r → r < mass m h r := by
    intro r hr
    have hh := mul_pos (show 0 < m by linarith) (lo_spec hr.1).1.1
    unfold mass
    linarith [(bias_spec hr).1.1]
  have htB := (hme t ht).trans ht'
  have hc : ContinuousOn (mass m h) (Icc t B) :=
    fun _ hx => (dmass m (ht.right hx.1)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc htB.le hc
    (show B ∈ Icc (mass m h t) (mass m h B) from ⟨ht'.le,(hme B (ht.right htB.le)).le⟩)
  have htb := hb.1.lt_of_ne (by intro e; rw [e] at ht'; exact ht'.ne he)
  refine ⟨b,ht.right hb.1,he,?_⟩
  obtain ⟨c,hc',hd⟩ := exists_deriv_eq_slope (mass m h) htb
    (fun _ hx => (dmass m (ht.right hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => (dmass m (ht.right hx.1.le)).differentiableAt.differentiableWithinAt)
  have hv := ht.right hc'.1.le
  rw [(dmass m hv).deriv,he] at hd
  exact bal_keep hm hv ((div_pos_iff_of_pos_right (big_pos hv.1)).mp
    (hd.symm ▸ div_pos (sub_pos.mpr ht') (sub_pos.mpr htb))) hc'.2

lemma mass_left (hm : 2 ≤ m) (hb : valid h b) (hp : balance m h b ≤ 0) :
    ∀ᶠ t in 𝓝 b, t < b → mass m h b < mass m h t := by
  have hn : ∀ᶠ t in 𝓝 b, t < b → balance m h t < 0 := by
    rcases hp.eq_or_lt with he|he
    · obtain ⟨v,hv,hv'⟩ := bal_cross hm hb he
      filter_upwards [cross hv hv'] with t ht
      exact fun htb => (ht.1 htb).trans_le hp
    · filter_upwards [(dbal m hb).continuousAt.eventually (gt_mem_nhds he)] with t ht using fun _ => ht
  have hc := (dmass m hb).continuousAt
  have hh : ∀ᶠ t in 𝓝 b, t < b → ∃ v, HasDerivAt (fun s => -mass m h s) v t ∧ 0 < v := by
    filter_upwards [hn,hb.nb] with t ht ht' htb
    exact ⟨_,(dmass m ht').neg, neg_pos.mpr (div_neg_of_neg_of_pos (ht htb) (big_pos ht'.1))⟩
  filter_upwards [riseLeft hc.neg hh] with t ht htb
  exact neg_lt_neg_iff.mp (ht htb)




end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {w x y : ι → ℝ} {B : ℝ}
def phi (w t : ℝ) := t*log t-t-t^2/2-w*t
def E (w x : ι → ℝ) := ∑ i, phi (w i) (x i)
def Z (w x : ι → ℝ) := ∑ i, exp (w i + x i)
def density (B : ℝ) (w x : ι → ℝ) := exp (-(∑ i, (x i)^2)/(2*B)) * Z w x
def post (B : ℝ) (w x : ι → ℝ) (i : ι) := B * exp (w i + x i) / Z w x
def plane (B : ℝ) := {x : ι → ℝ | ∑ i, x i = B}
def good (B : ℝ) (x : ι → ℝ) := (∀ i, 0 < x i) ∧ x ∈ plane B
def stat (w x : ι → ℝ) := ∀ i j, g (x i) - w i = g (x j) - w j
def mode (B : ℝ) (w x : ι → ℝ) := x ∈ plane B ∧ IsLocalMaxOn (density B w) (plane B) x
def well (B : ℝ) (w x : ι → ℝ) :=
  good B x ∧ ∀ᶠ y in 𝓝 x, good B y → E w x ≤ E w y

lemma Zpos (w x : ι → ℝ) : 0 < Z w x :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma sumDiv (u : ι → ℝ) (v : ℝ) : (∑ i, u i)/v = ∑ i, u i / v := by
  simp only [div_eq_mul_inv,Finset.sum_mul]
lemma post_good (hB : 0 < B) (w x : ι → ℝ) : good B (post B w x) := by
  refine ⟨fun i => div_pos (mul_pos hB (exp_pos _)) (Zpos w x), ?_⟩
  change (∑ i, B * exp (w i + x i) / Z w x) = B
  rw [← sumDiv, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ B (Zpos w x).ne'

lemma post_cont (B : ℝ) (w : ι → ℝ) : Continuous (post B w) := by
  have hz : Continuous (Z w) := continuous_finset_sum _ fun i _ =>
    (continuous_const.add (continuous_apply i)).rexp
  exact continuous_pi fun i => (continuous_const.mul
    (continuous_const.add (continuous_apply i)).rexp).div hz (fun x => (Zpos w x).ne')

lemma post_fixed (hx : good B x) (hs : stat w x) : post B w x = x := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  let c := g (x j) - w j
  have he (i : ι) : exp (w i+x i) = x i * exp (-c) := by
    have hh : w i+x i = log (x i) + -c := by
      have := hs i j
      unfold c
      unfold g at *
      linarith
    rw [hh,exp_add,exp_log (hx.1 i)]
  have he' : Z w x = B * exp (-c) := by
    unfold Z
    simp_rw [he]
    rw [← Finset.sum_mul, show ∑ i, x i = B from hx.2]
  funext i
  unfold post
  rw [div_eq_iff (Zpos w x).ne',he',he]
  ring

def energy (B : ℝ) (w x : ι → ℝ) := B * (log B - 1 - log (density B w x))
def gap (x y : ι → ℝ) := ∑ i, (x i-y i)^2/2

/-- Quadratic envelope inequality. Equality holds at the posterior vector. -/
lemma energy_le (hB : 0 < B) (hy : good B y) (w x : ι → ℝ) :
    energy B w x ≤ E w y + gap x y := by
  have hz := Zpos w x
  have hp := post_good hB w x
  have hi (i : ι) : y i * (log B-1-log (Z w x)) + (x i)^2/2 ≤
      phi (w i) (y i) + (x i-y i)^2/2 + (post B w x i - y i) := by
    have h0 := hy.1 i
    have hl := log_le_sub_one_of_pos (div_pos (hp.1 i) h0)
    rw [log_div (hp.1 i).ne' h0.ne',show log (post B w x i) = log B + (w i+x i) - log (Z w x) by
      rw [post,log_div (mul_pos hB (exp_pos _)).ne' hz.ne',log_mul hB.ne' (exp_pos _).ne',log_exp]] at hl
    have h1 := mul_le_mul_of_nonneg_right hl h0.le
    rw [sub_mul (post B w x i / y i) 1,div_mul_cancel₀ _ h0.ne'] at h1
    unfold phi
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← sumDiv, Finset.sum_add_distrib,
    Finset.sum_sub_distrib,show ∑ i, post B w x i = B from hp.2,
    show ∑ i, y i = B from hy.2, sub_self,add_zero,Finset.sum_add_distrib] at hsum
  unfold energy density
  rw [log_mul (exp_pos _).ne' hz.ne',log_exp]
  have eq : B*(log B-1-(-(∑ i, x i^2)/(2*B)+log (Z w x))) =
      B*(log B-1-log (Z w x))+(∑ i,x i^2)/2 := by field_simp; ring
  rw [eq]
  exact hsum


lemma energy_post (hB : 0 < B) (w x : ι → ℝ) :
    energy B w x = E w (post B w x) + gap x (post B w x) := by
  have hz := Zpos w x
  have hp := post_good hB w x
  have hi (i : ι) : phi (w i) (post B w x i) + (x i-post B w x i)^2/2 =
      post B w x i * (log B-1-log (Z w x)) + (x i)^2/2 := by
    unfold phi
    rw [show log (post B w x i) = log B + (w i+x i) - log (Z w x) by
      rw [post,log_div (mul_pos hB (exp_pos _)).ne' hz.ne',log_mul hB.ne' (exp_pos _).ne',log_exp]]
    ring
  unfold energy density E gap
  rw [log_mul (exp_pos _).ne' hz.ne',log_exp,← Finset.sum_add_distrib]
  simp_rw [hi]
  rw [Finset.sum_add_distrib,← Finset.sum_mul, ← sumDiv,
    show ∑ i, post B w x i = B from hp.2]
  field_simp
  ring

lemma energy_order (hB : 0 < B) : density B w y ≤ density B w x ↔
    energy B w x ≤ energy B w y := by
  unfold energy
  rw [mul_le_mul_iff_of_pos_left hB,sub_le_sub_iff_left]
  exact (log_le_log_iff (mul_pos (exp_pos _) (Zpos w y)) (mul_pos (exp_pos _) (Zpos w x))).symm

lemma fixed_of_mode (hB : 0 < B) (hm : mode B w x) : post B w x = x := by
  let y := post B w x
  have hy : good B y := post_good hB w x
  let path := fun (t : ℝ) i => x i + t*(y i-x i)
  have hpath : Continuous path := continuous_pi fun i =>
    continuous_const.add (continuous_id.mul continuous_const)
  have h0 : path 0 = x := by ext; simp [path]
  have hpl (t : ℝ) : path t ∈ plane B := by
    change (∑ i, (x i + t*(y i-x i))) = B
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      show ∑ i, x i = B from hm.1,show ∑ i, y i = B from hy.2]
    ring
  have hloc : ∀ᶠ z in 𝓝 x, z ∈ plane B → density B w z ≤ density B w x :=
    eventually_nhdsWithin_iff.mp hm.2
  have ht : Tendsto path (𝓝 0) (𝓝 x) := by simpa only [h0] using (hpath.continuousAt (x := 0)).tendsto
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := (ht.eventually hloc).exists_Ioo_subset
  obtain ⟨t,ht0,ht1⟩ := exists_between (lt_min hu zero_lt_one)
  have hd : energy B w x ≤ energy B w (path t) :=
    (energy_order hB).mp (hs (show t ∈ Ioo l u from ⟨by linarith,lt_of_lt_of_le ht1 (min_le_left _ _)⟩) (hpl t))
  rw [energy_post hB w x] at hd
  have hh : gap x y ≤ gap (path t) y := le_of_add_le_add_left (hd.trans (energy_le hB hy w (path t)))
  have hg : gap (path t) y = (1-t)^2 * gap x y := by
    unfold gap
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by unfold path; ring)
  rw [hg] at hh
  classical
  by_contra hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hp : 0 < gap x y := Finset.sum_pos' (fun j _ => by positivity)
    ⟨i,Finset.mem_univ _,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))) (by norm_num)⟩
  have ht2 := lt_of_lt_of_le ht1 (min_le_right _ _)
  exact not_le.mpr (mul_lt_of_lt_one_left hp (by nlinarith)) hh

lemma mode_well (hB : 0 < B) (hm : mode B w x) : well B w x := by
  have he := fixed_of_mode hB hm
  have hp := post_good hB w x
  rw [he] at hp
  have hloc : ∀ᶠ z in 𝓝 x, z ∈ plane B → density B w z ≤ density B w x :=
    eventually_nhdsWithin_iff.mp hm.2
  refine ⟨hp,?_⟩
  filter_upwards [hloc] with z hz hzg
  have hh := ((energy_order hB).mp (hz hzg.2)).trans (energy_le hB hzg w z)
  rw [energy_post hB w x,he] at hh
  simpa [gap] using hh

lemma well_mode (hB : 0 < B) (hm : well B w x) (hs : stat w x) : mode B w x := by
  have he := post_fixed hm.1 hs
  have ht : Tendsto (post B w) (𝓝 x) (𝓝 x) := by
    simpa only [he] using ((post_cont B w).continuousAt (x := x)).tendsto
  refine ⟨hm.1.2, eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [ht.eventually hm.2] with y hy _
  apply (energy_order hB).mpr
  rw [energy_post hB w x,he,energy_post hB w y]
  have hn : 0 ≤ gap y (post B w y) := Finset.sum_nonneg fun i _ => by positivity
  simpa only [show gap x x = 0 by simp [gap],add_zero] using
    add_le_add (hy (post_good hB w y)) hn


lemma mode_stat (hB : 0 < B) (hm : mode B w x) : stat w x := by
  have h := fixed_of_mode hB hm
  have he (i : ι) : g (x i) - w i = log B - log (Z w x) := by
    have hi := congrFun h i
    change B * exp (w i + x i) / Z w x = x i at hi
    have hl := congrArg log hi
    rw [log_div (mul_pos hB (exp_pos _)).ne' (Zpos w x).ne',
      log_mul hB.ne' (exp_pos _).ne',log_exp] at hl
    unfold g
    linarith
  exact fun i j => (he i).trans (he j).symm

lemma dphi {t : ℝ} (w : ℝ) (ht : 0 < t) : HasDerivAt (phi w) (g t-w) t := by
  have hd := hasDerivAt_id' t
  convert (((hd.mul (hasDerivAt_log ht.ne')).sub hd).sub
    ((hd.pow 2).div_const 2)).sub (hd.const_mul w) using 1
  unfold g
  simp [ht.ne']

lemma tangent {x y : ℝ} (w : ℝ) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    phi w x + (g x-w)*(y-x) ≤ phi w y := by
  let F := fun t => phi w t - (g x-w)*(t-x)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt F (g t-w - (g x-w)*1) t :=
    (dphi w ht).sub (((hasDerivAt_id' t).sub_const x).const_mul _)
  suffices F x ≤ F y by unfold F at this; linarith
  rcases lt_trichotomy x y with h|h|h
  · apply le_of_lt (rise h (fun t ht => (hd t (hx.1.trans_le ht.1)).continuousAt) ?_)
    exact fun t ht => ⟨_,hd t (hx.1.trans ht.1), by linarith [gup hx.1 ht.1 (ht.2.trans hy.2).le]⟩
  · rw [h]
  · apply le_of_lt (fall h (fun t ht => (hd t (hy.1.trans_le ht.1)).continuousAt) ?_)
    exact fun t ht => ⟨_,hd t (hy.1.trans ht.1), by linarith [gup (hy.1.trans ht.1) ht.2 hx.2.le]⟩


lemma on_path {v : ℝ → ι → ℝ} {b : ℝ} (hm : well B w (v b))
    (hc : ContinuousAt v b) (hg : ∀ᶠ t in 𝓝 b, good B (v t)) :
    IsLocalMin (fun t => E w (v t)) b := by
  filter_upwards [hc.eventually hm.2,hg] with t ht ht' using ht ht'

/-- A coordinate with positive speed parametrizes nearby slices. Support the other terms by their common tangent. -/
lemma lift_path {v : ℝ → ι → ℝ} {b r : ℝ} (i : ι)
    (hr : HasDerivAt (fun t => v t i) r b) (hrp : 0 < r)
    (hc : ∀ᶠ t in 𝓝 b, ContinuousAt (fun s => v s i) t)
    (hg : ∀ᶠ t in 𝓝 b, good B (v t) ∧ ∀ j, j ≠ i → v t j < 1)
    (hs : ∀ᶠ t in 𝓝 b, ∃ c, ∀ j, j ≠ i → g (v t j) - w j = c)
    (hm : IsLocalMin (fun t => E w (v t)) b) : well B w (v b) := by
  have hmin : ∀ᶠ t in 𝓝 b, E w (v b) ≤ E w (v t) := hm
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := (hc.and (hg.and (hs.and (hmin.and (cross hr hrp))))).exists_Ioo_subset
  obtain ⟨a,hla,ha⟩ := exists_between hl
  obtain ⟨z,hz,hzu⟩ := exists_between hu
  have h1 := (hh (show a ∈ Ioo l u from ⟨hla,ha.trans hu⟩)).2.2.2.2.1 ha
  have h2 := (hh (show z ∈ Ioo l u from ⟨hl.trans hz,hzu⟩)).2.2.2.2.2 hz
  have hnb : ∀ᶠ y in 𝓝 (v b), ∀ j, j ≠ i → y j < 1 := by
    apply eventually_all.mpr
    intro j
    by_cases e : j = i
    · exact Eventually.of_forall fun _ h => (h e).elim
    filter_upwards [(continuous_apply j).continuousAt.eventually
      (gt_mem_nhds (hg.self_of_nhds.2 j e))] with y hy using fun _ => hy
  refine ⟨hg.self_of_nhds.1,?_⟩
  filter_upwards [hnb,(continuous_apply i).continuousAt.eventually (Ioo_mem_nhds h1 h2)] with y hy hy' hyp
  have hmem {t : ℝ} (ht : t ∈ Icc a z) : t ∈ Ioo l u :=
    ⟨hla.trans_le ht.1,ht.2.trans_lt hzu⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (ha.trans hz).le
    (show ContinuousOn (fun s => v s i) (Icc a z) from
      fun _ h => (hh (hmem h)).1.continuousWithinAt)
    (show y i ∈ Icc (v a i) (v z i) from ⟨hy'.1.le,hy'.2.le⟩)
  obtain ⟨_,⟨htg,hts⟩,⟨c,heq⟩,hle,_⟩ := hh (hmem ht)
  apply hle.trans
  have htang (j : ι) : phi (w j) (v t j) + c*(y j-v t j) ≤ phi (w j) (y j) := by
    by_cases hj : j = i
    · subst j
      simp [he]
    rw [← heq j hj]
    exact tangent _ ⟨htg.1 j,hts j hj⟩ ⟨hyp.1 j,hy j hj⟩
  have hh' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => htang j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    show ∑ j, y j = B from hyp.2,show ∑ j, v t j = B from htg.2,
    sub_self,mul_zero,add_zero] at hh'
  exact hh'



end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] [Nonempty ι] {x w : ι → ℝ} {B : ℝ}
def curv (x r t : ℝ) := (1/(x+t*r)-1)*r^2
lemma descent (hm : well B w x) (r : ι → ℝ) (hr : ∑ i, r i = 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → (∑ i, curv (x i) (r i) t) < 0) : False := by
  let p := fun t i => x i+t*r i
  have h0 : p 0 = x := by ext; simp [p]
  have hc : Continuous p := continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), good B (p t) := by
    have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < p t i := by
      apply eventually_all.mpr
      intro i
      have hh : 0 < p 0 i := by rw [h0]; exact hm.1.1 i
      exact ((continuous_apply i).comp hc).continuousAt.eventually (lt_mem_nhds hh)
    filter_upwards [hp] with t ht
    refine ⟨ht,?_⟩
    change (∑ i, (x i+t*r i)) = B
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hr,mul_zero,add_zero]
    exact hm.1.2
  have hmin := on_path (v := p) (b := 0) (show well B w (p 0) by rwa [h0]) hc.continuousAt hg
  let F := fun t => ∑ i, (g (p t i)-w i)*r i
  have dp (t : ℝ) (i : ι) : HasDerivAt (fun s => p s i) (r i) t := by
    simpa only [p,one_mul] using ((hasDerivAt_id' t).mul_const (r i)).const_add (x i)
  have dE (t : ℝ) (ht : good B (p t)) : HasDerivAt (fun s => E w (p s)) (F t) t :=
    by
      apply HasDerivAt.sum
      intro i _
      have hi := (dphi (w i) (ht.1 i)).comp t (dp t i)
      exact hi
  have dF (t : ℝ) (ht : good B (p t)) :
      HasDerivAt F (∑ i, curv (x i) (r i) t) t := by
    apply HasDerivAt.sum
    intro i _
    convert ((((dg (ht.1 i)).comp t (dp t i)).sub_const (w i)).mul_const (r i)) using 1
    unfold curv p
    ring
  have hfall : ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → F t < F 0 := by
    apply fallRight (dF 0 hg.self_of_nhds).continuousAt
    filter_upwards [hg,hd] with t ht ht' hp using ⟨_,dF t ht,ht' hp⟩
  have he : F 0 = 0 := hmin.hasDerivAt_eq_zero (dE 0 hg.self_of_nhds)
  apply noRight hmin (dE 0 hg.self_of_nhds).continuousAt
  filter_upwards [hg,hfall] with t ht ht' hp using ⟨_,dE t ht,(ht' hp).trans_eq he⟩

lemma one_big (hm : well B w x) {i : ι} (hi : 1 < x i) (j : ι) (hj : j ≠ i) : x j < 1 := by
  classical
  by_contra! h
  let r := fun k : ι => (if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)
  apply descent hm r (by simp [r,Finset.sum_sub_distrib])
  have hh (t : ℝ) : (∑ k, curv (x k) (r k) t) = curv (x i) 1 t + curv (x j) (-1) t := by
    have he (k : ι) : curv (x k) (r k) t =
        (if k = i then curv (x i) 1 t else 0) + (if k = j then curv (x j) (-1) t else 0) := by
      by_cases h1 : k = i
      · subst k; simp [r,hj.symm]
      by_cases h2 : k = j
      · subst k; simp [r,hj]
      simp [r,h1,h2,curv]
    simp_rw [he]
    simp [Finset.sum_add_distrib]
  have hc (a b : ℝ) (ha : 0 < a) : ContinuousAt (curv a b) 0 := by
    unfold curv
    exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simpa using ha.ne')).sub continuousAt_const).mul continuousAt_const
  have hn : curv (x i) 1 0 + curv (x j) (-1) 0 < 0 := by
    have h1 := (div_lt_iff₀ (hm.1.1 i)).mpr (show 1 < 1*x i by linarith)
    have h2 := (div_le_iff₀ (hm.1.1 j)).mpr (show 1 ≤ 1*x j by linarith)
    norm_num [curv] at h1 h2 ⊢
    linarith
  filter_upwards [((hc _ 1 (hm.1.1 i)).add (hc _ (-1) (hm.1.1 j))).eventually
    (gt_mem_nhds hn)] with t ht _
  rw [hh]
  exact ht

/-- Three unit coordinates allow the mass-preserving variation (2, -1, -1). -/
lemma no_three (hm : well B w x) {i j k : ι} (hi : x i = 1) (hj : x j = 1) (hk : x k = 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  classical
  let r := fun l : ι => (if l = i then (2:ℝ) else 0) +
    (if l = j then -1 else 0) + (if l = k then -1 else 0)
  apply descent hm r (by norm_num [r,Finset.sum_add_distrib])
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with t ht hp
  have he (l : ι) : curv (x l) (r l) t =
      (if l = i then curv 1 2 t else 0) + (if l = j then curv 1 (-1) t else 0) +
      (if l = k then curv 1 (-1) t else 0) := by
    by_cases h1 : l = i
    · subst l; simp [r,hi,hij,hik]
    by_cases h2 : l = j
    · subst l; simp [r,hj,hij.symm,hjk]
    by_cases h3 : l = k
    · subst l; simp [r,hk,hik.symm,hjk.symm]
    simp [r,h1,h2,h3,curv]
  simp_rw [he]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change t < 1/2 at ht
  have h1 : 0 < 1+t*2 := by linarith
  have h2 : 0 < 1+t*(-1) := by linarith
  unfold curv
  have h3 : 0 < 1 + -t := by linarith
  field_simp
  apply div_neg_of_neg_of_pos _ (by positivity)
  linarith only [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp
    (show 12*t-6 < 0 by linarith)) h3]



end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {d : ℕ} {B h b z : ℝ}
abbrev Label (d : ℕ) := Option (Fin d)
def wt (d : ℕ) (h : ℝ) : Label d → ℝ
  | none => h
  | some _ => 0
def avg (d B z : ℝ) := (B-z)/d
def axis (d : ℕ) (B z : ℝ) : Label d → ℝ
  | none => z
  | some _ => avg d B z
def rest (m B h b : ℝ) := B-m*lo b-bias h b
/-- The distinguished ordinary coordinate receives the residual mass along this path. -/
def spoke (i : Fin d) (B h b : ℝ) : Label d → ℝ
  | none => bias h b
  | some j => if j = i then rest (d-1:ℝ) B h b else lo b
lemma sum_except (i : Fin d) (a b : ℝ) :
    (∑ j : Fin d, if j = i then b else a) = b + ((d:ℝ)-1)*a := by
  have he (j : Fin d) : (if j = i then b else a) = (if j = i then b-a else 0)+a := by
    split <;> ring
  simp_rw [he]
  simp [Finset.sum_add_distrib]
  ring

lemma spoke_plane (i : Fin d) (B h b : ℝ) : spoke i B h b ∈ plane B := by
  change ∑ j, spoke i B h b j = B
  rw [Fintype.sum_option]
  simp only [spoke,sum_except]
  unfold rest
  ring

lemma spoke_E (i : Fin d) (B h b : ℝ) : E (wt d h) (spoke i B h b) =
    phi h (bias h b) + (phi 0 (rest (d-1:ℝ) B h b) + (d-1:ℝ)*phi 0 (lo b)) := by
  rw [E,Fintype.sum_option]
  simp only [spoke,wt,apply_ite (phi 0),sum_except]

lemma spoke_fixed {i : Fin d} (he : mass (d-1:ℝ) h b = B) :
    spoke i B h b (some i) = b := by
  simp only [spoke,if_true,rest]
  unfold mass at he
  linarith

lemma spoke_stat {i : Fin d} (hb : valid h b) (he : mass (d-1:ℝ) h b = B) :
    stat (wt d h) (spoke i B h b) := by
  have hh (j : Label d) : g (spoke i B h b j) - wt d h j = g b := by
    cases j with
    | none => exact sub_eq_of_eq_add (bias_spec hb).2
    | some j =>
      by_cases hj : j = i
      · subst j
        rw [spoke_fixed he,wt,sub_zero]
      · simpa [spoke,hj,wt] using (lo_spec hb.1).2
  exact fun j k => (hh j).trans (hh k).symm

def speed (m h b : ℝ) := m*(odds (lo b)/big b)+odds (bias h b)/big b

lemma drest (m B : ℝ) (hb : valid h b) : HasDerivAt (rest m B h) (speed m h b) b := by
  convert (((dlo hb.1).const_mul m).const_sub B).sub (dbias hb) using 1
  unfold speed
  ring
lemma speed_pos {m : ℝ} (hm : 2 ≤ m) (hb : valid h b) : 0 < speed m h b :=
  add_pos (mul_pos (by linarith) (div_pos (odds_pos (lo_spec hb.1).1) (big_pos hb.1)))
    (div_pos (odds_pos (bias_spec hb).1) (big_pos hb.1))

lemma spoke_cont (i : Fin d) (B : ℝ) (hb : valid h b) : ContinuousAt (spoke i B h) b := by
  apply continuousAt_pi.mpr
  intro j
  cases j with
  | none => exact (dbias hb).continuousAt
  | some j =>
    by_cases hj : j = i
    · simpa [spoke,hj] using (drest (d-1:ℝ) B hb).continuousAt
    · simpa [spoke,hj] using (dlo hb.1).continuousAt

lemma spoke_good (i : Fin d) (hb : valid h b) (hr : 1 < rest (d-1:ℝ) B h b) :
    good B (spoke i B h b) ∧ ∀ j, j ≠ some i → spoke i B h b j < 1 := by
  refine ⟨⟨?_,spoke_plane i B h b⟩,?_⟩
  · rintro (_|j)
    · exact (bias_spec hb).1.1
    simp only [spoke]
    split
    · exact zero_lt_one.trans hr
    · exact (lo_spec hb.1).1.1
  · rintro (_|j) hj
    · exact (bias_spec hb).1.2
    simpa [spoke,show j ≠ i from fun e => hj (congrArg some e)] using (lo_spec hb.1).1.2

lemma dSpoke (i : Fin d) (hb : valid h b) (hr : 1 < rest (d-1:ℝ) B h b) :
    HasDerivAt (fun t => E (wt d h) (spoke i B h t))
      (speed (d-1:ℝ) h b * (g (rest (d-1:ℝ) B h b) - g b)) b := by
  simp_rw [spoke_E]
  have ha := lo_spec hb.1
  have hc := bias_spec hb
  convert ((dphi h hc.1.1).comp b (dbias hb)).add
    (((dphi 0 (zero_lt_one.trans hr)).comp b (drest (d-1:ℝ) B hb)).add
      (((dphi 0 ha.1.1).comp b (dlo hb.1)).const_mul (d-1:ℝ))) using 1
  rw [hc.2,ha.2]
  unfold speed
  ring


lemma spoke_iff (hd : 3 ≤ d) (hB : 0 < B) (i : Fin d) (hb : valid h b)
    (he : mass (d-1:ℝ) h b = B) :
    mode B (wt d h) (spoke i B h b) ↔ offRoot (d-1:ℝ) h B b := by
  have hm : 2 ≤ (d:ℝ)-1 := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb' : rest (d-1:ℝ) B h b = b := by unfold rest; unfold mass at he; linarith
  have hr : 1 < rest (d-1:ℝ) B h b := by rw [hb']; exact hb.1
  have hn : ∀ᶠ t in 𝓝 b, valid h t ∧ 1 < rest (d-1:ℝ) B h t :=
    hb.nb.and ((drest (d-1:ℝ) B hb).continuousAt.eventually (lt_mem_nhds hr))
  have hg := hn.mono fun t ht => spoke_good i ht.1 ht.2
  have hc := (dSpoke i hb hr).continuousAt
  constructor
  · intro hmode
    refine ⟨hb,he,?_⟩
    by_contra! hneg
    have hmin := on_path (mode_well hB hmode) (spoke_cont i B hb) (hg.mono fun t ht => ht.1)
    apply noLeft hmin hc
    filter_upwards [hn,mass_left hm hb hneg] with t ht ht' htb
    have hle := ht' htb
    rw [he] at hle
    have hrt : rest (d-1:ℝ) B h t < t := by unfold rest; unfold mass at hle; linarith
    exact ⟨_,dSpoke i ht.1 ht.2,mul_pos (speed_pos hm ht.1) (sub_pos.mpr (gdown ht.2.le hrt))⟩
  · intro hroot
    have hcr := cross (dmass _ hb) (div_pos hroot.2.2 (big_pos hb.1))
    apply well_mode hB _ (spoke_stat hb he)
    refine lift_path (v := spoke i B h) (b := b) (some i) (r := speed (d-1:ℝ) h b) ?der
      (speed_pos hm hb) ?cont hg ?_ ?_
    case der => simpa [spoke] using drest (d-1:ℝ) B hb
    case cont =>
      filter_upwards [hb.nb] with t ht
      simpa [spoke] using (drest (d-1:ℝ) B ht).continuousAt
    · filter_upwards [hb.nb] with t ht
      refine ⟨g t,?_⟩
      rintro (_|j) hj
      · exact sub_eq_of_eq_add (bias_spec ht).2
      simpa [spoke,wt,show j ≠ i from fun e => hj (congrArg some e)] using (lo_spec ht.1).2
    · apply yesMin hc
      filter_upwards [hn,hcr] with t ht ht'
      refine ⟨_,dSpoke i ht.1 ht.2,?_,?_⟩
      · intro htb
        have hs := ht'.1 htb
        rw [he] at hs
        have hrt : t < rest (d-1:ℝ) B h t := by unfold rest; unfold mass at hs; linarith
        exact (mul_neg_of_pos_of_neg (speed_pos hm ht.1) (sub_neg.mpr (gdown ht.1.1.le hrt))).le
      · intro hbt
        have hs := ht'.2 hbt
        rw [he] at hs
        have hrt : rest (d-1:ℝ) B h t < t := by unfold rest; unfold mass at hs; linarith
        exact (mul_pos (speed_pos hm ht.1) (sub_pos.mpr (gdown ht.2.le hrt))).le



def axisE (d B h z : ℝ) := phi h z + d*phi 0 (avg d B z)
def axial (d B h z : ℝ) := 0 < z ∧ avg d B z ∈ Ioo 0 1 ∧ IsLocalMin (axisE d B h) z
lemma axis_energy (d : ℕ) (B h z : ℝ) :
    E (wt d h) (axis d B z) = axisE d B h z := by
  rw [E,Fintype.sum_option]
  simp [wt,axis,axisE]

lemma axis_plane (hd : 0 < (d:ℝ)) (B z : ℝ) : axis d B z ∈ plane B := by
  change ∑ i, axis d B z i = B
  rw [Fintype.sum_option]
  simp [axis,avg]
  field_simp

lemma davg (d B z : ℝ) : HasDerivAt (avg d B) (-1/d) z :=
  ((hasDerivAt_id' z).const_sub B).div_const d

lemma daxisE {d : ℝ} (hd : 0 < d) (hz : 0 < z) (ha : 0 < avg d B z) (h : ℝ) :
    HasDerivAt (axisE d B h) (g z - h - g (avg d B z)) z := by
  have h1 := (dphi 0 ha).comp z (davg d B z)
  convert (dphi h hz).add (h1.const_mul d) using 1
  field_simp
  ring

lemma axis_nb {d : ℝ} (hz : 0 < z) (ha : avg d B z ∈ Ioo 0 1) :
    ∀ᶠ t in 𝓝 z, 0 < t ∧ avg d B t ∈ Ioo 0 1 :=
  (show ∀ᶠ t in 𝓝 z, 0 < t from lt_mem_nhds hz).and
    ((davg d B z).continuousAt.eventually (Ioo_mem_nhds ha.1 ha.2))

lemma axis_iff (hd : 0 < (d:ℝ)) (hB : 0 < B) (hz : 0 < z) (ha : avg d B z ∈ Ioo 0 1) :
    mode B (wt d h) (axis d B z) ↔ axial d B h z := by
  have hg : ∀ᶠ t in 𝓝 z, good B (axis d B t) ∧ ∀ j, j ≠ none → axis d B t j < 1 := by
    filter_upwards [axis_nb hz ha] with t ht
    refine ⟨⟨?_,axis_plane hd _ _⟩,?_⟩
    · rintro (_|j)
      · exact ht.1
      · exact ht.2.1
    · rintro (_|j) hj
      · exact (hj rfl).elim
      · exact ht.2.2
  have he : (fun t => E (wt d h) (axis d B t)) = axisE d B h :=
    funext (axis_energy d B h)
  constructor
  · intro hm
    refine ⟨hz,ha,?_⟩
    rw [← he]
    apply on_path (v := axis d B) (mode_well hB hm) _ (hg.mono fun _ h' => h'.1)
    apply continuousAt_pi.mpr
    rintro (_|j)
    · exact continuousAt_id
    · exact (davg d B z).continuousAt
  · rintro ⟨_,_,hm⟩
    have h0 := hm.hasDerivAt_eq_zero (daxisE hd hz ha.1 h)
    have hs (j : Label d) : g (axis d B z j) - wt d h j = g (avg d B z) := by
      cases j with
      | none => exact sub_eq_zero.mp h0
      | some j => exact sub_zero _
    apply well_mode hB _ (fun j k => (hs j).trans (hs k).symm)
    refine lift_path (v := axis d B) (b := z) none (hasDerivAt_id' z) zero_lt_one
      (Eventually.of_forall fun _ => continuousAt_id) hg ?_ (he.symm ▸ hm)
    exact Eventually.of_forall fun t => ⟨g (avg d B t),by
      rintro (_|j) hj
      · exact (hj rfl).elim
      · exact sub_zero _⟩

lemma g_inj {a c : ℝ} (ha : a ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1) (he : g a = g c) : a = c := by
  rcases lt_trichotomy a c with h|h|h
  · exact ((gup ha.1 h hc.2).ne he).elim
  · exact h
  · exact ((gup hc.1 h ha.2).ne he.symm).elim

/-- Every mode is axial or has exactly one large ordinary coordinate. -/
lemma classify (hd : 3 ≤ d) (hB : 0 < B) {x : Label d → ℝ} (hx : mode B (wt d h) x) :
    (∃ z, axial d B h z ∧ x = axis d B z) ∨
    (∃ i : Fin d, ∃ b, offRoot (d-1:ℝ) h B b ∧ x = spoke i B h b) := by
  have hw := mode_well hB hx
  have hs := mode_stat hB hx
  have hp := hw.1.1
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ordinary (i j : Fin d) : g (x (some i)) = g (x (some j)) := by
    simpa [wt] using hs (some i) (some j)
  have hsum : ∑ i, x i = B := hx.1
  by_cases hh : ∃ i : Fin d, 1 < x (some i)
  · right
    obtain ⟨i,hi⟩ := hh
    let b := x (some i)
    have hn := one_big hw hi none (by simp)
    have hg : g (x none) = g b + h := by
      have he := hs none (some i)
      simp only [wt,sub_zero] at he
      unfold b
      linarith
    have hv : valid h b := ⟨hi,by rw [← hg]; exact gup (hp none) hn le_rfl⟩
    have hc : x none = bias h b :=
      g_inj ⟨hp _,hn.le⟩ (Ioo_subset_Ioc_self (bias_spec hv).1) (hg.trans (bias_spec hv).2.symm)
    have hh' (j : Fin d) : x (some j) = if j = i then b else lo b := by
      split
      · rename_i e; rw [e]
      · rename_i e
        exact g_inj ⟨hp _,(one_big hw hi _ (by simpa using e)).le⟩
          (Ioo_subset_Ioc_self (lo_spec hi).1) ((ordinary j i).trans (lo_spec hi).2.symm)
    rw [Fintype.sum_option,hc] at hsum
    simp_rw [hh',sum_except] at hsum
    have he : mass (d-1:ℝ) h b = B := by unfold mass; linarith
    have hx' : x = spoke i B h b := by
      funext j
      cases j with
      | none => exact hc
      | some j =>
        rw [hh',spoke]
        have hr : rest (d-1:ℝ) B h b = b := by unfold rest; linarith
        rw [hr]
    refine ⟨i,b,(spoke_iff hd hB i hv he).mp ?_,hx'⟩
    rwa [← hx']
  · left
    push_neg at hh
    let i : Fin d := ⟨0,by omega⟩
    let j : Fin d := ⟨1,by omega⟩
    let k : Fin d := ⟨2,by omega⟩
    have hall (l : Fin d) : x (some l) = x (some i) :=
      g_inj ⟨hp _,hh l⟩ ⟨hp _,hh i⟩ (ordinary l i)
    have hlt : x (some i) < 1 := (hh i).lt_of_ne fun e =>
      no_three hw e ((hall j).trans e) ((hall k).trans e)
        (by simp [i,j,Fin.ext_iff]) (by simp [i,k,Fin.ext_iff]) (by simp [j,k,Fin.ext_iff])
    rw [Fintype.sum_option] at hsum
    have he : avg d B (x none) = x (some i) := by
      have he' : (fun l => x (some l)) = (fun _ : Fin d => x (some i)) := funext hall
      rw [he'] at hsum
      simp at hsum
      exact (div_eq_iff hd0.ne').mpr (by linarith)
    have hx' : x = axis d B (x none) := by
      funext l
      cases l with
      | none => rfl
      | some l => exact (hall l).trans he.symm
    refine ⟨x none, (axis_iff hd0 hB (hp _) (by rw [he]; exact ⟨hp _,hlt⟩)).mp ?_,hx'⟩
    rw [← hx']
    exact hx



end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {d B z h t : ℝ}
def leftEnd (d B : ℝ) := max 0 (B-d)
def K (d B z : ℝ) := f z / f (avg d B z)
def disc (d B : ℝ) := (B/2)^2 - d*B/(d+1)
def Lturn (d B : ℝ) := B/2 - √(disc d B)
def Rturn (d B : ℝ) := B/2 + √(disc d B)
def poly (d B z : ℝ) := (z-B/2)^2 - disc d B
/-- The two axial minima coexist precisely under these strict inequalities. -/
def band (d B q : ℝ) :=
  0 < disc d B ∧ B < d+1 ∧ K d B (leftEnd d B) < q ∧
    K d B (Rturn d B) < q ∧ q < K d B (Lturn d B)

lemma avg_pos (hd : 0 < d) (hz : z < B) : 0 < avg d B z := div_pos (sub_pos.mpr hz) hd
lemma in_axis (hd : 0 < d) :
    z ∈ Ioo (leftEnd d B) B ↔ 0 < z ∧ avg d B z ∈ Ioo 0 1 := by
  simp only [mem_Ioo,leftEnd,max_lt_iff,avg,div_pos_iff_of_pos_right hd,div_lt_iff₀ hd]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨h1,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨⟨h1,by linarith⟩,by linarith⟩

lemma cK (hd : 0 < d) (hz : z < B) : ContinuousAt (K d B) z :=
  cf.continuousAt.div (cf.continuousAt.comp (davg d B z).continuousAt)
    (fp (avg_pos hd hz)).ne'

def coeff (d B z : ℝ) :=
  exp (-z) * exp (-avg d B z) * (d+1) / (d^2 * f (avg d B z)^2)

lemma coeff_pos (hd : 0 < d) (hz : z < B) : 0 < coeff d B z := by
  have := fp (avg_pos hd hz)
  unfold coeff
  positivity

lemma dK (hd : 0 < d) (hz : z < B) : HasDerivAt (K d B) (coeff d B z * poly d B z) z := by
  have h1 := (df (avg d B z)).comp z (davg d B z)
  have ha := fp (avg_pos hd hz)
  have h2 : 0 < d+1 := by linarith
  convert (df z).div h1 ha.ne' using 1
  unfold coeff poly disc
  rw [div_mul_eq_mul_div]
  rw [div_mul_eq_div_div]
  congr 1
  unfold f avg
  field_simp
  ring

lemma eK (hd : 0 < d) (hz : z ∈ Ioo 0 B) :
    exp (g z - h - g (avg d B z)) = K d B z / exp h := by
  rw [exp_sub,exp_sub,eg hz.1,eg (avg_pos hd hz.2),K]
  ring

lemma axial_eq (hd : 0 < d) (ha : axial d B h z) : K d B z = exp h := by
  have h0 := ha.2.2.hasDerivAt_eq_zero (daxisE hd ha.1 ha.2.1.1 h)
  have hz := (in_axis hd).mpr ⟨ha.1,ha.2.1⟩
  have he := eK (h := h) hd (show z ∈ Ioo 0 B from ⟨ha.1,hz.2⟩)
  rw [h0,exp_zero] at he
  exact (div_eq_one_iff_eq (exp_pos _).ne').mp he.symm

lemma axial_of_pos (hd : 0 < d) (hz : z ∈ Ioo (leftEnd d B) B) (he : K d B z = exp h)
    (hp : 0 < poly d B z) : axial d B h z := by
  obtain ⟨hz',ha⟩ := (in_axis hd).mp hz
  have hh := cross (dK hd hz.2) (mul_pos (coeff_pos hd hz.2) hp)
  refine ⟨hz',ha,yesMin (daxisE hd hz' ha.1 h).continuousAt ?_⟩
  filter_upwards [hh,Ioo_mem_nhds hz.1 hz.2] with t ht ht'
  obtain ⟨ht0,ha'⟩ := (in_axis hd).mp ht'
  have he' := eK (h := h) hd (show t ∈ Ioo 0 B from ⟨ht0,ht'.2⟩)
  refine ⟨_,daxisE hd ht0 ha'.1 h,?_,?_⟩
  · intro htz
    rw [← exp_le_exp,he',exp_zero,div_le_iff₀ (exp_pos _),one_mul,← he]
    exact (ht.1 htz).le
  · intro hzt
    rw [← exp_le_exp,he',exp_zero,le_div_iff₀ (exp_pos _),one_mul,← he]
    exact (ht.2 hzt).le

lemma riseK (hd : 0 < d) (h : z < t) (ht : t < B)
    (hp : ∀ x ∈ Ioo z t, 0 < poly d B x) : K d B z < K d B t :=
  rise h (fun _ hx => cK hd (hx.2.trans_lt ht))
    fun _ hx => ⟨_,dK hd (hx.2.trans ht),mul_pos (coeff_pos hd (hx.2.trans ht)) (hp _ hx)⟩

lemma fallK (hd : 0 < d) (h : z < t) (ht : t < B)
    (hp : ∀ x ∈ Ioo z t, poly d B x < 0) : K d B t < K d B z :=
  fall h (fun _ hx => cK hd (hx.2.trans_lt ht))
    fun _ hx => ⟨_,dK hd (hx.2.trans ht),mul_neg_of_pos_of_neg (coeff_pos hd (hx.2.trans ht)) (hp _ hx)⟩


lemma leftPos (hz : z < Lturn d B) : 0 < poly d B z := by
  unfold Lturn at hz
  unfold poly
  have hh := Real.sqrt_nonneg (disc d B)
  by_cases hp : 0 ≤ disc d B
  · nlinarith [Real.sq_sqrt hp]
  · linarith [sq_nonneg (z-B/2)]
lemma rightPos (hz : Rturn d B < z) : 0 < poly d B z := by
  unfold Rturn at hz
  unfold poly
  have hh := Real.sqrt_nonneg (disc d B)
  by_cases hp : 0 ≤ disc d B
  · nlinarith [Real.sq_sqrt hp]
  · linarith [sq_nonneg (z-B/2)]

lemma middleNeg (hp : 0 < disc d B) (hz : z ∈ Ioo (Lturn d B) (Rturn d B)) :
    poly d B z < 0 := by
  unfold poly
  obtain ⟨hl,hr⟩ := hz
  unfold Lturn at hl
  unfold Rturn at hr
  nlinarith [Real.sq_sqrt hp.le,mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)]

lemma turns (hd : 0 < d) (hB : 0 < B) (hp : 0 < disc d B) :
    0 < Lturn d B ∧ Lturn d B < Rturn d B ∧ Rturn d B < B := by
  have hd' : disc d B < (B/2)^2 := sub_lt_self _ (by positivity)
  have hh : √(disc d B) < B/2 := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (disc d B)]
  unfold Lturn Rturn
  exact ⟨by linarith,by linarith [Real.sqrt_pos.mpr hp],by linarith⟩

lemma left_rise (hd : 0 < d) (hz : z < t) (ht : t < B) (hl : t ≤ Lturn d B) :
    K d B z < K d B t := riseK hd hz ht fun _ hx => leftPos (hx.2.trans_le hl)
lemma right_rise (hd : 0 < d) (hz : z < t) (ht : t < B) (hr : Rturn d B ≤ z) :
    K d B z < K d B t := riseK hd hz ht fun _ hx => rightPos (hr.trans_lt hx.1)
lemma mid_fall (hd : 0 < d) (hp : 0 < disc d B) (hz : z < t) (ht : t < B)
    (hl : Lturn d B ≤ z) (hr : t ≤ Rturn d B) : K d B t < K d B z :=
  fallK hd hz ht fun _ hx => middleNeg hp ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩

lemma axial_outside (hd : 0 < d) (hp : 0 < disc d B) (ha : axial d B h z) :
    z < Lturn d B ∨ Rturn d B < z := by
  have hz := (in_axis hd).mpr ⟨ha.1,ha.2.1⟩
  have he := axial_eq hd ha
  have hc := (daxisE hd ha.1 ha.2.1.1 h).continuousAt
  by_contra! hh
  rcases hh.2.eq_or_lt with e|e
  · apply noLeft ha.2.2 hc
    have hl : Lturn d B < z := by rw [e]; exact (turns hd (ha.1.trans hz.2) hp).2.1
    filter_upwards [lt_mem_nhds hl,Ioo_mem_nhds hz.1 hz.2] with t ht ht' htz
    have hh' := (in_axis hd).mp ht'
    refine ⟨_,daxisE hd hh'.1 hh'.2.1 h,?_⟩
    rw [← exp_lt_exp,exp_zero,eK hd (show t ∈ Ioo 0 B from ⟨hh'.1,ht'.2⟩),
      lt_div_iff₀ (exp_pos _),one_mul,← he]
    exact mid_fall hd hp htz hz.2 (le_of_lt ht) hh.2
  · apply noRight ha.2.2 hc
    filter_upwards [gt_mem_nhds e,Ioo_mem_nhds hz.1 hz.2] with t ht ht' hzt
    have hh' := (in_axis hd).mp ht'
    refine ⟨_,daxisE hd hh'.1 hh'.2.1 h,?_⟩
    rw [← exp_lt_exp,exp_zero,eK hd (show t ∈ Ioo 0 B from ⟨hh'.1,ht'.2⟩),
      div_lt_iff₀ (exp_pos _),one_mul,← he]
    exact mid_fall hd hp hzt ht'.2 hh.1 (le_of_lt ht)

lemma axial_split (hd : 0 < d) (az : axial d B h z) (at' : axial d B h t) (hzt : z < t) :
    0 < disc d B ∧ z < Lturn d B ∧ Rturn d B < t := by
  have hz := (in_axis hd).mpr ⟨az.1,az.2.1⟩
  have ht := (in_axis hd).mpr ⟨at'.1,at'.2.1⟩
  have he := (axial_eq hd az).trans (axial_eq hd at').symm
  have hr : z < Rturn d B := lt_of_not_ge fun hn => (right_rise hd hzt ht.2 hn).ne he
  have hl : Lturn d B < t := lt_of_not_ge fun hn => (left_rise hd hzt ht.2 hn).ne he
  have hp : 0 < disc d B := by
    by_contra! hn
    have eq : Lturn d B = Rturn d B := by simp [Lturn,Rturn,Real.sqrt_eq_zero_of_nonpos hn]
    rw [← eq] at hr
    exact ((left_rise hd hr (hl.trans ht.2) le_rfl).trans
      (right_rise hd hl ht.2 eq.ge)).ne he
  exact ⟨hp,(axial_outside hd hp az).resolve_right (not_lt.mpr hr.le),
    (axial_outside hd hp at').resolve_left (not_lt.mpr hl.le)⟩


lemma disc_bound (hd : 0 < d) (hB : 0 < B) :
    0 < disc d B ↔ 4*d < B*(d+1) := by
  have hdp : 0 < d+1 := by linarith
  rw [disc,sub_pos,div_lt_iff₀ hdp]
  constructor
  · intro hh
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith
  · intro hh
    linarith [mul_lt_mul_of_pos_left hh hB]

lemma leftTurn_iff (hd : 3 ≤ d) (hB : 0 < B) (hp : 0 < disc d B) :
    leftEnd d B < Lturn d B ↔ B < d+1 := by
  have hd0 : 0 < d := by linarith
  have h2 : 2 < B := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ d+1)
    linarith [(disc_bound hd0 hB).mp hp]
  have hid : poly d B 1 * (d+1) = d+1-B := by
    unfold poly disc
    have hp' : 0 < d+1 := by linarith
    field_simp
    ring
  constructor
  · intro hh
    by_contra! hn
    have hl : 1 < Lturn d B := lt_of_le_of_lt (le_max_of_le_right (by linarith)) hh
    linarith [mul_pos (leftPos hl) (show 0 < d+1 by linarith)]
  · intro hh
    have h1 : 1 < Lturn d B := by
      have he := Real.sq_sqrt hp.le
      have h3 : 0 < poly d B 1 := pos_of_mul_pos_left (by linarith) (by linarith : 0 ≤ d+1)
      unfold poly at h3
      unfold Lturn
      nlinarith [Real.sqrt_nonneg (disc d B)]
    exact lt_of_le_of_lt (max_le (by norm_num) (by linarith)) h1

lemma from_two (hd : 3 ≤ d) (az : axial d B h z) (at' : axial d B h t) (hzt : z < t) :
    band d B (exp h) := by
  have hd0 : 0 < d := by linarith
  have hz := (in_axis hd0).mpr ⟨az.1,az.2.1⟩
  have ht := (in_axis hd0).mpr ⟨at'.1,at'.2.1⟩
  have hB := az.1.trans hz.2
  obtain ⟨hp,hz',ht'⟩ := axial_split hd0 az at' hzt
  exact ⟨hp,(leftTurn_iff hd hB hp).mp (hz.1.trans hz'),
    (left_rise hd0 hz.1 hz.2 hz'.le).trans_eq (axial_eq hd0 az),
    (right_rise hd0 ht' ht.2 le_rfl).trans_eq (axial_eq hd0 at'),
    (axial_eq hd0 az).symm.trans_lt
      (left_rise hd0 hz' ((turns hd0 hB hp).2.1.trans (turns hd0 hB hp).2.2) le_rfl)⟩

lemma two_of_band (hd : 3 ≤ d) (hB : 0 < B) (hb : band d B (exp h)) :
    ∃ z t, axial d B h z ∧ axial d B h t ∧ z < t := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hp,hlt,ha,hr,hl⟩ := hb
  obtain ⟨_,hlr,hrB⟩ := turns hd0 hB hp
  have hal := (leftTurn_iff hd hB hp).mpr hlt
  have hlB := hlr.trans hrB
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hal.le
    (show ContinuousOn (K d B) (Icc (leftEnd d B) (Lturn d B)) from
      fun _ hx => (cK hd0 (hx.2.trans_lt hlB)).continuousWithinAt)
    (show exp h ∈ Icc (K d B (leftEnd d B)) (K d B (Lturn d B)) from ⟨ha.le,hl.le⟩)
  have hzl := hz.2.lt_of_ne fun e => hl.ne (he.symm.trans (congrArg _ e))
  have haz := hz.1.lt_of_ne fun e => ha.ne ((congrArg _ e).trans he)
  let F := fun s => f s - exp h * f (avg d B s)
  have hc : Continuous F := cf.sub (continuous_const.mul
    (cf.comp (continuous_iff_continuousAt.mpr fun _ => (davg _ _ _).continuousAt)))
  have hn : F (Rturn d B) < 0 := sub_neg.mpr ((div_lt_iff₀ (fp (avg_pos hd0 hrB))).mp hr)
  have hpos : 0 < F B := by simpa [F,avg,f] using fp hB
  obtain ⟨t,ht,het⟩ := intermediate_value_Icc hrB.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (F (Rturn d B)) (F B) from ⟨hn.le,hpos.le⟩)
  have hrt := ht.1.lt_of_ne fun e => hn.ne ((congrArg F e).trans het)
  have htB := ht.2.lt_of_ne fun e => hpos.ne (het.symm.trans (congrArg F e))
  have hkt : K d B t = exp h :=
    (div_eq_iff (fp (avg_pos hd0 htB)).ne').mpr (sub_eq_zero.mp het)
  have hzt := hzl.trans (hlr.trans hrt)
  exact ⟨z,t,axial_of_pos hd0 ⟨haz,hzl.trans hlB⟩ he (leftPos hzl),
    axial_of_pos hd0 ⟨haz.trans hzt,htB⟩ hkt (rightPos hrt),hzt⟩


end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {d : ℕ} {B h b z t : ℝ}
def axialSet (d : ℕ) (B h : ℝ) := axis d B '' {z | axial d B h z}
def otherSet (d : ℕ) (B h : ℝ) :=
  {x | ∃ i : Fin d, ∃ b, offRoot (d-1:ℝ) h B b ∧ x = spoke i B h b}
def modes (d : ℕ) (B h : ℝ) := {x | mode B (wt d h) x}

lemma all_modes (hd : 3 ≤ d) (hB : 0 < B) :
    modes d B h = axialSet d B h ∪ otherSet d B h := by
  ext x
  constructor
  · intro hx
    rcases classify hd hB hx with ⟨z,hz,he⟩|hh
    · exact Or.inl ⟨z,hz,he.symm⟩
    · exact Or.inr hh
  · rintro (⟨z,hz,rfl⟩|⟨i,b,hb,rfl⟩)
    · have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
      exact (axis_iff hd0 hB hz.1 hz.2.1).mpr hz
    · exact (spoke_iff hd hB i hb.1 hb.2.1).mpr hb

lemma only_two {d : ℝ} (hd : 0 < d) (az : axial d B h z) (at' : axial d B h t)
    (hzt : z < t) (ab : axial d B h b) : b = z ∨ b = t := by
  obtain ⟨hp,h1,h2⟩ := axial_split hd az at' hzt
  obtain ⟨_,h3,_⟩ := turns hd (az.1.trans ((in_axis hd).mpr ⟨az.1,az.2.1⟩).2) hp
  rcases lt_trichotomy b z with e|e|e
  · have := (axial_split hd ab az e).2.2
    linarith
  · exact Or.inl e
  rcases lt_trichotomy b t with e'|e'|e'
  · have hm1 := (axial_split hd az ab e).2.2
    have := (axial_split hd ab at' e').2.1
    linarith
  · exact Or.inr e'
  · have := (axial_split hd at' ab e').2.1
    linarith

lemma axis_count (hd : 3 ≤ d) (hB : 0 < B) :
    (axialSet d B h).Finite ∧ (axialSet d B h).ncard ≤ 2 ∧
    ((axialSet d B h).ncard = 2 ↔ band d B (exp h)) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  by_cases hb : band d B (exp h)
  · obtain ⟨x,y,hx,hy,hxy⟩ := two_of_band hd' hB hb
    have he : axialSet d B h = {axis d B x,axis d B y} := by
      ext r
      constructor
      · rintro ⟨s,hs,rfl⟩
        rcases only_two (by linarith) hx hy hxy hs with rfl|rfl <;> simp
      · rintro (rfl|hh)
        · exact ⟨x,hx,rfl⟩
        · exact ⟨y,hy,(show r = axis d B y from hh).symm⟩
    have hn : axis d B x ≠ axis d B y := fun e => hxy.ne (congrFun e none)
    rw [he,Set.ncard_pair hn]
    exact ⟨by simp,le_rfl,iff_of_true rfl hb⟩
  have hs : (axialSet d B h).Subsingleton := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rcases lt_trichotomy x y with e|e|e
    · exact (hb (from_two hd' hx hy e)).elim
    · rw [e]
    · exact (hb (from_two hd' hy hx e)).elim
  have hn := (Set.ncard_le_one_iff hs.finite).mpr (fun ha hb => hs ha hb)
  exact ⟨hs.finite,by omega,iff_of_false (by omega) hb⟩

lemma other_count (hd : 3 ≤ d) : (otherSet d B h).Finite ∧
    (otherSet d B h).ncard ≤ d ∧ ((otherSet d B h).ncard = d ↔ slack (d-1:ℝ) h B) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hm : 2 ≤ (d-1:ℝ) := by linarith
  by_cases hs : slack (d-1:ℝ) h B
  · obtain ⟨b,hb⟩ := slack_root hm hs
    let F := fun i : Fin d => spoke i B h b
    have he : otherSet d B h = F '' univ := by
      ext x
      constructor
      · rintro ⟨i,t,ht,rfl⟩
        rw [root_unique hm ht hb]
        exact ⟨i,mem_univ _,rfl⟩
      · rintro ⟨i,_,rfl⟩
        exact ⟨i,b,hb,rfl⟩
    have hin : Function.Injective F := by
      intro i j e
      by_contra hn
      have h1 := congrFun e (some i)
      change spoke i B h b (some i) = spoke j B h b (some i) at h1
      rw [spoke_fixed hb.2.1,spoke,if_neg hn] at h1
      exact (hb.1.1.trans (h1.trans_lt (lo_spec hb.1.1).1.2)).false
    rw [he,Set.ncard_image_of_injective _ hin, Set.ncard_univ, Nat.card_eq_fintype_card,Fintype.card_fin]
    exact ⟨finite_univ.image _,le_rfl,iff_of_true rfl hs⟩
  have he : otherSet d B h = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro x ⟨i,b,hb,_⟩
    exact (hs (root_slack hb)).elim
  rw [he,Set.ncard_empty]
  exact ⟨finite_empty,Nat.zero_le _,iff_of_false (by omega) hs⟩

lemma disjoint_modes (d : ℕ) (B h : ℝ) : Disjoint (axialSet d B h) (otherSet d B h) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨i,b,hb,e⟩
  have he := congrFun e (some i)
  rw [spoke_fixed hb.2.1] at he
  exact (hb.1.1.trans (he.symm.trans_lt hz.2.1.2)).false

/-- Count the disjoint sets, including parameters at which a stationary point is degenerate. -/
theorem count_modes (hd : 3 ≤ d) (hB : 0 < B) :
    (modes d B h).Finite ∧ (modes d B h).ncard ≤ d + 2 ∧
    ((modes d B h).ncard = d + 2 ↔ band d B (exp h) ∧ slack (d-1:ℝ) h B) := by
  obtain ⟨ha,h1,h2⟩ := axis_count (h := h) hd hB
  obtain ⟨hb,h3,h4⟩ := other_count (B := B) (h := h) hd
  rw [all_modes hd hB,Set.ncard_union_eq (disjoint_modes _ _ _) ha hb,← h2,← h4]
  exact ⟨ha.union hb,by omega,by omega⟩



end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {d B b h q : ℝ}

lemma small_cont : Continuous small := by
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases lt_or_ge y (g 1) with hy|hy
  · exact csmall hy
  have he : small y = 1 := by rw [small,dif_neg (not_lt.mpr hy)]
  apply tendsto_order.mpr
  rw [he]
  constructor
  · intro l hl
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hl zero_lt_one)
    have hal := (le_max_left _ _).trans_lt ha
    have hap := (le_max_right _ _).trans_lt ha
    have h1 := gup hap ha' le_rfl
    filter_upwards [lt_mem_nhds (h1.trans_le hy)] with t ht
    by_cases h : t < g 1
    · have hs := sm_mono (show g a ∈ Iio (g 1) from h1) (show t ∈ Iio (g 1) from h) ht
      rw [sm_eq ⟨hap,ha'⟩] at hs
      exact hal.trans hs
    · rwa [small,dif_neg h]
  · intro u hu
    apply Eventually.of_forall
    intro t
    by_cases h : t < g 1
    · exact (sm h).1.2.trans hu
    · rwa [small,dif_neg h]

def clip (x : ℝ) := min 1 (max 0 x)
def free (d B b : ℝ) := B-b-(d-1)*lo b
def ratio (d B t : ℝ) := f (clip (free d B (max 1 t))) / f (max 1 t)
/-- Largest feasible weight in the limiting off-axis test. The inequality for modes is strict. -/
def cap (d B : ℝ) := sSup (ratio d B '' Icc 1 (d+1))

lemma clip_range (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma lo_clamped : Continuous (fun b : ℝ => lo (max 1 b)) := by
  have hc : Continuous (fun b : ℝ => max 1 b) := continuous_const.max continuous_id
  exact small_cont.comp (continuous_iff_continuousAt.mpr fun b =>
    (dg (zero_lt_one.trans_le (le_max_left (1:ℝ) b))).continuousAt.comp hc.continuousAt)

lemma ratio_cont (d : ℝ) : Continuous (fun p : ℝ × ℝ => ratio d p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => max 1 p.2) := continuous_const.max continuous_snd
  have h1 : Continuous (fun p : ℝ × ℝ => free d p.1 (max 1 p.2)) :=
    (continuous_fst.sub hc).sub (continuous_const.mul (lo_clamped.comp continuous_snd))
  exact (cf.comp (continuous_const.min (continuous_const.max h1))).div (cf.comp hc)
    (fun p => (fp (zero_lt_one.trans_le (le_max_left (1:ℝ) p.2))).ne')

lemma cap_cont (d : ℝ) : Continuous (cap d) :=
  isCompact_Icc.continuous_sSup (f := ratio d) (ratio_cont d)

lemma ratio_one (hd : 0 < d) (B : ℝ) : ∃ t ∈ Icc 1 (d+1), cap d B = ratio d B t := by
  have hc : Continuous (ratio d B) := (ratio_cont d).comp (continuous_const.prodMk continuous_id)
  exact isCompact_Icc.exists_sSup_image_eq (nonempty_Icc.mpr (by linarith)) hc.continuousOn

lemma ratio_le (ht : b ∈ Icc 1 (d+1)) (B : ℝ) : ratio d B b ≤ cap d B := by
  have hc : Continuous (ratio d B) := (ratio_cont d).comp (continuous_const.prodMk continuous_id)
  exact le_csSup (isCompact_Icc.image hc).bddAbove (mem_image_of_mem _ ht)

lemma unclamp (hb : 1 ≤ b) : ratio d B b = f (clip (free d B b)) / f b := by
  simp only [ratio,max_eq_right hb]

lemma slack_cap (hd : 3 ≤ d) (hB : B ≤ d+1) :
    slack (d-1) h B ↔ exp h < cap d B := by
  constructor
  · rintro ⟨b,hb,hm⟩
    have ha := (lo_spec hb.1).1
    obtain ⟨hc,hc'⟩ := bias_spec hb
    have hm' := mul_pos (show 0 < d-1 by linarith) ha.1
    unfold mass at hm
    apply lt_of_lt_of_le _ (ratio_le (show b ∈ Icc 1 (d+1) from ⟨hb.1.le,by linarith [hc.1]⟩) B)
    rw [unclamp hb.1.le,lt_div_iff₀ (fp (zero_lt_one.trans hb.1)),mul_comm,← eg (zero_lt_one.trans hb.1),
      ← exp_add,← hc',eg hc.1]
    apply fup (Ioo_subset_Icc_self hc) (clip_range _)
    exact lt_min hc.2 (lt_max_of_lt_right (by unfold free; linarith))
  · intro he
    obtain ⟨t,ht,hc⟩ := ratio_one (by linarith : 0 < d) B
    rw [hc] at he
    have hc' : Continuous (ratio d B) := (ratio_cont d).comp (continuous_const.prodMk continuous_id)
    obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := (hc'.continuousAt.eventually (lt_mem_nhds he)).exists_Ioo_subset
    obtain ⟨b,hb,hbu⟩ := exists_between hu
    have hb1 := ht.1.trans_lt hb
    have hb0 := zero_lt_one.trans hb1
    have hh : exp h < ratio d B b := hs ⟨hl.trans hb,hbu⟩
    rw [unclamp hb1.le,lt_div_iff₀ (fp hb0),mul_comm,← eg hb0,← exp_add] at hh
    have hg : g b + h < g 1 := by
      rw [← exp_lt_exp,eg zero_lt_one]
      exact hh.trans_le (fup.monotoneOn (clip_range _) ⟨zero_le_one,le_rfl⟩ (clip_range _).2)
    have hv : valid h b := ⟨hb1,hg⟩
    obtain ⟨ha,ha'⟩ := bias_spec hv
    rw [← ha',eg ha.1] at hh
    have he' := (fup.lt_iff_lt (Ioo_subset_Icc_self ha) (clip_range _)).mp hh
    have hf := he'.trans_le (min_le_right _ _)
    have hh' := (lt_max_iff.mp hf).resolve_left (not_lt.mpr ha.1.le)
    refine ⟨b,hv,?_⟩
    unfold free at hh'
    unfold mass
    linarith


def V (d b : ℝ) := b+d*lo b
/-- Lower endpoint in inverse temperature. The infimum is attained. -/
def start (d : ℝ) := sInf (V d '' Icc 1 (d+1))
lemma start_spec (hd : 3 ≤ d) : ∃ b ∈ Icc 1 (d+1), start d = V d b ∧
    ∀ t ∈ Icc 1 (d+1), V d b ≤ V d t := by
  have hc : ContinuousOn (V d) (Icc 1 (d+1)) := by
    intro t ht
    exact (continuousAt_id.add (continuousAt_const.mul
      (small_cont.continuousAt.comp (dg (zero_lt_one.trans_le ht.1)).continuousAt))).continuousWithinAt
  exact isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr (by linarith)) hc

lemma start_le (hd : 3 ≤ d) (hb : b ∈ Icc 1 (d+1)) : start d ≤ V d b := by
  obtain ⟨_,_,he,hl⟩ := start_spec hd
  exact he.trans_le (hl b hb)

lemma start_slack (hd : 3 ≤ d) (hB : B ≤ d+1) :
    slack (d-1) 0 B ↔ start d < B := by
  constructor
  · rintro ⟨b,hb,hm⟩
    have he : mass (d-1) 0 b = V d b := by simp [mass,bias,lo,V]; ring
    rw [he] at hm
    have h1 := mul_pos (show 0 < d by linarith) (lo_spec hb.1).1.1
    apply lt_of_le_of_lt (start_le hd ⟨hb.1.le,?_⟩) hm
    unfold V at hm
    linarith
  · intro h
    obtain ⟨b,hb,he,_⟩ := start_spec hd
    have h1 : 1 < b := hb.1.lt_of_ne (by
      intro e
      rw [← e,V,lo,small,dif_neg (lt_irrefl _)] at he
      linarith)
    refine ⟨b,⟨h1,by simpa using gdown le_rfl h1⟩,?_⟩
    have hh : mass (d-1) 0 b = V d b := by simp [mass,bias,lo,V]; ring
    rwa [hh,← he]

lemma start_cap (hd : 3 ≤ d) (hB : B ≤ d+1) : 1 < cap d B ↔ start d < B := by
  simpa only [exp_zero] using (slack_cap (h := 0) hd hB).symm.trans (start_slack hd hB)

lemma K_one (hd : 0 < d) (hB : 0 < B) :
    K d B (B/(d+1)) = 1 := by
  have hd' : 0 < d+1 := by linarith
  have he : avg d B (B/(d+1)) = B/(d+1) := by unfold avg; field_simp; ring
  rw [K,he,div_self (fp (div_pos hB hd')).ne']

lemma V_lt (hd : 3 ≤ d) (hB : B ≤ d+1) (hb : 1 < b) (hbb : b < B)
    (hk : K d B b < 1) : start d < B := by
  have hd0 : 0 < d := by linarith
  have ha : avg d B b ∈ Ioo 0 1 :=
    ⟨avg_pos hd0 hbb,(div_lt_iff₀ hd0).mpr (by linarith)⟩
  have hh := lo_spec hb
  have he : f (lo b) = f b := by rw [← eg hh.1.1,hh.2,eg (zero_lt_one.trans hb)]
  rw [K,div_lt_iff₀ (fp ha.1),one_mul,← he] at hk
  have hlo := (fup.lt_iff_lt (Ioo_subset_Icc_self hh.1) (Ioo_subset_Icc_self ha)).mp hk
  apply lt_of_le_of_lt (start_le hd ⟨hb.le,hbb.le.trans hB⟩)
  unfold V
  linarith [(lt_div_iff₀ hd0).mp hlo]

lemma start_lt (hd : 3 ≤ d) : start d < d+1 := by
  have h0 : 0 < d := by linarith
  have hp : 0 < disc d (d+1) := (disc_bound h0 (by linarith)).mpr (by nlinarith)
  have hs : √(disc d (d+1)) = (d-1)/2 := by
    have he := Real.sq_sqrt hp.le
    have he' : disc d (d+1) = ((d-1)/2)^2 := by
      unfold disc
      rw [mul_div_cancel_right₀ _ (by linarith)]
      ring
    rw [he',Real.sqrt_sq (by linarith)]
  have hl : Lturn d (d+1) = 1 := by unfold Lturn; rw [hs]; ring
  have hr : Rturn d (d+1) = d := by unfold Rturn; rw [hs]; ring
  have hh := mid_fall h0 hp (show 1 < d by linarith) (by linarith) hl.le hr.ge
  have he := K_one h0 (show 0 < d+1 by linarith)
  rw [div_self (by linarith : d+1 ≠ 0)] at he
  exact V_lt hd le_rfl (by linarith) (by linarith) (hh.trans_eq he)


lemma turn_gt_one (hd : 3 ≤ d) (hB : 0 < B) (hB' : B < d+1) (hp : 0 < disc d B) :
    1 < Lturn d B := by
  have hd0 : 0 < d := by linarith
  have h2 : 2 < B := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ d+1)
    linarith [(disc_bound hd0 hB).mp hp]
  have he := Real.sq_sqrt hp.le
  have hh : 0 < poly d B 1 := by
    unfold poly disc
    have hdp : 0 < d+1 := by linarith
    field_simp
    linarith
  unfold poly at hh
  unfold Lturn
  nlinarith [Real.sqrt_nonneg (disc d B)]

lemma K_turn_test (hd : 3 ≤ d) (hB : B < d+1) (hb : 1 < b) (hbb : b < B)
    (hk : K d B b ≤ 1) : 0 < disc d B ∧ K d B (Rturn d B) ≤ K d B b := by
  have hd0 : 0 < d := by linarith
  have hB0 := (zero_lt_one.trans hb).trans hbb
  have hc : B/(d+1) < 1 := (div_lt_iff₀ (by linarith : 0 < d+1)).mpr (by linarith)
  have he := K_one hd0 hB0
  have hcb := hc.trans hb
  have hl : Lturn d B < b := by
    by_contra! hn
    exact not_le.mpr (left_rise hd0 hcb hbb hn) (hk.trans_eq he.symm)
  have hp : 0 < disc d B := by
    by_contra! hn
    have eq : Lturn d B = Rturn d B := by simp [Lturn,Rturn,Real.sqrt_eq_zero_of_nonpos hn]
    have hh : K d B (B/(d+1)) < K d B b := by
      rcases lt_or_ge (B/(d+1)) (Lturn d B) with hh|hh
      · exact (left_rise hd0 hh (hl.trans hbb) le_rfl).trans (right_rise hd0 hl hbb eq.ge)
      · exact right_rise hd0 hcb hbb (eq.ge.trans hh)
    exact not_le.mpr hh (hk.trans_eq he.symm)
  refine ⟨hp,?_⟩
  rcases lt_trichotomy b (Rturn d B) with h|h|h
  · exact (mid_fall hd0 hp h (turns hd0 hB0 hp).2.2 hl.le le_rfl).le
  · rw [h]
  · exact (right_rise hd0 h hbb le_rfl).le

lemma first_spec (hd : 3 ≤ d) : ∃ b, 1 < b ∧ start d = V d b ∧ b < start d := by
  obtain ⟨b,hb,he,_⟩ := start_spec hd
  have h1 : 1 < b := hb.1.lt_of_ne (by
    intro e
    rw [← e,V,lo,small,dif_neg (lt_irrefl _)] at he
    linarith [start_lt hd])
  refine ⟨b,h1,he,?_⟩
  rw [he,V]
  exact lt_add_of_pos_right _ (mul_pos (by linarith) (lo_spec h1).1.1)

lemma first_pos (hd : 3 ≤ d) : 0 < start d := by
  obtain ⟨_,h,_,h'⟩ := first_spec hd
  linarith

lemma above_first (hd : 3 ≤ d) (hs : start d ≤ B) (he : B < d+1) :
    0 < disc d B ∧ K d B (Rturn d B) ≤ 1 ∧
    (start d < B → K d B (Rturn d B) < 1) := by
  obtain ⟨b,hb,hbe,hb'⟩ := first_spec hd
  have hbb := hb'.trans_le hs
  have hd0 : 0 < d := by linarith
  have ha : avg d B b ∈ Ioo 0 1 :=
    ⟨avg_pos hd0 hbb,(div_lt_iff₀ hd0).mpr (by linarith)⟩
  have hh := lo_spec hb
  have hf : f (lo b) = f b := by rw [← eg hh.1.1,hh.2,eg (zero_lt_one.trans hb)]
  unfold V at hbe
  have hk : K d B b ≤ 1 := by
    rw [K,div_le_iff₀ (fp ha.1),one_mul,← hf]
    exact fup.monotoneOn (Ioo_subset_Icc_self hh.1) (Ioo_subset_Icc_self ha)
      ((le_div_iff₀ hd0).mpr (by linarith))
  obtain ⟨hp,hr⟩ := K_turn_test hd he hb hbb hk
  refine ⟨hp,hr.trans hk,fun ht => hr.trans_lt ?_⟩
  rw [K,div_lt_iff₀ (fp ha.1),one_mul,← hf]
  exact fup (Ioo_subset_Icc_self hh.1) (Ioo_subset_Icc_self ha)
    ((lt_div_iff₀ hd0).mpr (by linarith))

lemma first_cap (hd : 3 ≤ d) : cap d (start d) = 1 := by
  apply le_antisymm
  · exact le_of_not_gt fun hn => (lt_irrefl _) ((start_cap hd (start_lt hd).le).mp hn)
  obtain ⟨b,hb,he,hb'⟩ := first_spec hd
  apply le_trans _ (ratio_le (show b ∈ Icc 1 (d+1) from ⟨hb.le,(hb'.trans (start_lt hd)).le⟩) _)
  have hh := lo_spec hb
  have h1 : free d (start d) b = lo b := by unfold free; rw [he,V]; ring
  rw [unclamp hb.le,h1,clip,max_eq_right hh.1.1.le,min_eq_right hh.1.2.le,
    ← eg hh.1.1,hh.2,eg (zero_lt_one.trans hb),div_self (fp (zero_lt_one.trans hb)).ne']


def lower (d B : ℝ) := max (K d B (leftEnd d B)) (K d B (Rturn d B))
def upper (d B : ℝ) := min (K d B (Lturn d B)) (cap d B)
/-- Open parameter region with both axial modes and one mode for each ordinary label. -/
def strip (d B q : ℝ) := start d < B ∧ B < d+1 ∧ lower d B < q ∧ q < upper d B

lemma strip_iff (hd : 3 ≤ d) (hB : 0 < B) :
    band d B (exp h) ∧ slack (d-1) h B ↔ strip d B (exp h) := by
  have hd0 : 0 < d := by linarith
  constructor
  · rintro ⟨⟨hp,he,ha,hr,hl⟩,hs⟩
    have hc := (slack_cap hd he.le).mp hs
    refine ⟨?_,he,max_lt ha hr,lt_min hl hc⟩
    rcases lt_or_ge 1 (exp h) with hh|hh
    · exact (start_cap hd he.le).mp (hh.trans hc)
    have ht := turns hd0 hB hp
    exact V_lt hd he.le ((turn_gt_one hd hB he hp).trans ht.2.1) ht.2.2 (hr.trans_le hh)
  · rintro ⟨hs,he,hl,hr⟩
    obtain ⟨ha,hk⟩ := max_lt_iff.mp hl
    obtain ⟨ht,hc⟩ := lt_min_iff.mp hr
    exact ⟨⟨(above_first hd hs.le he).1,he,ha,hk,ht⟩,(slack_cap hd he.le).mpr hc⟩

lemma edges (hd : 3 ≤ d) (hs : start d ≤ B) (he : B < d+1) :
    K d B (leftEnd d B) < 1 ∧ 1 < K d B (Lturn d B) := by
  have hd0 : 0 < d := by linarith
  have hd' : 0 < d+1 := by linarith
  have hB := (first_pos hd).trans_le hs
  have hp := (above_first hd hs he).1
  have ht := turns hd0 hB hp
  have hl := turn_gt_one hd hB he hp
  have hc : B/(d+1) < 1 := (div_lt_iff₀ hd').mpr (by linarith)
  have hz : leftEnd d B < B/(d+1) := max_lt (div_pos hB hd')
    ((lt_div_iff₀ hd').mpr (by linarith [mul_lt_mul_of_pos_left he hd0]))
  have hl' := hc.trans hl
  have hlB := ht.2.1.trans ht.2.2
  have hk := K_one hd0 hB
  exact ⟨(left_rise hd0 hz (hl'.trans hlB) hl'.le).trans_eq hk,
    hk.symm.trans_lt (left_rise hd0 hl' hlB le_rfl)⟩

lemma start_edges (hd : 3 ≤ d) : lower d (start d) = 1 ∧ upper d (start d) = 1 := by
  have he := start_lt hd
  obtain ⟨hl,hr⟩ := edges hd le_rfl he
  have hB := first_pos hd
  obtain ⟨hp,hk,_⟩ := above_first hd le_rfl he
  have ht := turns (by linarith : 0 < d) hB hp
  have heq := hk.eq_or_lt.resolve_right (fun h => (lt_irrefl _) (V_lt hd he.le
    ((turn_gt_one hd hB he hp).trans ht.2.1) ht.2.2 h))
  simp [lower,upper,heq,first_cap hd,max_eq_right hl.le,min_eq_right hr.le]

lemma last_edges (hd : 3 ≤ d) : lower d (d+1) = 1 ∧ upper d (d+1) = 1 := by
  have h0 : 0 < d := by linarith
  have hp : 0 < disc d (d+1) := (disc_bound h0 (by linarith)).mpr (by nlinarith)
  have hs : √(disc d (d+1)) = (d-1)/2 := by
    have he' : disc d (d+1) = ((d-1)/2)^2 := by
      unfold disc
      rw [mul_div_cancel_right₀ _ (by linarith)]
      ring
    rw [he',Real.sqrt_sq (by linarith)]
  have hl : Lturn d (d+1) = 1 := by unfold Lturn; rw [hs]; ring
  have hr : Rturn d (d+1) = d := by unfold Rturn; rw [hs]; ring
  have hh := mid_fall h0 hp (show 1 < d by linarith) (by linarith) hl.le hr.ge
  have he := K_one h0 (show 0 < d+1 by linarith)
  rw [div_self (by linarith : d+1 ≠ 0)] at he
  have ha : leftEnd d (d+1) = 1 := by simp [leftEnd]
  have hc := (start_cap hd le_rfl).mpr (start_lt hd)
  rw [he] at hh
  simp [lower,upper,ha,hr,hl,he,max_eq_left hh.le,min_eq_left hc.le]

lemma inside_edges (hd : 3 ≤ d) (hs : start d < B) (he : B < d+1) :
    lower d B < 1 ∧ 1 < upper d B := by
  have hh := edges hd hs.le he
  exact ⟨max_lt hh.1 ((above_first hd hs.le he).2.2 hs),
    lt_min hh.2 ((start_cap hd he.le).mpr hs)⟩

lemma contK {v : ℝ → ℝ} (hd : 3 ≤ d) (hv : Continuous v) (ht : v B < B) :
    ContinuousAt (fun t => K d t (v t)) B := by
  have ha : Continuous (fun t => avg d t (v t)) := (continuous_id.sub hv).div_const d
  exact (cf.comp hv).continuousAt.div (cf.comp ha).continuousAt (fp (avg_pos (by linarith) ht)).ne'

lemma contEdges (hd : 3 ≤ d) (hs : start d ≤ B) (he : B ≤ d+1) :
    ContinuousAt (lower d) B ∧ ContinuousAt (upper d) B := by
  have hB := (first_pos hd).trans_le hs
  have hd0 : 0 < d := by linarith
  have hp : 0 < disc d B := by
    rcases he.eq_or_lt with e|e
    · subst B
      exact (disc_bound hd0 (by linarith)).mpr (by nlinarith)
    · exact (above_first hd hs e).1
  have ha : leftEnd d B < B := max_lt hB (by linarith)
  have ht := turns hd0 hB hp
  have cl : Continuous (leftEnd d) := continuous_const.max (continuous_id.sub continuous_const)
  have cd : Continuous (disc d) := ((continuous_id.div_const 2).pow 2).sub
    ((continuous_const.mul continuous_id).div_const (d+1))
  have cm : Continuous (Lturn d) := (continuous_id.div_const 2).sub cd.sqrt
  have cp : Continuous (Rturn d) := (continuous_id.div_const 2).add cd.sqrt
  exact ⟨(contK hd cl ha).max (contK hd cp ht.2.2),
    (contK hd cm (ht.2.1.trans ht.2.2)).min (cap_cont d).continuousAt⟩


end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

def invTemp (d σ : ℝ) := (d+1)/(d*σ^2)
def width (d B : ℝ) := √((d+1)/(d*B))
def phase (d : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ (modes d (invTemp d p.2) (log p.1)).ncard = d+2}
/-- The two closed boundary curves, including both common endpoints. -/
def graph (d : ℝ) (q σ : ℝ) :=
  let B := invTemp d σ
  start d ≤ B ∧ B ≤ d+1 ∧ (q = lower d B ∨ q = upper d B)

variable {d : ℕ} {q σ B : ℝ}
lemma cast3 (hd : 3 ≤ d) : (3:ℝ) ≤ d := by exact_mod_cast hd
lemma castpos (hd : 3 ≤ d) : 0 < (d:ℝ) := by linarith [cast3 hd]
lemma temp_pos (hd : 3 ≤ d) (hs : 0 < σ) : 0 < invTemp d σ := by
  have := castpos hd
  unfold invTemp
  positivity
lemma width_pos (hd : 3 ≤ d) (hb : 0 < B) : 0 < width d B := by
  have := castpos hd
  unfold width
  positivity

lemma temp_width (hd : 3 ≤ d) (hb : 0 < B) : invTemp d (width d B) = B := by
  have hp := castpos hd
  have hp' : 0 < (d:ℝ)+1 := by linarith
  unfold invTemp width
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  ring
lemma width_temp (hd : 3 ≤ d) (hs : 0 < σ) : width d (invTemp d σ) = σ := by
  have hp := castpos hd
  have hp' : 0 < (d:ℝ)+1 := by linarith
  unfold width invTemp
  rw [show ((d:ℝ)+1)/(d*(((d:ℝ)+1)/(d*σ^2))) = σ^2 by field_simp; ring,Real.sqrt_sq hs.le]

theorem phase_iff (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) :
    (q,σ) ∈ phase d ↔ strip d (invTemp d σ) q := by
  have he := (count_modes (h := log q) hd (temp_pos hd hs)).2.2.trans
    (strip_iff (cast3 hd) (temp_pos hd hs))
  rw [exp_log hq] at he
  exact ⟨fun h => he.mp h.2.2,fun h => ⟨hq,hs,he.mpr h⟩⟩

lemma temp_cont (hd : 3 ≤ d) (hs : 0 < σ) :
    ContinuousAt (fun p : ℝ × ℝ => invTemp d p.2) (q,σ) := by
  have h0 := castpos hd
  exact continuousAt_const.div (continuousAt_const.mul (continuousAt_snd.pow 2))
    (show (d:ℝ)*σ^2 ≠ 0 by positivity)

lemma phase_open (hd : 3 ≤ d) : IsOpen (phase d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨q,σ⟩ hp
  have hq : 0 < q := hp.1
  have hs : 0 < σ := hp.2.1
  obtain ⟨h1,h2,h3,h4⟩ := (phase_iff hd hq hs).mp hp
  have hc := temp_cont (q := q) hd hs
  have hf : ContinuousAt Prod.fst (q,σ) := continuousAt_fst
  have hg : ContinuousAt Prod.snd (q,σ) := continuousAt_snd
  obtain ⟨hl,hu⟩ := contEdges (cast3 hd) h1.le h2.le
  have hu' : Tendsto (fun p : ℝ × ℝ => upper d (invTemp d p.2)) (𝓝 (q,σ))
      (𝓝 (upper d (invTemp d σ))) := hu.tendsto.comp hc.tendsto
  have hl' : Tendsto (fun p : ℝ × ℝ => lower d (invTemp d p.2)) (𝓝 (q,σ))
      (𝓝 (lower d (invTemp d σ))) := hl.tendsto.comp hc.tendsto
  filter_upwards [hf.eventually (lt_mem_nhds hq),hg.eventually (lt_mem_nhds hs),
    hc.eventually (Ioo_mem_nhds h1 h2), hl'.eventually_lt hf.tendsto h3,
    hf.tendsto.eventually_lt hu' h4] with p hp1 hp2 hb ha hb'
  exact (phase_iff hd hp1 hp2).mpr ⟨hb.1,hb.2,ha,hb'⟩

lemma phase_weak (hd : 3 ≤ d) (hs : 0 < σ) (hp : (q,σ) ∈ closure (phase d)) :
    start d ≤ invTemp d σ ∧ invTemp d σ ≤ (d:ℝ)+1 ∧
    lower d (invTemp d σ) ≤ q ∧ q ≤ upper d (invTemp d σ) := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hp
  let l := 𝓝[phase d] (q,σ)
  have hc := (temp_cont (q := q) hd hs).continuousWithinAt (s := phase d)
  have hf : Tendsto Prod.fst l (𝓝 q) := continuousAt_fst.continuousWithinAt
  have hh : ∀ᶠ p in l, strip d (invTemp d p.2) p.1 := by
    filter_upwards [self_mem_nhdsWithin] with p ht
    exact (phase_iff hd ht.1 ht.2.1).mp ht
  have ht : Tendsto (fun p : ℝ × ℝ => invTemp d p.2) l (𝓝 (invTemp d σ)) := hc
  have h1 := ge_of_tendsto ht (hh.mono fun _ h => h.1.le)
  have h2 := le_of_tendsto ht (hh.mono fun _ h => h.2.1.le)
  obtain ⟨hl,hu⟩ := contEdges (cast3 hd) h1 h2
  exact ⟨h1,h2,le_of_tendsto_of_tendsto (hl.tendsto.comp ht) hf (hh.mono fun _ h => h.2.2.1.le),
    le_of_tendsto_of_tendsto hf (hu.tendsto.comp ht) (hh.mono fun _ h => h.2.2.2.le)⟩


lemma closure_axis (hd : 3 ≤ d) (hs : 0 < σ)
    (ha : start d ≤ invTemp d σ) (hb : invTemp d σ ≤ (d:ℝ)+1) :
    ((1:ℝ),σ) ∈ closure (phase d) := by
  have hB := temp_pos hd hs
  have hd' := castpos hd
  have hc : ContinuousAt (fun t : ℝ => ((1:ℝ),width d t)) (invTemp d σ) :=
    continuousAt_const.prodMk (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos hd' hB).ne').sqrt
  apply mem_closure_iff_nhds.mpr
  intro s h
  have he : ∀ᶠ t in 𝓝 (invTemp d σ), ((1:ℝ),width d t) ∈ s := by
    apply hc.eventually
    simpa only [width_temp hd hs] using h
  obtain ⟨l,u,⟨hl,hu⟩,hh⟩ := he.exists_Ioo_subset
  have hlt : max l (start d) < min u ((d:ℝ)+1) :=
    max_lt (lt_min (hl.trans hu) (hl.trans_le hb))
      (lt_min (ha.trans_lt hu) (start_lt (cast3 hd)))
  obtain ⟨t,ht,ht'⟩ := exists_between hlt
  obtain ⟨hlt',hat⟩ := max_lt_iff.mp ht
  obtain ⟨htu,htb⟩ := lt_min_iff.mp ht'
  have ht0 := (first_pos (cast3 hd)).trans hat
  refine ⟨(1,width d t),hh ⟨hlt',htu⟩,(phase_iff hd zero_lt_one (width_pos hd ht0)).mpr ?_⟩
  rw [temp_width hd ht0]
  exact ⟨hat,htb,inside_edges (cast3 hd) hat htb⟩

lemma closure_graph (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ)
    (hg : graph d q σ) : (q,σ) ∈ closure (phase d) := by
  obtain ⟨ha,hb,he⟩ := hg
  have hd' := cast3 hd
  rcases ha.eq_or_lt with h|h
  · have h1 : q = 1 := he.elim (fun e => by rw [e,← h,(start_edges hd').1])
      (fun e => by rw [e,← h,(start_edges hd').2])
    rw [h1]
    exact closure_axis hd hs ha hb
  rcases hb.eq_or_lt with h'|h'
  · have h1 : q = 1 := he.elim (fun e => by rw [e,h',(last_edges hd').1])
      (fun e => by rw [e,h',(last_edges hd').2])
    rw [h1]
    exact closure_axis hd hs ha hb
  obtain ⟨hl,hu⟩ := inside_edges hd' h h'
  apply mem_closure_iff_nhds.mpr
  intro s hmem
  have hc : ContinuousAt (fun t : ℝ => (t,σ)) q := continuousAt_id.prodMk continuousAt_const
  have he' : ∀ᶠ t in 𝓝 q, (t,σ) ∈ s := hc.eventually hmem
  obtain ⟨a,b,⟨ha',hb'⟩,hh⟩ := he'.exists_Ioo_subset
  rcases he with e|e
  · obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hb' (e.trans_lt hl))
    have htb := (lt_min_iff.mp ht').1
    have ht1 := (lt_min_iff.mp ht').2
    exact ⟨(t,σ),hh ⟨ha'.trans ht,htb⟩,(phase_iff hd (hq.trans ht) hs).mpr
      ⟨h,h',e.symm.trans_lt ht,ht1.trans hu⟩⟩
  · obtain ⟨t,ht,ht'⟩ := exists_between (max_lt ha' (hu.trans_eq e.symm))
    have hat := (max_lt_iff.mp ht).1
    have ht1 := (max_lt_iff.mp ht).2
    exact ⟨(t,σ),hh ⟨hat,ht'.trans hb'⟩,(phase_iff hd (zero_lt_one.trans ht1) hs).mpr
      ⟨h,h',hl.trans ht1,ht'.trans_eq e⟩⟩

theorem frontier_modes (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) :
    (q,σ) ∈ frontier (phase d) ↔ graph d q σ := by
  rw [frontier,(phase_open hd).interior_eq]
  constructor
  · rintro ⟨hp,hn⟩
    obtain ⟨ha,hb,hl,hu⟩ := phase_weak hd hs hp
    refine ⟨ha,hb,?_⟩
    rcases hl.eq_or_lt with e|e
    · exact Or.inl e.symm
    rcases hu.eq_or_lt with f|f
    · exact Or.inr f
    exfalso
    apply hn
    apply (phase_iff hd hq hs).mpr
    have he := e.trans f
    have h1 := start_edges (cast3 hd)
    have h2 := last_edges (cast3 hd)
    exact ⟨ha.lt_of_ne (by intro heq; rw [← heq,h1.1,h1.2] at he; exact lt_irrefl _ he),
      hb.lt_of_ne (by intro heq; rw [heq,h2.1,h2.2] at he; exact lt_irrefl _ he),e,f⟩
  · intro hg
    refine ⟨closure_graph hd hq hs hg,fun hp => ?_⟩
    obtain ⟨_,_,hl,hu⟩ := (phase_iff hd hq hs).mp hp
    exact hg.2.2.elim hl.ne' hu.ne


end Modes
end
noncomputable section
open Real Set Filter Topology
namespace Modes
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {d : ℕ} {q σ B : ℝ}
/-- Squared distance in the unit-circumradius simplex, using affine coordinates x/B. -/
def distSq (B : ℝ) (x : Label d → ℝ) (i : Label d) :=
  ((d:ℝ)+1)/d * ∑ j, (x j/B - if j = i then 1 else 0)^2

def gaussian (d : ℕ) (q σ : ℝ) (x : Label d → ℝ) :=
  ∑ i, (match i with | none => q | some _ => 1) *
    exp (-(distSq (invTemp d σ) x i)/(2*σ^2))

lemma dist_expand (_hB : 0 < B) (x : Label d → ℝ) (i : Label d) :
    distSq B x i = ((d:ℝ)+1)/d * ((∑ j, (x j)^2)/B^2 - 2*x i/B + 1) := by
  have he (j : Label d) : (x j/B - if j = i then 1 else 0)^2 =
      (x j)^2/B^2 - (if j = i then 2*x i/B else 0) + (if j = i then 1 else 0) := by
    split
    · subst j; ring
    · ring
  unfold distSq
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← sumDiv]
  simp

lemma gaussian_eq (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) (x : Label d → ℝ) :
    gaussian d q σ x = exp (-(invTemp d σ)/2) *
      density (invTemp d σ) (wt d (log q)) x := by
  let B := invTemp d σ
  have hB : 0 < B := temp_pos hd hs
  have hd0 := castpos hd
  have he : ((d:ℝ)+1)/d = B * σ^2 := by unfold B invTemp; field_simp; ring
  unfold gaussian density Z
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  have hw (i : Label d) : (match i with | none => q | some _ => 1) = exp (wt d (log q) i) := by
    cases i <;> simp [wt,exp_log hq]
  intro i _
  rw [hw i,dist_expand hB,he,← exp_add,← exp_add,← exp_add]
  congr 1
  change wt d (log q) i + -(B * σ^2 * ((∑ j, (x j)^2)/B^2 - 2*x i/B + 1))/(2*σ^2) =
    -B/2 + (-(∑ j, (x j)^2)/(2*B) + (wt d (log q) i + x i))
  field_simp
  ring

def gaussianPeaks (d : ℕ) (q σ : ℝ) :=
  {x | x ∈ plane (invTemp d σ) ∧ IsLocalMaxOn (gaussian d q σ) (plane (invTemp d σ)) x}

lemma gaussian_peaks (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) :
    gaussianPeaks d q σ = modes d (invTemp d σ) (log q) := by
  ext x
  apply and_congr_right
  intro _
  unfold IsLocalMaxOn IsMaxFilter
  simp_rw [gaussian_eq hd hq hs,mul_le_mul_iff_of_pos_left (exp_pos _)]

def physical (d : ℕ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ (gaussianPeaks d p.1 p.2).ncard = d+2}

/-- Sharp bound and exact criterion for a homoscedastic simplex mixture in affine coordinates. -/
theorem simplex_modes (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) :
    (gaussianPeaks d q σ).Finite ∧ (gaussianPeaks d q σ).ncard ≤ d+2 ∧
    ((gaussianPeaks d q σ).ncard = d+2 ↔ strip d (invTemp d σ) q) := by
  rw [gaussian_peaks hd hq hs]
  obtain ⟨h1,h2,h3⟩ := count_modes (h := log q) hd (temp_pos hd hs)
  have h4 := h3.trans (strip_iff (cast3 hd) (temp_pos hd hs))
  rw [exp_log hq] at h4
  exact ⟨h1,h2,h4⟩

/-- Topological boundary in the weight and bandwidth plane at positive parameters. -/
theorem simplex_boundary (hd : 3 ≤ d) (hq : 0 < q) (hs : 0 < σ) :
    (q,σ) ∈ frontier (physical d) ↔ graph d q σ := by
  have he : physical d = phase d := by
    ext p
    constructor
    · rintro ⟨h1,h2,h3⟩
      rw [gaussian_peaks hd h1 h2] at h3
      exact ⟨h1,h2,h3⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h1,h2,by rwa [gaussian_peaks hd h1 h2]⟩
  rw [he,frontier_modes hd hq hs]

#print axioms simplex_modes
#print axioms simplex_boundary


end Modes
end

