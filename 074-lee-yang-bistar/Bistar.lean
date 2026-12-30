import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.LinearCombination

noncomputable section
open Real Set
namespace Bistar

structure Model where
  c : ℝ
  q : ℝ
  hc : 0 < c
  hq : 0 < q
  small : q < 1

namespace Model
variable (m : Model)

def phase (t : ℝ) := arctan (m.c * tan t)
def cap := arccos (-m.q)
def F (n d t : ℝ) := cos (2*t + n*m.phase t) + m.q*cos (d*m.phase t)
def G (r x : ℝ) := cos x + m.q*cos (r*x)

theorem cap_pos : 0 < m.cap := arccos_pos.mpr (by linarith [m.hq])
theorem cap_lt : m.cap < π := by
  rw [cap, arccos_neg]
  linarith [arccos_pos.mpr m.small]

theorem at_cap : cos m.cap = -m.q :=
  cos_arccos (by linarith [m.small]) (by linarith [m.hq])

@[simp] theorem phase_zero : m.phase 0 = 0 := by simp [phase]
theorem phase_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y < π/2) (h : x < y) :
    m.phase x < m.phase y :=
  arctan_strictMono (mul_lt_mul_of_pos_left
    (tan_lt_tan_of_nonneg_of_lt_pi_div_two hx hy h) m.hc)

theorem phase_pos {t : ℝ} (h : 0 < t) (ht : t < π/2) : 0 < m.phase t := by
  simpa using m.phase_lt le_rfl ht h

theorem phase_nn {t : ℝ} (h : 0 ≤ t) (ht : t < π/2) : 0 ≤ m.phase t := by
  rcases h.eq_or_lt with e|e
  · simp [← e]
  exact (m.phase_pos e ht).le

theorem phase_cont {b : ℝ} (hb : b < π/2) : ContinuousOn m.phase (Icc 0 b) := by
  apply continuous_arctan.comp_continuousOn
  exact continuousOn_const.mul (continuousOn_tan_Ioo.mono
    (fun t ht => ⟨by linarith [ht.1, pi_pos], ht.2.trans_lt hb⟩))

structure Root (n d t : ℝ) : Prop where
  pos : 0 < t
  bound : 2*t + n*m.phase t ≤ m.cap
  short : t < π/2
  eqn : m.F n d t = 0

variable {n d e t z : ℝ}

theorem root_exists (hd : 0 ≤ d) (hn : d ≤ n) : ∃ t, m.Root n d t := by
  have hN := hd.trans hn
  have hb : m.cap/2 < π/2 := by linarith [m.cap_lt]
  have hp : 0 ≤ m.cap/2 := by linarith [m.cap_pos]
  let A := fun x => 2*x + n*m.phase x
  have ha : ContinuousOn A (Icc 0 (m.cap/2)) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul (m.phase_cont hb))
  obtain ⟨T,hT,he⟩ := intermediate_value_Icc hp ha (show m.cap ∈ Icc (A 0) (A (m.cap/2)) from
    ⟨by simpa [A] using m.cap_pos.le, by
      dsimp [A]
      linarith [mul_nonneg hN (m.phase_nn hp hb)]⟩)
  have hT' := hT.2.trans_lt hb
  have hf : ContinuousOn (m.F n d) (Icc 0 T) :=
    (continuous_cos.comp_continuousOn (ha.mono (Icc_subset_Icc_right hT.2))).add
      (continuousOn_const.mul (continuous_cos.comp_continuousOn
        (continuousOn_const.mul (m.phase_cont hT'))))
  have h0 : 0 < m.F n d 0 := by simpa [F] using add_pos one_pos m.hq
  have h1 : m.F n d T ≤ 0 := by
    change cos (A T) + _ ≤ 0
    rw [he, m.at_cap]
    linarith [mul_le_mul_of_nonneg_left (cos_le_one (d*m.phase T)) m.hq.le]
  obtain ⟨x,hx,hf'⟩ := intermediate_value_Icc' hT.1 hf (show 0 ∈ Icc _ _ from ⟨h1,h0.le⟩)
  have hl : m.phase x ≤ m.phase T := by
    rcases hx.2.eq_or_lt with eq|lt
    · rw [eq]
    exact (m.phase_lt hx.1 hT' lt).le
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 (fun eq => h0.ne' (eq.symm ▸ hf')), ?_, hx.2.trans_lt hT', hf'⟩⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hl hN)).trans he.le

theorem before (hd : 0 ≤ d) (hn : d ≤ n) (ht : m.Root n d t)
    (hz : 0 ≤ z) (h : z < t) : 0 < m.F n d z := by
  have hp := m.phase_lt hz ht.short h
  have hn' := hd.trans hn
  have hz' := m.phase_nn hz (h.trans ht.short)
  have hb := ht.bound.trans m.cap_lt.le
  have ha := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 2*z+n*m.phase z by positivity)
    hb (add_lt_add_of_lt_of_le (show 2*z < 2*t by linarith) (mul_le_mul_of_nonneg_left hp.le hn'))
  have hD := mul_le_mul_of_nonneg_right hn (m.phase_pos ht.pos ht.short).le
  have hc := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hd hz')
    (show d*m.phase t ≤ π by linarith [ht.pos]) (mul_le_mul_of_nonneg_left hp.le hd)
  exact ht.eqn ▸ (show m.F n d t < m.F n d z from
    add_lt_add_of_lt_of_le ha (mul_le_mul_of_nonneg_left hc m.hq.le))

theorem earlier (hd : 0 ≤ d) (hne : e ≤ n) (h : d < e)
    (ht : m.Root n d t) (hz : m.Root n e z) : z < t := by
  have hp := m.phase_pos ht.pos ht.short
  have hb : e*m.phase t ≤ π := by
    linarith [mul_le_mul_of_nonneg_right hne hp.le, ht.pos, ht.bound, m.cap_lt]
  have hl : m.F n e t < m.F n d t :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      (cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hd hp.le) hb
        (mul_lt_mul_of_pos_right h hp)) m.hq)
  rw [ht.eqn] at hl
  rcases lt_trichotomy z t with a|a|a
  · exact a
  · exact False.elim (hl.ne (a ▸ hz.eqn))
  exact False.elim (hl.asymm (m.before (hd.trans h.le) hne hz ht.pos.le a))

end Model
end Bistar
end

noncomputable section
open Real Set Filter Topology
namespace Bistar.Model
variable (m : Model)

structure LimitRoot (u X : ℝ) : Prop where
  pos : 0 < X
  bound : X ≤ m.cap
  eqn : m.G u X = 0

theorem limit_exists (u : ℝ) : ∃ X, m.LimitRoot u X := by
  have hf : ContinuousOn (m.G u) (Icc 0 m.cap) := by unfold G; fun_prop
  have h : m.G u m.cap ≤ 0 := by
    rw [G, m.at_cap]
    linarith [mul_le_mul_of_nonneg_left (cos_le_one (u*m.cap)) m.hq.le]
  have p : 0 < m.G u 0 := by simpa [G] using add_pos one_pos m.hq
  obtain ⟨X,hX,e⟩ := intermediate_value_Icc' m.cap_pos.le hf
    (show 0 ∈ Icc _ _ from ⟨h,p.le⟩)
  exact ⟨X,lt_of_le_of_ne hX.1 (by rintro rfl; exact p.ne' e),hX.2,e⟩

theorem anti {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    StrictAntiOn (m.G u) (Icc 0 m.cap) := by
  intro x hx y hy h
  have hb := hy.2.trans m.cap_lt.le
  exact add_lt_add_of_lt_of_le (cos_lt_cos_of_nonneg_of_le_pi hx.1 hb h)
    (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg hu.1 hx.1) ((mul_le_of_le_one_left hy.1 hu.2).trans hb)
      (mul_le_mul_of_nonneg_left h.le hu.1)) m.hq.le)

def speed (x : ℝ) := (1 / (1 + (m.c*tan x)^2)) * (m.c*(1 / cos x^2))

theorem speed_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => m.speed (x i)) atTop (𝓝 m.c) := by
  have h : ContinuousAt m.speed 0 := by
    have ht : ContinuousAt tan 0 := (hasDerivAt_tan (by simp : cos 0 ≠ 0)).continuousAt
    unfold speed
    fun_prop (disch := simp)
  simpa [Function.comp_def, speed] using h.tendsto.comp hx

theorem secant {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i)
    (hb : ∀ i, b i < π/2) (h : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun i => (m.phase (b i)-m.phase (a i))/(b i-a i)) atTop (𝓝 m.c) := by
  have aux (i : ℕ) : ∃ x ∈ Ioo (a i) (b i),
      m.speed x = (m.phase (b i)-m.phase (a i))/(b i-a i) := by
    apply exists_hasDerivAt_eq_slope m.phase m.speed (hab i)
      ((m.phase_cont (hb i)).mono (Icc_subset_Icc_left (ha i)))
    intro x hx
    have hp : 0 < cos x := cos_pos_of_mem_Ioo
      ⟨by linarith [ha i,hx.1,pi_pos],hx.2.trans (hb i)⟩
    exact (hasDerivAt_arctan _).comp x ((hasDerivAt_tan hp.ne').const_mul m.c)
  choose x hx he using aux
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun i => (ha i).trans (hx i).1.le) (fun i => (hx i).2.le)
  exact (m.speed_limit ht).congr' (Eventually.of_forall he)

variable {m} {N r t : ℕ → ℝ} {u X : ℝ}

structure Series (m : Model) (N r t : ℕ → ℝ) (u : ℝ) : Prop where
  hn : ∀ i, 0 < N i
  large : Tendsto N atTop atTop
  hr : ∀ i, r i ∈ Icc (0:ℝ) 1
  ratio : Tendsto r atTop (𝓝 u)
  root : ∀ i, m.Root (N i) (r i*N i) (t i)

namespace Series
variable (h : m.Series N r t u)
include h

theorem unit : u ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto h.ratio (Eventually.of_forall h.hr)

theorem vanishes : Tendsto t atTop (𝓝 0) := by
  have hs := (tendsto_const_nhds (x := m.cap)).div_atTop h.large
  have hp : Tendsto (fun i => m.phase (t i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun i => m.phase_nn (h.root i).pos.le (h.root i).short) ?_
    intro i
    apply (le_div_iff₀ (h.hn i)).mpr
    nlinarith [(h.root i).bound,(h.root i).pos]
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall fun i => ha.trans (h.root i).pos
  intro b hb
  by_cases he : b < π/2
  · filter_upwards [hp.eventually (gt_mem_nhds (m.phase_pos hb he))] with i hi
    by_contra! hf
    rcases hf.eq_or_lt with e|e
    · exact hi.ne (congrArg m.phase e.symm)
    exact not_le_of_gt hi (m.phase_lt hb.le (h.root i).short e).le
  exact Eventually.of_forall fun i => (h.root i).short.trans_le (le_of_not_gt he)


theorem scaled (H : m.LimitRoot u X) :
    Tendsto (fun i => N i*m.phase (t i)) atTop (𝓝 X) := by
  let W := fun i => N i*m.phase (t i)
  have hw (i) : 0 ≤ W i :=
    mul_nonneg (h.hn i).le (m.phase_nn (h.root i).pos.le (h.root i).short)
  have hb (i) : 2*t i + W i ≤ π := (h.root i).bound.trans m.cap_lt.le
  let f := fun i x => cos (2*t i + x) + m.q*cos (r i*x)
  have hz (i) : f i (W i) = 0 := by
    simpa [f,W,F,mul_assoc] using (h.root i).eqn
  have hf (x : ℝ) : Tendsto (fun i => f i x) atTop (𝓝 (m.G u x)) := by
    have hv := ((tendsto_const_nhds (x := (2:ℝ))).mul h.vanishes).add
      (tendsto_const_nhds (x := x))
    simpa [G,f,Function.comp_def] using ((continuous_cos.tendsto _).comp hv).add
      (((continuous_cos.tendsto _).comp (h.ratio.mul_const x)).const_mul m.q)
  have cmp (i : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hB : 2*t i + b ≤ π) :
      f i b ≤ f i a := by
    have p := (h.root i).pos
    have hb' := (mul_le_of_le_one_left (ha.trans hab) (h.hr i).2)
    exact add_le_add (cos_le_cos_of_nonneg_of_le_pi (by linarith) hB (by linarith))
      (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
        (mul_nonneg (h.hr i).1 ha) (by linarith)
        (mul_le_mul_of_nonneg_left hab (h.hr i).1)) m.hq.le)
  have hX : X ∈ Icc 0 m.cap := ⟨H.pos.le,H.bound⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hn : a < 0
    · exact Eventually.of_forall fun i => hn.trans_le (hw i)
    have hn' := le_of_not_gt hn
    have hp := m.anti h.unit ⟨hn',ha.le.trans H.bound⟩ hX ha
    rw [H.eqn] at hp
    have hπ : Tendsto (fun i => 2*t i+a) atTop (𝓝 a) := by
      simpa using (h.vanishes.const_mul 2).add_const a
    filter_upwards [(hf a).eventually (lt_mem_nhds hp),
      hπ.eventually (gt_mem_nhds (ha.trans_le (H.bound.trans m.cap_lt.le)))] with i hi hi'
    exact lt_of_not_ge fun he => not_le_of_gt hi ((cmp i _ _ (hw i) he hi'.le).trans (hz i).le)
  · intro b hb'
    by_cases hn : m.cap < b
    · exact Eventually.of_forall fun i => show W i < b by
        have hv : 2*t i + W i ≤ m.cap := (h.root i).bound
        linarith [(h.root i).pos]
    have hp := m.anti h.unit hX ⟨H.pos.le.trans hb'.le,le_of_not_gt hn⟩ hb'
    rw [H.eqn] at hp
    filter_upwards [(hf b).eventually (gt_mem_nhds hp)] with i hi
    exact lt_of_not_ge fun he => not_le_of_gt hi ((hz i).ge.trans
      (cmp i _ _ (H.pos.le.trans hb'.le) he (hb i)))

theorem field_limit (H : m.LimitRoot u X) :
    Tendsto (fun i => N i*t i) atTop (𝓝 (X/m.c)) := by
  have hs : Tendsto (fun i => m.phase (t i)/t i) atTop (𝓝 m.c) := by
    simpa using m.secant (a := fun _ => 0) (fun _ => le_rfl)
      (fun i => (h.root i).pos) (fun i => (h.root i).short) h.vanishes
  apply ((h.scaled H).div hs m.hc.ne').congr'
  exact Eventually.of_forall fun i => by
    have ht := (h.root i).pos.ne'
    have hp := (m.phase_pos (h.root i).pos (h.root i).short).ne'
    field_simp
    ring

end Series
end Bistar.Model
end

noncomputable section
open Real Set Filter Topology
namespace Bistar
def sc := dslope sin (0:ℝ)
theorem sc_cont : Continuous sc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr (differentiableAt_sin)
  exact (continuousAt_dslope_of_ne h).mpr continuous_sin.continuousAt

@[simp] theorem sc_zero : sc 0 = 1 := by
  rw [sc,dslope_same,(hasDerivAt_sin 0).deriv, cos_zero]

theorem sc_mul (x : ℝ) : x * sc x = sin x := by
  by_cases h : x = 0
  · simp [h]
  rw [sc,dslope_of_ne _ h,slope_def_field,sin_zero,sub_zero,sub_zero]
  field_simp

theorem sc_pos {x : ℝ} (h : -π < x) (h' : x < π) : 0 < sc x := by
  rcases lt_trichotomy x 0 with e|e|e
  · have hp := sin_pos_of_pos_of_lt_pi (neg_pos.mpr e) (by linarith)
    rw [sin_neg, ← sc_mul x] at hp
    exact pos_of_mul_pos_right (show 0 < -x * sc x by linarith) (neg_pos.mpr e).le
  · simp [e]
  exact pos_of_mul_pos_right (by rw [sc_mul]; exact sin_pos_of_pos_of_lt_pi e h') e.le

def D (x y : ℝ) := sin ((x+y)/2) * sc ((x-y)/2)
def P (q r s V : ℝ) :=
  q * V^2 / 2 * sc ((s+r)*V/2) * sc ((s-r)*V/2)
def Q (q r h p A C W V : ℝ) :=
  (h+p)*D A C + q*r*p*D (r*W) (r*V)

theorem cos_diff (x y : ℝ) : cos y - cos x = (x-y)*D x y := by
  rw [← neg_sub, cos_sub_cos, ← sc_mul ((x-y)/2), D]
  ring

theorem transfer (q r s V : ℝ) :
    q*(cos (r*V)-cos (s*V)) = (s^2-r^2)*P q r s V := by
  rw [cos_diff,D,← sc_mul ((s*V+r*V)/2), ← add_mul, ← sub_mul,P]
  ring

namespace Model
variable {m : Model} {u v X Y : ℝ}

theorem positive (H : m.LimitRoot u X) (L : m.LimitRoot v Y)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < P m.q u v Y ∧ 0 < Q m.q u 0 m.c X Y X Y := by
  have hx := H.bound.trans_lt m.cap_lt
  have hy := L.bound.trans_lt m.cap_lt
  have px := H.pos
  have py := L.pos
  have hq := m.hq
  have hc := m.hc
  have a := mul_nonneg hu.1 px.le
  have b := mul_nonneg hu.1 py.le
  have c := mul_nonneg hv.1 py.le
  have a' := mul_le_of_le_one_left px.le hu.2
  have b' := mul_le_of_le_one_left py.le hu.2
  have c' := mul_le_of_le_one_left py.le hv.2
  constructor
  · unfold P
    have h1 : 0 < sc ((v+u)*Y/2) := sc_pos (by rw [add_mul]; linarith)
      (by rw [add_mul]; linarith)
    have h2 : 0 < sc ((v-u)*Y/2) := sc_pos (by rw [sub_mul]; linarith)
      (by rw [sub_mul]; linarith)
    positivity
  have h1 : 0 < D X Y := mul_pos
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (sc_pos (by linarith) (by linarith))
  have h2 : 0 ≤ D (u*X) (u*Y) := mul_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (sc_pos (by linarith) (by linarith)).le
  have := hu.1
  unfold Q
  positivity


theorem identity {n r s t z : ℝ} (ht : m.Root n (r*n) t)
    (hz : m.Root n (s*n) z) (hn : 0 < n) (hlt : z < t) :
    let W := n*m.phase t
    let V := n*m.phase z
    let p := (m.phase t-m.phase z)/(t-z)
    n*(t-z)*Q m.q r (2/n) p (2*t+W) (2*z+V) W V =
      (s^2-r^2)*P m.q r s V := by
  intro W V p
  have hw : W-V = n*(t-z)*p := by
    unfold W V p
    have := sub_ne_zero.mpr hlt.ne'
    field_simp
    ring
  have ha : 2*t+W-(2*z+V) = n*(t-z)*(2/n+p) := by
    rw [mul_add]
    have h : n*(t-z)*(2/n) = 2*(t-z) := by field_simp; ring
    rw [h, ← hw]
    ring
  have e1 : cos (2*t+W) + m.q*cos (r*W) = 0 := by
    simpa [F,W,mul_assoc] using ht.eqn
  have e2 : cos (2*z+V) + m.q*cos (s*V) = 0 := by
    simpa [F,V,mul_assoc] using hz.eqn
  have a := cos_diff (2*t+W) (2*z+V)
  rw [ha] at a
  have b := cos_diff (r*W) (r*V)
  rw [← mul_sub,hw] at b
  rw [← transfer,Q]
  linear_combination e2 - e1 - a - m.q*b

theorem gap {N r s t z : ℕ → ℝ}
    (h : m.Series N r t u) (k : m.Series N s z v)
    (H : m.LimitRoot u X) (L : m.LimitRoot v Y)
    (lt : ∀ i, r i < s i) :
    let R := P m.q u v Y / Q m.q u 0 m.c X Y X Y
    0 < R ∧ Tendsto (fun i => N i*(t i-z i)/(s i^2-r i^2)) atTop (𝓝 R) := by
  intro R
  have good := positive H L h.unit k.unit
  refine ⟨div_pos good.1 good.2, ?_⟩
  let W := fun i => N i*m.phase (t i)
  let V := fun i => N i*m.phase (z i)
  let p := fun i => (m.phase (t i)-m.phase (z i))/(t i-z i)
  let B := fun i => Q m.q (r i) (2/N i) (p i) (2*t i+W i) (2*z i+V i) (W i) (V i)
  have hlt (i) : z i < t i := m.earlier (mul_nonneg (h.hr i).1 (h.hn i).le)
    (mul_le_of_le_one_left (h.hn i).le (k.hr i).2)
    (mul_lt_mul_of_pos_right (lt i) (h.hn i)) (h.root i) (k.root i)
  have hp : Tendsto p atTop (𝓝 m.c) := m.secant (fun i => (k.root i).pos.le)
    hlt (fun i => (h.root i).short) h.vanishes
  have hn : Tendsto (fun i => 2/N i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h.large
  have hw : Tendsto W atTop (𝓝 X) := h.scaled H
  have hv : Tendsto V atTop (𝓝 Y) := k.scaled L
  have ha : Tendsto (fun i => 2*t i + W i) atTop (𝓝 X) := by
    simpa using (h.vanishes.const_mul 2).add hw
  have hc : Tendsto (fun i => 2*z i + V i) atTop (𝓝 Y) := by
    simpa using (k.vanishes.const_mul 2).add hv
  have hd {a b : ℕ → ℝ} {x y : ℝ} (a' : Tendsto a atTop (𝓝 x))
      (b' : Tendsto b atTop (𝓝 y)) :
      Tendsto (fun i => D (a i) (b i)) atTop (𝓝 (D x y)) :=
    ((continuous_sin.tendsto _).comp ((a'.add b').div_const 2)).mul
      ((sc_cont.tendsto _).comp ((a'.sub b').div_const 2))
  have hb : Tendsto B atTop (𝓝 (Q m.q u 0 m.c X Y X Y)) :=
    ((hn.add hp).mul (hd ha hc)).add (((h.ratio.const_mul m.q).mul hp).mul
      (hd (h.ratio.mul hw) (h.ratio.mul hv)))
  have hP : Tendsto (fun i => P m.q (r i) (s i) (V i)) atTop (𝓝 (P m.q u v Y)) :=
    ((((hv.pow 2).const_mul m.q).div_const 2).mul
      ((sc_cont.tendsto _).comp (((k.ratio.add h.ratio).mul hv).div_const 2))).mul
      ((sc_cont.tendsto _).comp (((k.ratio.sub h.ratio).mul hv).div_const 2))
  apply (hP.div hb good.2.ne').congr'
  filter_upwards [hb.eventually (lt_mem_nhds good.2)] with i hi
  have hs : 0 < s i^2-r i^2 := by nlinarith [lt i,(h.hr i).1]
  change P m.q (r i) (s i) (V i) / B i = _
  apply (div_eq_div_iff hi.ne' hs.ne').mpr
  rw [mul_comm (P _ _ _ _)]
  exact (identity (h.root i) (k.root i) (h.hn i) (hlt i)).symm

end Model
end Bistar
end
noncomputable section
open Real Set
namespace Bistar

/-- With the first hub fixed up, an aligned leaf contributes field step t
at an up hub and -t at a down hub. Each call sums both alignments. -/
def leaves (J t : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | a+1 => fun x => exp J * leaves J t f a (x+t) + exp (-J) * leaves J t f a (x-t)

/-- Global reversal pairs the two complex field factors into twice a cosine. -/
def partition (J K : ℝ) (a b : ℕ) (t : ℝ) :=
  2 * (exp K * leaves J t (leaves J t cos b) a (2*t) +
       exp (-K) * leaves J t (leaves J (-t) cos b) a 0)

def coeff (J : ℝ) := (exp J - exp (-J))/(exp J + exp (-J))
def model {J K : ℝ} (hJ : 0 < J) (hK : 0 < K) : Model where
  c := coeff J
  q := exp (-K)/exp K
  hc := div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by positivity)
  hq := by positivity
  small := (div_lt_one (exp_pos K)).mpr (exp_lt_exp.mpr (by linarith))

def factor (J t w : ℝ) := (exp J + exp (-J))*cos t/cos w

theorem step {J t w : ℝ} (ht : cos t ≠ 0) (hw : cos w ≠ 0)
    (he : tan w = coeff J * tan t) (x : ℝ) :
    exp J * cos (x+t) + exp (-J) * cos (x-t) = factor J t w * cos (x+w) := by
  rw [coeff,tan_eq_sin_div_cos,tan_eq_sin_div_cos] at he
  have hp : 0 < exp J + exp (-J) := by positivity
  field_simp at he
  rw [cos_add,cos_sub,cos_add,factor]
  field_simp
  linear_combination sin x * he

theorem sum_leaves {J t w : ℝ} (ht : cos t ≠ 0) (hw : cos w ≠ 0)
    (he : tan w = coeff J * tan t) (a : ℕ) (u C x : ℝ) :
    leaves J t (fun y => C*cos (y+u)) a x =
      factor J t w ^ a * C * cos (x+a*w+u) := by
  induction a generalizing x with
  | zero => simp [leaves]
  | succ a ih =>
    simp only [leaves,ih,pow_succ,Nat.cast_succ]
    rw [show x+t+a*w+u = x+a*w+u+t by ring,
        show x-t+a*w+u = x+a*w+u-t by ring,
        show x+((a:ℝ)+1)*w+u = x+a*w+u+w by ring]
    linear_combination (factor J t w ^ a * C) * step ht hw he (x+a*w+u)

theorem simple_sum {J t w : ℝ} (ht : cos t ≠ 0) (hw : cos w ≠ 0)
    (he : tan w = coeff J * tan t) (b : ℕ) :
    leaves J t cos b = fun x => factor J t w ^ b * cos (x+b*w) := by
  funext x
  simpa using sum_leaves ht hw he b 0 1 x

def total (a b : ℕ) : ℝ := (a:ℝ)+b
def diff (a b : ℕ) : ℝ := |(a:ℝ)-b|

theorem feasible (a b : ℕ) : diff a b ∈ Icc 0 (total a b) := by
  unfold total diff
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a],
    by linarith [Nat.cast_nonneg (α := ℝ) b]⟩⟩

variable {J K : ℝ} (hJ : 0 < J) (hK : 0 < K)
include hJ hK

theorem reduction (a b : ℕ) {t : ℝ} (ht : 0 ≤ t) (hs : t < π/2) :
    partition J K a b t = 0 ↔ (model hJ hK).F (total a b) (diff a b) t = 0 := by
  let m := model hJ hK
  let w := m.phase t
  have hw : 0 < cos w := cos_arctan_pos _
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hs⟩
  have he : tan w = coeff J * tan t := tan_arctan _
  have hn : tan (-w) = coeff J * tan (-t) := by rw [tan_neg,tan_neg,he,mul_neg]
  have hc' : cos (-t) ≠ 0 := by rw [cos_neg]; exact hc.ne'
  have hw' : cos (-w) ≠ 0 := by rw [cos_neg]; exact hw.ne'
  have hp : 0 < factor J t w := div_pos (mul_pos (by positivity) hc) hw
  have eq : partition J K a b t =
      (2*exp K*factor J t w^a*factor J t w^b) * m.F (total a b) (diff a b) t := by
    rw [partition,simple_sum hc.ne' hw.ne' he,simple_sum hc' hw' hn,
        sum_leaves hc.ne' hw.ne' he,sum_leaves hc.ne' hw.ne' he]
    have hf : factor J (-t) (-w) = factor J t w := by simp [factor]
    have hd : cos (diff a b*w) = cos (((a:ℝ)-b)*w) := by
      unfold diff
      rcases le_total 0 ((a:ℝ)-b) with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,neg_mul,cos_neg]
    rw [hf,Model.F]
    change _ = _ * (cos (2*t + total a b*w) + (exp (-K)/exp K)*cos (diff a b*w))
    rw [hd,total,add_mul,sub_mul,show 2*t+(a:ℝ)*w+b*w = 2*t+(a*w+b*w) by ring,
      show 0+(a:ℝ)*w+b*(-w) = a*w-b*w by ring]
    field_simp
    ring
  rw [eq,mul_eq_zero,or_iff_right (by positivity : 2*exp K*factor J t w^a*factor J t w^b ≠ 0)]

def First (J K : ℝ) (a b : ℕ) (t : ℝ) :=
  0 < t ∧ partition J K a b t = 0 ∧ ∀ z, 0 < z → z < t → partition J K a b z ≠ 0

theorem first_iff (a b : ℕ) (t : ℝ) :
    First J K a b t ↔ (model hJ hK).Root (total a b) (diff a b) t := by
  have aux (x : ℝ) (h : (model hJ hK).Root (total a b) (diff a b) x) :
      First J K a b x := by
    refine ⟨h.pos,(reduction hJ hK a b h.pos.le h.short).mpr h.eqn,?_⟩
    intro z hz hzx he
    exact ((model hJ hK).before (feasible a b).1 (feasible a b).2 h hz.le hzx).ne'
      ((reduction hJ hK a b hz.le (hzx.trans h.short)).mp he)
  refine ⟨?_,aux t⟩
  intro h
  obtain ⟨x,hx⟩ := (model hJ hK).root_exists (feasible a b).1 (feasible a b).2
  rcases lt_trichotomy x t with lt|eq|gt
  · exact False.elim (h.2.2 x hx.pos lt (aux x hx).2.1)
  · exact eq ▸ hx
  exact False.elim ((aux x hx).2.2 t h.1 gt h.2.1)

theorem existence (a b : ℕ) : ∃ t, First J K a b t := by
  obtain ⟨t,ht⟩ := (model hJ hK).root_exists (feasible a b).1 (feasible a b).2
  exact ⟨t,(first_iff hJ hK a b t).mpr ht⟩

theorem ordering {a b c d : ℕ} {t z : ℝ} (hn : total a b = total c d)
    (ht : First J K a b t) (hz : First J K c d z) :
    (z < t ↔ diff a b < diff c d) ∧ (t = z ↔ diff a b = diff c d) := by
  have h := (first_iff hJ hK a b t).mp ht
  have k := (first_iff hJ hK c d z).mp hz
  have f := feasible a b
  have g := feasible c d
  rw [hn] at h f
  have l := fun e => (model hJ hK).earlier f.1 g.2 e h k
  have r := fun e => (model hJ hK).earlier g.1 f.2 e k h
  have same (e : diff a b = diff c d) : t = z := by
    rw [e] at h
    apply le_antisymm
    · exact le_of_not_gt fun p => ((model hJ hK).before g.1 g.2 h k.pos.le p).ne' k.eqn
    exact le_of_not_gt fun p => ((model hJ hK).before g.1 g.2 k h.pos.le p).ne' h.eqn
  constructor
  · refine ⟨fun p => ?_,l⟩
    rcases lt_trichotomy (diff a b) (diff c d) with e|e|e
    · exact e
    · exact False.elim (p.ne' (same e))
    exact False.elim (p.asymm (r e))
  exact ⟨fun e => le_antisymm (le_of_not_gt fun p => (r p).ne e)
    (le_of_not_gt fun p => (l p).ne' e),same⟩

end Bistar
end
noncomputable section
open Real Set Filter Topology
namespace Bistar
variable {J K : ℝ} (hJ : 0 < J) (hK : 0 < K)
variable {a b c d : ℕ → ℕ} {N t z : ℕ → ℝ} {u v X Y : ℝ}
include hJ hK

theorem toSeries (hN : ∀ i, 0 < N i) (large : Tendsto N atTop atTop)
    (hn : ∀ i, total (a i) (b i) = N i)
    (r : Tendsto (fun i => diff (a i) (b i)/N i) atTop (𝓝 u))
    (ht : ∀ i, First J K (a i) (b i) (t i)) :
    (model hJ hK).Series N (fun i => diff (a i) (b i)/N i) t u := by
  refine ⟨hN,large,?_,r,?_⟩
  · intro i
    have f := feasible (a i) (b i)
    exact ⟨div_nonneg f.1 (hN i).le,(div_le_one (hN i)).mpr (f.2.trans (hn i).le)⟩
  intro i
  rw [div_mul_cancel₀ _ (hN i).ne']
  simpa only [hn i] using (first_iff hJ hK _ _ _).mp (ht i)

theorem asymptotics (hN : ∀ i, 0 < N i) (large : Tendsto N atTop atTop)
    (hn : ∀ i, total (a i) (b i) = N i) (kn : ∀ i, total (c i) (d i) = N i)
    (r : Tendsto (fun i => diff (a i) (b i)/N i) atTop (𝓝 u))
    (s : Tendsto (fun i => diff (c i) (d i)/N i) atTop (𝓝 v))
    (lt : ∀ i, diff (a i) (b i) < diff (c i) (d i))
    (ht : ∀ i, First J K (a i) (b i) (t i)) (hz : ∀ i, First J K (c i) (d i) (z i))
    (H : (model hJ hK).LimitRoot u X) (L : (model hJ hK).LimitRoot v Y) :
    let m := model hJ hK
    let R := P m.q u v Y / Q m.q u 0 m.c X Y X Y
    Tendsto (fun i => N i*t i) atTop (𝓝 (X/m.c)) ∧ 0 < R ∧
      Tendsto (fun i => N i^3*(t i-z i)/(diff (c i) (d i)^2-diff (a i) (b i)^2))
        atTop (𝓝 R) := by
  intro m R
  have h := toSeries hJ hK hN large hn r ht
  have k := toSeries hJ hK hN large kn s hz
  have g := Model.gap h k H L (fun i => div_lt_div_of_pos_right (lt i) (hN i))
  refine ⟨h.field_limit H,g.1,g.2.congr ?_⟩
  intro i
  rw [div_pow,div_pow,← sub_div,div_div_eq_mul_div]
  ring

end Bistar
#print axioms Bistar.existence
#print axioms Bistar.ordering
#print axioms Bistar.Model.limit_exists
#print axioms Bistar.Model.anti
#print axioms Bistar.Model.Series.field_limit
#print axioms Bistar.asymptotics
end
noncomputable section
open Set Real
namespace Bistar

theorem same_split {a b c d : ℕ} (hn : total a b = total c d) :
    diff a b = diff c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold total at hn
  unfold diff
  rw [abs_eq_abs]
  constructor
  · rintro (h|h)
    · left
      constructor
      · exact_mod_cast (show (a:ℝ) = c by linarith)
      exact_mod_cast (show (b:ℝ) = d by linarith)
    right
    constructor
    · exact_mod_cast (show (a:ℝ) = d by linarith)
    exact_mod_cast (show (b:ℝ) = c by linarith)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr (by ring)

namespace Model
variable (m : Model)
theorem endpoints : m.LimitRoot 0 m.cap ∧ m.LimitRoot 1 (π/2) := by
  have h : π/2 ≤ m.cap := by
    by_contra! he
    have hp := cos_pos_of_mem_Ioo (show m.cap ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [pi_pos,m.cap_pos],he⟩)
    rw [m.at_cap] at hp
    linarith [m.hq]
  exact ⟨⟨m.cap_pos,le_rfl,by simp [G,m.at_cap]⟩,
    ⟨by linarith [pi_pos],h,by simp [G]⟩⟩

theorem unique {u x y : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hx : m.LimitRoot u x) (hy : m.LimitRoot u y) : x = y :=
  (m.anti hu).injOn ⟨hx.pos.le,hx.bound⟩ ⟨hy.pos.le,hy.bound⟩
    (hx.eqn.trans hy.eqn.symm)

theorem limit_order {u v x y : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (h : u < v)
    (hx : m.LimitRoot u x) (hy : m.LimitRoot v y) : y < x := by
  have hl : m.G v x < m.G u x := add_lt_add_of_le_of_lt le_rfl
    (mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi
      (mul_nonneg hu.1 hx.pos.le)
      ((mul_le_of_le_one_left hx.pos.le hv.2).trans (hx.bound.trans m.cap_lt.le))
      (mul_lt_mul_of_pos_right h hx.pos)) m.hq)
  rw [hx.eqn, ← hy.eqn] at hl
  exact ((m.anti hv).lt_iff_lt ⟨hx.pos.le,hx.bound⟩ ⟨hy.pos.le,hy.bound⟩).mp hl

theorem coincident (u X : ℝ) :
    P m.q u u X / Q m.q u 0 m.c X X X X =
    m.q*X^2*sc (u*X)/(2*m.c*(sin X+m.q*u*sin (u*X))) := by
  have hd (x : ℝ) : D x x = sin x := by simp [D,show (x+x)/2=x by ring]
  rw [P,Q,hd,hd,show (u+u)*X/2 = u*X by ring,sub_self,zero_mul,zero_div,sc_zero]
  rw [show (0+m.c)*sin X + m.q*u*m.c*sin (u*X) =
    m.c*(sin X+m.q*u*sin (u*X)) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Model
end Bistar
#print axioms Bistar.same_split
#print axioms Bistar.Model.endpoints
#print axioms Bistar.Model.unique
#print axioms Bistar.Model.limit_order
#print axioms Bistar.Model.coincident
end
