import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Fixed-end chains with two variable masses. The main results are
EndMass.decision, EndMass.heavy_opt, EndMass.small and EndMass.open_phase.
The number of moving sites is k + 2. -/

noncomputable section
open Set Filter Topology
namespace EndMass

/-- Uniform continuant at angular frequency w. -/
def U : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, w => 2 - w^2
  | k+2, w => (2-w^2)*U (k+1) w - U k w

/-- After starting with an extra mass u, append k unit sites. -/
def left (u : ℝ) (k : ℕ) (w : ℝ) := U (k+1) w - u*w^2*U k w

def step (m : ℝ) (f g : ℝ → ℝ) (w : ℝ) := (2-m*w^2)*f w - g w

def prev (u : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, w => left u k w

def A (k : ℕ) (s w : ℝ) := U (k+2) w - s*w^2*U (k+1) w
def B (k : ℕ) (w : ℝ) := w^4*U k w
def D (k : ℕ) (s p w : ℝ) := A k s w + p*B k w

theorem more (k : ℕ) (u : ℝ) : left u (k+1) = step 1 (left u k) (prev u k) := by
  funext w
  cases k with
  | zero => simp only [step, prev, left, U]; ring
  | succ k =>
    simp only [step, prev, left, U]
    ring

/-- k interior sites, so the number of moving sites is k+2. -/
theorem chain (k : ℕ) (u v : ℝ) :
    D k (u+v) (u*v) = step (1+v) (left u k) (prev u k) := by
  funext w
  have e := congrFun (more k u) w
  unfold left step at e
  unfold D A B step left
  linear_combination e

lemma uni (k : ℕ) (w : ℝ) : AnalyticAt ℝ (U k) w := by
  induction k using Nat.twoStepInduction with
  | zero => exact analyticAt_const
  | one => exact analyticAt_const.sub (analyticAt_id.pow 2)
  | more k h g => exact ((analyticAt_const.sub (analyticAt_id.pow 2)).mul g).sub h

lemma anA (k : ℕ) (s w : ℝ) : AnalyticAt ℝ (A k s) w :=
  (uni _ w).sub ((analyticAt_const.mul (analyticAt_id.pow 2)).mul (uni _ w))

lemma anB (k : ℕ) (w : ℝ) : AnalyticAt ℝ (B k) w :=
  (analyticAt_id.pow 4).mul (uni _ w)

lemma anD (k : ℕ) (s p w : ℝ) : AnalyticAt ℝ (D k s p) w :=
  (anA k s w).add (analyticAt_const.mul (anB k w))

lemma zeroU (k : ℕ) : U k 0 = k + (1 : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => norm_num [U]
  | more k h g => rw [U, h, g]; push_cast; ring

lemma origin (k : ℕ) (s p : ℝ) : 0 < D k s p 0 := by
  simp [D, A, B, zeroU]
  positivity

/-- Strict Wronskian inequalities for consecutive shooting solutions. -/
structure Good (f g : ℝ → ℝ) : Prop where
  af : ∀ z, AnalyticAt ℝ f z
  ag : ∀ z, AnalyticAt ℝ g z
  init : g 0 < f 0
  pos : 0 < f 0
  wr : ∀ z, 0 < z → deriv f z * g z - f z * deriv g z < 0

lemma first (m : ℝ) (hm : 0 < m) :
    Good (fun z => 2 - m*z^2) (fun _ => 1) := by
  refine ⟨fun z => analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.pow 2)),
    fun _ => analyticAt_const, by norm_num, by norm_num, ?_⟩
  intro z hz
  rw [((hasDerivAt_const z (2 : ℝ)).sub (((hasDerivAt_id' z).pow 2).const_mul m)).deriv,
    deriv_const]
  simp
  positivity

lemma Good.next {f g : ℝ → ℝ} (h : Good f g) (m : ℝ) (hm : 0 < m) :
    Good (step m f g) f := by
  refine ⟨fun z => ((analyticAt_const.sub (analyticAt_const.mul
    (analyticAt_id.pow 2))).mul (h.af z)).sub (h.ag z), h.af, ?_, ?_, ?_⟩
  · simp [step]; linarith [h.init]
  · simp [step]; linarith [h.init,h.pos]
  intro z hz
  have hf := (h.af z).differentiableAt.hasDerivAt
  have hg := (h.ag z).differentiableAt.hasDerivAt
  have h1 := ((hasDerivAt_const z (2 : ℝ)).sub (((hasDerivAt_id' z).pow 2).const_mul m))
  unfold step
  rw [((h1.mul hf).sub hg).deriv]
  norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  linarith only [h.wr z hz, show 0 ≤ m*z*(f z)^2 by positivity]

lemma Good.simple {f g : ℝ → ℝ} (h : Good f g) {z : ℝ} (hz : 0 < z) (e : f z = 0) :
    deriv f z ≠ 0 ∧ g z ≠ 0 := by
  have w := h.wr z hz
  rw [e, zero_mul, sub_zero] at w
  exact ⟨left_ne_zero_of_mul w.ne, right_ne_zero_of_mul w.ne⟩

lemma goodLeft (k : ℕ) (u : ℝ) (hu : 0 ≤ u) : Good (left u k) (prev u k) := by
  induction k with
  | zero =>
    have h : left u 0 = fun w => 2-(1+u)*w^2 := by funext w; simp [left,U]; ring
    rw [h]
    exact first _ (by linarith)
  | succ k ih => rw [more]; exact ih.next 1 one_pos

lemma goodD (k : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Good (D k (u+v) (u*v)) (left u k) := by
  rw [chain]
  exact (goodLeft k u hu).next _ (by linarith)

structure Low (f : ℝ → ℝ) (x y : ℝ) : Prop where
  pos : 0 < x
  lt : x < y
  fst : f x = 0
  snd : f y = 0
  before : ∀ z ∈ Ioo 0 x, 0 < f z
  between : ∀ z ∈ Ioo x y, f z < 0

lemma Low.unique {f : ℝ → ℝ} {x y a b : ℝ} (h : Low f x y) (k : Low f a b) :
    x = a ∧ y = b := by
  have e : x = a := by
    rcases lt_trichotomy x a with l|l|l
    · exact ((k.before x ⟨h.pos,l⟩).ne' h.fst).elim
    · exact l
    · exact ((h.before a ⟨k.pos,l⟩).ne' k.fst).elim
  subst a
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy y b with l|l|l
  · exact ((k.between y ⟨h.lt,l⟩).ne h.snd).elim
  · exact l
  · exact ((h.between b ⟨k.lt,l⟩).ne k.snd).elim

lemma Good.ratio {f g : ℝ → ℝ} (h : Good f g) {a b : ℝ} (ha : 0 ≤ a)
    (hn : ∀ z ∈ Ioo a b, g z ≠ 0) : StrictAntiOn (fun z => f z / g z) (Ioo a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact (continuous_iff_continuousAt.2 fun z => (h.af z).continuousAt).continuousOn.div
      (continuous_iff_continuousAt.2 fun z => (h.ag z).continuousAt).continuousOn hn
  intro z hz
  have i := interior_subset hz
  rw [deriv_div (h.af z).differentiableAt (h.ag z).differentiableAt (hn z i)]
  exact div_neg_of_neg_of_pos (h.wr z (ha.trans_lt i.1)) (sq_pos_of_ne_zero (hn z i))

def Cross (f g : ℝ → ℝ) := ∃ x y, Low f x y ∧ 0 < g x ∧ g y < 0

lemma cross_of {f g : ℝ → ℝ} (h : Good f g) {a b : ℝ} (ha : 0 < a) (hb : a < b)
    (na : f a < 0) (pb : 0 < f b) (gp : ∀ z ∈ Ioo 0 a, 0 < g z)
    (gn : ∀ z ∈ Ioo a b, g z < 0) : Cross f g := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun z => (h.af z).continuousAt
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' ha.le hc.continuousOn (show (0:ℝ) ∈ Ioo (f a) (f 0) from ⟨na,h.pos⟩)
  obtain ⟨y,hy,ey⟩ := intermediate_value_Ioo hb.le hc.continuousOn (show (0:ℝ) ∈ Ioo (f a) (f b) from ⟨na,pb⟩)
  have h₁ := h.ratio (le_refl 0) (fun z hz => (gp z hz).ne')
  have h₂ := h.ratio ha.le (fun z hz => (gn z hz).ne)
  refine ⟨x,y,⟨hx.1,hx.2.trans hy.1,ex,ey,?_,?_⟩,gp x hx,gn y hy⟩
  · intro z hz
    have i : z ∈ Ioo 0 a := ⟨hz.1,hz.2.trans hx.2⟩
    have t := h₁ i hx hz.2
    simp only [ex,zero_div] at t
    exact (div_pos_iff_of_pos_right (gp z i)).mp t
  · intro z hz
    rcases lt_trichotomy z a with l|l|l
    · have i : z ∈ Ioo 0 a := ⟨hx.1.trans hz.1,l⟩
      have t := h₁ hx i hz.1
      simp only [ex,zero_div] at t
      exact lt_of_not_ge (fun a => not_le.mpr t (div_nonneg a (gp z i).le))
    · exact l.symm ▸ na
    · have i : z ∈ Ioo a b := ⟨l,hz.2.trans hy.2⟩
      have t := h₂ i hy hz.2
      simp only [ey,zero_div] at t
      exact lt_of_not_ge (fun a => not_le.mpr t (div_nonpos_of_nonneg_of_nonpos a (gn z i).le))

lemma Cross.extend {f g : ℝ → ℝ} (h : Cross f g) (e : Good f g)
    (m : ℝ) (hm : 0 < m) : Cross (step m f g) f := by
  obtain ⟨x,y,l,p,n⟩ := h
  exact cross_of (e.next m hm) l.pos l.lt (by simp [step,l.fst,p])
    (by simp [step,l.snd,n]) l.before l.between

lemma baseCross {m t : ℝ} (hm : 1 ≤ m) (ht : 1 ≤ t) :
    Cross (step t (fun z => 2-m*z^2) (fun _ => 1)) (fun z => 2-m*z^2) := by
  have mp : 0 < m := by linarith
  let a := Real.sqrt (2/m)
  have ap : 0 < a := Real.sqrt_pos.2 (by positivity)
  have eq : m*a^2 = 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have al : a < 2 := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg a)]
  apply cross_of ((first m mp).next t (by linarith)) ap al
  · simp [step,eq]
  · simp only [step]; nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]
  · intro z hz
    have k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz.2 hz.1.le (by decide : 2 ≠ 0)) mp
    linarith
  · intro z hz
    have k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz.1 ap.le (by decide : 2 ≠ 0)) mp
    linarith

lemma crossD (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Cross (D k (u+v) (u*v)) (left u k) := by
  rw [chain]
  induction k generalizing v with
  | zero =>
    have h : left u 0 = fun w => 2-(1+u)*w^2 := by funext w; simp [left,U]; ring
    rw [h]
    exact baseCross (by linarith) (by linarith)
  | succ k ih =>
    have t : Cross (left u (k+1)) (prev u (k+1)) := by
      rw [more]
      simpa only [zero_add,add_zero] using ih (v := 0) le_rfl
    exact t.extend (goodLeft _ _ hu) _ (by linarith)

def budget (s : ℝ) := Icc (0:ℝ) (s^2/4)

lemma split {s p : ℝ} (hs : 0 ≤ s) (hp : p ∈ budget s) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ s = u+v ∧ p = u*v := by
  let z := Real.sqrt (s^2 - 4*p)
  have h : z^2 = s^2 - 4*p := Real.sq_sqrt (by linarith [hp.2])
  have t : z ≤ s := by nlinarith [hp.1]
  exact ⟨(s+z)/2,(s-z)/2,by linarith [show 0 ≤ z from Real.sqrt_nonneg _],
    by linarith,by ring,by nlinarith⟩

theorem spectrum (k : ℕ) {s p : ℝ} (hs : 0 ≤ s) (hp : p ∈ budget s) :
    (∃ x y, Low (D k s p) x y) ∧ ∀ w, 0 < w → D k s p w = 0 → deriv (D k s p) w ≠ 0 := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := split hs hp
  obtain ⟨x,y,h,_⟩ := crossD k hu hv
  exact ⟨⟨x,y,h⟩,fun _ hw e => ((goodD k _ _ hu hv).simple hw e).1⟩
end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass

lemma invChart {r : ℝ → ℝ} {w d : ℝ} (a : AnalyticAt ℝ r w)
    (h : HasDerivAt r d w) (hd : d ≠ 0) :
    ∃ l : ℝ → ℝ, AnalyticAt ℝ l (r w) ∧ l (r w) = w ∧
      (∀ᶠ p in 𝓝 (r w), r (l p) = p) ∧ ∀ᶠ z in 𝓝 w, l (r z) = z := by
  obtain ⟨t,ht⟩ := a
  let i := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd)
  have hi : HasStrictFDerivAt r (i : ℝ →L[ℝ] ℝ) w := by
    have he := ht.hasStrictDerivAt
    rw [he.hasDerivAt.unique h] at he
    exact he.hasStrictFDerivAt_equiv hd
  let e := hi.toPartialHomeomorph r
  have hw : w ∈ e.source := hi.mem_toPartialHomeomorph_source
  have eq : t 1 = (continuousMultilinearCurryFin1 ℝ ℝ ℝ).symm i := by
    apply (continuousMultilinearCurryFin1 ℝ ℝ ℝ).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact ht.hasFDerivAt.unique hi.hasFDerivAt
  exact ⟨e.symm,⟨_, e.hasFPowerSeriesAt_symm hw ht eq⟩,e.left_inv hw,
    e.eventually_right_inverse' hw,e.eventually_left_inverse hw⟩

variable {k : ℕ} {s p w : ℝ}

lemma aff (k : ℕ) (s p q z : ℝ) : D k s q z = D k s p z + (q-p)*B k z := by
  unfold D; ring

lemma branch (e : D k s p w = 0) (d : deriv (D k s p) w ≠ 0) :
    ∃ l : ℝ → ℝ, AnalyticAt ℝ l p ∧ l p = w ∧
      (∀ᶠ q in 𝓝 p, D k s q (l q) = 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (p,w), D k s z.1 z.2 = 0 → z.2 = l z.1 := by
  by_cases b : B k w = 0
  · have af := (anD k s p w).differentiableAt.hasDerivAt
    have ag := (anB k w).differentiableAt.hasDerivAt
    refine ⟨fun _ => w,analyticAt_const,rfl,Eventually.of_forall fun q => ?_,?_⟩
    · rw [aff k s p q,e,b]; ring
    have c : ContinuousAt (fun z : ℝ × ℝ =>
        dslope (D k s p) w z.2 + (z.1-p)*dslope (B k) w z.2) (p,w) :=
      ((continuousAt_dslope_same.mpr af.differentiableAt).comp continuousAt_snd).add
        ((continuousAt_fst.sub continuousAt_const).mul
          ((continuousAt_dslope_same.mpr ag.differentiableAt).comp continuousAt_snd))
    have ne : dslope (D k s p) w w + (p-p)*dslope (B k) w w ≠ 0 := by
      simpa using d
    filter_upwards [c.eventually_ne ne] with z hn hz
    by_contra h
    apply hn
    rw [dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field,e,b]
    rw [aff k s p z.1] at hz
    simp only [sub_zero, ← mul_div_assoc, ← add_div, hz, zero_div]
  let r := fun z => p - D k s p z / B k z
  have nr : AnalyticAt ℝ r w := analyticAt_const.sub ((anD k s p w).div (anB k w) b)
  have dr := (hasDerivAt_const w p).sub
    (((anD k s p w).differentiableAt.hasDerivAt).div (anB k w).differentiableAt.hasDerivAt b)
  have er : r w = p := by simp [r,e]
  have di : ∃ d, HasDerivAt r d w ∧ d ≠ 0 := by
    refine ⟨_,dr,?_⟩
    simp [e,d,b]
  obtain ⟨t,ht,nt⟩ := di
  obtain ⟨l,al,el,ri,li⟩ := invChart nr ht nt
  rw [er] at al el ri
  refine ⟨l,al,el,?_,?_⟩
  · have nb : B k (l p) ≠ 0 := el.symm ▸ b
    filter_upwards [ri, ((anB k (l p)).continuousAt.comp al.continuousAt).eventually_ne nb] with q eq nq
    change B k (l q) ≠ 0 at nq
    change p - D k s p (l q) / B k (l q) = q at eq
    rw [aff k s p q]
    field_simp at eq
    linarith
  · have j : Tendsto (@Prod.snd ℝ ℝ) (𝓝 (p,w)) (𝓝 w) := continuousAt_snd
    filter_upwards [j.eventually li,j.eventually ((anB k w).continuousAt.eventually_ne b)]
      with z ez nz hz
    have eq : r z.2 = z.1 := by
      rw [aff k s p z.1] at hz
      unfold r
      field_simp
      linarith
    rw [← eq]; exact ez.symm

structure Pair (f : ℝ → ℝ) (x y : ℝ) : Prop where
  pos : 0 < x
  lt : x < y
  fst : f x = 0
  snd : f y = 0
  only : ∀ z ∈ Icc 0 y, f z = 0 → z = x ∨ z = y

lemma Pair.unique {f : ℝ → ℝ} {x y a b : ℝ} (h : Pair f x y) (g : Pair f a b) :
    x = a ∧ y = b := by
  have e : x = a := by
    rcases lt_trichotomy x a with l|l|l
    · rcases g.only x ⟨h.pos.le,(l.trans g.lt).le⟩ h.fst with r|r <;> linarith [g.lt]
    · exact l
    · rcases h.only a ⟨g.pos.le,(l.trans h.lt).le⟩ g.fst with r|r <;> linarith [h.lt]
  refine ⟨e,?_⟩
  rcases lt_trichotomy y b with l|l|l
  · rcases g.only y ⟨(h.pos.trans h.lt).le,l.le⟩ h.snd with r|r <;> linarith [h.lt]
  · exact l
  · rcases h.only b ⟨(g.pos.trans g.lt).le,l.le⟩ g.snd with r|r <;> linarith [g.lt]

lemma pairEx (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) : ∃ x y, Pair (D k s p) x y := by
  obtain ⟨x,y,h⟩ := (spectrum k hs hp).1
  refine ⟨x,y,h.pos,h.lt,h.fst,h.snd,?_⟩
  intro z hz he
  rcases hz.1.eq_or_lt with a|a
  · subst z; exact ((origin k s p).ne' he).elim
  rcases hz.2.eq_or_lt with b|b
  · exact Or.inr b
  rcases lt_trichotomy z x with c|c|c
  · exact ((h.before z ⟨a,c⟩).ne' he).elim
  · exact Or.inl c
  · exact ((h.between z ⟨c,b⟩).ne he).elim

open Classical in
def modes (k : ℕ) (s p : ℝ) : ℝ × ℝ :=
  if h : ∃ v : ℝ × ℝ, Pair (D k s p) v.1 v.2 then h.choose else (0,0)
def X (k : ℕ) (s p : ℝ) := (modes k s p).1
def Y (k : ℕ) (s p : ℝ) := (modes k s p).2
def gap (k : ℕ) (s p : ℝ) := Y k s p - X k s p

lemma pick {x y : ℝ} (h : Pair (D k s p) x y) : X k s p = x ∧ Y k s p = y := by
  have e : ∃ v : ℝ × ℝ, Pair (D k s p) v.1 v.2 := ⟨(x,y),h⟩
  unfold X Y modes
  rw [dif_pos e]
  exact e.choose_spec.unique h

lemma correct (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) : Pair (D k s p) (X k s p) (Y k s p) := by
  obtain ⟨x,y,h⟩ := pairEx k hs hp
  rw [(pick h).1,(pick h).2]
  exact h

lemma charts (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) :
    AnalyticAt ℝ (X k s) p ∧ AnalyticAt ℝ (Y k s) p ∧
    ∀ᶠ q in 𝓝 p, Pair (D k s q) (X k s q) (Y k s q) := by
  have h := correct k hs hp
  have d := (spectrum k hs hp).2
  obtain ⟨x,ax,ex,rx,ux⟩ := branch h.fst (d _ h.pos h.fst)
  obtain ⟨y,ay,ey,ry,uy⟩ := branch h.snd (d _ (h.pos.trans h.lt) h.snd)
  rw [← ex] at ux
  rw [← ey] at uy
  have g : Pair (D k s p) (x p) (y p) := by rw [ex,ey]; exact h
  have cy := ay.continuousAt
  have cx := ax.continuousAt
  have py := g.pos.trans g.lt
  have hh : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1,
      D k s q (t*y q) = 0 → t*y q = x q ∨ t*y q = y q := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have cw : ContinuousAt (fun z : ℝ × ℝ => z.2*y z.1) (p,t) :=
      continuousAt_snd.mul (cy.comp continuousAt_fst)
    have ct : Tendsto (fun z : ℝ × ℝ => (z.1,z.2*y z.1)) (𝓝 (p,t)) (𝓝 (p,t*y p)) :=
      continuousAt_fst.prodMk_nhds cw
    by_cases e : D k s p (t*y p) = 0
    · rcases g.only _ ⟨mul_nonneg ht.1 py.le,mul_le_of_le_one_left py.le ht.2⟩ e with r|r
      · rw [r] at ct
        filter_upwards [ct.eventually ux] with z hz he using Or.inl (hz he)
      · rw [r] at ct
        filter_upwards [ct.eventually uy] with z hz he using Or.inr (hz he)
    · have cd : ContinuousAt (fun z : ℝ × ℝ => D k s z.1 (z.2*y z.1)) (p,t) :=
        ((anA k s _).continuousAt.comp cw).add
          (continuousAt_fst.mul ((anB k _).continuousAt.comp cw))
      filter_upwards [cd.eventually_ne e] with z hz he using (hz he).elim
  have ep : ∀ᶠ q in 𝓝 p, Pair (D k s q) (x q) (y q) := by
    filter_upwards [rx,ry,hh,cx.eventually (Ioi_mem_nhds g.pos),
      (cx.eventually_lt cy g.lt)] with q eqx eqy hq qx qy
    refine ⟨qx,qy,eqx,eqy,?_⟩
    intro w hw
    have yp : 0 < y q := lt_trans qx qy
    have r := hq (w/y q) ⟨div_nonneg hw.1 yp.le,(div_le_one yp).mpr hw.2⟩
    rwa [div_mul_cancel₀ _ yp.ne'] at r
  refine ⟨ax.congr (ep.mono fun _ r => (pick r).1.symm),
    ay.congr (ep.mono fun _ r => (pick r).2.symm),?_⟩
  filter_upwards [ep] with q hq
  rw [(pick hq).1,(pick hq).2]
  exact hq
end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass
variable {k : ℕ} {s p w : ℝ}

lemma velocity {l : ℝ → ℝ} (a : AnalyticAt ℝ l p)
    (e : ∀ᶠ q in 𝓝 p, D k s q (l q) = 0) :
    deriv (D k s p) (l p) * deriv l p + B k (l p) = 0 := by
  have h := ((anD k s p (l p)).differentiableAt.hasDerivAt.comp p a.differentiableAt.hasDerivAt).add
    (((hasDerivAt_id' p).sub_const p).mul
      ((anB k (l p)).differentiableAt.hasDerivAt.comp p a.differentiableAt.hasDerivAt))
  have h0 := h.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) (by
    filter_upwards [e] with q eq
    rw [aff k s p q] at eq
    exact eq.symm)
  simpa using h0.unique (hasDerivAt_const p (0:ℝ))

lemma uniWr (k : ℕ) : Good (U (k+1)) (U k) := by
  have h := goodLeft k 0 le_rfl
  have e : ∀ n, left 0 n = U (n+1) := by intro n; funext z; simp [left]
  have r : prev 0 k = U k := by
    cases k with
    | zero => rfl
    | succ j => exact e j
  rw [e,r] at h
  exact h

lemma bSimple (hw : 0 < w) (e : B k w = 0) : deriv (B k) w ≠ 0 := by
  have f := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 4 hw.ne')
  have h := (uniWr k).wr w hw
  rw [f] at h
  have ne : deriv (U k) w ≠ 0 := by intro t; rw [t] at h; simp at h
  unfold B
  rw [(((hasDerivAt_id' w).pow 4).mul (uni k w).differentiableAt.hasDerivAt).deriv]
  simp [f,ne,hw.ne']

lemma common (hw : 0 < w) (e : D k s p w = 0) (b : B k w = 0) :
    (1+s)*w^2 = 2 := by
  have f := (mul_eq_zero.mp b).resolve_left (pow_ne_zero 4 hw.ne')
  have h := (uniWr k).wr w hw
  rw [f] at h
  have ne : U (k+1) w ≠ 0 := by intro t; rw [t] at h; simp at h
  unfold D A at e
  rw [b,U,f] at e
  apply mul_right_cancel₀ ne
  linarith

lemma noTranslate {d : ℝ} (hd : 0 < d) (k : ℕ) (s : ℝ)
    (e : (fun z => A k s z * B k (z+d)) = (fun z => A k s (z+d)*B k z)) : False := by
  have h : A k s 0 ≠ 0 := by simpa [D] using (origin k s 0).ne'
  have b : B k 0 = 0 := by simp [B]
  have z := congrFun e 0
  simp only [zero_add,b,mul_zero] at z
  have r := (mul_eq_zero.mp z).resolve_left h
  have f := (anA k s 0).differentiableAt.hasDerivAt
  
  have a : HasDerivAt (fun z => z+d) 1 0 := (hasDerivAt_id' (0:ℝ)).add_const _
  have gg : HasDerivAt (fun z => B k (z+d)) (deriv (B k) d) 0 := by
    simpa [Function.comp_def] using ((anB k (0+d)).differentiableAt.hasDerivAt.comp 0 a)
  have ff : HasDerivAt (fun z => A k s (z+d)) (deriv (A k s) d) 0 := by
    simpa [Function.comp_def] using ((anA k s (0+d)).differentiableAt.hasDerivAt.comp 0 a)
  have bb : HasDerivAt (B k) 0 0 := by
    simpa [B] using (((hasDerivAt_id' (0:ℝ)).pow 4).mul (uni k 0).differentiableAt.hasDerivAt)
  have t := f.mul gg
  rw [e] at t
  have u := t.unique (ff.mul bb)
  simp [b,r,h,bSimple hd r] at u

lemma nonflat (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s)
    (e : ∀ᶠ q in 𝓝 p, gap k s q = gap k s p) : False := by
  obtain ⟨ax,ay,ep⟩ := charts k hs hp
  have h := correct k hs hp
  have vx := velocity ax (ep.mono fun _ h => h.fst)
  have vy := velocity ay (ep.mono fun _ h => h.snd)
  let d := gap k s p
  have hd : 0 < d := sub_pos.mpr h.lt
  have dx : deriv (X k s) p ≠ 0 := by
    intro z
    have t := (ay.differentiableAt.hasDerivAt.sub ax.differentiableAt.hasDerivAt)
    have t0 : HasDerivAt (fun _ => d) (deriv (Y k s) p - deriv (X k s) p) p := t.congr_of_eventuallyEq (e.mono fun _ j => j.symm)
    have dy := t0.unique (hasDerivAt_const p d)
    have bx : B k (X k s p) = 0 := by simpa [z] using vx
    have by' : B k (Y k s p) = 0 := by simpa [show deriv (Y k s) p = 0 by linarith] using vy
    have ex := common h.pos h.fst bx
    have ey := common (h.pos.trans h.lt) h.snd by'
    have lt := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h.lt h.pos.le (by decide : 2 ≠ 0))
      (show 0 < 1+s by linarith)
    linarith
  obtain ⟨t,ht⟩ := ax
  have st := ht.hasStrictDerivAt
  rw [st.hasDerivAt.deriv.symm] at st
  have m := st.map_nhds_eq dx
  have a : AnalyticOnNhd ℝ (fun z => A k s z * B k (z+d)) univ :=
    fun z _ => (anA k s z).mul ((anB k (z+d)).comp' (f := fun w : ℝ => w + d) (x := z) (analyticAt_id.add analyticAt_const))
  have b : AnalyticOnNhd ℝ (fun z => A k s (z+d)*B k z) univ :=
    fun z _ => ((anA k s (z+d)).comp' (f := fun w : ℝ => w + d) (x := z) (analyticAt_id.add analyticAt_const)).mul (anB k z)
  apply noTranslate hd k s
  apply a.eq_of_eventuallyEq b (z₀ := X k s p)
  rw [← m]
  apply eventually_map.mpr
  filter_upwards [ep,e] with q g eq
  have r : X k s q + d = Y k s q := by
    change Y k s q - X k s q = d at eq
    linarith
  change A k s (X k s q)*B k (X k s q+d) = A k s (X k s q+d)*B k (X k s q)
  rw [r]
  have t₁ := g.fst
  have t₂ := g.snd
  unfold D at t₁ t₂
  linear_combination B k (Y k s q) * t₁ - B k (X k s q) * t₂

end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass
variable {k : ℕ} {s p : ℝ}

theorem regular (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) :
    AnalyticAt ℝ (gap k s) p :=
  (charts k hs hp).2.1.sub (charts k hs hp).1

theorem stationary_finite (k : ℕ) (hs : 0 ≤ s) :
    {p ∈ budget s | deriv (gap k s) p = 0}.Finite := by
  by_contra h
  have hi : {p ∈ budget s | deriv (gap k s) p = 0}.Infinite := h
  obtain ⟨p,hp,acc⟩ := hi.exists_accPt_of_subset_isCompact
    (show IsCompact (budget s) from isCompact_Icc) (fun _ hx => hx.1)
  have fr : ∃ᶠ q in 𝓝[≠] p, q ∈ {r ∈ budget s | deriv (gap k s) r = 0} :=
    frequently_iff_neBot.mpr acc
  have a := regular k hs hp
  have e := a.deriv.frequently_zero_iff_eventually_zero.mp (fr.mono fun _ hq => hq.2)
  apply nonflat k hs hp
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (e.and a.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball p r).isPreconnected
    (fun z hz => (show AnalyticAt ℝ (gap k s) z from (he hz).2).differentiableAt.differentiableWithinAt)
    (fun z hz => (he hz).1) hq (Metric.mem_ball_self hr)

/-- An algebraic test in the two lowest positive roots. -/
def score (k : ℕ) (s p : ℝ) :=
  B k (X k s p) / deriv (D k s p) (X k s p) -
  B k (Y k s p) / deriv (D k s p) (Y k s p)

lemma score_eq (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) :
    score k s p = deriv (gap k s) p := by
  obtain ⟨ax,ay,ep⟩ := charts k hs hp
  have h := correct k hs hp
  have vx := velocity ax (ep.mono fun _ r => r.fst)
  have vy := velocity ay (ep.mono fun _ r => r.snd)
  have d := (spectrum k hs hp).2
  have a := d _ h.pos h.fst
  have b := d _ (h.pos.trans h.lt) h.snd
  have i : B k (X k s p) / deriv (D k s p) (X k s p) = -deriv (X k s) p :=
    (div_eq_iff a).mpr (by linarith)
  have j : B k (Y k s p) / deriv (D k s p) (Y k s p) = -deriv (Y k s) p :=
    (div_eq_iff b).mpr (by linarith)
  unfold score gap
  rw [i,j,(ay.differentiableAt.hasDerivAt.sub ax.differentiableAt.hasDerivAt).deriv]
  ring

def candidates (k : ℕ) (s : ℝ) : Set ℝ :=
  {p ∈ budget s | p = 0 ∨ p = s^2/4 ∨ score k s p = 0}

lemma finite_list (k : ℕ) (hs : 0 ≤ s) : (candidates k s).Finite := by
  apply ((stationary_finite k hs).insert (s^2/4) |>.insert 0).subset
  rintro p ⟨h,hp⟩
  rcases hp with e|e|e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨h,(score_eq k hs h).symm.trans e⟩)

def best (f : ℝ → ℝ) (S : Set ℝ) (r : ℝ → ℝ → Prop) (p : ℝ) :=
  p ∈ S ∧ ∀ t ∈ S, r (f p) (f t)

lemma test {r : ℝ → ℝ → Prop} (hr : r = (· ≤ ·) ∨ r = (· ≥ ·))
    (hs : 0 ≤ s) (h : best (gap k s) (budget s) r p) : p ∈ candidates k s := by
  refine ⟨h.1,?_⟩
  by_cases e : p = 0
  · exact Or.inl e
  by_cases b : p = s^2/4
  · exact Or.inr (Or.inl b)
  refine Or.inr (Or.inr ?_)
  rw [score_eq k hs h.1]
  have hm : budget s ∈ 𝓝 p := Icc_mem_nhds (h.1.1.lt_of_ne (Ne.symm e)) (h.1.2.lt_of_ne b)
  have l : IsLocalExtr (gap k s) p := by
    rcases hr with rfl|rfl
    · exact Or.inl (Filter.eventually_of_mem hm h.2)
    · exact Or.inr (Filter.eventually_of_mem hm h.2)
  exact l.deriv_eq_zero

lemma attained (k : ℕ) (hs : 0 ≤ s) {r : ℝ → ℝ → Prop}
    (hr : r = (· ≤ ·) ∨ r = (· ≥ ·)) : ∃ p, best (gap k s) (budget s) r p := by
  have c : ContinuousOn (gap k s) (budget s) :=
    fun _ h => (regular k hs h).continuousAt.continuousWithinAt
  have ne : (budget s).Nonempty := ⟨0,le_rfl,by positivity⟩
  rcases hr with rfl|rfl
  · exact isCompact_Icc.exists_isMinOn ne c
  · exact isCompact_Icc.exists_isMaxOn ne c

/-- Both global allocation problems reduce to exactly the same finite list. -/
theorem phase (k : ℕ) (hs : 0 ≤ s) :
    (candidates k s).Finite ∧
    (∀ t ∈ budget s, Pair (D k s t) (X k s t) (Y k s t)) ∧
    ∀ r : ℝ → ℝ → Prop, (r = (· ≤ ·) ∨ r = (· ≥ ·)) →
    (∃ p, best (gap k s) (budget s) r p) ∧
    ∀ p, best (gap k s) (budget s) r p ↔ best (gap k s) (candidates k s) r p := by
  refine ⟨finite_list k hs,fun _ => correct k hs,?_⟩
  intro r hr
  refine ⟨attained k hs hr,?_⟩
  intro p
  constructor
  · intro h
    exact ⟨test hr hs h,fun z hz => h.2 z hz.1⟩
  intro h
  obtain ⟨q,hq⟩ := attained k hs hr
  have t := h.2 q (test hr hs hq)
  refine ⟨h.1.1,?_⟩
  intro z hz
  rcases hr with rfl|rfl
  · exact le_trans t (hq.2 z hz)
  · exact le_trans (hq.2 z hz) t
end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass
variable {k : ℕ} {s p a : ℝ}

structure Pole (k : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  root : U k a = 0
  before : ∀ z ∈ Ioo 0 a, 0 < U k z
  next : U (k+1) a < 0

lemma poleEx (k : ℕ) : ∃ a, Pole (k+1) a := by
  cases k with
  | zero =>
    let a := Real.sqrt 2
    have h : a^2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨a,by unfold a; positivity,by simp [U,h],?_,by simp [U,h]⟩
    intro z hz
    rw [U]
    linarith [pow_lt_pow_left₀ hz.2 hz.1.le (by decide : 2 ≠ 0)]
  | succ k =>
    obtain ⟨x,y,t,e,_⟩ := crossD k (u := 0) (v := 0) le_rfl le_rfl
    have h : D k (0+0) (0*0) = U (k+2) := by funext z; simp [D,A]
    rw [h] at t
    simp only [left,zero_mul,sub_zero] at e
    refine ⟨x,t.pos,t.fst,t.before,?_⟩
    rw [U,t.fst]
    linarith

lemma cassini (k : ℕ) (u z : ℝ) :
    (2-z^2)*left u k z * U k z - U (k+1) z * left u k z -
      U k z * prev u k z = -1 := by
  induction k with
  | zero => simp [U,left,prev]
  | succ k ih =>
    have f : U (k+2) z = (2-z^2)*U (k+1) z - U k z := by rw [U]
    rw [more, f]
    rw [show prev u (k+1) z = left u k z from rfl]
    simp only [step,one_mul]
    linear_combination ih

lemma negative (h : Pole k a) (u v : ℝ) (hu : 0 ≤ u) :
    ∃ z ∈ Ioo 0 a, D k (u+v) (u*v) z < 0 := by
  have g := goodLeft k u hu
  have c : Continuous (left u k) := continuous_iff_continuousAt.mpr fun z => (g.af z).continuousAt
  have n : left u k a < 0 := by simpa [left,h.root] using h.next
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' h.pos.le c.continuousOn
    (show (0:ℝ) ∈ Ioo (left u k a) (left u k 0) from ⟨n,g.pos⟩)
  have i := cassini k u z
  rw [ez] at i
  have t : 0 < prev u k z := pos_of_mul_pos_right
    (show 0 < U k z * prev u k z by linarith) (h.before z hz).le
  exact ⟨z,hz,by rw [chain]; simp [step,ez,t]⟩

lemma signs (k : ℕ) (hs : 0 ≤ s) (hp : p ∈ budget s) :
    Low (D k s p) (X k s p) (Y k s p) ∧
    deriv (D k s p) (X k s p) < 0 ∧ 0 < deriv (D k s p) (Y k s p) := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := split hs hp
  obtain ⟨x,y,l,ex,ey⟩ := crossD k hu hv
  have e := correct k (add_nonneg hu hv) hp

  have j : Low (D k (u+v) (u*v)) (X k (u+v) (u*v)) (Y k (u+v) (u*v)) := by
    have xeq : X k (u+v) (u*v) = x := by
      rcases lt_trichotomy (X k (u+v) (u*v)) x with lt|lt|lt
      · exact ((l.before _ ⟨e.pos,lt⟩).ne' e.fst).elim
      · exact lt
      · rcases e.only x ⟨l.pos.le,(lt.trans e.lt).le⟩ l.fst with b|b <;> linarith [e.lt]
    have yeq : Y k (u+v) (u*v) = y := by
      rcases lt_trichotomy (Y k (u+v) (u*v)) y with lt|lt|lt
      · exact ((l.between _ ⟨xeq ▸ e.lt,lt⟩).ne e.snd).elim
      · exact lt
      · rcases e.only y ⟨(l.pos.trans l.lt).le,lt.le⟩ l.snd with b|b <;> linarith [l.lt]
    rw [xeq,yeq]; exact l
  rw [(j.unique l).1,(j.unique l).2]
  have f := goodD k u v hu hv
  have t₁ := f.wr x l.pos
  have t₂ := f.wr y (l.pos.trans l.lt)
  rw [l.fst,zero_mul,sub_zero] at t₁
  rw [l.snd,zero_mul,sub_zero] at t₂
  exact ⟨l,neg_of_mul_neg_left t₁ ex.le,pos_of_mul_neg_left t₂ ey.le⟩

lemma below (h : Pole k a) (hs : 0 ≤ s) (hp : p ∈ budget s) :
    X k s p < a := by
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := split hs hp
  obtain ⟨z,hz,n⟩ := negative h u v hu
  have l := (signs k (add_nonneg hu hv) hp).1
  by_contra! w
  exact not_lt.mpr (l.before z ⟨hz.1,hz.2.trans_le w⟩).le n

lemma heavySecond (h : Pole k a) (hs : 0 ≤ s) (hp : p ∈ budget s)
    (large : 2 ≤ (1+s)*a^2) : Y k s p ≤ a := by
  have g : 0 ≤ D k s p a := by
    have i := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr large) h.next.le
    unfold D A B
    rw [U,h.root]
    linarith
  exact le_of_not_gt fun t => not_lt.mpr g ((signs k hs hp).1.between _ ⟨below h hs hp,t⟩)

def Heavy (k : ℕ) (s : ℝ) := k = 0 ∨ ∃ a, Pole k a ∧ 2 ≤ (1+s)*a^2

theorem heavy_drop (k : ℕ) (hs : 0 ≤ s) (h : Heavy k s) :
    StrictAntiOn (gap k s) (budget s) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun z hz => (regular k hs hz).continuousAt.continuousWithinAt
  intro p hi
  have hp : p ∈ budget s := interior_subset hi
  rw [← score_eq k hs hp]
  obtain ⟨l,f,g⟩ := signs k hs hp
  have c : 0 < U k (X k s p) ∧ 0 ≤ U k (Y k s p) := by
    rcases h with rfl|⟨a,h,t⟩
    · simp [U]
    refine ⟨h.before _ ⟨l.pos,below h hs hp⟩,?_⟩
    rcases (heavySecond h hs hp t).eq_or_lt with e|e
    · rw [e,h.root]
    exact (h.before _ ⟨l.pos.trans l.lt,e⟩).le
  have i := mul_pos (pow_pos l.pos 4) c.1
  have j := mul_nonneg (pow_nonneg (l.pos.trans l.lt).le 4) c.2
  exact sub_neg.mpr ((div_neg_of_pos_of_neg i f).trans_le (div_nonneg j g.le))

lemma short (hs : 0 ≤ s) : Heavy 1 s := by
  obtain ⟨a,h⟩ := poleEx 0
  have e := h.root
  rw [U] at e
  exact Or.inr ⟨a,h,by nlinarith [mul_nonneg hs (sq_nonneg a)]⟩

lemma feasible {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : u*v ∈ budget (u+v) :=
  ⟨mul_nonneg hu hv,by nlinarith [sq_nonneg (u-v)]⟩

theorem heavy_opt (k : ℕ) (hs : 0 ≤ s) (h : Heavy k s) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : s = u+v) :
    (best (gap k s) (budget s) (· ≥ ·) (u*v) ↔ u = 0 ∨ v = 0) ∧
    (best (gap k s) (budget s) (· ≤ ·) (u*v) ↔ u = v) := by
  have t := heavy_drop k hs h
  have b : u*v ∈ budget s := e.symm ▸ feasible hu hv
  have i : 0 ∈ budget s := ⟨le_rfl,by positivity⟩
  have j : s^2/4 ∈ budget s := ⟨by positivity,le_rfl⟩
  constructor
  · rw [← mul_eq_zero]
    constructor
    · intro r
      exact b.1.eq_or_lt.elim Eq.symm (fun l => (not_le.mpr (t i b l) (r.2 0 i)).elim)
    intro z
    exact ⟨b,fun _ f => t.antitoneOn b f (z ▸ f.1)⟩
  constructor
  · intro r
    have m : u*v = s^2/4 := b.2.eq_or_lt.elim id
      (fun l => (not_le.mpr (t b j l) (r.2 _ j)).elim)
    subst s
    nlinarith [sq_nonneg (u-v)]
  intro z
  have m : s^2/4 = u*v := by rw [e,z]; ring
  exact ⟨b,fun _ f => t.antitoneOn f b (m ▸ f.2)⟩
end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass

/-- The original problem stated directly in the two nonnegative added loads. -/
def wins (k : ℕ) (s : ℝ) (r : ℝ → ℝ → Prop) (u v : ℝ) :=
  0 ≤ u ∧ 0 ≤ v ∧ u+v = s ∧
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = s →
    r (gap k (u+v) (u*v)) (gap k (a+b) (a*b))

def target (k : ℕ) (s : ℝ) (r : ℝ → ℝ → Prop) :=
  {p | best (gap k s) (candidates k s) r p}

/-- Full classification by a finite set of real root tests.
    Each surviving p gives the two loads through their sum and product. -/
theorem allocation (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (r : ℝ → ℝ → Prop)
    (hr : r = (· ≤ ·) ∨ r = (· ≥ ·)) :
    (candidates k s).Finite ∧ (target k s r).Finite ∧ (target k s r).Nonempty ∧
    (∀ p ∈ target k s r, ∃ u v, wins k s r u v ∧ u*v = p) ∧
    (∀ u v, wins k s r u v ↔ 0 ≤ u ∧ 0 ≤ v ∧ u+v = s ∧ u*v ∈ target k s r) ∧
    (∀ u v, wins k s r u v → Pair (step (1+v) (left u k) (prev u k))
      (X k s (u*v)) (Y k s (u*v))) := by
  obtain ⟨fin,pair,sol⟩ := phase k hs
  obtain ⟨⟨p,bp⟩,bic⟩ := sol r hr
  have main : ∀ u v, wins k s r u v ↔ 0 ≤ u ∧ 0 ≤ v ∧ u+v = s ∧ u*v ∈ target k s r := by
    intro u v
    constructor
    · rintro ⟨hu,hv,e,h⟩
      refine ⟨hu,hv,e,(bic _).mp ⟨e ▸ feasible hu hv,?_⟩⟩
      intro q hq
      obtain ⟨a,b,ha,hb,t,y⟩ := split hs hq
      have z := h a b ha hb t.symm
      rwa [e,← t,← y] at z
    rintro ⟨hu,hv,e,h⟩
    refine ⟨hu,hv,e,?_⟩
    intro a b ha hb t
    rw [e,t]
    exact ((bic _).mpr h).2 _ (t ▸ feasible ha hb)
  refine ⟨fin,fin.subset (fun _ h => h.1),⟨p,(bic _).mp bp⟩,?_,main,?_⟩
  · intro q hq
    obtain ⟨u,v,hu,hv,e,y⟩ := split hs ((bic q).mpr hq).1
    exact ⟨u,v,(main u v).mpr ⟨hu,hv,e.symm,y ▸ hq⟩,y.symm⟩
  · intro u v w
    obtain ⟨hu,hv,e,_⟩ := (main u v).mp w
    rw [← chain,e]
    exact pair _ (e ▸ feasible hu hv)

theorem same_product {u v a b : ℝ} (e : u+v = a+b) (h : u*v = a*b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have t : (u-a)*(u-b) = 0 := by linear_combination u*e - h
  rcases mul_eq_zero.mp t with i|i
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end EndMass

noncomputable section
open Real Set Filter Topology
namespace EndMass
def wave (t : ℝ) := 2 * sin (t/2)
lemma dispersion (t : ℝ) : (wave t)^2 = 2 - 2*cos t := by
  have e := cos_two_mul' (t/2)
  rw [show 2*(t/2)=t by ring] at e
  unfold wave
  linarith [sin_sq_add_cos_sq (t/2)]

lemma wavePos {t : ℝ} (p : 0 < t) (h : t ≤ π) : 0 < wave t :=
  mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma waveMono {u v : ℝ} (a : 0 ≤ u) (b : u < v) (c : v ≤ π) : wave u < wave v := by
  have e := cos_lt_cos_of_nonneg_of_le_pi a c b
  nlinarith [dispersion u,dispersion v,wavePos (a.trans_lt b) c]

lemma waveCont : Continuous wave := by unfold wave; fun_prop

lemma trig (k : ℕ) (t : ℝ) :
    U k (wave t)*sin t = sin (((k:ℝ)+1)*t) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one =>
    rw [U,dispersion]
    norm_num
    rw [sin_two_mul]
    ring
  | more k h g =>
    rw [U,dispersion, sub_mul, mul_assoc, g,h]
    push_cast
    have e := sin_add (((k:ℝ)+1+1)*t) t
    have f := sin_sub (((k:ℝ)+1+1)*t) t
    rw [show ((k:ℝ)+1+1)*t+t=(k+2+1)*t by ring] at e
    rw [show ((k:ℝ)+1+1)*t-t=(k+1)*t by ring] at f
    linarith

lemma onShell {k : ℕ} {t : ℝ} (a : 0 < t) (b : t < π)
    (h : sin (((k:ℝ)+3)*t) = 0) : U (k+2) (wave t) = 0 := by
  have f := trig (k+2) t
  push_cast at f
  rw [show (k:ℝ)+2+1=k+3 by ring,h] at f
  exact (mul_eq_zero.mp f).resolve_right (sin_pos_of_pos_of_lt_pi a b).ne'

lemma free (k : ℕ) : D k 0 0 = U (k+2) := by funext z; simp [D,A]

lemma harmonic {k : ℕ} {t : ℝ} (a : 0 < t) (b : 2*t < π)
    (h : ((k:ℝ)+3)*t = π) :
    Pair (D k 0 0) (wave t) (wave (2*t)) := by
  rw [free]
  have c : t < π := by linarith
  have tt : ((k:ℝ)+3)*(2*t) = 2*π := by linarith
  have d := waveMono a.le (show t < 2*t by linarith) b.le
  refine ⟨wavePos a c.le,d,onShell a c (by rw [h,sin_pi]),
    onShell (by linarith) b (by rw [tt,sin_two_pi]),?_⟩
  intro z hz e
  have w0 : wave 0 = 0 := by simp [wave]
  have g : z ∈ Icc (wave 0) (wave (2*t)) := by rwa [w0]
  obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc (show 0 ≤ 2*t by linarith) waveCont.continuousOn g
  have rp : 0 < r := hr.1.lt_of_ne (by
    intro l
    subst r
    rw [w0,zeroU] at e
    exact (show 0 < ((k+2:ℕ):ℝ)+1 by positivity).ne' e)
  have ns := trig (k+2) r
  rw [e,zero_mul] at ns
  push_cast at ns
  rw [show (k:ℝ)+2+1=k+3 by ring] at ns
  rcases lt_trichotomy r t with l|l|l
  · exact ((sin_pos_of_pos_of_lt_pi (show 0 < ((k:ℝ)+3)*r by positivity)
      ((mul_lt_mul_of_pos_left l (show 0 < (k:ℝ)+3 by positivity)).trans_eq h)).ne ns).elim
  · exact Or.inl (congrArg wave l)
  rcases hr.2.eq_or_lt with j|j
  · exact Or.inr (congrArg wave j)
  have l₁ := mul_lt_mul_of_pos_left l (show 0 < (k:ℝ)+3 by positivity)
  have l₂ := mul_lt_mul_of_pos_left j (show 0 < (k:ℝ)+3 by positivity)
  have q := sin_pos_of_pos_of_lt_pi (show 0 < ((k:ℝ)+3)*r-π by linarith) (by linarith)
  rw [sin_sub_pi,← ns] at q
  linarith

lemma waveDeriv (t : ℝ) : HasDerivAt wave (cos (t/2)) t := by
  have e := (((hasDerivAt_id' t).div_const 2).sin).const_mul 2
  convert e using 1
  ring

lemma onRatio {k : ℕ} {t : ℝ} (a : 0 < t) (b : t < π)
    (h : sin (((k:ℝ)+3)*t) = 0) :
    B k (wave t) / deriv (D k 0 0) (wave t) =
      -(wave t)^5 * (4-(wave t)^2) * cos t / (2*((k:ℝ)+3)) := by
  rw [free]
  have l := onShell a b h
  have j := sin_pos_of_pos_of_lt_pi a b
  have r := trig k t
  rw [show ((k:ℝ)+1)*t = (k+3)*t - 2*t by ring, sin_sub, h, sin_two_mul] at r
  have d := ((uni (k+2) (wave t)).differentiableAt.hasDerivAt.comp t
    (waveDeriv t)).mul (hasDerivAt_sin t)
  have ew : (fun z => (U (k+2) ∘ wave) z * sin z) = fun z => sin (((k:ℝ)+3)*z) := by
    funext z
    have g := trig (k+2) z
    push_cast at g
    rw [show (k:ℝ)+2+1=k+3 by ring] at g
    exact g
  rw [ew] at d
  have eq := d.unique (((hasDerivAt_id' t).const_mul ((k:ℝ)+3)).sin)
  simp only [Function.comp_apply,l,zero_mul,add_zero,mul_one] at eq
  have nd : deriv (U (k+2)) (wave t) ≠ 0 := by
    intro z
    have m := sin_sq_add_cos_sq (((k:ℝ)+3)*t)
    rw [h] at m
    have ne : cos (((k:ℝ)+3)*t) ≠ 0 := by intro g; rw [g] at m; norm_num at m
    have n : 0 < (k:ℝ)+3 := by positivity
    simp [z,ne,n.ne'] at eq
  have zz : wave t * (4-(wave t)^2) = 4*cos (t/2)*sin t := by
    have d₂ := sin_two_mul (t/2)
    rw [show 2*(t/2)=t by ring] at d₂
    unfold wave
    rw [d₂]
    linear_combination -8*sin (t/2) * sin_sq_add_cos_sq (t/2)
  have ru : U k (wave t) = -2*cos (((k:ℝ)+3)*t)*cos t := by
    apply mul_right_cancel₀ j.ne'
    linarith
  have nn : 0 < (k:ℝ)+3 := by positivity
  unfold B
  rw [ru,div_eq_div_iff nd (by positivity)]
  linear_combination 4*(wave t)^4*cos t * eq +
    (wave t)^4 * cos t * deriv (U (k+2)) (wave t) * zz

lemma initial {k : ℕ} (h : 2 ≤ k) : 0 < score k 0 0 := by
  let t := π/((k:ℝ)+3)
  have kn : (2:ℝ) ≤ k := by exact_mod_cast h
  have np : 0 < (k:ℝ)+3 := by positivity
  have a : 0 < t := by unfold t; positivity
  have e : ((k:ℝ)+3)*t = π := by unfold t; field_simp
  have b : 2*t < π := by nlinarith
  have tt : ((k:ℝ)+3)*(2*t) = 2*π := by linarith
  have m := pick (harmonic a b e)
  unfold score
  rw [m.1,m.2,onRatio a (by linarith) (by rw [e,sin_pi]),
    onRatio (by linarith) b (by rw [tt,sin_two_pi])]
  have ct : 4/5 < cos t := by
    have f := cos_le_cos_of_nonneg_of_le_pi a.le (show π/5 ≤ π by linarith [pi_pos])
      (show t ≤ π/5 by nlinarith)
    have j := quadratic_root_cos_pi_div_five
    change 4 * cos (π/5)^2 - 2*cos (π/5) - 1 = 0 at j
    have q := cos_pos_of_mem_Ioo (show π/5 ∈ Ioo (-(π/2)) (π/2) by
      constructor <;> linarith [pi_pos])
    nlinarith
  have dt : 1/4 < cos (2*t) := by rw [cos_two_mul]; nlinarith
  have xp := wavePos a (show t ≤ π by linarith)
  have yp := wavePos (show 0 < 2*t by positivity) b.le
  have lm : (3/2)*wave t < wave (2*t) := by
    have f : (wave (2*t))^2 = (wave t)^2*(2+2*cos t) := by
      rw [dispersion,dispersion,cos_two_mul];ring
    nlinarith [mul_pos (sq_pos_of_pos xp) (sub_pos.mpr ct)]
  have xy := pow_lt_pow_left₀ lm (by positivity) (by decide : 5 ≠ 0)
  have l : 4*(wave t)^5 < (wave (2*t))^5 * (4-(wave (2*t))^2) * cos (2*t) := by
    have g : 5/2 < 4-(wave (2*t))^2 := by rw [dispersion]; linarith
    have j := mul_lt_mul_of_pos_right g (pow_pos yp 5)
    have i := mul_lt_mul_of_pos_left dt (mul_pos (pow_pos yp 5) (show 0 < 4-(wave (2*t))^2 by linarith))
    linarith [pow_pos xp 5]
  have u : (wave t)^5 * (4-(wave t)^2) * cos t ≤ 4*(wave t)^5 := by
    have t₁ := mul_le_mul_of_nonneg_left (cos_le_one t)
      (mul_nonneg (pow_pos xp 5).le (show 0 ≤ 4-(wave t)^2 by rw [dispersion]; linarith))
    linarith [pow_pos xp 7]
  rw [sub_pos,div_lt_div_iff_of_pos_right (by positivity)]
  linarith

end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass
variable {k : ℕ} {s p : ℝ}

def admissible : Set (ℝ × ℝ) := {t | 0 ≤ t.1 ∧ t.2 ∈ budget t.1}
def cur (k : ℕ) (t : ℝ × ℝ) := D k t.1 t.2
def low (k : ℕ) (t : ℝ × ℝ) := X k t.1 t.2
def high (k : ℕ) (t : ℝ × ℝ) := Y k t.1 t.2

lemma smoothD (k : ℕ) :
    Continuous (fun z : (ℝ × ℝ) × ℝ => cur k z.1 z.2) ∧
    Continuous (fun z : (ℝ × ℝ) × ℝ => deriv (cur k z.1) z.2) := by
  let f := fun w : ℝ => w^2*U (k+1) w
  have a : ∀ w, AnalyticAt ℝ f w := fun w => (analyticAt_id.pow 2).mul (uni _ w)
  have C : ∀ g : ℝ → ℝ, (∀ z, AnalyticAt ℝ g z) → Continuous g ∧ Continuous (deriv g) :=
    fun g h => ⟨continuous_iff_continuousAt.mpr fun z => (h z).continuousAt,
      continuous_iff_continuousAt.mpr fun z => (h z).deriv.continuousAt⟩
  have c := C _ (uni (k+2))
  have e := C _ a
  have b := C _ (anB k)
  have r : ∀ t, cur k t = fun w => U (k+2) w - t.1*f w + t.2*B k w := by
    intro t; funext w; unfold cur D A f; ring
  constructor
  · simp only [r]
    exact ((c.1.comp continuous_snd).sub ((continuous_fst.fst).mul
      (e.1.comp continuous_snd))).add (continuous_fst.snd.mul (b.1.comp continuous_snd))
  have d : ∀ t w, deriv (cur k t) w = deriv (U (k+2)) w - t.1*deriv f w + t.2*deriv (B k) w := by
    intro t w
    rw [r]
    exact (((uni (k+2) w).differentiableAt.hasDerivAt.sub
      ((a w).differentiableAt.hasDerivAt.const_mul t.1)).add
      ((anB k w).differentiableAt.hasDerivAt.const_mul t.2)).deriv
  simp only [d]
  exact ((c.2.comp continuous_snd).sub (continuous_fst.fst.mul
    (e.2.comp continuous_snd))).add (continuous_fst.snd.mul (b.2.comp continuous_snd))

lemma after {f : ℝ → ℝ} {x b : ℝ} (h : f x = 0) (d : 0 < deriv f x) (l : x < b) :
    ∃ z ∈ Ioo x b, 0 < f z := by
  have t := (differentiableAt_of_deriv_ne_zero d.ne').hasDerivAt
  have v := (hasDerivAt_iff_tendsto_slope.mp t).mono_left (nhdsGT_le_nhdsNE x)
  obtain ⟨z,⟨g,j⟩,u⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds l |>.filter_mono nhdsWithin_le_nhds)).and
    (v.eventually (Ioi_mem_nhds d))).exists
  refine ⟨z,⟨g,j⟩,?_⟩
  change 0 < slope f x z at u
  rw [slope_def_field,h,sub_zero] at u
  exact (div_pos_iff_of_pos_right (sub_pos.mpr g)).mp u

lemma motion (k : ℕ) : ContinuousOn (low k) admissible ∧ ContinuousOn (high k) admissible := by
  have c := (smoothD k).1
  have d := (smoothD k).2
  have ct (a : ℝ) : Continuous (fun t : ℝ × ℝ => cur k t a) :=
    c.comp (continuous_id.prodMk continuous_const)
  have before (t : ℝ × ℝ) (ht : t ∈ admissible) (b : ℝ) (l : b < high k t) :
      ∀ᶠ q in 𝓝 t, ∀ z ∈ Icc 0 b, cur k q z ≠ 0 ∨ deriv (cur k q) z < 0 := by
    obtain ⟨h,r,_⟩ := signs k ht.1 ht.2
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z hz
    by_cases e : cur k t z = 0
    · have f := (correct k ht.1 ht.2).only z ⟨hz.1,hz.2.trans l.le⟩ e
      have x : z = low k t := f.resolve_right (hz.2.trans_lt l).ne
      have m : deriv (cur k t) z < 0 := x.symm ▸ r
      exact ((d.continuousAt (x := (t,z))).eventually (Iio_mem_nhds m)).mono
        fun _ u => Or.inr u
    exact ((c.continuousAt (x := (t,z))).eventually_ne e).mono fun _ u => Or.inl u
  have belowX (t : ℝ × ℝ) (ht : t ∈ admissible) (b : ℝ) (l : low k t < b) :
      ∀ᶠ q in 𝓝[admissible] t, low k q < b := by
    have h := (signs k ht.1 ht.2).1
    obtain ⟨z,hz,j⟩ := exists_between (lt_min l (show low k t < high k t from h.lt))
    have m : cur k t z < 0 := h.between _ ⟨hz,(lt_min_iff.mp j).2⟩
    filter_upwards [self_mem_nhdsWithin,
      ((ct z).continuousAt.eventually (Iio_mem_nhds m)).filter_mono nhdsWithin_le_nhds]
      with q hq g
    have f := (signs k hq.1 hq.2).1
    refine lt_of_le_of_lt ?_ (lt_min_iff.mp j).1
    exact le_of_not_gt fun w => not_lt.mpr (f.before z ⟨h.pos.trans hz,w⟩).le g
  constructor
  · intro t ht
    apply tendsto_order.mpr
    refine ⟨?_,belowX t ht⟩
    intro b l
    have f : ∀ᶠ q in 𝓝 t, ∀ z ∈ Icc 0 b, cur k q z ≠ 0 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro z hz
      have m : cur k t z ≠ 0 := by
        rcases hz.1.eq_or_lt with e|e
        · subst z; exact (origin k _ _).ne'
        exact ((signs k ht.1 ht.2).1.before _ ⟨e,hz.2.trans_lt l⟩).ne'
      exact (c.continuousAt (x := (t,z))).eventually_ne m
    filter_upwards [self_mem_nhdsWithin,f.filter_mono nhdsWithin_le_nhds] with q hq g
    have v := correct k hq.1 hq.2
    exact lt_of_not_ge fun w => g _ ⟨v.pos.le,w⟩ v.fst
  · intro t ht
    apply tendsto_order.mpr
    constructor
    · intro b l
      filter_upwards [self_mem_nhdsWithin,(before t ht b l).filter_mono nhdsWithin_le_nhds]
        with q hq g
      obtain ⟨v,_,w⟩ := signs k hq.1 hq.2
      exact lt_of_not_ge fun r => (not_lt.mpr w.le)
        ((g _ ⟨(v.pos.trans v.lt).le,r⟩).resolve_left (not_not.mpr v.snd))
    intro b l
    obtain ⟨v,_,w⟩ := signs k ht.1 ht.2
    obtain ⟨z,hz,j⟩ := after v.snd w l
    filter_upwards [self_mem_nhdsWithin,belowX t ht z (v.lt.trans hz.1),
      ((ct z).continuousAt.eventually (Ioi_mem_nhds j)).filter_mono nhdsWithin_le_nhds]
      with q hq i g
    exact lt_of_le_of_lt (le_of_not_gt fun r => not_lt.mpr (le_of_lt g)
      ((signs k hq.1 hq.2).1.between z ⟨i,r⟩)) hz.2

lemma quotient_cont (u : ℝ → ℝ) (v : (ℝ × ℝ) × ℝ → ℝ) (g : Continuous u) (c : Continuous v)
    (f : ℝ × ℝ → ℝ) (h : ContinuousOn f admissible)
    (n : ∀ t ∈ admissible, v (t,f t) ≠ 0) :
    ContinuousOn (fun t => u (f t) / v (t,f t)) admissible := by
  have cg : ContinuousOn (fun t => u (f t)) admissible := g.comp_continuousOn h
  have cd : ContinuousOn (fun t => v (t,f t)) admissible :=
    c.comp_continuousOn (continuousOn_id.prodMk h)
  exact cg.div cd n

lemma score_cont (k : ℕ) :
    ContinuousOn (fun t : ℝ × ℝ => score k t.1 t.2) admissible := by
  obtain ⟨a,b⟩ := motion k
  have x : ∀ t ∈ admissible, deriv (cur k t) (low k t) ≠ 0 :=
    fun t ht => (signs k ht.1 ht.2).2.1.ne
  have y : ∀ t ∈ admissible, deriv (cur k t) (high k t) ≠ 0 :=
    fun t ht => (signs k ht.1 ht.2).2.2.ne'
  have g : Continuous (B k) := continuous_iff_continuousAt.mpr fun w => (anB k w).continuousAt
  have Q := quotient_cont _ _ g (smoothD k).2
  exact (Q (low k) a x).sub (Q (high k) b y)

end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass

lemma nearZero (f : ℝ × ℝ → ℝ) (c : ContinuousOn f admissible) (w : 0 < f (0,0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, ∀ p ∈ budget s, 0 < f (s,p) := by
  have g : (0,0) ∈ admissible := ⟨le_rfl,le_rfl,by norm_num⟩
  have ev : {t : ℝ × ℝ | 0 < f t} ∈ 𝓝[admissible] (0,0) :=
    (c _ g).eventually (Ioi_mem_nhds w)
  obtain ⟨r,hr,i⟩ := Metric.mem_nhdsWithin_iff.mp ev
  refine ⟨min r 1,lt_min hr one_pos,?_⟩
  intro s hs p b
  have j := lt_min_iff.mp hs.2
  have l : p < r := by nlinarith [b.2,hs.1,j.1,j.2]
  have v : (s,p) ∈ Metric.ball (0,0) r := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simpa [Real.dist_eq,abs_of_pos hs.1,abs_of_nonneg b.1] using (max_lt j.1 l)
  exact i ⟨v,hs.1.le,b⟩

lemma small {k : ℕ} (h : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, StrictMonoOn (gap k s) (budget s) := by
  obtain ⟨δ,hδ,i⟩ := nearZero _ (score_cont k) (initial h)
  refine ⟨δ,hδ,?_⟩
  intro s hs
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun _ hp => (regular k hs.1.le hp).continuousAt.continuousWithinAt
  intro p hp
  have b : p ∈ budget s := interior_subset hp
  rw [← score_eq k hs.1.le b]
  exact i s hs p b

lemma eventualHeavy (k : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ s ≥ L, Heavy k s := by
  cases k with
  | zero => exact ⟨1,one_pos,fun _ _ => Or.inl rfl⟩
  | succ n =>
    obtain ⟨a,h⟩ := poleEx n
    have f := sq_pos_of_pos h.pos
    refine ⟨2/a^2,by positivity,fun s hs => Or.inr ⟨a,h,?_⟩⟩
    linarith [(div_le_iff₀ f).mp hs]

def diff (k : ℕ) (s : ℝ) := gap k s (s^2/4) - gap k s 0

lemma diff_aux (f : ℝ × ℝ → ℝ) (c : ContinuousOn f admissible) :
    ContinuousOn (fun s => f (s,s^2/4) - f (s,0)) (Ici 0) := by
  have g : Continuous (fun s : ℝ => (s,s^2/4)) := by fun_prop
  have h : Continuous (fun s : ℝ => (s,(0:ℝ))) := by fun_prop
  have u : MapsTo (fun s : ℝ => (s,s^2/4)) (Ici 0) admissible :=
    fun s hs => ⟨hs,by change 0 ≤ s^2/4; positivity,le_rfl⟩
  have v : MapsTo (fun s : ℝ => (s,(0:ℝ))) (Ici 0) admissible :=
    fun s hs => ⟨hs,le_rfl,by change 0 ≤ s^2/4; positivity⟩
  exact (c.comp g.continuousOn u).sub (c.comp h.continuousOn v)

lemma diff_cont (k : ℕ) : ContinuousOn (diff k) (Ici 0) :=
  diff_aux (fun t => gap k t.1 t.2) ((motion k).2.sub (motion k).1)

lemma ends {s : ℝ} (h : 0 < s) :
    0 ∈ budget s ∧ s^2/4 ∈ budget s ∧ 0 < s^2/4 :=
  ⟨⟨le_rfl,by positivity⟩,⟨by positivity,le_rfl⟩,by positivity⟩

theorem tie {k : ℕ} (h : 2 ≤ k) : ∃ s : ℝ, 0 < s ∧ diff k s = 0 := by
  obtain ⟨δ,hd,f⟩ := small h
  obtain ⟨L,hl,g⟩ := eventualHeavy k
  have a : 0 < δ/2 := by positivity
  have b : 0 < L+δ := by positivity
  obtain ⟨i,j,l⟩ := ends a
  obtain ⟨u,v,w⟩ := ends b
  have p : 0 < diff k (δ/2) := sub_pos.mpr (f _ ⟨a,by linarith⟩ i j l)
  have n : diff k (L+δ) < 0 := sub_neg.mpr (heavy_drop k b.le (g _ (by linarith)) u v w)
  have c : ContinuousOn (diff k) (Icc (δ/2) (L+δ)) :=
    (diff_cont k).mono (fun z hz => a.le.trans hz.1)
  obtain ⟨s,hs,e⟩ := intermediate_value_Ioo' (by linarith) c
    (show 0 ∈ Ioo (diff k (L+δ)) (diff k (δ/2)) from ⟨n,p⟩)
  exact ⟨s,a.trans hs.1,e⟩

lemma varies (k : ℕ) {s : ℝ} (h : 0 < s) :
    ∃ p ∈ Ioo 0 (s^2/4), gap k s p ≠ gap k s 0 := by
  by_contra! e
  obtain ⟨x,hx,hy⟩ := exists_between (ends h).2.2
  apply nonflat k h.le (show x ∈ budget s from ⟨hx.le,hy.le⟩)
  filter_upwards [Ioo_mem_nhds hx hy] with p hp using (e p hp).trans (e x ⟨hx,hy⟩).symm

/-- At a positive tie load, at least one optimization problem excludes both extremes. -/
theorem interior_phase {k : ℕ} (h : 2 ≤ k) :
    ∃ s : ℝ, 0 < s ∧ diff k s = 0 ∧
      ∃ r : ℝ → ℝ → Prop, (r = (· ≤ ·) ∨ r = (· ≥ ·)) ∧
      (target k s r).Nonempty ∧ target k s r ⊆ Ioo 0 (s^2/4) := by
  obtain ⟨s,hs,e⟩ := tie h
  obtain ⟨p,hp,t⟩ := varies k hs
  have eq := sub_eq_zero.mp e
  have u : p ∈ budget s := ⟨hp.1.le,hp.2.le⟩
  have aux (r : ℝ → ℝ → Prop) (hr : r = (· ≤ ·) ∨ r = (· ≥ ·))
      (w : ¬ r (gap k s 0) (gap k s p)) :
      (target k s r).Nonempty ∧ target k s r ⊆ Ioo 0 (s^2/4) := by
    refine ⟨(allocation k hs.le r hr).2.2.1,?_⟩
    intro q hq
    have b := (((phase k hs.le).2.2 r hr).2 q).mpr hq
    have j := b.2 p u
    have ne : gap k s q ≠ gap k s 0 := fun r => w (r ▸ j)
    exact ⟨b.1.1.lt_of_ne (fun z => ne (congrArg (gap k s) z.symm)),
      b.1.2.lt_of_ne (fun z => ne ((congrArg (gap k s) z).trans eq))⟩
  refine ⟨s,hs,e,?_⟩
  rcases lt_or_gt_of_ne t with l|l
  · exact ⟨(· ≤ ·),Or.inl rfl,aux _ (Or.inl rfl) (not_le.mpr l)⟩
  · exact ⟨(· ≥ ·),Or.inr rfl,aux _ (Or.inr rfl) (not_le.mpr l)⟩

end EndMass

noncomputable section
open Set Filter Topology
namespace EndMass

/-- A division-free sensitivity recurrence in the frequency variable. -/
def V : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, w => -2*w
  | k+2, w => (2-w^2)*V (k+1) w - 2*w*U (k+1) w - V k w

def J (k : ℕ) (s p w : ℝ) :=
  V (k+2) w - s*(2*w*U (k+1) w + w^2*V (k+1) w) +
    p*(4*w^3*U k w + w^4*V k w)

theorem du (k : ℕ) (w : ℝ) : HasDerivAt (U k) (V k w) w := by
  have d := (hasDerivAt_const w (2:ℝ)).sub ((hasDerivAt_id' w).pow 2)
  induction k using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const _ _
  | one =>
    have eq : 0 - (↑(2:ℕ) * w^(2-1:ℕ) * 1) = -2*w := by norm_num
    rw [eq] at d
    exact d
  | more k a b =>
    have g := (d.mul b).sub a
    have eq : (0 - (↑(2:ℕ) * w^(2-1:ℕ) * 1))*U (k+1) w +
        (2-w^2)*V (k+1) w - V k w = V (k+2) w := by
      rw [V]
      norm_num
      ring
    rw [eq] at g
    exact g

lemma jac (k : ℕ) (s p w : ℝ) : deriv (D k s p) w = J k s p w := by
  have t := ((du (k+2) w).sub ((((hasDerivAt_id' w).pow 2).const_mul s).mul (du (k+1) w))).add
    ((((hasDerivAt_id' w).pow 4).mul (du k w)).const_mul p)
  unfold D A B J
  rw [t.deriv]
  norm_num
  ring

/-- Only addition, multiplication, order and real roots are required. -/
def entry (k : ℕ) (s p x y : ℝ) :=
  0 ≤ p ∧ 4*p ≤ s^2 ∧ Pair (D k s p) x y ∧
    (p = 0 ∨ 4*p = s^2 ∨ B k x * J k s p y = B k y * J k s p x)

def table (k : ℕ) (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {t | entry k s t.1 t.2.1 t.2.2}

def chosen (k : ℕ) (s : ℝ) (r : ℝ → ℝ → Prop) (p : ℝ) :=
  ∃ x y, entry k s p x y ∧ ∀ q z w, entry k s q z w → r (y-x) (w-z)

variable {k : ℕ} {s p x y : ℝ}

lemma row (hs : 0 ≤ s) : entry k s p x y ↔
    p ∈ candidates k s ∧ x = X k s p ∧ y = Y k s p := by
  have aux (hp : p ∈ budget s) : score k s p = 0 ↔
      B k (X k s p) * J k s p (Y k s p) = B k (Y k s p) * J k s p (X k s p) := by
    obtain ⟨_,a,b⟩ := signs k hs hp
    unfold score
    rw [sub_eq_zero,div_eq_div_iff a.ne b.ne',jac,jac]
  constructor
  · rintro ⟨a,b,h,f⟩
    have hp : p ∈ budget s := ⟨a,by linarith⟩
    obtain ⟨e,t⟩ := pick h
    rw [← e,← t] at f
    refine ⟨⟨hp,?_⟩,e.symm,t.symm⟩
    rw [aux hp]
    rcases f with z|z|z
    · exact Or.inl z
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr z)
  rintro ⟨⟨hp,h⟩,rfl,rfl⟩
  refine ⟨hp.1,by linarith [hp.2],correct k hs hp,?_⟩
  rcases h with z|z|z
  · exact Or.inl z
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr ((aux hp).mp z))

lemma tables (k : ℕ) (hs : 0 ≤ s) : (table k s).Finite := by
  apply ((finite_list k hs).image (fun p => (p, X k s p, Y k s p))).subset
  rintro ⟨p,x,y⟩ h
  obtain ⟨i,rfl,rfl⟩ := (row (k := k) (p := p) (x := x) (y := y) hs).mp h
  exact ⟨p,i,rfl⟩

lemma choose_iff (hs : 0 ≤ s) {r : ℝ → ℝ → Prop} :
    chosen k s r p ↔ p ∈ target k s r := by
  constructor
  · rintro ⟨x,y,h,u⟩
    obtain ⟨i,rfl,rfl⟩ := (row hs).mp h
    exact ⟨i,fun q j => u q _ _ ((row hs).mpr ⟨j,rfl,rfl⟩)⟩
  intro h
  refine ⟨_,_,(row hs).mpr ⟨h.1,rfl,rfl⟩,?_⟩
  intro q z w a
  obtain ⟨i,rfl,rfl⟩ := (row hs).mp a
  exact h.2 _ i

/-- Complete phase test in the original loads, with all ties.
    k is the number of unit interior sites. -/
theorem decision (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (table k s).Finite ∧
    ∀ r : ℝ → ℝ → Prop, (r = (· ≤ ·) ∨ r = (· ≥ ·)) →
    (∃ p, chosen k s r p) ∧
    (∀ p, chosen k s r p → ∃ u v, wins k s r u v ∧ u*v = p) ∧
    (∀ u v, wins k s r u v ↔ 0 ≤ u ∧ 0 ≤ v ∧ u+v=s ∧ chosen k s r (u*v)) ∧
    (wins k s r s 0 ↔ chosen k s r 0) ∧
    (wins k s r (s/2) (s/2) ↔ chosen k s r (s^2/4)) ∧
    ((∃ u v, wins k s r u v ∧ 0 < u ∧ 0 < v ∧ u ≠ v) ↔
      ∃ p ∈ Ioo 0 (s^2/4), chosen k s r p) := by
  refine ⟨tables k hs,?_⟩
  intro r hr
  obtain ⟨_,_,⟨p,hp⟩,ex,ck,_⟩ := allocation k hs r hr
  have c (u v : ℝ) : wins k s r u v ↔ 0 ≤ u ∧ 0 ≤ v ∧ u+v=s ∧ chosen k s r (u*v) := by
    rw [choose_iff hs,ck]
  refine ⟨⟨p,(choose_iff hs).mpr hp⟩,fun q h => ex q ((choose_iff hs).mp h),c,?_,?_,?_⟩
  · simp [c,hs]
  · rw [c,show s/2*(s/2)=s^2/4 by ring]
    simp [show 0 ≤ s/2 by positivity]
  constructor
  · rintro ⟨u,v,h,hu,hv,n⟩
    obtain ⟨_,_,e,t⟩ := (c u v).mp h
    exact ⟨u*v,⟨mul_pos hu hv,by rw [← e]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr n)]⟩,t⟩
  rintro ⟨q,hq,t⟩
  obtain ⟨u,v,h,e⟩ := ex q ((choose_iff hs).mp t)
  obtain ⟨hu,hv,g,_⟩ := (c u v).mp h
  have j := hq.1
  have i := hq.2
  refine ⟨u,v,h,hu.lt_of_ne ?_,hv.lt_of_ne ?_,?_⟩
  · intro z; rw [← z,zero_mul] at e; linarith
  · intro z; rw [← z,mul_zero] at e; linarith
  · intro z; rw [← g,z] at i; rw [z] at e; nlinarith

end EndMass

namespace EndMass
noncomputable section
open Set Filter Topology

lemma path_aux (G : ℝ × ℝ → ℝ) (g : ContinuousOn G admissible) {s : ℝ} {f : ℝ → ℝ}
    (c : ContinuousAt f s) (e : ∀ᶠ t in 𝓝 s, (t, f t) ∈ admissible) :
    ContinuousAt (fun t => G (t, f t)) s := by
  have i : Tendsto (fun t => (t,f t)) (𝓝 s) (𝓝[admissible] (s,f s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_id.prodMk_nhds c,e⟩
  exact (g _ e.self_of_nhds).tendsto.comp i

lemma gap_path {k : ℕ} {s : ℝ} {f : ℝ → ℝ}
    (c : ContinuousAt f s) (e : ∀ᶠ t in 𝓝 s, (t, f t) ∈ admissible) :
    ContinuousAt (fun t => gap k t (f t)) s :=
  path_aux (fun z => gap k z.1 z.2) ((motion k).2.sub (motion k).1) c e

lemma separation {s p : ℝ} (k : ℕ) (hs : 0 < s) (hp : p ∈ Ioo 0 (s^2/4))
    (h : diff k s = 0) (w : gap k s p ≠ gap k s 0) :
    ∃ r : ℝ → ℝ → Prop, (r = (· ≤ ·) ∨ r = (· ≥ ·)) ∧
      ∀ᶠ t in 𝓝 s, 0 < t ∧ p ∈ budget t ∧ ¬r (gap k t 0) (gap k t p) ∧
        ¬r (gap k t (t^2/4)) (gap k t p) := by
  have c : ContinuousAt (fun t : ℝ => t^2/4) s := by fun_prop
  have pos := eventually_gt_nhds hs
  have b : ∀ᶠ t in 𝓝 s, p ∈ budget t :=
    (c.eventually (Ioi_mem_nhds hp.2)).mono fun _ v => ⟨hp.1.le,le_of_lt v⟩
  have a₁ := gap_path (k := k) (f := fun _ => (0:ℝ)) continuousAt_const
    (pos.mono fun _ t => ⟨t.le,(ends t).1⟩)
  have a₂ := gap_path (k := k) c (pos.mono fun _ t => ⟨t.le,(ends t).2.1⟩)
  have a₃ := gap_path (k := k) (f := fun _ => p) continuousAt_const
    ((pos.and b).mono fun _ t => ⟨t.1.le,t.2⟩)
  have e : gap k s (s^2/4) = gap k s 0 := sub_eq_zero.mp h
  rcases lt_or_gt_of_ne w with l|l
  · refine ⟨(· ≤ ·),Or.inl rfl,?_⟩
    filter_upwards [pos,b,a₃.eventually_lt a₁ l,a₃.eventually_lt a₂ (l.trans_eq e.symm)]
      with t i j m n using ⟨i,j,not_le.mpr m,not_le.mpr n⟩
  · refine ⟨(· ≥ ·),Or.inr rfl,?_⟩
    filter_upwards [pos,b,a₁.eventually_lt a₃ l,a₂.eventually_lt a₃ (e.trans_lt l)]
      with t i j m n using ⟨i,j,not_le.mpr m,not_le.mpr n⟩

theorem open_phase {k : ℕ} (h : 2 ≤ k) :
    ∃ s : ℝ, 0 < s ∧ diff k s = 0 ∧
      ∃ r : ℝ → ℝ → Prop, (r = (· ≤ ·) ∨ r = (· ≥ ·)) ∧
        ∀ᶠ t in 𝓝 s, 0 < t ∧ (target k t r).Nonempty ∧ target k t r ⊆ Ioo 0 (t^2/4) := by
  obtain ⟨s,hs,e⟩ := tie h
  obtain ⟨p,hp,w⟩ := varies k hs
  obtain ⟨r,hr,a⟩ := separation k hs hp e w
  refine ⟨s,hs,e,r,hr,?_⟩
  filter_upwards [a] with t ht
  obtain ⟨i,j,m,n⟩ := ht
  refine ⟨i,(allocation k i.le r hr).2.2.1,?_⟩
  intro q hq
  have b := (((phase k i.le).2.2 r hr).2 q).mpr hq
  have v := b.2 p j
  exact ⟨b.1.1.lt_of_ne (fun z => m (z.symm ▸ v)),b.1.2.lt_of_ne (fun z => n (z ▸ v))⟩
end
end EndMass

#print axioms EndMass.allocation
#print axioms EndMass.phase
#print axioms EndMass.heavy_opt
#print axioms EndMass.same_product
#print axioms EndMass.poleEx
#print axioms EndMass.short
#print axioms EndMass.small
#print axioms EndMass.interior_phase
#print axioms EndMass.eventualHeavy
#print axioms EndMass.decision
#print axioms EndMass.open_phase
