import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Dispersion, scalar equations and uniqueness on each parity branch.
The auxiliary logarithmic equation is used only below the isolated levels. -/
noncomputable section
namespace Triple
open Real Filter Set Topology

def k (s : ℝ) := arsinh (s / 2)
def E (s : ℝ) := √(4 + s^2)
def t (n : ℕ) (s : ℝ) := exp (-(n:ℝ) * k s)
def m (n : ℕ) (a b s : ℝ) := √(a*(s+b)) * t n s
def O (n : ℕ) (a s : ℝ) := s-a+a*t n s^2
def P (n : ℕ) (a b s : ℝ) := (s-a)*(s-b)-a*(s+b)*t n s^2

theorem Ep (s : ℝ) : 0 < E s := by unfold E; positivity
theorem Es (s : ℝ) : E s ^2 = 4+s^2 := Real.sq_sqrt (by positivity)
theorem tp (n : ℕ) (s : ℝ) : 0 < t n s := exp_pos _
theorem kp {s : ℝ} (h : 0 < s) : 0 < k s := arsinh_pos_iff.mpr (by positivity)
theorem kd (s : ℝ) : HasDerivAt k (E s)⁻¹ s := by
  have h : E s = 2 * √(1+(s/2)^2) := by
    unfold E
    rw [show 4 + s^2 = 2^2 * (1+(s/2)^2) by ring, Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have d := ((hasDerivAt_id' s).div_const 2).arsinh
  rw [smul_eq_mul] at d
  rw [h, mul_inv_rev, ← one_div (2:ℝ)]
  exact d

theorem td (n : ℕ) (s : ℝ) :
    HasDerivAt (t n) (t n s * (-(n:ℝ) * (E s)⁻¹)) s :=
  ((kd s).const_mul (-(n:ℝ))).exp

theorem Em {x y : ℝ} (h : 0 ≤ x) (g : x < y) : E x < E y :=
  Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
theorem tm (n : ℕ) {x y : ℝ} (h : x ≤ y) : t n y ≤ t n x :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (arsinh_le_arsinh.mpr (by linarith)) (by simp))

theorem tc (n : ℕ) : Continuous (t n) := continuous_iff_continuousAt.mpr
  fun s => (td n s).continuousAt

def f (n : ℕ) (a b j s : ℝ) :=
  log a - log (a-s) + j*(log (b+s)-log (b-s)) - 2*(n:ℝ)*k s
def df (n : ℕ) (a b j s : ℝ) :=
  1/(a-s) + j*(2*b/(b^2-s^2)) - 2*(n:ℝ)*(E s)⁻¹

variable {n : ℕ} {a b x y s : ℝ}

theorem fd (n : ℕ) (j : ℝ) (hx : 0 ≤ x) (ha : x < a) (hb : x < b) :
    HasDerivAt (f n a b j) (df n a b j x) x := by
  have h := (((hasDerivAt_const x (log a)).sub
    (((hasDerivAt_id' x).const_sub a).log (by dsimp; linarith))).add
    (((((hasDerivAt_id' x).const_add b).log (by dsimp; linarith)).sub
    (((hasDerivAt_id' x).const_sub b).log (by dsimp; linarith))).const_mul j)).sub
    ((kd x).const_mul (2*(n:ℝ)))
  convert h using 1
  unfold df
  have z : b^2-x^2 = (b+x)*(b-x) := by ring
  rw [z]
  have h1 : a-x ≠ 0 := by linarith
  have h2 : b+x ≠ 0 := by linarith
  have h3 : b-x ≠ 0 := by linarith
  field_simp
  ring_nf
  simp

theorem uniqueLow (j : ℝ) (hj : 0 ≤ j) (hx : 0 < x) (h : x < y)
    (ha : y < a) (hb : y < b) (u : f n a b j x = 0) (v : f n a b j y = 0) : False := by
  have seg (p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ y)
      (h1 : f n a b j p = 0) (h2 : f n a b j q = 0) :
      ∃ z ∈ Ioo p q, df n a b j z = 0 := by
    have d (z : ℝ) (hz : z ∈ Icc p q) := fd n j (hp.trans hz.1)
      (hz.2.trans_lt (hq.trans_lt ha)) (hz.2.trans_lt (hq.trans_lt hb))
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope (f n a b j) (df n a b j) hpq
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => d z (Ioo_subset_Icc_self hz))
    exact ⟨z,hz,by simpa [h1,h2] using e⟩
  obtain ⟨p,hp,ep⟩ := seg 0 x le_rfl hx h.le (by simp [f,k]) u
  obtain ⟨q,hq,eq⟩ := seg x y hx.le h le_rfl u v
  have pq := hp.2.trans hq.1
  have g := one_div_lt_one_div_of_lt (show 0 < a-q by linarith [hq.2])
    (show a-q < a-p by linarith)
  have l := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (show 0 ≤ 2*b by linarith) (show 0 < b^2-q^2 by nlinarith [hq.1,hq.2])
    (show b^2-q^2 ≤ b^2-p^2 by nlinarith [hp.1])) hj
  have r := mul_le_mul_of_nonneg_left (inv_anti₀ (Ep p) (Em hp.1.le pq).le)
    (show 0 ≤ 2*(n:ℝ) by positivity)
  unfold df at ep eq
  linarith

end Triple
end
noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

theorem logt (n : ℕ) (s : ℝ) : log (t n s ^ 2) = -(2*(n:ℝ)*k s) := by
  rw [Real.log_pow,t,Real.log_exp]; push_cast; ring

theorem fo (ha : 0 < a) (h : O n a s = 0) : f n a a 0 s = 0 := by
  unfold O at h
  have eq : a-s = a*t n s^2 := by linarith
  simp only [f,eq,zero_mul,add_zero,Real.log_mul ha.ne' (pow_ne_zero 2 (tp n s).ne'),logt]
  ring

theorem fp (hs : 0 < s) (ha : s < a) (hb : s < b) (h : P n a b s = 0) :
    f n a b 1 s = 0 := by
  unfold P at h
  have eq : (a-s)*(b-s) = a*(s+b)*t n s^2 := by linarith
  have e := congrArg Real.log eq
  rw [Real.log_mul (by linarith) (by linarith),
    Real.log_mul (mul_ne_zero (by linarith) (by linarith)) (pow_ne_zero 2 (tp n s).ne'),
    Real.log_mul (by linarith) (by linarith),add_comm s b,logt] at e
  unfold f
  linarith

theorem sep (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (h : P n a b s = 0) :
    (s < a ∧ s < b) ∨ (a < s ∧ b < s) := by
  have g : 0 < (s-a)*(s-b) := by
    rw [sub_eq_zero.mp h]
    have := tp n s
    positivity
  rcases mul_pos_iff.mp g with e | e
  · right; constructor <;> linarith [e.1,e.2]
  · left; constructor <;> linarith [e.1,e.2]

theorem oh (ha : 0 < a) (h : O n a s = 0) : s < a := by
  unfold O at h
  linarith [mul_pos ha (pow_pos (tp n s) 2)]

theorem ou (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (u : O n a x = 0)
    (v : O n a y = 0) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (uniqueLow 0 le_rfl hx h (oh ha v) (oh ha v) (fo ha u) (fo ha v)).elim
  · exact h
  · exact (uniqueLow 0 le_rfl hy h (oh ha u) (oh ha u) (fo ha v) (fo ha u)).elim

theorem hi_no (ha : 0 < a) (hb : 0 < b) (ax : a < x) (bx : b < x) (xy : x < y)
    (u : P n a b x = 0) (v : P n a b y = 0) : False := by
  have hx := ha.trans ax
  have hy := hx.trans xy
  have l : (x-b)/(x+b) < (y-b)/(y+b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e (z : ℝ) (hz : 0 < z) (p : P n a b z = 0) :
      (z-a)*((z-b)/(z+b)) = a*t n z^2 := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    unfold P at p
    linarith
  have g := mul_lt_mul_of_pos_left l (sub_pos.mpr ax)
  have j := mul_lt_mul_of_pos_right (sub_lt_sub_right xy a)
    (div_pos (sub_pos.mpr (bx.trans xy)) (show 0 < y+b by positivity))
  rw [e x hx u] at g
  rw [e y hy v] at j
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tp n y).le (tm n xy.le) 2) ha.le)) (g.trans j)

def Branch (n : ℕ) (a b : ℝ) (up : Bool) (s : ℝ) : Prop :=
  0 < s ∧ P n a b s = 0 ∧ (if up then a < s else s < a)

theorem side {i : Bool} (ha : 0 < a) (hb : 0 < b) (h : Branch n a b i s) :
    if i then b < s else s < b := by
  have e := h.2.2
  rcases sep ha hb h.1 h.2.1 with g|g <;> cases i <;> simp at e ⊢ <;> linarith [g.2,g.1]

theorem bu {i : Bool} (ha : 0 < a) (hb : 0 < b)
    (u : Branch n a b i x) (v : Branch n a b i y) : x = y := by
  have no (p q : ℝ) (g : Branch n a b i p) (h : Branch n a b i q) (w : p < q) : False := by
    have ap := g.2.2
    have aq := h.2.2
    have bp := side ha hb g
    have bq := side ha hb h
    cases i <;> simp at ap aq bp bq
    · exact uniqueLow 1 zero_le_one g.1 w aq bq (fp g.1 ap bp g.2.1) (fp h.1 aq bq h.2.1)
    · exact hi_no ha hb ap bp w g.2.1 h.2.1
  exact le_antisymm (le_of_not_gt (no y x v u)) (le_of_not_gt (no x y u v))

end Triple
end
noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

open Classical
/-- The odd root, used only on the eventual existence set. -/
def oddRoot (n : ℕ) (a : ℝ) := Classical.epsilon fun s => 0 < s ∧ O n a s = 0
def root (n : ℕ) (a b : ℝ) (i : Bool) := Classical.epsilon fun s => Branch n a b i s
variable {ι : Type*} {L : Filter ι} {N : ι → ℕ} {B S : ι → ℝ}

theorem tl (hn : Tendsto N L atTop) (hx : 0 < x) :
    Tendsto (fun z => t (N z) x) L (𝓝 0) := by
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-k x)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (kp hx)))).comp hn
  exact d.congr fun z => by simp only [Function.comp_apply,← Real.exp_nat_mul,t,neg_mul,mul_neg]

theorem pl (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (hx : 0 < x) (e : x ≠ a) :
    ∀ᶠ z in L, 0 < P (N z) a (B z) x := by
  have h : Tendsto (fun z => P (N z) a (B z) x) L (𝓝 ((x-a)*(x-a))) := by
    simpa [P] using (((tendsto_const_nhds (x := x-a)).mul
      ((tendsto_const_nhds (x := x)).sub hb)).sub
      (((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := x)).add hb)).mul
      ((tl hn hx).pow 2)))
  exact h.eventually (lt_mem_nhds (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr e)]))

theorem bounds (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a))
    (hx : 0 < x) (xa : x < a) (ay : a < y) :
    ∀ᶠ z in L, (0 < oddRoot (N z) a ∧ O (N z) a (oddRoot (N z) a) = 0 ∧
      oddRoot (N z) a ∈ Ioo x y) ∧ ∀ i, Branch (N z) a (B z) i (root (N z) a (B z) i) ∧
        root (N z) a (B z) i ∈ Ioo x y := by
  have h : Tendsto (fun z => O (N z) a x) L (𝓝 (x-a)) := by
    simpa [O] using ((tendsto_const_nhds (x := x-a)).add
      ((tendsto_const_nhds (x := a)).mul ((tl hn hx).pow 2)))
  filter_upwards [hb.eventually (lt_mem_nhds ha),pl hn hb hx xa.ne,
    pl hn hb (ha.trans ay) ay.ne',h.eventually (gt_mem_nhds (sub_neg.mpr xa))]
    with z bz px py ox
  have op : 0 < O (N z) a a := by simpa [O] using mul_pos ha (pow_pos (tp (N z) a) 2)
  have pp : P (N z) a (B z) a < 0 := by
    simp only [P,sub_self,zero_mul,zero_sub,neg_lt_zero]
    exact mul_pos (mul_pos ha (add_pos ha bz)) (pow_pos (tp (N z) a) 2)
  have oc : Continuous (O (N z) a) := by unfold O; have := tc (N z); fun_prop
  have pc : Continuous (P (N z) a (B z)) := by unfold P; have := tc (N z); fun_prop
  constructor
  · obtain ⟨p,hp,ep⟩ := intermediate_value_Ioo xa.le oc.continuousOn (show (0:ℝ) ∈ _ from ⟨ox,op⟩)
    have g : 0 < p ∧ O (N z) a p = 0 := ⟨hx.trans hp.1,ep⟩
    have r : 0 < oddRoot (N z) a ∧ O (N z) a (oddRoot (N z) a) = 0 :=
      epsilon_spec (p := fun s => 0 < s ∧ O (N z) a s = 0) ⟨p,g⟩
    rw [ou ha r.1 g.1 r.2 g.2]
    exact ⟨g.1,g.2,hp.1,hp.2.trans ay⟩
  · intro i
    suffices ∃ p, Branch (N z) a (B z) i p ∧ p ∈ Ioo x y by
      obtain ⟨p,g,hp⟩ := this
      have r : Branch (N z) a (B z) i (root (N z) a (B z) i) :=
        epsilon_spec (p := Branch (N z) a (B z) i) ⟨p,g⟩
      rw [bu ha bz r g]
      exact ⟨g,hp⟩
    cases i
    · obtain ⟨p,hp,ep⟩ := intermediate_value_Ioo' xa.le pc.continuousOn (show (0:ℝ) ∈ _ from ⟨pp,px⟩)
      exact ⟨p,⟨hx.trans hp.1,ep,hp.2⟩,hp.1,hp.2.trans ay⟩
    · obtain ⟨p,hp,ep⟩ := intermediate_value_Ioo ay.le pc.continuousOn (show (0:ℝ) ∈ _ from ⟨pp,py⟩)
      exact ⟨p,⟨ha.trans hp.1,ep,hp.1⟩,xa.trans hp.1,hp.2⟩

theorem limits (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) :
    Tendsto (fun z => oddRoot (N z) a) L (𝓝 a) ∧
    ∀ i, Tendsto (fun z => root (N z) a (B z) i) L (𝓝 a) := by
  have low (x : ℝ) (h : x < a) := bounds ha hn hb
    (show 0 < max x (a/2) by exact lt_max_of_lt_right (by linarith))
    (max_lt h (by linarith)) (show a < a+1 by linarith)
  have high (y : ℝ) (h : a < y) := bounds ha hn hb (half_pos ha) (half_lt_self ha) h
  constructor
  · exact tendsto_order.2 ⟨fun x h => (low x h).mono fun z g =>
      (le_max_left _ _).trans_lt g.1.2.2.1, fun y h => (high y h).mono fun z g => g.1.2.2.2⟩
  · exact fun i => tendsto_order.2 ⟨fun x h => (low x h).mono fun z g =>
      (le_max_left _ _).trans_lt (g.2 i).2.1, fun y h => (high y h).mono fun z g => (g.2 i).2.2⟩
end Triple
end

noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

variable {ι : Type*} {L : Filter ι} {N : ι → ℕ} {B S : ι → ℝ}

theorem tpow (n : ℕ) (s : ℝ) : t n s = (exp (-k s))^n := by
  rw [← Real.exp_nat_mul,t,neg_mul,mul_neg]

theorem tv (ha : 0 < a) (hn : Tendsto N L atTop) (hs : Tendsto S L (𝓝 a)) :
    Tendsto (fun z => t (N z) (S z)) L (𝓝 0) ∧
    Tendsto (fun z => (N z:ℝ) * t (N z) (S z)) L (𝓝 0) := by
  have h : ∀ᶠ z in L, t (N z) (S z) ≤ t (N z) (a/2) :=
    (hs.eventually (lt_mem_nhds (half_lt_self ha))).mono fun z hz => tm _ hz.le
  have d := (tendsto_self_mul_const_pow_of_lt_one (exp_pos (-k (a/2))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (kp (half_pos ha))))).comp hn
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tl hn (half_pos ha))
      (Eventually.of_forall fun z => (tp _ _).le) h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
      (Eventually.of_forall fun z => mul_nonneg (Nat.cast_nonneg _) (tp _ _).le) ?_
    filter_upwards [h] with z hz
    simp only [Function.comp_apply, ← tpow]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

variable {C : ι → ℝ}

/-- A vanishing derivative on moving intervals gives a vanishing divided difference. -/
theorem slopeZero (ha : 0 < a) (hs : Tendsto S L (𝓝 a)) (hc : Tendsto C L (𝓝 a))
    (F D : ι → ℝ → ℝ) (hd : ∀ᶠ z in L, ∀ u, 0 < u → HasDerivAt (F z) (D z u) u)
    (dl : ∀ U : ι → ℝ, Tendsto U L (𝓝 a) → Tendsto (fun z => D z (U z)) L (𝓝 0)) :
    Tendsto (fun z => (F z (S z)-F z (C z))/(S z-C z)) L (𝓝 0) := by
  have w : ∀ᶠ z in L, ∃ u ∈ Icc (min (S z) (C z)) (max (S z) (C z)),
      |(F z (S z)-F z (C z))/(S z-C z)| ≤ |D z u| := by
    filter_upwards [hd,hs.eventually (lt_mem_nhds ha),hc.eventually (lt_mem_nhds ha)]
      with z d ps pc
    have aux (p q : ℝ) (hp : 0 < p) (h : p < q) :=
      exists_hasDerivAt_eq_slope (F z) (D z) h
        (fun u hu => (d u (hp.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu => d u (hp.trans hu.1))
    rcases lt_trichotomy (S z) (C z) with l|e|r
    · obtain ⟨u,hu,g⟩ := aux _ _ ps l
      rw [min_eq_left l.le,max_eq_right l.le]
      exact ⟨u,Ioo_subset_Icc_self hu,by rw [g,← neg_sub (F z (C z)),← neg_sub (C z),neg_div,div_neg,neg_neg]⟩
    · rw [e,min_self,max_self]
      exact ⟨_,left_mem_Icc.mpr le_rfl,by simp⟩
    · obtain ⟨u,hu,g⟩ := aux _ _ pc r
      rw [min_eq_right r.le,max_eq_left r.le]
      exact ⟨u,Ioo_subset_Icc_self hu,by rw [g]⟩
  classical
  let U := fun z => Classical.epsilon fun u => u ∈ Icc (min (S z) (C z)) (max (S z) (C z)) ∧
    |(F z (S z)-F z (C z))/(S z-C z)| ≤ |D z u|
  have W : ∀ᶠ z in L, U z ∈ Icc (min (S z) (C z)) (max (S z) (C z)) ∧
      |(F z (S z)-F z (C z))/(S z-C z)| ≤ |D z (U z)| :=
    w.mono fun _ h => Classical.epsilon_spec h
  have hU : Tendsto U L (𝓝 a) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hs.min hc) (by simpa using hs.max hc)
    (W.mono fun _ h => h.1.1) (W.mono fun _ h => h.1.2)
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using W.mono (fun _ h => h.2))
    (by simpa using (dl U hU).abs)

theorem tsl (ha : 0 < a) (hn : Tendsto N L atTop) (hs : Tendsto S L (𝓝 a))
    (hc : Tendsto C L (𝓝 a)) :
    Tendsto (fun z => (t (N z) (S z)-t (N z) (C z))/(S z-C z)) L (𝓝 0) := by
  refine slopeZero ha hs hc (fun z => t (N z))
    (fun z u => t (N z) u * (-(N z:ℝ) * (E u)⁻¹))
    (Eventually.of_forall fun z u _ => td _ _) ?_
  intro U hu
  have el : Tendsto (fun z => E (U z)) L (𝓝 (E a)) :=
    ((tendsto_const_nhds (x := (4:ℝ))).add (hu.pow 2)).sqrt
  have g := ((tv ha hn hu).2.neg.mul (el.inv₀ (Ep a).ne'))
  rw [neg_zero,zero_mul] at g
  exact g.congr fun z => by simp only; ring

theorem msl (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a))
    (hs : Tendsto S L (𝓝 a)) (hc : Tendsto C L (𝓝 a)) :
    Tendsto (fun z => (m (N z) a (B z) (S z)-m (N z) a (B z) (C z))/(S z-C z)) L (𝓝 0) := by
  refine slopeZero ha hs hc (fun z => m (N z) a (B z))
    (fun z u => (a*1)/(2*√(a*(u+B z))) * t (N z) u +
      √(a*(u+B z)) * (t (N z) u * (-(N z:ℝ)*(E u)⁻¹))) ?_ ?_
  · filter_upwards [hb.eventually (lt_mem_nhds ha)] with z hz u hu
    exact ((((hasDerivAt_id' u).add_const (B z)).const_mul a).sqrt
      (by dsimp; positivity)).mul (td _ _)
  intro U hu
  have el : Tendsto (fun z => E (U z)) L (𝓝 (E a)) :=
    ((tendsto_const_nhds (x := (4:ℝ))).add (hu.pow 2)).sqrt
  have g := ((tv ha hn hu).2.neg.mul (el.inv₀ (Ep a).ne'))
  rw [neg_zero,zero_mul] at g
  have r := ((tendsto_const_nhds (x := a)).mul (hu.add hb)).sqrt
  have l := (((tendsto_const_nhds (x := a*1)).div
    ((tendsto_const_nhds (x := (2:ℝ))).mul r) (by positivity)).mul (tv ha hn hu).1).add (r.mul g)
  rw [mul_zero,mul_zero,add_zero] at l
  exact l.congr fun z => by simp only [Pi.div_apply]; ring
end Triple
end


noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

def F (i : Bool) (d z : ℝ) := (d + if i then √(d^2+4*z^2) else -√(d^2+4*z^2))/2
def X (n : ℕ) (a b : ℝ) (i : Bool) := F i (b-a) (m n a b a)
def Y (n : ℕ) (a b : ℝ) (i : Bool) := F i (a-b) (m n a b b)
def W (n : ℕ) (a : ℝ) := -a * t n a^2

theorem fs (i : Bool) (d z : ℝ) : F i d z * (F i d z - d) = z^2 := by
  have h := Real.sq_sqrt (show 0 ≤ d^2+4*z^2 by positivity)
  cases i <;> simp only [F,Bool.false_eq_true,if_false,if_true] <;> nlinarith

theorem ff {i : Bool} {c d z : ℝ} (e : (s-c)*(s-d) = z^2)
    (g : if i then c < s else s < c) (h : if i then d < s else s < d) :
    s-c = F i (d-c) z := by
  have r : (d-c)^2+4*z^2 = (2*s-c-d)^2 := by linarith
  unfold F
  rw [r,Real.sqrt_sq_eq_abs]
  cases i <;> simp at g h ⊢
  · rw [abs_of_neg (by linarith : 2*s-c-d < 0)]; ring
  · rw [abs_of_pos (by linarith : 0 < 2*s-c-d)]; ring

theorem fl (i : Bool) (d : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |F i d x - F i d y| ≤ |x-y| := by
  let u := √(d^2+4*x^2)
  let v := √(d^2+4*y^2)
  have hu : u^2 = d^2+4*x^2 := Real.sq_sqrt (by positivity)
  have hv : v^2 = d^2+4*y^2 := Real.sq_sqrt (by positivity)
  have pu : 2*x ≤ u := by nlinarith [show 0 ≤ u by unfold u; positivity]
  have pv : 2*y ≤ v := by nlinarith [show 0 ≤ v by unfold v; positivity]
  have m1 := mul_le_mul_of_nonneg_right (show 2*(x+y) ≤ u+v by linarith) (abs_nonneg (x-y))
  have l : u-v ≤ 2*|x-y| := by
    apply le_of_mul_le_mul_right _ (show 0 < u+v by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (x-y)) (add_pos hx hy).le]
  have r : v-u ≤ 2*|x-y| := by
    apply le_of_mul_le_mul_right _ (show 0 < u+v by linarith)
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (x-y)) (add_pos hx hy).le]
  unfold u v at l r
  cases i <;> simp only [F,Bool.false_eq_true,if_false,if_true,abs_le] <;> constructor <;> linarith

theorem mp (n : ℕ) (ha : 0 < a) (hb : 0 < b) (h : 0 < s) : 0 < m n a b s :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (tp _ _)
theorem ms (n : ℕ) (ha : 0 < a) (hb : 0 < b) (h : 0 < s) :
    m n a b s ^ 2 = a*(s+b)*t n s^2 := by
  rw [m,mul_pow,Real.sq_sqrt (by positivity)]

variable {ι : Type*} {L : Filter ι} {N : ι → ℕ} {B S : ι → ℝ}

variable {C D : ι → ℝ} {i : Bool}
theorem approxF (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a))
    (hs : Tendsto S L (𝓝 a)) (hc : Tendsto C L (𝓝 a))
    (h : ∀ᶠ z in L, S z - C z = F i (D z) (m (N z) a (B z) (S z))) :
    Tendsto (fun z => (S z - C z) / F i (D z) (m (N z) a (B z) (C z))) L (𝓝 1) := by
  have g : Tendsto (fun z => ((S z-C z) - F i (D z) (m (N z) a (B z) (C z)))/(S z-C z)) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto _ L (𝓝 0) from
      (by simpa only [abs_zero] using (msl ha hn hb hs hc).abs :
        Tendsto (fun z => |(m (N z) a (B z) (S z)-m (N z) a (B z) (C z))/(S z-C z)|) L (𝓝 0)))
    filter_upwards [h,hb.eventually (lt_mem_nhds ha),hs.eventually (lt_mem_nhds ha),
      hc.eventually (lt_mem_nhds ha)] with z hz bz sz cz
    rw [Real.norm_eq_abs,abs_div,abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    rw [hz]
    exact fl _ _ (mp _ ha bz sz) (mp _ ha bz cz)
  have l := ((tendsto_const_nhds (x := (1:ℝ))).sub g).inv₀ (by norm_num)
  rw [sub_zero,inv_one] at l
  refine l.congr' ?_
  filter_upwards [h,hb.eventually (lt_mem_nhds ha),hs.eventually (lt_mem_nhds ha)] with z hz bz sz
  have nz : S z-C z ≠ 0 := by
    have v := fs i (D z) (m (N z) a (B z) (S z))
    rw [← hz] at v
    intro e
    rw [e,zero_mul] at v
    exact (pow_pos (mp _ ha bz sz) 2).ne v
  rw [sub_div,div_self nz,sub_sub_cancel,inv_div]

theorem valid (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) :
    ∀ᶠ z in L, 0 < B z ∧ (0 < oddRoot (N z) a ∧ O (N z) a (oddRoot (N z) a) = 0) ∧
      ∀ i, Branch (N z) a (B z) i (root (N z) a (B z) i) := by
  filter_upwards [hb.eventually (lt_mem_nhds ha),bounds ha hn hb (half_pos ha)
    (half_lt_self ha) (show a < a+1 by linarith)] with z h g
  exact ⟨h,⟨g.1.1,g.1.2.1⟩,fun i => (g.2 i).1⟩

/-- Freeze at a different endpoint for each displacement. -/
theorem both (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (i : Bool) :
    Tendsto (fun z => (root (N z) a (B z) i-a)/X (N z) a (B z) i) L (𝓝 1) ∧
    Tendsto (fun z => (root (N z) a (B z) i-B z)/Y (N z) a (B z) i) L (𝓝 1) := by
  have h := (limits ha hn hb).2 i
  constructor
  · refine approxF (D := fun z => B z-a) (i := i) ha hn hb h tendsto_const_nhds ?_
    filter_upwards [valid ha hn hb] with z g
    have p := g.2.2 i
    exact ff ((sub_eq_zero.mp p.2.1).trans (ms _ ha g.1 p.1).symm) p.2.2 (side ha g.1 p)
  · refine approxF (D := fun z => a-B z) (i := i) ha hn hb h hb ?_
    filter_upwards [valid ha hn hb] with z g
    have p := g.2.2 i
    exact ff ((mul_comm _ _).trans ((sub_eq_zero.mp p.2.1).trans (ms _ ha g.1 p.1).symm))
      (side ha g.1 p) p.2.2

theorem oddShift (ha : 0 < a) (hn : Tendsto N L atTop) :
    Tendsto (fun z => (oddRoot (N z) a-a)/W (N z) a) L (𝓝 1) := by
  have b : Tendsto (fun _ : ι => a) L (𝓝 a) := tendsto_const_nhds
  have hs := (limits ha hn b).1
  have g := (((tsl ha hn hs b).mul ((tv ha hn hs).1.add (tl hn ha))).const_mul a).add
    (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_mul,mul_zero,zero_add] at g
  have l := g.inv₀ one_ne_zero
  rw [inv_one] at l
  refine l.congr' ?_
  filter_upwards [valid ha hn b] with z h
  have e := h.2.1.2
  have nz := (sub_neg.mpr (oh ha e)).ne
  unfold O at e
  dsimp [W]
  rw [inv_eq_iff_eq_inv,inv_div,eq_div_iff nz]
  field_simp
  linarith
end Triple
end
noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

def q (s : ℝ) := exp (-k s)
theorem qp (s : ℝ) : 0 < q s := exp_pos _
theorem ql (h : 0 < s) : q s < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (kp h))
theorem qt (n : ℕ) (s : ℝ) : q s ^ n = t n s := by
  rw [q,← Real.exp_nat_mul,t,neg_mul,mul_neg]
theorem idq (s : ℝ) : (q s)⁻¹-q s = s ∧ (q s)⁻¹+q s = E s := by
  have d := Real.sinh_arsinh (s/2)
  rw [Real.sinh_eq] at d
  have g : (q s)⁻¹-q s = s := by
    rw [q,← Real.exp_neg,neg_neg,k]
    linarith
  have h : ((q s)⁻¹+q s)^2 = E s^2 := by
    rw [Es]
    nlinarith [inv_mul_cancel₀ (qp s).ne',congrArg (fun x : ℝ => x^2) g]
  exact ⟨g,by nlinarith [Ep s,qp s,inv_pos.mpr (qp s)]⟩

/-- Exponential kernel with unit value at its source. -/
def G (s : ℝ) (p j : ℤ) := q s ^ (j-p).natAbs
def jump (e : ℝ) (u : ℤ → ℝ) (j : ℤ) := e*u j-u (j-1)-u (j+1)
def V (n : ℕ) (a b : ℝ) (j : ℤ) :=
  (if j = -(n:ℤ) then a else 0)+(if j = 0 then b else 0)+(if j = (n:ℤ) then a else 0)
def Sol (n : ℕ) (a b e : ℝ) (u : ℤ → ℝ) :=
  ∀ j, jump e u j = V n a b j * u j
def Sq (u : ℤ → ℝ) := Summable (fun j => u j ^ 2)
def Level (n : ℕ) (a b e : ℝ) := ∃ u, Sq u ∧ u ≠ 0 ∧ Sol n a b e u

theorem green (s : ℝ) (p j : ℤ) :
    jump (E s) (G s p) j = if j=p then s else 0 := by
  unfold jump G
  rw [← (idq s).2]
  have h := inv_mul_cancel₀ (qp s).ne'
  split
  · next e => subst j; simp; linarith [(idq s).1]
  · next ne =>
      rcases lt_or_gt_of_ne ne with l|l
      · rw [show (j-1-p).natAbs = (j-p).natAbs+1 by omega,pow_succ,
          show (j-p).natAbs = (j+1-p).natAbs+1 by omega,pow_succ]
        linear_combination (q s ^ (j+1-p).natAbs) * h
      · rw [show (j+1-p).natAbs = (j-p).natAbs+1 by omega,pow_succ,
          show (j-p).natAbs = (j-1-p).natAbs+1 by omega,pow_succ]
        linear_combination (q s ^ (j-1-p).natAbs) * h

set_option maxHeartbeats 450000 in
theorem gs (h : 0 < s) (p : ℤ) : Sq (G s p) := by
  have r := summable_geometric_of_lt_one (sq_nonneg (q s))
    (show q s ^ 2 < 1 by nlinarith [qp s,ql h])
  have e : Summable (fun j : ℤ => (q s ^ j.natAbs)^2) := by
    have R : Summable (fun j : ℕ => (q s ^ j)^2) := by
      convert r using 1
      funext j
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    apply Summable.of_nat_of_neg <;> simpa only [Int.natAbs_neg,Int.natAbs_natCast] using R
  have v := (Equiv.subRight p).summable_iff (f := fun j : ℤ => (q s ^ j.natAbs)^2)
  exact v.mpr e

variable {u w : ℤ → ℝ}
theorem Sq.scale (hu : Sq u) (r : ℝ) : Sq (fun j => r * u j) := by
  unfold Sq at *
  simp only [mul_pow]
  exact hu.mul_left _
theorem Sq.plus (hu : Sq u) (hw : Sq w) : Sq (fun j => u j+w j) := by
  unfold Sq at *
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) ?_ ((hu.add hw).mul_left 2)
  intro j
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u j-w j)]

theorem zero_of_bound (hu : Sq u) (he : 2 < x)
    (h : ∀ j, x*|u j| ≤ |u (j-1)|+|u (j+1)|) : u = 0 := by
  unfold Sq at hu
  let r := fun j => |u j|
  have hb : BddAbove (range r) := by
    refine ⟨(∑' j, u j ^2)+1,?_⟩
    rintro _ ⟨j,rfl⟩
    unfold r
    nlinarith [hu.le_tsum j (fun k _ => sq_nonneg _),sq_abs (u j)]
  let M := ⨆ j, r j
  have ub (j : ℤ) : |u j| ≤ M := le_ciSup hb j
  have aux : M ≤ 2*M/x := by
    refine ciSup_le fun j => ?_
    rw [le_div_iff₀ (by linarith)]
    unfold r
    linarith [h j,ub (j-1),ub (j+1)]
  have t := (le_div_iff₀ (by linarith : 0 < x)).mp aux
  funext j
  exact abs_nonpos_iff.mp (by nlinarith [ub j])

theorem below (ha : 0 < a) (hb : 0 < b) (h : x < -2) : ¬Level n a b x := by
  rintro ⟨u,hu,ne,g⟩
  refine ne (zero_of_bound hu (show 2 < -x by linarith) fun j => ?_)
  have v : 0 ≤ V n a b j := by unfold V; split_ifs <;> linarith
  have e : (x-V n a b j)*u j = u (j-1)+u (j+1) := by
    have f := g j
    unfold jump at f
    linarith
  have d := abs_add_le (u (j-1)) (u (j+1))
  rw [← e,abs_mul] at d
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [neg_le_abs (x-V n a b j)])
    (abs_nonneg _)) d

def mix (n : ℕ) (s l c r : ℝ) (j : ℤ) :=
  l*G s (-(n:ℤ)) j + c*G s 0 j + r*G s n j

variable {l c r : ℝ}
theorem mixSq (n : ℕ) (hs : 0 < s) (l c r : ℝ) : Sq (mix n s l c r) :=
  (((gs hs _).scale l).plus ((gs hs _).scale c)).plus ((gs hs _).scale r)

theorem mj (n : ℕ) (s l c r : ℝ) (j : ℤ) :
    jump (E s) (mix n s l c r) j =
    l*(if j = -(n:ℤ) then s else 0)+c*(if j = 0 then s else 0)+r*(if j = (n:ℤ) then s else 0) := by
  rw [← green,← green,← green]
  unfold jump mix
  ring

theorem eqJump (n : ℕ) (a b : ℝ) (_hs : 0 < s)
    (hl : s*l = a*u (-(n:ℤ))) (hc : s*c = b*u 0) (hr : s*r = a*u n) (j : ℤ) :
    jump (E s) (mix n s l c r) j = V n a b j * u j := by
  rw [mj,V,add_mul,add_mul]
  congr 1
  · congr 1
    · split <;> simp_all [mul_comm]
    · split <;> simp_all [mul_comm]
  · split <;> simp_all [mul_comm]

theorem rep (hs : 0 < s) (hu : Sq u) (h : Sol n a b (E s) u) :
    u = mix n s (a*u (-(n:ℤ))/s) (b*u 0/s) (a*u n/s) := by
  let w := mix n s (a*u (-(n:ℤ))/s) (b*u 0/s) (a*u n/s)
  have hw : Sq w := mixSq n hs _ _ _
  have ht : 2 < E s := by nlinarith [Es s,Ep s]
  have g : ∀ j, jump (E s) w j = V n a b j * u j :=
    eqJump n a b hs (by field_simp) (by field_simp) (by field_simp)
  have z : (fun j => u j + -1*w j) = 0 := by
    apply zero_of_bound (hu.plus (hw.scale (-1))) ht
    intro j
    have e := h j
    have f := g j
    unfold jump at e f
    have d : E s*(u j + -1*w j) = (u (j-1)+ -1*w (j-1))+(u (j+1)+ -1*w (j+1)) := by linarith
    rw [← abs_of_pos (Ep s),← abs_mul,d]
    exact abs_add_le _ _
  funext j
  have e : u j + -1*w j = 0 := congrFun z j
  change u j = w j
  linarith

theorem sites (n : ℕ) (s l c r : ℝ) :
    mix n s l c r (-(n:ℤ)) = l+c*t n s+r*t n s^2 ∧
    mix n s l c r 0 = l*t n s+c+r*t n s ∧
    mix n s l c r n = l*t n s^2+c*t n s+r := by
  simp only [mix,G,show (-(n:ℤ)-n).natAbs = n+n by omega,
    show ((n:ℤ)- -n).natAbs = n+n by omega,sub_self,zero_sub,sub_zero,
    Int.natAbs_zero,Int.natAbs_neg,Int.natAbs_natCast,pow_add,qt,pow_zero,mul_one]
  constructor
  · ring
  constructor <;> ring

theorem construct (hn : 0 < n) (hs : 0 < s)
    (hl : s = a*(1+c*t n s+r*t n s^2)) (hc : s*c = b*(t n s+c+r*t n s))
    (hr : s*r = a*(t n s^2+c*t n s+r)) : Level n a b (E s) := by
  refine ⟨mix n s 1 c r,mixSq n hs _ _ _,?_,?_⟩
  · intro e
    have d := mj n s 1 c r (-(n:ℤ))
    rw [e] at d
    simp [jump,show -(n:ℤ) ≠ 0 by omega,show -(n:ℤ) ≠ n by omega] at d
    linarith
  · obtain ⟨p,q',v⟩ := sites n s 1 c r
    apply eqJump n a b hs
    · rw [p,mul_one]; exact hl
    · rw [q',one_mul]; exact hc
    · rw [v,one_mul]; exact hr
end Triple
end


noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

def center (n : ℕ) (b s : ℝ) := 2*b*t n s/(s-b)
def Profile (n : ℕ) (a b s : ℝ) (u : ℤ → ℝ) :=
  ∃ l : ℝ, l ≠ 0 ∧ ((O n a s = 0 ∧ u = mix n s l 0 (-l)) ∨
    (P n a b s = 0 ∧ u = mix n s l (l*center n b s) l))

/-- Every nonzero square summable mode has one of two coefficient patterns. -/
theorem classify (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {u : ℤ → ℝ}
    (hu : Sq u) (ne : u ≠ 0) (g : Sol n a b (E s) u) : Profile n a b s u := by
  let l := a*u (-(n:ℤ))/s
  let c := b*u 0/s
  let r := a*u n/s
  have e : u = mix n s l c r := rep hs hu g
  obtain ⟨el,ec,er⟩ := sites n s l c r
  have v : s*l = a*(l+c*t n s+r*t n s^2) := by
    rw [← el,← e]; unfold l; field_simp
  have w : s*c = b*(l*t n s+c+r*t n s) := by
    rw [← ec,← e]; unfold c; field_simp
  have z : s*r = a*(l*t n s^2+c*t n s+r) := by
    rw [← er,← e]; unfold r; field_simp
  have atp := mul_pos ha (tp n s)
  have nz : l ≠ 0 ∨ r ≠ 0 := by
    by_contra! h
    have cz : c = 0 := by
      apply (mul_eq_zero.mp (show a*t n s*c = 0 by rw [h.1,h.2] at v; linarith)).resolve_left atp.ne'
    apply ne
    rw [e,h.1,h.2,cz]
    funext j; simp [mix]
  have o : O n a s * (l-r) = 0 := by unfold O; linarith
  have p : P n a b s * (l+r) = 0 := by
    unfold P
    linear_combination (s-b)*v + 2*a*t n s*w + (s-b)*z
  rcases mul_eq_zero.mp o with h|h
  · have hP : P n a b s ≠ 0 := by
      intro hp
      have bad : 2*a*s*t n s^2 = 0 := by
        unfold O at h
        unfold P at hp
        linear_combination (s-b)*h - hp
      have := tp n s
      exact (show 0 < 2*a*s*t n s^2 by positivity).ne' bad
    have rr := (mul_eq_zero.mp p).resolve_left hP
    have rl : r = -l := by linarith
    have nl : l ≠ 0 := by intro j; rw [rl,j] at nz; simp at nz
    have cz : c = 0 := by
      apply (mul_eq_zero.mp (show a*t n s*c = 0 by rw [rl] at v z; linarith)).resolve_left atp.ne'
    exact ⟨l,nl,Or.inl ⟨h,by rw [e,rl,cz]⟩⟩
  · have rl := (sub_eq_zero.mp h).symm
    have nl : l ≠ 0 := by rwa [rl,or_self] at nz
    have hp := (mul_eq_zero.mp p).resolve_right (by rw [rl]; exact fun e => nl (by linarith))
    have nb : s-b ≠ 0 := by
      rcases sep ha hb hs hp with j|j <;> linarith [j.2]
    have cc : c = l*center n b s := by
      rw [center,← mul_div_assoc,eq_div_iff nb]
      rw [rl] at w
      linarith
    exact ⟨l,nl,Or.inr ⟨hp,by rw [e,rl,cc]⟩⟩

theorem spec (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    Level n a b (E s) ↔ O n a s = 0 ∨ P n a b s = 0 := by
  constructor
  · rintro ⟨u,hu,ne,g⟩
    obtain ⟨l,_,h|h⟩ := classify ha hb hs hu ne g
    · exact Or.inl h.1
    · exact Or.inr h.1
  rintro (h|h)
  · unfold O at h
    apply construct (c := 0) (r := -1) hn hs <;> linarith
  · have nb : s-b ≠ 0 := by rcases sep ha hb hs h with j|j <;> linarith [j.2]
    have d : center n b s * (s-b) = 2*b*t n s := div_mul_cancel₀ _ nb
    have left : s = a*(1+center n b s*t n s+1*t n s^2) := by
      apply mul_right_cancel₀ nb
      unfold P at h
      linear_combination h - a*t n s*d
    apply construct (c := center n b s) (r := 1) hn hs <;> linarith

theorem param {e : ℝ} (he : 2 < e) : ∃ s, 0 < s ∧ E s = e := by
  have h : 0 < e^2-4 := by nlinarith
  refine ⟨√(e^2-4),Real.sqrt_pos.2 h,?_⟩
  rw [E,Real.sq_sqrt h.le,show 4+(e^2-4)=e^2 by ring,Real.sqrt_sq (by linarith)]

end Triple
end

noncomputable section
namespace Triple
open Real Filter Set Topology
variable {n : ℕ} {a b x y s : ℝ}

def v (a : ℝ) := a/E a
def odds (n : ℕ) (b s : ℝ) := center n b s ^ 2 / 2
def ratio (n : ℕ) (a b : ℝ) (i : Bool) := X n a b i/Y n a b i
def outer (r : ℝ) := 1/(2*(1+r))
def middle (r : ℝ) := r/(1+r)

theorem prodX (n : ℕ) (ha : 0 < a) (hb : 0 < b) (i : Bool) :
    X n a b i*(X n a b i-(b-a)) = a*(a+b)*t n a^2 :=
  (fs _ _ _).trans (ms n ha hb ha)
theorem xn (n : ℕ) (ha : 0 < a) (hb : 0 < b) (i : Bool) : X n a b i ≠ 0 := by
  intro h
  have e := prodX n ha hb i
  rw [h,zero_mul] at e
  have := tp n a
  exact (show 0 < a*(a+b)*t n a^2 by positivity).ne e

theorem coeff (ha : 0 < a) (hb : 0 < b) {i : Bool} (p : Branch n a b i s) :
    odds n b s = 2*b^2/(a*(s+b))*((s-a)/(s-b)) := by
  have h := p.1
  have ne : s-b ≠ 0 := by rcases sep ha hb h p.2.1 with l|l <;> linarith [l.2]
  have d := p.2.1
  unfold P at d
  unfold odds center
  field_simp
  linear_combination -4*b^2*(s-b)*d

variable {ι : Type*} {L : Filter ι} {N : ι → ℕ} {B S : ι → ℝ}

variable {C D : ι → ℝ}
theorem energy (_ha : 0 < a) (hs : Tendsto S L (𝓝 a)) (hc : Tendsto C L (𝓝 a))
    (h : Tendsto (fun z => (S z-C z)/D z) L (𝓝 1)) :
    Tendsto (fun z => (E (S z)-E (C z))/D z) L (𝓝 (v a)) := by
  have el (U : ι → ℝ) (hu : Tendsto U L (𝓝 a)) : Tendsto (fun z => E (U z)) L (𝓝 (E a)) :=
    ((tendsto_const_nhds (x := (4:ℝ))).add (hu.pow 2)).sqrt
  have g := h.mul ((hs.add hc).div ((el _ hs).add (el _ hc)) (add_pos (Ep a) (Ep a)).ne')
  rw [one_mul,show (a+a)/(E a+E a) = v a by unfold v; have := Ep a; field_simp;ring] at g
  refine g.congr fun z => ?_
  have e : E (S z)-E (C z) = (S z-C z)*((S z+C z)/(E (S z)+E (C z))) := by
    rw [← mul_div_assoc,eq_div_iff (add_pos (Ep _) (Ep _)).ne']
    nlinarith [Es (S z),Es (C z)]
  simp only [Pi.div_apply,e]
  ring

theorem small (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (i : Bool) :
    Tendsto (fun z => W (N z) a / X (N z) a (B z) i) L (𝓝 0) := by
  have h : Tendsto (fun z => X (N z) a (B z) i) L (𝓝 0) := by
    have d := hb.sub (tendsto_const_nhds (x := a))
    have r := (((tendsto_const_nhds (x := a)).mul
      ((tendsto_const_nhds (x := a)).add hb)).sqrt).mul (tl hn ha)
    have g := ((d.pow 2).add ((tendsto_const_nhds (x := (4:ℝ))).mul (r.pow 2))).sqrt
    cases i
    · simpa [X,F,m] using (d.add g.neg).div_const 2
    · simpa [X,F,m] using (d.add g).div_const 2
  have g := ((h.sub (hb.sub (tendsto_const_nhds (x := a)))).neg.div
    ((tendsto_const_nhds (x := a)).add hb) (add_pos ha ha).ne')
  rw [sub_self,sub_zero,neg_zero,zero_div] at g
  refine g.congr' ?_
  filter_upwards [hb.eventually (lt_mem_nhds ha)] with z hz
  simp only [Pi.div_apply,W]
  rw [div_eq_div_iff (add_pos ha hz).ne' (xn _ ha hz i)]
  linarith [prodX (N z) ha hz i]

theorem gap (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (i : Bool) :
    Tendsto (fun z => (E (root (N z) a (B z) i)-E (oddRoot (N z) a))/X (N z) a (B z) i)
      L (𝓝 (v a)) := by
  refine energy ha ((limits ha hn hb).2 i) (limits ha hn hb).1 ?_
  have g := (both ha hn hb i).1.sub ((oddShift ha hn).mul (small ha hn hb i))
  rw [mul_zero,sub_zero] at g
  refine g.congr fun z => ?_
  have nw : W (N z) a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha.ne') (pow_ne_zero _ (tp _ _).ne')
  rw [div_mul_div_cancel₀ nw,← sub_div]
  ring

theorem oddsLaw (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (i : Bool) :
    Tendsto (fun z => odds (N z) (B z) (root (N z) a (B z) i) / ratio (N z) a (B z) i)
      L (𝓝 1) := by
  have r := ((hb.pow 2).const_mul 2).div
    ((((limits ha hn hb).2 i).add hb).const_mul a) (by positivity)
  have e : 2*a^2/(a*(a+a)) = 1 := by field_simp; ring
  rw [e] at r
  have g := r.mul ((both ha hn hb i).1.div (both ha hn hb i).2 one_ne_zero)
  rw [div_one,mul_one] at g
  refine g.congr' ?_
  filter_upwards [valid ha hn hb] with z hz
  simp only [Pi.div_apply,ratio,coeff ha hz.1 (hz.2.2 i),div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem normalize (ho : ∀ z, 0 ≤ S z) (h : Tendsto (fun z => S z/C z) L (𝓝 1)) :
    Tendsto (fun z => outer (S z)/outer (C z)) L (𝓝 1) ∧
    Tendsto (fun z => middle (S z)/middle (C z)) L (𝓝 1) := by
  have pos : ∀ᶠ z in L, 0 < S z ∧ 0 < C z := by
    filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with z hz
    rcases div_pos_iff.mp hz with g|g
    · exact g
    · exact False.elim (not_lt_of_ge (ho z) g.1)
  have d := h.inv₀ one_ne_zero
  simp only [inv_one,inv_div] at d
  have e : Tendsto (fun z => (1+C z)/(1+S z)-1) L (𝓝 0) := by
    have l := (d.sub (tendsto_const_nhds (x := (1:ℝ)))).abs
    rw [sub_self,abs_zero] at l
    refine squeeze_zero_norm' ?_ l
    filter_upwards [pos] with z hz
    have sp := hz.1
    rw [Real.norm_eq_abs,div_sub_one (by positivity),div_sub_one sp.ne',
      add_sub_add_left_eq_sub,abs_div,abs_div,abs_of_pos sp,abs_of_pos (by positivity : 0 < 1+S z)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) sp (by linarith)
  have g := e.add (tendsto_const_nhds (x := (1:ℝ)))
  simp only [sub_add_cancel,zero_add] at g
  constructor
  · refine g.congr' ?_
    filter_upwards [pos] with z hz
    have h1 := hz.1
    have h2 := hz.2
    unfold outer
    field_simp
    ring
  · have l := h.mul g
    rw [one_mul] at l
    exact l.congr fun z => by simp only [middle,div_eq_mul_inv,mul_inv_rev,inv_inv]; ring

theorem wt (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) (i : Bool) :
    Tendsto (fun z => outer (odds (N z) (B z) (root (N z) a (B z) i)) /
      outer (ratio (N z) a (B z) i)) L (𝓝 1) ∧
    Tendsto (fun z => middle (odds (N z) (B z) (root (N z) a (B z) i)) /
      middle (ratio (N z) a (B z) i)) L (𝓝 1) :=
  normalize (fun z => div_nonneg (sq_nonneg _) (by norm_num)) (oddsLaw ha hn hb i)

theorem ordered (ha : 0 < a) (hb : 0 < b) (p : Branch n a b false x)
    (po : 0 < y) (o : O n a y = 0) : x < y := by
  have h : x < b := side ha hb p
  have g : O n a x < 0 := by
    have f := p.2.1
    unfold P at f
    have d : O n a x * (x-b) = 2*a*x*t n x^2 := by unfold O; linarith
    have e := p.1
    have := tp n x
    by_contra! r
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos r (sub_nonpos.mpr h.le)))
      (d.symm ▸ (show 0 < 2*a*x*t n x^2 by positivity))
  have op : 0 < O n a a := by simpa [O] using mul_pos ha (pow_pos (tp n a) 2)
  have oc : Continuous (O n a) := by unfold O; have := tc n; fun_prop
  have l : x < a := p.2.2
  obtain ⟨u,hu,e⟩ := intermediate_value_Ioo l.le oc.continuousOn (show (0:ℝ) ∈ _ from ⟨g,op⟩)
  exact hu.1.trans_eq (ou ha (p.1.trans hu.1) po e o)

def Three (n : ℕ) (a b : ℝ) :=
  let x := root n a b false
  let y := oddRoot n a
  let z := root n a b true
  0 < x ∧ x < y ∧ y < z ∧ E x < E y ∧ E y < E z ∧
    ∀ e : ℝ, (2 < |e| ∧ Level n a b e) ↔ e = E x ∨ e = E y ∨ e = E z

theorem count (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) :
    ∀ᶠ z in L, Three (N z) a (B z) := by
  filter_upwards [valid ha hn hb,hn.eventually (eventually_gt_atTop 0)] with z g nz
  obtain ⟨bz,⟨yo,oe⟩,h⟩ := g
  have p := h false
  have r := h true
  have xy := ordered ha bz p yo oe
  have yz := (oh ha oe).trans (show a < root (N z) a (B z) true from r.2.2)
  refine ⟨p.1,xy,yz,Em p.1.le xy,Em yo.le yz,?_⟩
  intro e
  constructor
  · rintro ⟨out,u⟩
    rcases lt_abs.mp out with pos|neg
    · obtain ⟨s,hs,rfl⟩ := param pos
      rcases (spec nz ha bz hs).mp u with o|v'
      · exact Or.inr (Or.inl (congrArg E (ou ha hs yo o oe)))
      rcases sep ha bz hs v' with l|l
      · exact Or.inl (congrArg E (bu (i := false) ha bz ⟨hs,v',l.1⟩ p))
      · exact Or.inr (Or.inr (congrArg E (bu (i := true) ha bz ⟨hs,v',l.1⟩ r)))
    · exact False.elim (below ha bz (by linarith : e < -2) u)
  · have aux (s : ℝ) (hs : 0 < s) (g : O (N z) a s = 0 ∨ P (N z) a (B z) s = 0) :
        2 < |E s| ∧ Level (N z) a (B z) (E s) := by
      rw [abs_of_pos (Ep s)]
      exact ⟨by nlinarith [Es s,Ep s],(spec nz ha bz hs).mpr g⟩
    rintro (rfl|rfl|rfl)
    · exact aux _ p.1 (Or.inr p.2.1)
    · exact aux _ yo (Or.inl oe)
    · exact aux _ r.1 (Or.inr r.2.1)

/-- The joint limit along arbitrary filters, with no restriction on the detuning rate. -/
theorem splitting (ha : 0 < a) (hn : Tendsto N L atTop) (hb : Tendsto B L (𝓝 a)) :
    (∀ᶠ z in L, Three (N z) a (B z)) ∧
    Tendsto (fun z => (E (oddRoot (N z) a)-E a)/W (N z) a) L (𝓝 (v a)) ∧
    ∀ i, Tendsto (fun z => (E (root (N z) a (B z) i)-E (oddRoot (N z) a))/X (N z) a (B z) i)
      L (𝓝 (v a)) ∧
    Tendsto (fun z => (E (root (N z) a (B z) i)-E a)/X (N z) a (B z) i) L (𝓝 (v a)) ∧
    Tendsto (fun z => (E (root (N z) a (B z) i)-E (B z))/Y (N z) a (B z) i) L (𝓝 (v a)) ∧
    Tendsto (fun z => outer (odds (N z) (B z) (root (N z) a (B z) i)) /
      outer (ratio (N z) a (B z) i)) L (𝓝 1) ∧
    Tendsto (fun z => middle (odds (N z) (B z) (root (N z) a (B z) i)) /
      middle (ratio (N z) a (B z) i)) L (𝓝 1) := by
  have h := limits ha hn hb
  exact ⟨count ha hn hb,energy ha h.1 tendsto_const_nhds (oddShift ha hn),fun i =>
    ⟨gap ha hn hb i,energy ha (h.2 i) tendsto_const_nhds (both ha hn hb i).1,
      energy ha (h.2 i) hb (both ha hn hb i).2,wt ha hn hb i⟩⟩


def Weights (l c r d e : ℝ) :=
  l^2/(l^2+c^2+r^2) = d ∧ c^2/(l^2+c^2+r^2) = e ∧ r^2/(l^2+c^2+r^2) = d

theorem distinct (ha : 0 < a) (hs : 0 < s) (h : O n a s = 0) : P n a b s ≠ 0 := by
  intro hp
  have bad : 2*a*s*t n s^2 = 0 := by
    unfold O at h
    unfold P at hp
    linear_combination (s-b)*h - hp
  have := tp n s
  exact (show 0 < 2*a*s*t n s^2 by positivity).ne' bad

theorem modes (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) {u : ℤ → ℝ}
    (hu : Sq u) (ne : u ≠ 0) (g : Sol n a b (E s) u) :
    (O n a s = 0 → ∃ l : ℝ, l ≠ 0 ∧ u = mix n s l 0 (-l) ∧ Weights l 0 (-l) (1/2) 0) ∧
    (P n a b s = 0 → ∃ l : ℝ, l ≠ 0 ∧ u = mix n s l (l*center n b s) l ∧
      Weights l (l*center n b s) l (outer (odds n b s)) (middle (odds n b s))) := by
  obtain ⟨l,nl,h|h⟩ := classify ha hb hs hu ne g
  · refine ⟨fun _ => ⟨l,nl,h.2,?_⟩,fun p => (distinct ha hs h.1 p).elim⟩
    have z := sq_pos_of_ne_zero nl
    unfold Weights
    simp only [neg_sq,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div]
    constructor
    · rw [div_eq_div_iff (by positivity) (by norm_num)]; ring
    · exact ⟨trivial,by rw [div_eq_div_iff (by positivity) (by norm_num)]; ring⟩
  · refine ⟨fun o => (distinct ha hs o h.1).elim,fun _ => ⟨l,nl,h.2,?_⟩⟩
    have z := sq_pos_of_ne_zero nl
    unfold Weights outer middle odds
    refine ⟨?_,?_,?_⟩ <;> rw [div_eq_div_iff (by positivity) (by positivity)] <;> ring

#print axioms modes

#print axioms splitting
#print axioms classify
#print axioms spec
end Triple
end

