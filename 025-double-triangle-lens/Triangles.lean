import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Set.Card
/- LensReal -/

noncomputable section
namespace Lens
open Polynomial Finset

def P (a b c x : ℝ) := x^6 - a*x^4 + (b-1)*x^3 - c*x - b
def G (a b t : ℝ) := t^3 - a*t^2 + b
def Good (a b c t : ℝ) := 0 < t ∧ G a b t = 0 ∧ t*((b-1)*t-c)^2 < 4*b^2

def polyP (a b c : ℝ) : ℝ[X] :=
  X^6 - C a * X^4 + C (b-1) * X^3 - C c * X - C b
def polyG (a b : ℝ) : ℝ[X] := X^3 - C a * X^2 + C b
def axis (a b c : ℝ) := (polyP a b c).roots.toFinset
open scoped Classical in
def layers (a b c : ℝ) := (polyG a b).roots.toFinset.filter (Good a b c)

variable {a b c x y s t k : ℝ}

lemma mem_axis (hb : 1 < b) : x ∈ axis a b c ↔ P a b c x = 0 := by
  have hn : polyP a b c ≠ 0 := by
    intro h
    have e := congrArg (eval (0 : ℝ)) h
    simp [polyP] at e
    linarith
  rw [axis, Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
  simp [polyP, P]

lemma mem_layers (hb : 1 < b) : t ∈ layers a b c ↔ Good a b c t := by
  have hn : polyG a b ≠ 0 := by
    intro h
    have e := congrArg (eval (0 : ℝ)) h
    simp [polyG] at e
    linarith
  classical
  rw [layers, mem_filter, Multiset.mem_toFinset, mem_roots hn, IsRoot.def]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  simpa [polyG, G] using h.2.1

lemma axis_six (a b c : ℝ) : (axis a b c).card ≤ 6 := by
  refine le_trans (Multiset.toFinset_card_le _) ((card_roots' (polyP a b c)).trans ?_)
  unfold polyP
  compute_degree

lemma layer_order (hs : Good a b c s) (ht : Good a b c t) (hst : s < t) :
    3*s < 2*a ∧ 2*a < 3*t := by
  have h := hs.2.1
  have i := ht.2.1
  unfold G at h i
  have e : (t-s)*(t^2+t*s+s^2-a*(t+s)) = 0 := by linear_combination i-h
  have j := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hst.ne')
  have u := hs.1
  have v := ht.1
  constructor
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ t+s by positivity)
    nlinarith only [j, mul_pos (sub_pos.mpr hst) (show 0 < 2*t+s by positivity)]
  · apply lt_of_mul_lt_mul_right _ (show 0 ≤ t+s by positivity)
    nlinarith only [j, mul_pos (sub_pos.mpr hst) (show 0 < t+2*s by positivity)]

lemma layer_two (hb : 1 < b) (a c : ℝ) : (layers a b c).card ≤ 2 := by
  by_contra! h
  let e := (layers a b c).orderEmbOfCardLe (show 3 ≤ _ from h)
  have m (i : Fin 3) : Good a b c (e i) :=
    (mem_layers hb).mp (orderEmbOfCardLe_mem _ _ _)
  exact not_le_of_gt (layer_order (m 0) (m 1) (e.strictMono (by decide))).2
    (layer_order (m 1) (m 2) (e.strictMono (by decide))).1.le

private def dP (a b c x : ℝ) := 6*x^5 - 4*a*x^3 + 3*(b-1)*x^2 - c
private def ddP (a b x : ℝ) := 6*x*(5*x^3-2*a*x+(b-1))

private lemma first (a b c x : ℝ) : HasDerivAt (P a b c) (dP a b c x) x := by
  unfold P dP
  convert ((((hasDerivAt_pow 6 x).sub ((hasDerivAt_pow 4 x).const_mul a)).add
    ((hasDerivAt_pow 3 x).const_mul (b-1))).sub ((hasDerivAt_id' x).const_mul c)).sub_const b using 1
  norm_num
  ring

private lemma second (a b c x : ℝ) : HasDerivAt (dP a b c) (ddP a b x) x := by
  unfold dP ddP
  convert ((((hasDerivAt_pow 5 x).const_mul (6 : ℝ)).sub
    ((hasDerivAt_pow 3 x).const_mul (4*a))).add
    ((hasDerivAt_pow 2 x).const_mul (3*(b-1)))).sub_const c using 1
  norm_num
  ring

private lemma between {f d : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (d u) u)
    (h : x < y) (hx : f x = 0) (hy : f y = 0) : ∃ z ∈ Set.Ioo x y, d z = 0 :=
  exists_hasDerivAt_eq_zero h (continuous_iff_continuousAt.mpr
    fun u => (hf u).continuousAt).continuousOn (hx.trans hy.symm) (fun u _ => hf u)

private lemma no_four (hb : 1 < b) {u v w z : ℝ} (uv : u < v) (vw : v < w)
    (wz : w < z) (hz : z < 0) (p : P a b c u = 0) (q : P a b c v = 0)
    (r : P a b c w = 0) (s' : P a b c z = 0) : False := by
  obtain ⟨i,hi,ei⟩ := between (first a b c) uv p q
  obtain ⟨j,hj,ej⟩ := between (first a b c) vw q r
  obtain ⟨l,hl,el⟩ := between (first a b c) wz r s'
  obtain ⟨x,hx,ex⟩ := between (second a b c) (hi.2.trans hj.1) ei ej
  obtain ⟨y,hy,ey⟩ := between (second a b c) (hj.2.trans hl.1) ej el
  have xy := hx.2.trans hy.1
  have yn := hy.2.trans (hl.2.trans hz)
  have xn := xy.trans yn
  have ex' := (mul_eq_zero.mp ex).resolve_left (mul_ne_zero (by norm_num) xn.ne)
  have ey' := (mul_eq_zero.mp ey).resolve_left (mul_ne_zero (by norm_num) yn.ne)
  have hpos : 0 < 5*x*y*(-x-y)+(b-1) := by
    have := mul_pos_of_neg_of_neg xn yn
    rw [mul_assoc 5 x y]
    exact add_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have ne := mul_pos (sub_pos.mpr xy) hpos
  linarith only [ne, congrArg (fun t => y*t) ex', congrArg (fun t => x*t) ey']

private lemma kernel_nonneg (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ 1-2*y+3*y^4-2*y^6 := by
  have e : 1-2*y+3*y^4-2*y^6 = (1-y)*(1-y-(1+y)*(y^2*(1-2*y^2))) := by ring
  rw [e]
  apply mul_nonneg (by linarith)
  by_cases h : 1 ≤ 2*y^2
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) (by linarith))).trans (by linarith))
  have h1 : y ≤ 3/4 := by nlinarith
  have h2 : y^2*(1-2*y^2) ≤ 1/8 := by nlinarith [sq_nonneg (4*y^2-1)]
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+y by positivity)]

private lemma inner (hb : 1 < b) (hk : Good a b c k) (ha : 2*a ≤ 3*k)
    (hx : 0 < x) (hx' : x^2 ≤ k) : P a b c x < 0 := by
  let r := Real.sqrt k
  have hr : 0 < r := Real.sqrt_pos.2 hk.1
  have er : r^2 = k := Real.sq_sqrt hk.1.le
  have hg := hk.2.1
  unfold G at hg
  have hk3 : 2*b ≤ k^3 := by nlinarith only [hg,mul_le_mul_of_nonneg_right ha (sq_nonneg k)]
  have hu : r*((b-1)*k-c) < 2*b := by
    have h : (r*((b-1)*k-c))^2 < (2*b)^2 := by
      rw [mul_pow,er]
      nlinarith only [hk.2.2]
    nlinarith
  let y := x/r
  have ey : x = r*y := (mul_div_cancel₀ x hr.ne').symm
  have hy : 0 < y := by unfold y; positivity
  have hy' : y ≤ 1 := (div_le_one hr).mpr (by nlinarith)
  have h1 : x*((b-1)*x^2-c) < 2*b*y := by
    calc
      _ ≤ x*((b-1)*k-c) := by gcongr; linarith
      _ = r*((b-1)*k-c)*y := by rw [ey]; ring
      _ < _ := mul_lt_mul_of_pos_right hu hy
  have h2 : x^6-a*x^4 = -k^3*((1-y^2)*y^4)-b*y^4 := by
    have e4 : x^4 = k^2*y^4 := by rw [ey, ← er]; ring
    have e6 : x^6 = k^3*y^6 := by rw [ey, ← er]; ring
    rw [e4,e6]
    linear_combination y^4*hg
  have h3 := mul_le_mul_of_nonneg_right hk3
    (mul_nonneg (show 0 ≤ 1-y^2 by nlinarith) (show 0 ≤ y^4 by positivity))
  unfold P
  linarith only [h1,h2,h3,mul_nonneg (show 0 ≤ b by linarith) (kernel_nonneg hy.le hy')]

private lemma outer (hb : 1 < b) (hx : 0 < x) (ha : 2*a ≤ 3*x^2)
    (hy : x < y) (px : P a b c x = 0) (py : P a b c y = 0) : False := by
  obtain ⟨d,hd,rfl⟩ : ∃ d : ℝ, 0 < d ∧ y = x+d := ⟨y-x,sub_pos.mpr hy,by ring⟩
  have h : 0 < (x+d)^5-x^5-a*((x+d)^3-x^3)+(b-1)*((x+d)^2-x^2) := by
    rw [show (x+d)^5-x^5-a*((x+d)^3-x^3)+(b-1)*((x+d)^2-x^2) =
      d*(x^2*(5*x^2-3*a)+d*x*(10*x^2-3*a)+d^2*(10*x^2-a)+
          5*x*d^3+d^4+(b-1)*(2*x+d)) by ring]
    have h1 : 0 < 5*x^2-3*a := by nlinarith
    have h2 : 0 < 10*x^2-3*a := by nlinarith
    have h3 : 0 < 10*x^2-a := by nlinarith
    have h4 := sub_pos.mpr hb
    positivity
  have h' := add_pos (mul_pos (mul_pos hx (add_pos hx hd)) h)
    (mul_pos (show 0 < b by linarith) hd)
  unfold P at px py
  linarith only [h', congrArg (fun t => x*t) py, congrArg (fun t => (x+d)*t) px]

lemma axis_four (hb : 1 < b) (h : 2 ≤ (layers a b c).card) : (axis a b c).card ≤ 4 := by
  let l := (layers a b c).orderEmbOfCardLe h
  have m (i : Fin 2) : Good a b c (l i) := (mem_layers hb).mp (orderEmbOfCardLe_mem _ _ _)
  have ha := (layer_order (m 0) (m 1) (l.strictMono (by decide))).2
  by_contra! hf
  let e := (axis a b c).orderEmbOfCardLe (show 5 ≤ _ from hf)
  have p (i : Fin 5) : P a b c (e i) = 0 := (mem_axis hb).mp (orderEmbOfCardLe_mem _ _ _)
  rcases lt_trichotomy (e 3) 0 with hn | hz | hp
  · exact no_four hb (e.strictMono (by decide : (0 : Fin 5) < 1))
      (e.strictMono (by decide)) (e.strictMono (by decide)) hn (p 0) (p 1) (p 2) (p 3)
  · have h0 := p 3
    simp [hz,P] at h0
    linarith
  have ht : l 1 < (e 3)^2 := by
    by_contra! hu
    exact (inner hb (m 1) ha.le hp hu).ne (p 3)
  exact outer hb hp (by linarith) (e.strictMono (by decide)) (p 3) (p 4)

theorem real_bound (hb : 1 < b) (a c : ℝ) :
    (axis a b c).card + 2*(layers a b c).card ≤ 8 := by
  have := layer_two hb a c
  have := axis_six a b c
  have := @axis_four a b c hb
  omega

end Lens
end
/- Windows -/

noncomputable section
namespace Lens
open Finset
variable {a b c x y : ℝ}

def WindowI (a b c : ℝ) : Prop :=
  15.999 < a ∧ a < 16.001 ∧ 1.27 < b ∧ b < 1.28 ∧ 4.3 < c ∧ c < 4.4

def WindowII (a b c : ℝ) : Prop :=
  99.99 < a ∧ a < 100.01 ∧ 399 < b ∧ b < 401 ∧ 849 < c ∧ c < 851

private lemma crossZero {f : ℝ → ℝ} (hf : Continuous f) (h : x ≤ y)
    (sign : (0 < f x ∧ f y < 0) ∨ (f x < 0 ∧ 0 < f y)) :
    ∃ z ∈ Set.Ioo x y, f z = 0 := by
  rcases sign with p | p
  · exact intermediate_value_Ioo' h hf.continuousOn ⟨p.2,p.1⟩
  · exact intermediate_value_Ioo h hf.continuousOn p

private lemma crossAxis (hb : 1 < b) (h : x ≤ y)
    (sign : (0 < P a b c x ∧ P a b c y < 0) ∨ (P a b c x < 0 ∧ 0 < P a b c y)) :
    ∃ z ∈ Set.Ioo x y, z ∈ axis a b c := by
  have hf : Continuous (P a b c) := by unfold P; fun_prop
  obtain ⟨z,hz,he⟩ := crossZero hf h sign
  exact ⟨z,hz,(mem_axis hb).mpr he⟩

private lemma band {l u v w : ℝ} (hb : 1 < b) (bl : l < b) (bu : b < u)
    (cl : v < c) (cu : c < w) (x0 : 0 < x) (xy : x < y) {d : ℝ}
    (left : -d ≤ (l-1)*x-w) (right : (u-1)*y-v ≤ d)
    (bound : y*d^2 < 4*l^2) (lo : 1 < l)
    (sign : (0 < G a b x ∧ G a b y < 0) ∨ (G a b x < 0 ∧ 0 < G a b y)) :
    ∃ t ∈ Set.Ioo x y, t ∈ layers a b c := by
  have hf : Continuous (G a b) := by unfold G; fun_prop
  obtain ⟨t,ht,he⟩ := crossZero hf xy.le sign
  have tp := x0.trans ht.1
  refine ⟨t,ht,(mem_layers hb).mpr ⟨tp,he,?_⟩⟩
  have m1 := mul_le_mul (sub_le_sub_right bl.le 1) ht.1.le x0.le (sub_nonneg.mpr hb.le)
  have m2 := mul_le_mul (sub_le_sub_right bu.le 1) ht.2.le tp.le (sub_nonneg.mpr (hb.trans bu).le)
  have h1 : -d ≤ (b-1)*t-c := by linarith
  have h2 : (b-1)*t-c ≤ d := by linarith
  have h3 : ((b-1)*t-c)^2 ≤ d^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  exact (mul_le_mul ht.2.le h3 (sq_nonneg _) (tp.trans ht.2).le).trans_lt
    (bound.trans_le (by gcongr))


set_option maxHeartbeats 700000 in
theorem windowI_counts (h : WindowI a b c) :
    (axis a b c).card = 4 ∧ (layers a b c).card = 2 := by
  obtain ⟨al,au,bl,bu,cl,cu⟩ := h
  have hb : 1 < b := by linarith
  have h0 : 0 < P a b c (-5) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h1 : P a b c (-1) < 0 := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h2 : 0 < P a b c (-2/5) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h3 : P a b c (0) < 0 := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h4 : 0 < P a b c (5) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  obtain ⟨x0,⟨l0,r0⟩,m0⟩ := crossAxis (a := a) (c := c) (x := -5) (y := -1) hb (by norm_num) (Or.inl ⟨h0,h1⟩)
  obtain ⟨x1,⟨l1,r1⟩,m1⟩ := crossAxis (a := a) (c := c) (x := -1) (y := -2/5) hb (by norm_num) (Or.inr ⟨h1,h2⟩)
  obtain ⟨x2,⟨l2,r2⟩,m2⟩ := crossAxis (a := a) (c := c) (x := -2/5) (y := 0) hb (by norm_num) (Or.inl ⟨h2,h3⟩)
  obtain ⟨x3,⟨l3,r3⟩,m3⟩ := crossAxis (a := a) (c := c) (x := 0) (y := 5) hb (by norm_num) (Or.inr ⟨h3,h4⟩)
  have ha : 4 ≤ (axis a b c).card := by
    have sub : ({x0,x1,x2,x3} : Finset ℝ) ⊆ axis a b c := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨m0,m1,m2,m3⟩
    have eq : ({x0,x1,x2,x3} : Finset ℝ).card = 4 := by
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r0 l1), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l2)), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l3))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r1 l2), ne_of_lt (lt_trans r1 (lt_trans (by norm_num) l3))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ne_of_lt (lt_trans r2 l3)
      rw [card_singleton]
    simpa only [eq] using card_le_card sub
  obtain ⟨t0,i0,j0⟩ := band (a := a) (x := 0.28) (y := 0.30) (d := 4.4) hb bl bu cl cu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left; constructor <;> unfold G <;> linarith only [al,au,bl,bu])
  obtain ⟨t1,i1,j1⟩ := band (a := a) (x := 15.99) (y := 16.01) (d := 0.2) hb bl bu cl cu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by right; constructor <;> unfold G <;> linarith only [al,au,bl,bu])
  have hl : 2 ≤ (layers a b c).card := by
    have sub : ({t0,t1} : Finset ℝ) ⊆ layers a b c := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨j0,j1⟩
    have ne : t0 ≠ t1 := by linarith [i0.2,i1.1]
    simpa only [card_pair ne] using card_le_card sub
  have := real_bound hb a c
  omega

set_option maxHeartbeats 900000 in
theorem windowII_counts (h : WindowII a b c) :
    (axis a b c).card = 6 ∧ (layers a b c).card = 1 := by
  obtain ⟨al,au,bl,bu,cl,cu⟩ := h
  have hb : 1 < b := by linarith
  have h0 : 0 < P a b c (-15) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h1 : P a b c (-2) < 0 := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h2 : 0 < P a b c (-3/4) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h3 : P a b c (0) < 0 := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h4 : 0 < P a b c (3) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h5 : P a b c (5) < 0 := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  have h6 : 0 < P a b c (15) := by unfold P; linarith only [al,au,bl,bu,cl,cu]
  obtain ⟨x0,⟨l0,r0⟩,m0⟩ := crossAxis (a := a) (c := c) (x := -15) (y := -2) hb (by norm_num) (Or.inl ⟨h0,h1⟩)
  obtain ⟨x1,⟨l1,r1⟩,m1⟩ := crossAxis (a := a) (c := c) (x := -2) (y := -3/4) hb (by norm_num) (Or.inr ⟨h1,h2⟩)
  obtain ⟨x2,⟨l2,r2⟩,m2⟩ := crossAxis (a := a) (c := c) (x := -3/4) (y := 0) hb (by norm_num) (Or.inl ⟨h2,h3⟩)
  obtain ⟨x3,⟨l3,r3⟩,m3⟩ := crossAxis (a := a) (c := c) (x := 0) (y := 3) hb (by norm_num) (Or.inr ⟨h3,h4⟩)
  obtain ⟨x4,⟨l4,r4⟩,m4⟩ := crossAxis (a := a) (c := c) (x := 3) (y := 5) hb (by norm_num) (Or.inl ⟨h4,h5⟩)
  obtain ⟨x5,⟨l5,r5⟩,m5⟩ := crossAxis (a := a) (c := c) (x := 5) (y := 15) hb (by norm_num) (Or.inr ⟨h5,h6⟩)
  have ha : 6 ≤ (axis a b c).card := by
    have sub : ({x0,x1,x2,x3,x4,x5} : Finset ℝ) ⊆ axis a b c := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨m0,m1,m2,m3,m4,m5⟩
    have eq : ({x0,x1,x2,x3,x4,x5} : Finset ℝ).card = 6 := by
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r0 l1), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l2)), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l3)), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l4)), ne_of_lt (lt_trans r0 (lt_trans (by norm_num) l5))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r1 l2), ne_of_lt (lt_trans r1 (lt_trans (by norm_num) l3)), ne_of_lt (lt_trans r1 (lt_trans (by norm_num) l4)), ne_of_lt (lt_trans r1 (lt_trans (by norm_num) l5))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r2 l3), ne_of_lt (lt_trans r2 (lt_trans (by norm_num) l4)), ne_of_lt (lt_trans r2 (lt_trans (by norm_num) l5))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ⟨ne_of_lt (lt_trans r3 l4), ne_of_lt (lt_trans r3 (lt_trans (by norm_num) l5))⟩
      rw [card_insert_of_not_mem]
      swap
      · simp only [mem_insert,mem_singleton,not_or]
        exact ne_of_lt (lt_trans r4 l5)
      rw [card_singleton]
    simpa only [eq] using card_le_card sub
  obtain ⟨t0,i0,j0⟩ := band (a := a) (x := 2) (y := 2.1) (d := 60) hb bl bu cl cu
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left; constructor <;> unfold G <;> linarith only [al,au,bl,bu])
  have hl := card_pos.mpr (show (layers a b c).Nonempty from ⟨t0,j0⟩)
  have := real_bound hb a c
  omega

end Lens
end
/- Orbits -/

noncomputable section
namespace Lens
open Finset Complex
open scoped Classical

def Q (a b c t : ℝ) (w : ℂ) : ℂ :=
  ((t-a : ℝ) : ℂ)*w^2 + (((b-1)*t-c : ℝ) : ℂ)*w - ((b*t : ℝ) : ℂ)

def Fits (a b c : ℝ) (w : ℂ) := ∃ t : ℝ, 0 < t ∧ normSq w = t^3 ∧ Q a b c t w = 0

def mid (b c t : ℝ) := ((b-1)*t-c)*t^2/(2*b)
def height (b c t : ℝ) := Real.sqrt (t^3-(mid b c t)^2)
def pair (b c t : ℝ) : Finset ℂ :=
  {⟨mid b c t, height b c t⟩, ⟨mid b c t, -height b c t⟩}
def axial (x : ℝ) : ℂ := ↑(x^3)
def orbits (a b c : ℝ) : Finset ℂ :=
  ((axis a b c).image axial) ∪ ((layers a b c).biUnion (pair b c))

variable {a b c t x : ℝ} {w : ℂ}

lemma cube_inj : Function.Injective (fun x : ℝ => x^3) :=
  Odd.pow_injective (⟨1,rfl⟩ : Odd 3)

lemma axial_iff (hb : 1 < b) : Fits a b c (axial x) ↔ x ∈ axis a b c := by
  have n : normSq (axial x) = (x^2)^3 := by rw [axial,normSq_ofReal]; ring
  have q : Q a b c (x^2) (axial x) = ↑(x^2*P a b c x) := by
    unfold Q P axial
    push_cast
    ring
  rw [mem_axis hb]
  constructor
  · rintro ⟨t,ht,hn,hq⟩
    have e : x^2 = t := cube_inj (n.symm.trans hn)
    subst t
    rw [q, ofReal_eq_zero] at hq
    exact (mul_eq_zero.mp hq).resolve_left ht.ne'
  · intro p
    have hx : x ≠ 0 := by
      rintro rfl
      simp [P] at p
      linarith
    exact ⟨x^2,sq_pos_of_ne_zero hx,n,by rw [q,p,mul_zero,ofReal_zero]⟩

private lemma parts : Q a b c t w = 0 ↔
    (t-a)*(w.re^2-w.im^2)+((b-1)*t-c)*w.re-b*t = 0 ∧
    (2*(t-a)*w.re+((b-1)*t-c))*w.im = 0 := by
  rw [Complex.ext_iff]
  simp only [Q, pow_two, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_re, zero_im]
  ring_nf

private lemma off_system (ht : 0 < t) (hn : normSq w = t^3) (hi : w.im ≠ 0) :
    Q a b c t w = 0 ↔ G a b t = 0 ∧ 2*b*w.re = ((b-1)*t-c)*t^2 := by
  rw [parts]
  rw [normSq_apply] at hn
  unfold G
  constructor
  · rintro ⟨r,i⟩
    have j := (mul_eq_zero.mp i).resolve_right hi
    have g : t^3-a*t^2+b = 0 := by
      apply mul_left_cancel₀ ht.ne'
      rw [mul_zero]
      linear_combination w.re*j-r-(t-a)*hn
    exact ⟨g,by linear_combination 2*w.re*g-t^2*j⟩
  · rintro ⟨g,e⟩
    have j : 2*(t-a)*w.re+((b-1)*t-c) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
      rw [mul_zero]
      linear_combination 2*w.re*g-e
    exact ⟨by linear_combination w.re*j-(t-a)*hn-t*g, by rw [j,zero_mul]⟩

private lemma disc (hb : 1 < b) (ht : 0 < t) :
    t*((b-1)*t-c)^2 < 4*b^2 ↔ 0 < t^3-(mid b c t)^2 := by
  have bp : 0 < b := by linarith
  have e : (2*b)^2*(t^3-(mid b c t)^2) = t^3*(4*b^2-t*((b-1)*t-c)^2) := by
    unfold mid
    field_simp
    ring
  rw [← mul_pos_iff_of_pos_left (show 0 < (2*b)^2 by positivity), e,
    mul_pos_iff_of_pos_left (show 0 < t^3 by positivity), sub_pos]

private lemma line (hb : 1 < b) : w.re = mid b c t ↔ 2*b*w.re = ((b-1)*t-c)*t^2 := by
  unfold mid
  rw [eq_div_iff (show 2*b ≠ 0 by linarith),mul_comm w.re]

lemma pair_info (hb : 1 < b) (h : Good a b c t) (hw : w ∈ pair b c t) :
    w.im ≠ 0 ∧ normSq w = t^3 ∧ Fits a b c w := by
  have hd := (disc hb h.1).mp h.2.2
  have hp : 0 < height b c t := Real.sqrt_pos.mpr hd
  have he : height b c t ^ 2 = t^3-(mid b c t)^2 := Real.sq_sqrt hd.le
  simp only [pair,mem_insert,mem_singleton] at hw
  have e : w.re = mid b c t ∧ w.im ≠ 0 ∧ normSq w = t^3 := by
    rcases hw with rfl|rfl
    · exact ⟨rfl,hp.ne',by rw [normSq_apply]; dsimp; nlinarith only [he]⟩
    · exact ⟨rfl,neg_ne_zero.mpr hp.ne',by rw [normSq_apply]; dsimp; nlinarith only [he]⟩
  exact ⟨e.2.1,e.2.2,t,h.1,e.2.2,(off_system h.1 e.2.2 e.2.1).mpr
    ⟨h.2.1,(line hb).mp e.1⟩⟩


theorem mem_orbits (hb : 1 < b) : w ∈ orbits a b c ↔ Fits a b c w := by
  rw [orbits,mem_union,mem_image,mem_biUnion]
  constructor
  · rintro (⟨x,hx,rfl⟩ | ⟨t,ht,hw⟩)
    · exact (axial_iff hb).mpr hx
    · exact (pair_info hb ((mem_layers hb).mp ht) hw).2.2
  · intro h
    obtain ⟨t,ht,hn,hq⟩ := h
    by_cases hi : w.im = 0
    · left
      have hx : (w.re/t)^3 = w.re := by
        rw [normSq_apply,hi] at hn
        field_simp
        linear_combination w.re*hn
      have he : axial (w.re/t) = w := Complex.ext (by simp [axial,hx]) ((ofReal_im _).trans hi.symm)
      exact ⟨_,(axial_iff hb).mp (he.symm ▸ (show Fits a b c w from ⟨t,ht,hn,hq⟩)),he⟩
    right
    obtain ⟨hg,hl⟩ := (off_system ht hn hi).mp hq
    have e := (line hb).mpr hl
    rw [normSq_apply,e] at hn
    have hd : 0 < t^3-(mid b c t)^2 := by nlinarith only [hn,sq_pos_of_ne_zero hi]
    have hv : w.im^2 = height b c t ^ 2 := by
      rw [height,Real.sq_sqrt hd.le]
      nlinarith only [hn]
    refine ⟨t,(mem_layers hb).mpr ⟨ht,hg,(disc hb ht).mpr hd⟩,?_⟩
    rw [pair,mem_insert,mem_singleton]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hv).imp (fun i => Complex.ext e i) (fun i => Complex.ext e i)

lemma orbit_card (hb : 1 < b) (a c : ℝ) :
    (orbits a b c).card = (axis a b c).card + 2*(layers a b c).card := by
  have inj : Function.Injective axial := fun _ _ h => cube_inj (ofReal_injective h)
  have dis : Disjoint ((axis a b c).image axial) ((layers a b c).biUnion (pair b c)) := by
    refine disjoint_left.mpr ?_
    intro w hx ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨t,h,hw⟩ := mem_biUnion.mp ht
    exact (pair_info hb ((mem_layers hb).mp h) hw).1 (ofReal_im _)
  have pd : (layers a b c : Set ℝ).PairwiseDisjoint (pair b c) := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro w hu hv
    have u := (pair_info hb ((mem_layers hb).mp hi) hu).2.1
    have v := (pair_info hb ((mem_layers hb).mp hj) hv).2.1
    exact ne (cube_inj (u.symm.trans v))
  rw [orbits, card_union_of_disjoint dis, card_image_of_injective _ inj,card_biUnion pd]
  congr 1
  calc
    _ = ∑ _t ∈ layers a b c, (2 : ℕ) := by
      refine sum_congr rfl ?_
      intro t ht
      have h := (mem_layers hb).mp ht
      have hp : 0 < height b c t := Real.sqrt_pos.mpr ((disc hb h.1).mp h.2.2)
      apply card_pair
      intro he
      have e : height b c t = -height b c t := congrArg Complex.im he
      linarith
    _ = _ := by simp [Nat.mul_comm]

end Lens
end
/- Physical -/

noncomputable section
namespace Lens
open Finset Complex Polynomial
open scoped Classical ComplexConjugate

def rot : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

private lemma rot_quad : rot^2+rot+1 = 0 := by
  apply Complex.ext <;> simp [rot,pow_two,mul_re,mul_im]
  all_goals nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

private lemma rot_cube : rot^3 = 1 := by
  linear_combination (rot-1)*rot_quad

private lemma rot_ne : rot ≠ 1 := by
  intro h
  have he := rot_quad
  rw [h] at he
  norm_num at he

private lemma triple (w : ℂ) (hw : w ≠ 0) :
    (nthRootsFinset 3 w).card = 3 := by
  let z := w ^ ((3:ℂ)⁻¹)
  have he : z^3 = w := Complex.cpow_ofNat_inv_pow w 3
  have hn : z ≠ 0 := by intro h; apply hw; rw [← he,h]; norm_num
  have u : rot^2 ≠ 1 := by
    intro h
    have e := rot_cube
    rw [pow_succ, h,one_mul] at e
    exact rot_ne e
  have v : rot ≠ rot^2 := by
    intro h
    apply rot_ne
    have e : rot^3 = rot := by calc
      _ = rot^2*rot := by ring
      _ = rot*rot := by rw [← h]
      _ = rot := by rw [← pow_two,← h]
    exact e.symm.trans rot_cube
  have sub : ({z,z*rot,z*rot^2} : Finset ℂ) ⊆ nthRootsFinset 3 w := by
    simp only [insert_subset_iff,singleton_subset_iff, mem_nthRootsFinset (by decide : 0 < 3)]
    exact ⟨he,by rw [mul_pow,he,rot_cube,mul_one],
      by rw [mul_pow,he,← pow_mul, Nat.mul_comm 2 3,pow_mul,rot_cube,one_pow,mul_one]⟩
  have size : ({z,z*rot,z*rot^2} : Finset ℂ).card = 3 := by
    have ne : z*rot ≠ z*rot^2 := fun h => v (mul_left_cancel₀ hn h)
    have nz : z ∉ ({z*rot,z*rot^2} : Finset ℂ) := by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun h => rot_ne (mul_left_cancel₀ hn (h.symm.trans (mul_one z).symm)),
        fun h => u (mul_left_cancel₀ hn (h.symm.trans (mul_one z).symm))⟩
    rw [card_insert_of_not_mem nz,card_pair ne]
  apply le_antisymm
  · rw [nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots 3 w)
  · simpa only [size] using card_le_card sub

def triangle (r z : ℂ) : ℂ :=
  1/(z-r) + 1/(z-r*rot) + 1/(z-r*rot^2)

lemma factor (z r : ℂ) : (z-r)*(z-r*rot)*(z-r*rot^2) = z^3-r^3 := by
  linear_combination (-z^2*r+z*r^2)*rot_quad+(z*r^2-r^3)*rot_cube

lemma triangle_id {z r : ℂ} (h : z^3 ≠ r^3) :
    triangle r z = 3*z^2/(z^3-r^3) := by
  have nz : (z-r)*(z-r*rot)*(z-r*rot^2) ≠ 0 := by rw [factor]; exact sub_ne_zero.mpr h
  have h3 := right_ne_zero_of_mul nz
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  unfold triangle
  rw [← factor]
  field_simp
  linear_combination (-2*z*r+r^2)*rot_quad+r^2*rot_cube

def mass (m q : ℝ) := 3*(m+q)
def bias (b m q : ℝ) := 3*(m*b-q)

def Image (R m q : ℝ) (z : ℂ) : Prop :=
  z^3 ≠ 1 ∧ z^3 ≠ -(↑(R^3) : ℂ) ∧
  conj z = (m:ℂ)*triangle 1 z + (q:ℂ)*triangle (-(R:ℂ)) z

private lemma expand (b m q : ℝ) (z : ℂ) :
    Q (mass m q) b (bias b m q) (normSq z) (z^3) =
      z*(conj z*(z^3-1)*(z^3+(b:ℂ)) -
        ((m:ℂ)*3*z^2*(z^3+(b:ℂ))+(q:ℂ)*3*z^2*(z^3-1))) := by
  unfold Q mass bias
  push_cast
  rw [← mul_conj]
  ring

private lemma poles {b m q : ℝ} {t : ℝ} {w : ℂ} (hb : 1 < b) (hm : 0 < m) (hq : 0 < q)
    (e : Q (mass m q) b (bias b m q) t w = 0) : w ≠ 1 ∧ w ≠ -(b:ℂ) := by
  have bp : 0 < b := by linarith
  constructor
  · rintro rfl
    apply ne_of_lt (show -3*m*(1+b) < 0 by
      have : 0 < 3*m*(1+b) := by positivity
      linarith)
    apply Complex.ofReal_injective
    unfold Q mass bias at e
    push_cast at e ⊢
    linear_combination e
  · rintro rfl
    apply ne_of_lt (show -3*q*b*(1+b) < 0 by
      have : 0 < 3*q*b*(1+b) := by positivity
      linarith)
    apply Complex.ofReal_injective
    unfold Q mass bias at e
    push_cast at e ⊢
    linear_combination e


variable {R m q : ℝ} {z : ℂ}

lemma image_iff (hb : 1 < R^3) (hm : 0 < m) (hq : 0 < q) :
    Image R m q z ↔ z = 0 ∨ Fits (mass m q) (R^3) (bias (R^3) m q) (z^3) := by
  let b := R^3
  have nr : (-(R:ℂ))^3 = -(b:ℂ) := by unfold b; push_cast; ring
  have h1 : (1:ℂ)^3 = 1 := one_pow _
  have red (p : z^3 ≠ 1) (u : z^3 ≠ -(b:ℂ)) :
      Image R m q z ↔ conj z*(z^3-1)*(z^3+(b:ℂ)) -
        ((m:ℂ)*3*z^2*(z^3+(b:ℂ))+(q:ℂ)*3*z^2*(z^3-1)) = 0 := by
    have r1 := triangle_id (z := z) (r := 1) (by rw [h1]; exact p)
    have r2 := triangle_id (z := z) (r := -(R:ℂ)) (by rw [nr]; exact u)
    rw [h1] at r1
    rw [nr,sub_neg_eq_add] at r2
    have n1 := sub_ne_zero.mpr p
    have n2 := sub_ne_zero.mpr u
    rw [sub_neg_eq_add] at n2
    unfold Image
    rw [and_iff_right p,and_iff_right u,r1,r2]
    field_simp
    constructor <;> intro he <;> linear_combination he
  have n : normSq (z^3) = normSq z ^ 3 := map_pow _ _ _
  by_cases hz : z = 0
  · have p := poles hb hm hq (t := normSq z) (w := z^3)
      (by rw [expand,hz,zero_mul])
    rw [red p.1 p.2,hz]
    simp
  constructor
  · intro h
    right
    exact ⟨normSq z,normSq_pos.mpr hz,n,by rw [expand,(red h.1 h.2.1).mp h,mul_zero]⟩
  · rintro (h | ⟨t,_,hn,he⟩)
    · exact (hz h).elim
    have et : normSq z = t := cube_inj (n.symm.trans hn)
    subst t
    obtain ⟨p,u⟩ := poles hb hm hq he
    rw [expand] at he
    exact (red p u).mpr ((mul_eq_zero.mp he).resolve_left hz)

def images (R m q : ℝ) : Finset ℂ :=
  insert 0 ((orbits (mass m q) (R^3) (bias (R^3) m q)).biUnion (fun w : ℂ => nthRootsFinset 3 w))

theorem mem_images (hb : 1 < R^3) (hm : 0 < m) (hq : 0 < q) :
    z ∈ images R m q ↔ Image R m q z := by
  rw [image_iff hb hm hq,images,mem_insert,mem_biUnion]
  simp only [mem_nthRootsFinset (by decide : 0 < 3),mem_orbits hb,exists_eq_right']

theorem count (hb : 1 < R^3) (m q : ℝ) :
    (images R m q).card =
      1+3*((axis (mass m q) (R^3) (bias (R^3) m q)).card +
        2*(layers (mass m q) (R^3) (bias (R^3) m q)).card) := by
  let S := orbits (mass m q) (R^3) (bias (R^3) m q)
  have nz : ∀ w ∈ S, w ≠ 0 := by
    intro w hw he
    obtain ⟨t,ht,hn,_⟩ := (mem_orbits hb).mp hw
    rw [he,map_zero] at hn
    exact (pow_pos ht 3).ne hn
  have h0 : 0 ∉ S.biUnion (fun w : ℂ => nthRootsFinset 3 w) := by
    intro h
    obtain ⟨w,hw,e⟩ := mem_biUnion.mp h
    apply nz w hw
    rw [← (mem_nthRootsFinset (by decide : 0 < 3) w).mp e]
    norm_num
  have pd : (S : Set ℂ).PairwiseDisjoint (fun w : ℂ => nthRootsFinset 3 w) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro x hi hj
    exact ne (((mem_nthRootsFinset (by decide : 0 < 3) i).mp hi).symm.trans
      ((mem_nthRootsFinset (by decide : 0 < 3) j).mp hj))
  have he : (S.biUnion (fun w : ℂ => nthRootsFinset 3 w)).card = 3*S.card := by
    rw [card_biUnion pd]
    calc
      _ = ∑ _w ∈ S, (3:ℕ) := sum_congr rfl fun w hw => triple w (nz w hw)
      _ = _ := by simp [Nat.mul_comm]
  rw [images,card_insert_of_not_mem h0, he,Nat.add_comm,← orbit_card hb]

end Lens
end
/- DoubleTriangle -/

noncomputable section
namespace Lens

abbrev Params := ℝ × ℝ × ℝ
def Valid (p : Params) := 1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2
def A (p : Params) := mass p.2.1 p.2.2
def B (p : Params) := p.1^3
def C (p : Params) := bias (B p) p.2.1 p.2.2
def n (p : Params) := (axis (A p) (B p) (C p)).card
def h (p : Params) := (layers (A p) (B p) (C p)).card
def solutions (p : Params) : Set ℂ := {z | Image p.1 p.2.1 p.2.2 z}
def U : Set Params := {p | Valid p ∧ WindowI (A p) (B p) (C p)}
def V : Set Params := {p | Valid p ∧ WindowII (A p) (B p) (C p)}

variable {p : Params}

lemma b_gt (hp : Valid p) : 1 < B p := one_lt_pow₀ hp.1 (by decide)

theorem formula (hp : Valid p) :
    (solutions p).Finite ∧ (solutions p).ncard = 1+3*(n p+2*h p) := by
  have e : solutions p = ↑(images p.1 p.2.1 p.2.2) := by
    ext z
    exact (mem_images (R := p.1) (b_gt hp) hp.2.1 hp.2.2).symm
  rw [e,Set.ncard_coe_Finset]
  exact ⟨Finset.finite_toSet _,count (R := p.1) (b_gt hp) _ _⟩

theorem maximum_and_types (hp : Valid p) :
    (solutions p).ncard ≤ 25 ∧
    ((solutions p).ncard = 25 ↔ (n p = 4 ∧ h p = 2) ∨ (n p = 6 ∧ h p = 1)) := by
  have hx : n p ≤ 6 := axis_six _ _ _
  have ht : h p ≤ 2 := layer_two (b_gt hp) _ _
  have hu : n p+2*h p ≤ 8 := real_bound (b_gt hp) _ _
  rw [(formula hp).2]
  omega

private lemma op {f g : Params → Prop} (hf : IsOpen {p | f p}) (hg : IsOpen {p | g p}) :
    IsOpen {p | f p ∧ g p} := hf.inter hg

theorem openU : IsOpen U := by
  unfold U Valid WindowI A C B mass bias
  repeat' first | apply op | (apply isOpen_lt <;> fun_prop)

theorem openV : IsOpen V := by
  unfold V Valid WindowII A C B mass bias
  repeat' first | apply op | (apply isOpen_lt <;> fun_prop)

def examplePoint (r a c : ℝ) : Params :=
  (r,(a+c)/(3*(r^3+1)),(a*r^3-c)/(3*(r^3+1)))

theorem inhabitedU : U.Nonempty := by
  refine ⟨examplePoint (13/12) 16 (87/20), ?_⟩
  norm_num [U,Valid,WindowI,A,B,C,mass,bias,examplePoint]

theorem inhabitedV : V.Nonempty := by
  refine ⟨examplePoint (737/100) 100 850, ?_⟩
  norm_num [V,Valid,WindowII,A,B,C,mass,bias,examplePoint]

theorem attainU (hp : p ∈ U) : Valid p ∧ (solutions p).ncard = 25 ∧ n p = 4 ∧ h p = 2 := by
  have hc : n p = 4 ∧ h p = 2 := windowI_counts hp.2
  exact ⟨hp.1,(maximum_and_types hp.1).2.mpr (.inl hc),hc⟩

theorem attainV (hp : p ∈ V) : Valid p ∧ (solutions p).ncard = 25 ∧ n p = 6 ∧ h p = 1 := by
  have hc : n p = 6 ∧ h p = 1 := windowII_counts hp.2
  exact ⟨hp.1,(maximum_and_types hp.1).2.mpr (.inr hc),hc⟩

theorem double_triangle :
    (∀ p, Valid p → (solutions p).Finite ∧ (solutions p).ncard ≤ 25) ∧
    (IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U, Valid p ∧ (solutions p).ncard = 25 ∧ n p = 4 ∧ h p = 2) ∧
    (IsOpen V ∧ V.Nonempty ∧ ∀ p ∈ V, Valid p ∧ (solutions p).ncard = 25 ∧ n p = 6 ∧ h p = 1) :=
  ⟨fun _ hp => ⟨(formula hp).1,(maximum_and_types hp).1⟩,
    ⟨openU,inhabitedU,fun _ => attainU⟩,⟨openV,inhabitedV,fun _ => attainV⟩⟩

#print axioms formula
#print axioms maximum_and_types
#print axioms double_triangle
end Lens
end
