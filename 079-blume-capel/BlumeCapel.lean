import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.FunProp
import Mathlib.Data.List.Chain
import Mathlib.Topology.Order.IntermediateValue

/-! # Thirteen real fixed points for the trimodal Blume--Capel equation -/

/-! ## The response and its derivative -/

noncomputable section
open Real
namespace BC

def response (a x : ℝ) := sinh x / (a + cosh x)

def residual (a b h m : ℝ) :=
  (response a (b*m) + response a (b*(m+h)) + response a (b*(m-h))) / 3 - m

def Solves (a b h m : ℝ) : Prop :=
  m = (response a (b*m) + response a (b*(m+h)) + response a (b*(m-h))) / 3

theorem zero_iff (a b h m : ℝ) : residual a b h m = 0 ↔ Solves a b h m :=
  sub_eq_zero.trans eq_comm

theorem reflect (a b h m : ℝ) : residual a b h (-m) = -residual a b h m := by
  have odd (x : ℝ) : response a (-x) = -response a x := by
    simp [response, neg_div]
  unfold residual
  rw [show -m+h = -(m-h) by ring, show -m-h = -(m+h) by ring]
  simp only [mul_neg, odd]
  ring

theorem center (a b h : ℝ) : residual a b h 0 = 0 := by
  have H := reflect a b h 0
  rw [neg_zero] at H
  linarith

def den (a v : ℝ) := 1 + 2*a*v + v*v

def num (a b v : ℝ) := b * (2*a*v + 4*v^2 + 2*a*v^3)

theorem den_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) : 0 < den a v := by
  unfold den
  positivity

theorem rational (a x : ℝ) :
    response a x = (exp x * exp x - 1) / den a (exp x) := by
  unfold response den
  rw [sinh_eq, cosh_eq, exp_neg]
  have hp := (exp_pos x).ne'
  have h1 : (exp x - (exp x)⁻¹)/2 = (exp x * exp x - 1)/(2*exp x) := by
    field_simp
    exact Or.inl (mul_comm _ _)
  have h2 : a + (exp x + (exp x)⁻¹)/2 =
      (1 + 2*a*exp x + exp x*exp x)/(2*exp x) := by
    field_simp
    ring
  rw [h1, h2, div_div_div_cancel_right₀ (by positivity)]

def slope (a b v : ℝ) := num a b v / (den a v)^2

lemma response_deriv {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} {b x : ℝ}
    (hg : HasDerivAt g b x) :
    HasDerivAt (fun m => response a (g m)) (slope a b (exp (g x))) x := by
  have he := hg.exp
  have hs := he.mul he
  have hn := hs.sub_const 1
  have hd := ((he.const_mul (2*a)).const_add 1).add hs
  have hh := hn.div hd (den_pos ha (exp_pos (g x))).ne'
  simp only [rational]
  unfold slope num den
  convert hh using 1
  ring

lemma derivative {a : ℝ} (ha : 0 < a) (b h x : ℝ) :
    HasDerivAt (residual a b h)
      ((slope a b (exp (b*x)) + slope a b (exp (b*(x+h))) +
        slope a b (exp (b*(x-h)))) / 3 - 1) x := by
  have hi := hasDerivAt_id' x
  have h₀ := response_deriv ha (hi.const_mul b)
  have h₁ := response_deriv ha ((hi.add_const h).const_mul b)
  have h₂ := response_deriv ha ((hi.sub_const h).const_mul b)
  simpa only [mul_one, residual] using (((h₀.add h₁).add h₂).div_const 3).sub hi

theorem continuous_residual {a : ℝ} (ha : 0 < a) (b h : ℝ) :
    Continuous (residual a b h) :=
  continuous_iff_continuousAt.mpr fun x => (derivative ha b h x).continuousAt

end BC

end

/-! ## Counting critical points -/

noncomputable section
open Real Polynomial
namespace BC

private def Q (a u : ℝ) : ℝ[X] :=
  let v := C u * X
  (1 + C (2*a)*v + v*v)^2

private def D (a b u : ℝ) : ℝ[X] :=
  let v := C u * X
  C b * (C (2*a)*v + C 4*v^2 + C (2*a)*v^3)

private def P (a b u v : ℝ) :=
  D a b 1 * Q a u * Q a v + D a b u * Q a 1 * Q a v +
  D a b v * Q a 1 * Q a u - C 3 * Q a 1 * Q a u * Q a v

private lemma degQ (a u : ℝ) : (Q a u).natDegree ≤ 4 := by
  have hv : (C u * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  exact natDegree_pow_le_of_le 2 (natDegree_add_le_of_le
    (natDegree_add_le_of_le (natDegree_one.le) ((natDegree_C_mul_le _ _).trans hv))
    (natDegree_mul_le_of_le hv hv))

private lemma degD (a b u : ℝ) : (D a b u).natDegree ≤ 4 := by
  have hv : (C u * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le_of_le (natDegree_add_le_of_le
    ((natDegree_C_mul_le _ _).trans hv)
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hv)))
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 3 hv))).trans ?_
  decide

private lemma degP (a b u v : ℝ) : (P a b u v).natDegree ≤ 12 := by
  have term (r s t : ℝ) : (D a b r * Q a s * Q a t).natDegree ≤ 12 :=
    natDegree_mul_le_of_le (natDegree_mul_le_of_le (degD a b r) (degQ a s)) (degQ a t)
  exact natDegree_sub_le_of_le (natDegree_add_le_of_le
    (natDegree_add_le_of_le (term 1 u v) (term u 1 v)) (term v 1 u))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le
      ((natDegree_C_mul_le _ _).trans (degQ a 1)) (degQ a u)) (degQ a v))

private lemma pne (a b u v : ℝ) : P a b u v ≠ 0 := by
  intro he
  have hh := congrArg (Polynomial.eval (0 : ℝ)) he
  norm_num [P, D, Q] at hh

private lemma clear_three {r s t x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : (r/x + s/y + t/z)/3 - 1 = 0) :
    r*y*z + s*x*z + t*x*y - 3*x*y*z = 0 := by
  field_simp at he
  linarith

private lemma critical {a : ℝ} (ha : 0 < a) (b h m : ℝ)
    (he : deriv (residual a b h) m = 0) :
    (P a b (exp (b*h)) (exp (b*(-h)))).IsRoot (exp (b*m)) := by
  rw [(derivative ha b h m).deriv, sub_eq_add_neg m h, mul_add, mul_add,
      exp_add, exp_add, mul_comm (exp (b*m)) (exp (b*h)),
      mul_comm (exp (b*m)) (exp (b*(-h)))] at he
  simp only [IsRoot, P, Q, D, eval_sub, eval_add, eval_mul, eval_C, eval_pow,
    eval_one, eval_X, one_mul]
  unfold slope den num at he
  apply clear_three _ _ _ he
  all_goals positivity

private theorem cover {a : ℝ} (ha : 0 < a) (b h : ℝ) :
    ∃ t : Finset ℝ, t.card ≤ 12 ∧ ∀ x, deriv (residual a b h) x = 0 → x ∈ t := by
  classical
  by_cases hb : b = 0
  · subst b
    refine ⟨∅, by simp, fun x hx => ?_⟩
    rw [(derivative ha 0 h x).deriv] at hx
    norm_num [slope, num] at hx
  let p := P a b (exp (b*h)) (exp (b*(-h)))
  have hf : Function.Injective (fun x : ℝ => exp (b*x)) :=
    fun _ _ e => mul_left_cancel₀ hb (Real.exp_injective e)
  refine ⟨p.roots.toFinset.preimage _ hf.injOn, ?_, fun x hx => ?_⟩
  · rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans (degP _ _ _ _)))
  · exact Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr
      ((mem_roots (pne _ _ _ _)).mpr (critical ha b h x hx)))

theorem count_and_simple {a : ℝ} (ha : 0 < a) (b h : ℝ)
    (s : Finset ℝ) (hs : ∀ x ∈ s, Solves a b h x) :
    s.card ≤ 13 ∧ (s.card = 13 → ∀ x ∈ s, deriv (residual a b h) x ≠ 0) := by
  obtain ⟨t, ht, hc⟩ := cover ha b h
  have hi : s.card ≤ (t \ s).card + 1 := by
    refine Finset.card_le_diff_of_interleaved fun x hx y hy hxy _ => ?_
    have e : residual a b h x = residual a b h y := by
      rw [(zero_iff _ _ _ _).mpr (hs x hx), (zero_iff _ _ _ _).mpr (hs y hy)]
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_zero hxy
      (continuous_residual ha b h).continuousOn e
    exact ⟨z, hc z he, hz⟩
  have hl := Finset.card_le_card (Finset.sdiff_subset : t \ s ⊆ t)
  refine ⟨by omega, fun eq x hx he => ?_⟩
  have lt : (t \ s).card < t.card :=
    Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub =>
      (Finset.mem_sdiff.mp (hsub (hc x he))).2 hx⟩
  omega

end BC

end

/-! ## A uniform open region -/

noncomputable section
open Real
namespace BC

def Box (a b h : ℝ) : Prop :=
  144 < b ∧ 15/48 < h ∧ h < 17/48 ∧ exp (23*b/48) < a ∧ a < exp (25*b/48)

def region : Set (ℝ × ℝ × ℝ) := {p | Box p.1 p.2.1 p.2.2}

theorem region_open : IsOpen region := by
  unfold region Box
  simp only [Set.setOf_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt <;> fun_prop

theorem region_nonempty : region.Nonempty := by
  refine ⟨(exp 75, 150, 1/3), ?_⟩
  norm_num [region, Box, exp_lt_exp]

lemma Box.pos {a b h : ℝ} (H : Box a b h) : 0 < a :=
  (exp_pos _).trans H.2.2.2.1

private lemma gap {x y : ℝ} (h : 6+x < y) : 48 * exp x < exp y := by
  have e : 48 ≤ exp 6 := by
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 6
    rw [← exp_nat_mul] at w
    norm_num at w
    linarith
  calc
    _ ≤ exp 6 * exp x := mul_le_mul_of_nonneg_right e (exp_pos _).le
    _ = exp (6+x) := (exp_add _ _).symm
    _ < _ := exp_lt_exp.mpr h

lemma low {a b h y : ℝ} (H : Box a b h) (hl : -21/48 ≤ y) (hu : y ≤ 21/48) :
    -1/12 < response a (b*y) ∧ response a (b*y) < 1/12 := by
  have ha := H.pos
  obtain ⟨hb, _, _, h₁, _⟩ := H
  have bp : 0 < b := by linarith
  have hp : 48 * exp (b*y) < a :=
    (gap (x := b*y) (y := 23*b/48) (by linarith [mul_le_mul_of_nonneg_left hu bp.le])).trans h₁
  have hn : 48 * exp (-(b*y)) < a :=
    (gap (x := -(b*y)) (y := 23*b/48) (by linarith [mul_le_mul_of_nonneg_left hl bp.le])).trans h₁
  have hd := add_pos ha (cosh_pos (b*y))
  rw [response, lt_div_iff₀ hd, div_lt_iff₀ hd, sinh_eq, cosh_eq]
  constructor <;> linarith only [hp, hn, exp_pos (b*y), exp_pos (-(b*y))]

lemma high {a b h y : ℝ} (H : Box a b h) (hl : 27/48 ≤ y) :
    11/12 < response a (b*y) ∧ response a (b*y) < 13/12 := by
  have ha := H.pos
  obtain ⟨hb, _, _, h₁, h₂⟩ := H
  have bp : 0 < b := by linarith
  have bl := mul_le_mul_of_nonneg_left hl bp.le
  have hp : 48 * a < exp (b*y) :=
    (mul_lt_mul_of_pos_left h₂ (by norm_num : (0:ℝ) < 48)).trans (gap (by linarith))
  have hn : exp (-(b*y)) < a := (exp_lt_exp.mpr (show -(b*y) < 23*b/48 by linarith)).trans h₁
  have hd := add_pos ha (cosh_pos (b*y))
  rw [response, lt_div_iff₀ hd, div_lt_iff₀ hd, sinh_eq, cosh_eq]
  constructor <;> linarith only [ha, hp, hn, exp_pos (-(b*y))]

end BC

end

/-! ## Alternating signs and distinct witnesses -/

noncomputable section
open Real
namespace BC

private theorem signs {a b h : ℝ} (H : Box a b h) :
    residual a b h (1/12) < 0 ∧ 0 < residual a b h (3/12) ∧
    residual a b h (5/12) < 0 ∧ 0 < residual a b h (7/12) ∧
    residual a b h (9/12) < 0 ∧ 0 < residual a b h (11/12) ∧
    residual a b h (13/12) < 0 := by
  have hl := H.2.1
  have hu := H.2.2.1
  unfold residual
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [
      (low (y := 1/12) H (by linarith) (by linarith)).2,
      (low (y := 1/12+h) H (by linarith) (by linarith)).2,
      (low (y := 1/12-h) H (by linarith) (by linarith)).2]
  · linarith only [
      (low (y := 3/12) H (by linarith) (by linarith)).1,
      (high (y := 3/12+h) H (by linarith)).1,
      (low (y := 3/12-h) H (by linarith) (by linarith)).1]
  · linarith only [
      (low (y := 5/12) H (by linarith) (by linarith)).2,
      (high (y := 5/12+h) H (by linarith)).2,
      (low (y := 5/12-h) H (by linarith) (by linarith)).2]
  · linarith only [
      (high (y := 7/12) H (by linarith)).1,
      (high (y := 7/12+h) H (by linarith)).1,
      (low (y := 7/12-h) H (by linarith) (by linarith)).1]
  · linarith only [
      (high (y := 9/12) H (by linarith)).2,
      (high (y := 9/12+h) H (by linarith)).2,
      (low (y := 9/12-h) H (by linarith) (by linarith)).2]
  · linarith only [
      (high (y := 11/12) H (by linarith)).1,
      (high (y := 11/12+h) H (by linarith)).1,
      (high (y := 11/12-h) H (by linarith)).1]
  · linarith only [
      (high (y := 13/12) H (by linarith)).2,
      (high (y := 13/12+h) H (by linarith)).2,
      (high (y := 13/12-h) H (by linarith)).2]

theorem witnesses {a b h : ℝ} (H : Box a b h) :
    ∃ s : Finset ℝ, s.card = 13 ∧ ∀ x ∈ s, Solves a b h x := by
  obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩ := signs H
  have hc := continuous_residual H.pos b h
  obtain ⟨x1, ⟨l1,u1⟩, e1⟩ := intermediate_value_Ioo
    (by norm_num : (1:ℝ)/12 ≤ 3/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₁,s₂⟩)
  obtain ⟨x2, ⟨l2,u2⟩, e2⟩ := intermediate_value_Ioo'
    (by norm_num : (3:ℝ)/12 ≤ 5/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₃,s₂⟩)
  obtain ⟨x3, ⟨l3,u3⟩, e3⟩ := intermediate_value_Ioo
    (by norm_num : (5:ℝ)/12 ≤ 7/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₃,s₄⟩)
  obtain ⟨x4, ⟨l4,u4⟩, e4⟩ := intermediate_value_Ioo'
    (by norm_num : (7:ℝ)/12 ≤ 9/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₅,s₄⟩)
  obtain ⟨x5, ⟨l5,u5⟩, e5⟩ := intermediate_value_Ioo
    (by norm_num : (9:ℝ)/12 ≤ 11/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₅,s₆⟩)
  obtain ⟨x6, ⟨l6,u6⟩, e6⟩ := intermediate_value_Ioo'
    (by norm_num : (11:ℝ)/12 ≤ 13/12) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨s₇,s₆⟩)
  let L : List ℝ := [-x6,-x5,-x4,-x3,-x2,-x1,0,x1,x2,x3,x4,x5,x6]
  have hL : L.Chain' (· < ·) := by
    simp only [L, List.chain'_cons, List.chain'_singleton, and_true]
    repeat' apply And.intro
    all_goals linarith only [l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6]
  have nd : L.Nodup := (List.chain'_iff_pairwise.mp hL).imp (fun hxy => ne_of_lt hxy)
  refine ⟨L.toFinset, (List.toFinset_card_of_nodup nd).trans rfl, ?_⟩
  intro x hx
  apply (zero_iff _ _ _ _).mp
  simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [reflect, e1, e2, e3, e4, e5, e6, center, neg_zero]

end BC

end

/-! ## The sharp bound -/

noncomputable section
namespace BC

/-- The complete set of solutions is finite and has at most thirteen elements. -/
theorem upper {a : ℝ} (ha : 0 < a) (b h : ℝ) :
    ∃ s : Finset ℝ, s.card ≤ 13 ∧ (∀ x, x ∈ s ↔ Solves a b h x) ∧
      (s.card = 13 → ∀ x ∈ s, deriv (residual a b h) x ≠ 0) := by
  have hf : {x | Solves a b h x}.Finite := by
    by_contra hinf
    obtain ⟨t, ht, he⟩ := Set.Infinite.exists_subset_card_eq hinf 14
    have := (count_and_simple ha b h t (fun _ hx => ht hx)).1
    omega
  have hm : ∀ x, x ∈ hf.toFinset ↔ Solves a b h x := fun _ => hf.mem_toFinset
  obtain ⟨le, simple⟩ :=
    count_and_simple ha b h hf.toFinset (fun x hx => (hm x).mp hx)
  exact ⟨hf.toFinset, le, hm, simple⟩

/-- On the specified open region every root is simple and the bound is attained. -/
theorem attained {a b h : ℝ} (H : Box a b h) :
    0 < a ∧ ∃ s : Finset ℝ, s.card = 13 ∧ (∀ x, x ∈ s ↔ Solves a b h x) ∧
      ∀ x ∈ s, deriv (residual a b h) x ≠ 0 := by
  obtain ⟨s, le, hm, hs⟩ := upper H.pos b h
  obtain ⟨t, ht, hv⟩ := witnesses H
  have hsub : t ⊆ s := fun x hx => (hm x).mpr (hv x hx)
  have hcard : s.card = 13 := le_antisymm le (ht ▸ Finset.card_le_card hsub)
  exact ⟨H.pos, s, hcard, hm, hs hcard⟩

theorem sharp :
    (∀ a b h : ℝ, 0 < a → ∃ s : Finset ℝ, s.card ≤ 13 ∧
      (∀ x, x ∈ s ↔ Solves a b h x) ∧
      (s.card = 13 → ∀ x ∈ s, deriv (residual a b h) x ≠ 0)) ∧
    IsOpen region ∧ region.Nonempty ∧
    (∀ a b h : ℝ, (a,b,h) ∈ region → 0 < a ∧
      ∃ s : Finset ℝ, s.card = 13 ∧ (∀ x, x ∈ s ↔ Solves a b h x) ∧
        ∀ x ∈ s, deriv (residual a b h) x ≠ 0) :=
  ⟨fun _ b h ha => upper ha b h, region_open, region_nonempty,
    fun _ _ _ h => attained h⟩

end BC

#print axioms BC.upper
#print axioms BC.attained
#print axioms BC.sharp

end

