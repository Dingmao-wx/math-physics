import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace BinaryCore

/-! ## The lens map and its two branches -/
def den (b z y : ℝ) := b^2 + z^2 + y^2

def ImageAt (a b s : ℝ) (p : ℝ × ℝ) : Prop :=
  p.1 = (p.1-a) / den b (p.1-a) p.2 + (p.1+a) / den b (p.1+a) p.2 ∧
  s = p.2 - p.2 / den b (p.1-a) p.2 - p.2 / den b (p.1+a) p.2

def F (C s y : ℝ) := (y-s)*(y^2+C)-2*y
def X (A u : ℝ) := A*(1+u)^2-u
def branch (A B s x y : ℝ) : Prop :=
  ∃ u : ℝ, (A+s^2)*u^2-u+B = 0 ∧ y = -s*u ∧ x^2 = X A u

lemma cleared {a b s x y : ℝ} (hb : 0 < b) :
    ImageAt a b s (x,y) ↔
      let t := x^2+y^2+b^2-a^2
      let P := t^2+4*a^2*(y^2+b^2)
      x*(P-2*t) = 0 ∧ s*P = y*(P-2*t-4*a^2) := by
  have hm : den b (x-a) y ≠ 0 := by unfold den; positivity
  have hp : den b (x+a) y ≠ 0 := by unfold den; positivity
  simp only [ImageAt]
  apply and_congr
  · field_simp
    unfold den
    constructor <;> intro h <;> linarith only [h]
  · field_simp
    unfold den
    constructor <;> intro h <;> linarith only [h]

lemma on_axis {a b s y : ℝ} (hb : 0 < b) :
    ImageAt a b s (0,y) ↔ F (a^2+b^2) s y = 0 := by
  have hd : b^2 + a^2 + y^2 ≠ 0 := by positivity
  simp only [ImageAt, den, zero_sub, zero_add, neg_sq, neg_div, neg_add_cancel, true_and]
  unfold F
  field_simp
  constructor <;> intro h <;> linarith only [h]

lemma reduce_branch {A B s x y : ℝ} (hA : 0 < A) (hx : x ≠ 0) :
    (let t := x^2+y^2+B-A
     let P := t^2+4*A*(y^2+B)
     x*(P-2*t) = 0 ∧ s*P = y*(P-2*t-4*A)) ↔ branch A B s x y := by
  let t := x^2+y^2+B-A
  let P := t^2+4*A*(y^2+B)
  change (x*(P-2*t) = 0 ∧ s*P = y*(P-2*t-4*A)) ↔ _
  constructor
  · rintro ⟨h, k⟩
    have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hx)
    let u := t/(2*A)
    have ht : t = 2*A*u := by unfold u; field_simp
    have hy : y = -s*u := by
      rw [e, ht] at k
      apply mul_left_cancel₀ (show 4*A ≠ 0 by positivity)
      linarith only [k]
    have hq : (A+s^2)*u^2-u+B = 0 := by
      change t^2+4*A*(y^2+B) = 2*t at e
      rw [ht, hy] at e
      apply mul_left_cancel₀ (show 4*A ≠ 0 by positivity)
      linarith only [e]
    refine ⟨u, hq, hy, ?_⟩
    change x^2+y^2+B-A = 2*A*u at ht
    rw [hy] at ht
    unfold X
    linarith only [ht,hq]
  · rintro ⟨u, hq, hy, he⟩
    have ht : t = 2*A*u := by
      unfold t
      rw [he,hy]
      unfold X
      linarith only [hq]
    have hp : P = 2*t := by
      unfold P
      rw [ht,hy]
      linear_combination 4*A*hq
    rw [hp, ht, hy]
    constructor <;> ring

lemma off_axis {a b s x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ≠ 0) :
    ImageAt a b s (x,y) ↔ branch (a^2) (b^2) s x y := by
  rw [cleared hb]
  exact reduce_branch (sq_pos_of_pos ha) hx

def lo (H k d : ℝ) := (k-Real.sqrt d)/(2*H)
def hi (H k d : ℝ) := (k+Real.sqrt d)/(2*H)

lemma lo_lt_hi {H k d : ℝ} (hH : 0 < H) (hd : 0 < d) :
    lo H k d < hi H k d := by
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*H)).2
  linarith [Real.sqrt_pos.2 hd]

lemma quad {H k c d z : ℝ} (hH : 0 < H) (hd : d = k^2-4*H*c) :
    H*z^2-k*z+c = 0 ↔ 0 ≤ d ∧ (z = lo H k d ∨ z = hi H k d) := by
  have e : H*z^2-k*z+c = 0 ↔ (2*H*z-k)^2 = d := by
    rw [hd]
    constructor
    · intro h
      linear_combination 4*H*h
    · intro h
      apply mul_left_cancel₀ (show 4*H ≠ 0 by positivity)
      linarith only [h]
  rw [e]
  have nz : 2*H ≠ 0 := by positivity
  by_cases h : 0 ≤ d
  · rw [and_iff_right h, ← Real.sq_sqrt h] -- rewrite the target square
    rw [sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg d), lo, hi, eq_div_iff nz]
    constructor <;> rintro (h'|h')
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  · exact iff_of_false (fun he => h (he ▸ sq_nonneg _)) (fun he => h he.1)

/-! ## The axial cubic -/
def delta (C s : ℝ) :=
  s^2*(C-2)^2 - 4*(C-2)^3 - 4*s^4*C - 27*s^2*C^2 + 18*s^2*C*(C-2)

def axialCount (v : ℝ) : ℕ := if 0 < v then 3 else if 0 ≤ v then 2 else 1

lemma outer {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∃ r, s < r ∧ F C s r = 0 := by
  have hc : Continuous (F C s) :=
    (continuous_id.sub continuous_const).mul ((continuous_id.pow 2).add continuous_const)
      |>.sub (continuous_const.mul continuous_id)
  have hl : F C s s < 0 := by unfold F; linarith
  have hu : 0 < F C s (s+2) := by unfold F; nlinarith
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo (show s ≤ s+2 by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F C s s) (F C s (s+2)) from ⟨hl,hu⟩)
  exact ⟨r,hr.1,he⟩

lemma disc_identity {C s r q : ℝ} (e : r*q = s*C) (f : q = r^2-s*r+C-2) :
    delta C s = ((s-r)^2-4*q)*(r^2-(s-r)*r+q)^2 := by
  unfold delta
  have t : C-2 = q-r^2+s*r := by linarith
  rw [t, show 4*s^4*C = 4*s^3*(r*q) by rw [e]; ring,
    show 27*s^2*C^2 = 27*(r*q)^2 by rw [e]; ring,
    show 18*s^2*C = 18*s*(r*q) by rw [e]; ring]
  ring

abbrev Cloud := Finset (ℝ × ℝ)

lemma axis_set {C s : ℝ} (hC : 0 < C) (hs : 0 < s) :
    ∃ T : Cloud, (∀ x y : ℝ, (x,y) ∈ T ↔ x = 0 ∧ F C s y = 0) ∧
      T.card = axialCount (delta C s) := by
  obtain ⟨r,hr,hf⟩ := outer hC hs
  let q := r^2-s*r+C-2
  let d := (s-r)^2-4*q
  let Q := fun z : ℝ => z^2-(s-r)*z+q
  have he : r*q = s*C := by unfold q; unfold F at hf; linarith only [hf]
  have hrp := hs.trans hr
  have hq : 0 < q := pos_of_mul_pos_right (he.symm ▸ mul_pos hs hC : 0 < r*q) hrp.le
  have hp : 0 < Q r := by
    change 0 < r^2-(s-r)*r+q
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr hr) hrp]
  have hd : delta C s = d*(Q r)^2 := disc_identity he rfl
  have hd' : axialCount (delta C s) = axialCount d := by
    unfold axialCount
    simp only [hd, mul_pos_iff_of_pos_right (sq_pos_of_pos hp),
      mul_nonneg_iff_of_pos_right (sq_pos_of_pos hp)]
  let l := lo 1 (s-r) d
  let u := hi 1 (s-r) d
  have hroot (y : ℝ) : Q y = 0 ↔ 0 ≤ d ∧ (y = l ∨ y = u) := by
    simpa only [one_mul,Q,l,u] using
      (quad (z := y) (k := s-r) (c := q) (d := d) zero_lt_one (by unfold d; ring))
  have form (y : ℝ) : F C s y = 0 ↔ y = r ∨ 0 ≤ d ∧ (y = l ∨ y = u) := by
    have fac : F C s y = (y-r)*Q y := by
      unfold F Q
      unfold q at he ⊢
      linarith only [he]
    rw [fac,mul_eq_zero,sub_eq_zero,hroot]
  rw [hd']
  by_cases hn : 0 ≤ d
  · have hne : r ≠ l ∧ r ≠ u := by
      have ht : ¬ (r = l ∨ r = u) := fun ho => hp.ne' ((hroot r).mpr ⟨hn,ho⟩)
      exact not_or.mp ht
    refine ⟨{(0,r),(0,l),(0,u)}, ?_, ?_⟩
    · intro x y
      simp [form,hn,Prod.mk.injEq,← and_or_left]
    · rw [Finset.card_insert_of_not_mem (by simp [hne.1,hne.2])]
      by_cases hpos : 0 < d
      · have hlt : l < u := lo_lt_hi zero_lt_one hpos
        rw [Finset.card_pair (by simp [hlt.ne])]
        simp [axialCount,hpos]
      · have hz : d = 0 := le_antisymm (le_of_not_gt hpos) hn
        have hlu : l = u := by simp [l,u,lo,hi,hz]
        simp [hlu,axialCount,hpos,hn]
  · exact ⟨{(0,r)}, by intro x y; simp [form,hn],
      by simp [axialCount,hn,show ¬ 0 < d from fun h => hn h.le]⟩

/-! ## Reflected pairs from the off-axis quadratic -/
def pair (A s u : ℝ) : Cloud :=
  if 0 < X A u then {(Real.sqrt (X A u), -s*u), (-Real.sqrt (X A u), -s*u)} else ∅

def weight (A u : ℝ) : ℕ := if 0 < X A u then 2 else 0

lemma mem_pair (A s u x y : ℝ) :
    (x,y) ∈ pair A s u ↔ x ≠ 0 ∧ y = -s*u ∧ x^2 = X A u := by
  unfold pair
  split_ifs with h
  · have hp := Real.sqrt_pos.2 h
    have he : x^2 = X A u ↔ x = Real.sqrt (X A u) ∨ x = -Real.sqrt (X A u) := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg,Real.sq_sqrt h.le]
    rw [he]
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,hy⟩|⟨rfl,hy⟩)
      · exact ⟨hp.ne',hy,Or.inl rfl⟩
      · exact ⟨(neg_neg_of_pos hp).ne,hy,Or.inr rfl⟩
    · rintro ⟨_,hy,hl|hu⟩
      · exact Or.inl ⟨hl,hy⟩
      · exact Or.inr ⟨hu,hy⟩
  · refine iff_of_false (by simp) ?_
    rintro ⟨hx,_,he⟩
    exact h (he ▸ sq_pos_of_ne_zero hx)

lemma pair_card (A s u : ℝ) : (pair A s u).card = weight A u := by
  unfold pair weight
  split_ifs with h
  · have hp := Real.sqrt_pos.2 h
    exact Finset.card_pair (fun he => (show Real.sqrt (X A u) ≠ -Real.sqrt (X A u)
      by linarith) (congrArg Prod.fst he))
  · exact Finset.card_empty

def offCount (A H B : ℝ) : ℕ :=
  let d := 1-4*H*B
  if 0 ≤ d then
    weight A (lo H 1 d) + (if 0 < d then weight A (hi H 1 d) else 0)
  else 0

lemma pairs_set {A B s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    ∃ T : Cloud, (∀ x y : ℝ, (x,y) ∈ T ↔ x ≠ 0 ∧ branch A B s x y) ∧
      T.card = offCount A (A+s^2) B := by
  let H := A+s^2
  let d := 1-4*H*B
  let l := lo H 1 d
  let u := hi H 1 d
  have hH : 0 < H := by unfold H; positivity
  have hroot (z : ℝ) : H*z^2-z+B = 0 ↔ 0 ≤ d ∧ (z = l ∨ z = u) := by
    simpa only [one_mul,l,u] using
      (quad (z := z) (k := 1) (c := B) (d := d) hH (by unfold d; ring))
  have form (x y : ℝ) : x ≠ 0 ∧ branch A B s x y ↔
      0 ≤ d ∧ ((x,y) ∈ pair A s l ∨ (x,y) ∈ pair A s u) := by
    simp only [mem_pair]
    constructor
    · rintro ⟨hx,z,hz,hy,he⟩
      obtain ⟨hn,hl|hu⟩ := (hroot z).mp hz
      · subst z; exact ⟨hn,Or.inl ⟨hx,hy,he⟩⟩
      · subst z; exact ⟨hn,Or.inr ⟨hx,hy,he⟩⟩
    · rintro ⟨hn,⟨hx,hy,he⟩|⟨hx,hy,he⟩⟩
      · exact ⟨hx,l,(hroot l).mpr ⟨hn,Or.inl rfl⟩,hy,he⟩
      · exact ⟨hx,u,(hroot u).mpr ⟨hn,Or.inr rfl⟩,hy,he⟩
  change ∃ T : Cloud, (∀ x y : ℝ, (x,y) ∈ T ↔ x ≠ 0 ∧ branch A B s x y) ∧ T.card =
    if 0 ≤ d then weight A l + (if 0 < d then weight A u else 0) else 0
  by_cases hn : 0 ≤ d
  · refine ⟨pair A s l ∪ pair A s u, by intro x y; rw [form]; simp [hn], ?_⟩
    rw [if_pos hn]
    by_cases hp : 0 < d
    · have dis : Disjoint (pair A s l) (pair A s u) := by
        apply Finset.disjoint_left.mpr
        rintro ⟨x,y⟩ hl hu
        have hlt : l < u := lo_lt_hi hH hp
        exact hlt.ne (mul_left_cancel₀ (neg_ne_zero.mpr hs.ne')
          (((mem_pair _ _ _ _ _).mp hl).2.1.symm.trans ((mem_pair _ _ _ _ _).mp hu).2.1))
      rw [Finset.card_union_of_disjoint dis,pair_card,pair_card,if_pos hp]
    · have hz := le_antisymm (le_of_not_gt hp) hn
      have hlu : l = u := by simp [l,u,lo,hi,hz]
      simp [hlu,hp,pair_card]
  · exact ⟨∅, by intro x y; rw [form]; simp [hn], by simp [hn]⟩

/-! ## Counting, sharpness and attainment -/
def total (a b s : ℝ) : ℕ :=
  axialCount (delta (a^2+b^2) s) + offCount (a^2) (a^2+s^2) (b^2)

def region (a b s : ℝ) : Prop :=
  let H := a^2+s^2
  let d := 1-4*H*b^2
  0 < delta (a^2+b^2) s ∧ 0 < d ∧
    0 < X (a^2) (lo H 1 d) ∧ 0 < X (a^2) (hi H 1 d)

theorem exact_count {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∃ T : Cloud, (∀ p, p ∈ T ↔ ImageAt a b s p) ∧ T.card = total a b s := by
  obtain ⟨L,hL,nL⟩ := axis_set (show 0 < a^2+b^2 by positivity) hs
  obtain ⟨R,hR,nR⟩ := pairs_set (B := b^2) (sq_pos_of_pos ha) hs
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hl hr
    exact ((hR x y).mp hr).1 ((hL x y).mp hl).1
  refine ⟨L ∪ R, ?_, ?_⟩
  · rintro ⟨x,y⟩
    rw [Finset.mem_union,hL,hR]
    by_cases h : x = 0
    · subst x
      simp [on_axis hb]
    · simp [h,off_axis ha hb h]
  · rw [Finset.card_union_of_disjoint hdis,nL,nR]
    rfl

lemma off_bound (A H B : ℝ) :
    offCount A H B ≤ 4 ∧ (offCount A H B = 4 ↔
      0 < 1-4*H*B ∧ 0 < X A (lo H 1 (1-4*H*B)) ∧ 0 < X A (hi H 1 (1-4*H*B))) := by
  unfold offCount
  by_cases h : 0 < 1-4*H*B
  · simp only [if_pos h.le, if_pos h, h, true_and]
    unfold weight
    split_ifs <;> simp_all
  · simp only [h, if_false, false_and, add_zero]
    unfold weight
    split_ifs <;> decide

lemma sum_bound (v : ℝ) (m : ℕ) (hm : m ≤ 4) :
    axialCount v + m ≤ 7 ∧ (axialCount v + m = 7 ↔ 0 < v ∧ m = 4) := by
  unfold axialCount
  by_cases h : 0 < v
  · rw [if_pos h, and_iff_right h]
    omega
  · rw [if_neg h]
    simp only [h, false_and, iff_false]
    split_ifs <;> omega

theorem sharp {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∃ T : Cloud, (∀ p, p ∈ T ↔ ImageAt a b s p) ∧ T.card ≤ 7 ∧
      (T.card = 7 ↔ region a b s) := by
  obtain ⟨T,hT,nT⟩ := exact_count ha hb hs
  refine ⟨T,hT,?_⟩
  obtain ⟨hu,he⟩ := off_bound (a^2) (a^2+s^2) (b^2)
  rw [nT]
  unfold total
  simp only [region]
  rw [← he]
  exact sum_bound _ _ hu

theorem attained :
    ∃ a b s : ℝ, 0 < a ∧ 0 < b ∧ 0 < s ∧
      ∃ T : Cloud, (∀ p, p ∈ T ↔ ImageAt a b s p) ∧ T.card = 7 := by
  have hb : 0 < Real.sqrt (12/65) := by positivity
  have hs : 0 < (1:ℝ)/8 := by norm_num
  obtain ⟨T,hT,_,he⟩ := sharp zero_lt_one hb hs
  refine ⟨1,_,_,zero_lt_one,hb,hs,T,hT,he.mpr ?_⟩
  have hX (u : ℝ) : 0 < X 1 u := by unfold X; nlinarith [sq_nonneg (u+1/2)]
  simp only [region]
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12/65), one_pow]
  exact ⟨by norm_num [delta], by norm_num, hX _, hX _⟩

#print axioms exact_count
#print axioms sharp
#print axioms attained
end BinaryCore
end
