import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
open Real Set
namespace Alternating

def Acute (x : ℝ) := x ∈ Ioo (-(π/2)) (π/2)
def left (s : ℝ) := max (-(π/2)) (s - π/2)
def right (s : ℝ) := min (π/2) (s + π/2)
def flow (a s x : ℝ) := sin x - a * sin (s - x)
def lower (a s : ℝ) := if 0 ≤ s then -a - cos s else -1 - a * cos s
def upper (a s : ℝ) := if 0 ≤ s then 1 + a * cos s else a + cos s
def Inside (a u s : ℝ) := -π < s ∧ s < π ∧ lower a s < u ∧ u < upper a s

variable {a u s x : ℝ}

lemma bounds : left s < right s ↔ -π < s ∧ s < π := by
  simp only [left, right, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, h⟩, h', _⟩
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    exact ⟨⟨by linarith [pi_pos], by linarith⟩, by linarith, by linarith [pi_pos]⟩

lemma acute_iff : Acute x ∧ Acute (s - x) ↔ x ∈ Ioo (left s) (right s) := by
  simp only [Acute, mem_Ioo, left, right, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨h, i⟩, j, k⟩
    exact ⟨⟨h, by linarith⟩, i, by linarith⟩
  · rintro ⟨⟨h, i⟩, j, k⟩
    exact ⟨⟨h, j⟩, by linarith, by linarith⟩

lemma flow_ends (a s : ℝ) :
    flow a s (left s) = lower a s ∧ flow a s (right s) = upper a s := by
  unfold flow left right lower upper
  by_cases h : 0 ≤ s
  · rw [if_pos h, if_pos h, max_eq_right (by linarith : -(π/2) ≤ s - π/2),
      min_eq_left (by linarith : π/2 ≤ s + π/2), sub_sub_cancel,
      sin_sub_pi_div_two, sin_pi_div_two]
    constructor <;> ring
  · rw [if_neg h, if_neg h, max_eq_left (by linarith : s - π/2 ≤ -(π/2)),
      min_eq_right (by linarith : s + π/2 ≤ π/2), sub_neg_eq_add,
      show s - (s + π/2) = -(π/2) by ring, sin_neg, sin_pi_div_two, sin_add_pi_div_two]
    constructor <;> ring

lemma flow_strict (ha : 0 < a) (s : ℝ) :
    StrictMonoOn (flow a s) (Icc (left s) (right s)) := by
  intro x hx y hy h
  simp only [mem_Icc, left, right, max_le_iff, le_min_iff] at hx hy
  have h₁ := sin_lt_sin_of_lt_of_le_pi_div_two hx.1.1 hy.2.1 h
  have h₂ := sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [hy.2.2] : -(π/2) ≤ s-y) (by linarith [hx.1.2] : s-x ≤ π/2)
    (by linarith : s-y < s-x)
  exact sub_lt_sub h₁ (mul_lt_mul_of_pos_left h₂ ha)

lemma ordered (ha : 0 < a) (hs : -π < s ∧ s < π) : lower a s < upper a s := by
  have h := bounds.mpr hs
  rw [← (flow_ends a s).1, ← (flow_ends a s).2]
  exact flow_strict ha s (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem window (ha : 0 < a) :
    (∃ x, (Acute x ∧ Acute (s-x)) ∧ flow a s x = u) ↔ Inside a u s := by
  simp_rw [acute_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := hx.1.trans hx.2
    refine ⟨(bounds.mp h).1, (bounds.mp h).2, ?_, ?_⟩
    · rw [← (flow_ends a s).1]
      exact flow_strict ha s (left_mem_Icc.mpr h.le) (Ioo_subset_Icc_self hx) hx.1
    · rw [← (flow_ends a s).2]
      exact flow_strict ha s (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr h.le) hx.2
  · rintro ⟨hl, hr, h, k⟩
    rw [← (flow_ends a s).1] at h
    rw [← (flow_ends a s).2] at k
    have hc : Continuous (flow a s) :=
      continuous_sin.sub (continuous_const.mul (continuous_sin.comp
        (continuous_const.sub continuous_id)))
    exact intermediate_value_Ioo (bounds.mpr ⟨hl, hr⟩).le hc.continuousOn
      (show u ∈ Ioo (flow a s (left s)) (flow a s (right s)) from ⟨h, k⟩)

end Alternating
end

noncomputable section
open Real Set Finset
namespace Alternating
variable {m : ℕ} {a u : ℝ}
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Edges (m : ℕ) := Row m × Row m

def Balanced (a u : ℝ) (e : Edges m) :=
  (∀ i, sin (e.1 i) - a * sin (e.2 i) = u) ∧
  ∀ i j : Fin m, j.val = (i.val+1) % m → sin (e.1 j) - a * sin (e.2 i) = u

def energy (x p : Row m) := ∑ i, cos (x i) * (p i)^2

def Strict (a : ℝ) (e : Edges m) :=
  ∀ p r : Row m, (∑ i, p i) + (∑ i, r i) = 0 →
    (∃ i, p i ≠ 0 ∨ r i ≠ 0) → 0 < energy e.1 p + a * energy e.2 r

def Principal (x : Row m) := ∀ i, x i ∈ Ioc (-π) π

lemma same_sine {e : Edges m} (ha : 0 < a) (h : Balanced a u e) (o : Fin m)
    (ho : o.val = 0) :
    (∀ i, sin (e.1 i) = sin (e.1 o)) ∧ (∀ i, sin (e.2 i) = sin (e.2 o)) := by
  have h1 : ∀ i, sin (e.1 i) = sin (e.1 o) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero =>
      have he : (⟨0, hi⟩ : Fin m) = o := Fin.ext ho.symm
      rw [he]
    | succ i ih =>
      let j : Fin m := ⟨i, Nat.lt_of_succ_lt hi⟩
      have hn := h.2 j ⟨i+1, hi⟩ (Nat.mod_eq_of_lt hi).symm
      exact (sub_left_inj.mp (hn.trans (h.1 j).symm)).trans (ih j.isLt)
  refine ⟨h1, fun i => mul_left_cancel₀ ha.ne' ?_⟩
  linarith [h.1 i, h.1 o, h1 i]

def pulse (i j : Fin m) : Row m := fun k =>
  (if i = k then 1 else 0) - (if j = k then 1 else 0)

lemma probe (x : Row m) {i j : Fin m} (h : i ≠ j) :
    (∑ k, pulse i j k) = 0 ∧ pulse i j i ≠ 0 ∧
    energy x (pulse i j) = cos (x i) + cos (x j) := by
  refine ⟨by simp [pulse, sum_sub_distrib], by simp [pulse, Ne.symm h], ?_⟩
  unfold energy
  have h' : ∀ k, cos (x k) * pulse i j k ^ 2 =
      (if i = k then cos (x k) else 0) + (if j = k then cos (x k) else 0) := by
    intro k
    by_cases hi : i = k
    · subst k
      simp [pulse, Ne.symm h]
    · by_cases hj : j = k <;> simp [pulse, hi, hj]
  simp_rw [h']
  simp [sum_add_distrib]

lemma positive_pairs {e : Edges m} (ha : 0 < a) (hs : Strict a e)
    (i j : Fin m) (hne : i ≠ j) :
    0 < cos (e.1 i) + cos (e.1 j) ∧ 0 < cos (e.2 i) + cos (e.2 j) := by
  obtain ⟨hz, hp, hx⟩ := probe e.1 hne
  have hy := (probe e.2 hne).2.2
  have ez : ∀ x : Row m, energy x (fun _ => 0) = 0 := by intro x; simp [energy]
  have h1 := hs (pulse i j) (fun _ => 0) (by simp [hz]) ⟨i, Or.inl hp⟩
  have h2 := hs (fun _ => 0) (pulse i j) (by simp [hz]) ⟨i, Or.inr hp⟩
  rw [ez, hx, mul_zero, add_zero] at h1
  rw [ez, hy, zero_add] at h2
  exact ⟨h1, pos_of_mul_pos_right h2 ha.le⟩

lemma acute_of_pair {x y : ℝ} (hx : x ∈ Ioc (-π) π)
    (he : sin x = sin y) (h : 0 < cos x + cos y) : Acute x := by
  have hc : cos x ^ 2 = cos y ^ 2 := by
    have h' := sin_sq_add_cos_sq x
    rw [he] at h'
    linarith [sin_sq_add_cos_sq y]
  have heq : cos x = cos y := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (cos x - cos y) * (cos x + cos y) = 0 by nlinarith)).resolve_right h.ne')
  have hp : 0 < cos x := by linarith
  have hpi := pi_pos
  constructor
  · apply lt_of_not_ge
    intro ht
    have hl := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π/2)
      (by linarith [hx.1] : -x ≤ π) (by linarith : π/2 ≤ -x)
    rw [cos_neg, cos_pi_div_two] at hl
    exact hp.not_le hl
  · apply lt_of_not_ge
    intro ht
    have hl := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π/2) hx.2 ht
    rw [cos_pi_div_two] at hl
    exact hp.not_le hl

lemma rigid (hm : 2 ≤ m) {x : Row m} (o : Fin m) (hx : Principal x)
    (he : ∀ i, sin (x i) = sin (x o))
    (hp : ∀ i j, i ≠ j → 0 < cos (x i) + cos (x j)) :
    Acute (x o) ∧ x = fun _ => x o := by
  have hall : ∀ i, Acute (x i) := by
    intro i
    let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hn : i ≠ j := by
      unfold j
      split <;> intro h <;> have := congrArg Fin.val h <;> simp at this <;> omega
    exact acute_of_pair (hx i) ((he i).trans (he j).symm) (hp i j hn)
  exact ⟨hall o, funext fun i => strictMonoOn_sin.injOn
    (Ioo_subset_Icc_self (hall i)) (Ioo_subset_Icc_self (hall o)) (he i)⟩

lemma strict_acute {e : Edges m} (ha : 0 < a) (hx : ∀ i, Acute (e.1 i))
    (hy : ∀ i, Acute (e.2 i)) : Strict a e := by
  rintro p r _ ⟨i, hi⟩
  unfold energy
  rw [mul_sum, ← sum_add_distrib]
  have px := fun j => cos_pos_of_mem_Ioo (hx j)
  have py := fun j => cos_pos_of_mem_Ioo (hy j)
  apply sum_pos'
  · intro j _
    exact add_nonneg (mul_nonneg (px j).le (sq_nonneg _))
      (mul_nonneg ha.le (mul_nonneg (py j).le (sq_nonneg _)))
  · refine ⟨i, mem_univ _, ?_⟩
    have := px i
    have := py i
    rcases hi with h | h <;> positivity

end Alternating
end

noncomputable section
open Real Set
namespace Alternating
variable {m : ℕ} {a u d : ℝ} {q : ℤ}

def pitch (m : ℕ) (d : ℝ) (q : ℤ) := 2 * π * q / m - d

def Locked (a u d : ℝ) (q : ℤ) (e : Edges m) :=
  Principal e.1 ∧ Principal e.2 ∧ Balanced a u e ∧ Strict a e ∧
  (∑ i, (e.1 i + e.2 i)) = 2 * π * q - m * d

def patternE (m : ℕ) (s x : ℝ) : Edges m := (fun _ => x, fun _ => s-x)

lemma reduce (hm : 2 ≤ m) (ha : 0 < a) (e : Edges m) :
    Locked a u d q e ↔ ∃ x, (Acute x ∧ Acute (pitch m d q - x)) ∧
      flow a (pitch m d q) x = u ∧ e = patternE m (pitch m d q) x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : (m : ℝ) * pitch m d q = 2 * π * q - m * d := by
    unfold pitch
    rw [mul_sub, mul_div_cancel₀ _ hm'.ne']
  constructor
  · rintro ⟨hx, hy, hb, hs, hw⟩
    let o : Fin m := ⟨0, by omega⟩
    obtain ⟨h1, h2⟩ := same_sine ha hb o rfl
    obtain ⟨ax, ex⟩ := rigid hm o hx h1 (fun i j h => (positive_pairs ha hs i j h).1)
    obtain ⟨ay, ey⟩ := rigid hm o hy h2 (fun i j h => (positive_pairs ha hs i j h).2)
    have he : e.2 o = pitch m d q - e.1 o := by
      rw [ex, ey] at hw
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw
      have eq := mul_left_cancel₀ hm'.ne' (hw.trans hc.symm)
      linarith
    refine ⟨e.1 o, ⟨ax, he ▸ ay⟩, ?_, Prod.ext ex ?_⟩
    · unfold flow
      rw [← he]
      exact hb.1 o
    · exact ey.trans (congrArg (fun z => fun _ : Fin m => z) he)
  · rintro ⟨x, ⟨ax, ay⟩, hf, rfl⟩
    have pr : ∀ z, Acute z → z ∈ Ioc (-π) π := by
      intro z h
      exact ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩
    refine ⟨fun _ => pr _ ax, fun _ => pr _ ay, ⟨fun _ => hf, fun _ _ _ => hf⟩,
      strict_acute ha (fun _ => ax) (fun _ => ay), ?_⟩
    simp [patternE, hc]

theorem classification (hm : 2 ≤ m) (ha : 0 < a) :
    (∃ e : Edges m, Locked a u d q e) ↔ Inside a u (pitch m d q) := by
  rw [← window ha]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨x, hx, h, _⟩ := (reduce hm ha e).mp he
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, (reduce hm ha _).mpr ⟨x, hx, h, rfl⟩⟩

theorem unique (hm : 2 ≤ m) (ha : 0 < a) {e f : Edges m}
    (he : Locked a u d q e) (hf : Locked a u d q f) : e = f := by
  obtain ⟨x, hx, h, rfl⟩ := (reduce hm ha e).mp he
  obtain ⟨y, hy, k, rfl⟩ := (reduce hm ha f).mp hf
  exact congrArg _ ((flow_strict ha _).injOn (Ioo_subset_Icc_self (acute_iff.mp hx))
    (Ioo_subset_Icc_self (acute_iff.mp hy)) (h.trans k.symm))

open scoped Classical in
def tags (m : ℕ) (a d u : ℝ) : Finset ℤ :=
  (Finset.Icc (-(m : ℤ)) m).filter fun q => Inside a u (pitch m d q)

lemma mem_tags (hm : 2 ≤ m) (hd : d ∈ Icc 0 π) :
    q ∈ tags m a d u ↔ Inside a u (pitch m d q) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  classical
  rw [tags, Finset.mem_filter, Finset.mem_Icc]
  refine and_iff_right_of_imp fun h => ?_
  have l := (lt_div_iff₀ hm').mp (lt_sub_iff_add_lt.mp h.1)
  have r := (div_lt_iff₀ hm').mp (sub_lt_iff_lt_add.mp h.2.1)
  have pp := pi_pos
  have lo : -(m : ℝ) ≤ q := by
    apply le_of_mul_le_mul_left _ pp
    nlinarith [mul_nonneg hd.1 hm'.le]
  have hi : (q : ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ pp
    nlinarith [mul_le_mul_of_nonneg_right hd.2 hm'.le]
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

def States (m : ℕ) (a d u : ℝ) :=
  {p : ℤ × Edges m // Locked a u d p.1 p.2}

theorem count (hm : 2 ≤ m) (ha : 0 < a) (hd : d ∈ Icc 0 π) :
    Nat.card (States m a d u) = (tags m a d u).card := by
  let f : States m a d u → ↥(tags m a d u) :=
    fun p => ⟨p.val.1, (mem_tags hm hd).mpr ((classification hm ha).mp ⟨_, p.property⟩)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, e⟩, he⟩ ⟨⟨j, g⟩, hg⟩ hij
      have eq : i = j := congrArg Subtype.val hij
      subst j
      exact Subtype.ext (Prod.ext rfl (unique hm ha he hg))
    · rintro ⟨q, hq⟩
      obtain ⟨e, he⟩ := (classification hm ha).mpr ((mem_tags hm hd).mp hq)
      exact ⟨⟨⟨q, e⟩, he⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]

end Alternating
end

noncomputable section
open Real Set
namespace Alternating
variable {m : ℕ} {a u v d : ℝ} {q : ℤ}

def last (m : ℕ) : ℤ := ((m : ℤ) - 1) / 2

lemma mono_pitch (hm : 2 ≤ m) : StrictMono (pitch m 0) := by
  intro i j h
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold pitch
  rw [sub_zero, sub_zero]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (by exact_mod_cast h : (i : ℝ) < j) (by positivity : 0 < 2 * π)) hm'

lemma pitch_neg (m : ℕ) (q : ℤ) : pitch m 0 (-q) = -pitch m 0 q := by
  simp [pitch, neg_div]

lemma last_bounds (hm : 2 ≤ m) :
    0 ≤ pitch m 0 (last m) ∧ pitch m 0 (last m) < π ∧
    π ≤ pitch m 0 (last m + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hp := pi_pos
  have hz : pitch m 0 0 = 0 := by simp [pitch]
  refine ⟨hz.ge.trans ((mono_pitch hm).monotone (show 0 ≤ last m by unfold last; omega)), ?_, ?_⟩
  · unfold pitch
    rw [sub_zero, div_lt_iff₀ hm']
    have h : (2 : ℝ) * (last m : ℝ) < m := by
      exact_mod_cast (show 2 * last m < (m : ℤ) by unfold last; omega)
    linarith [mul_lt_mul_of_pos_left h hp]
  · unfold pitch
    rw [sub_zero, le_div_iff₀ hm']
    have h : (m : ℝ) ≤ 2 * (((last m + 1 : ℤ) : ℝ)) := by
      exact_mod_cast (show (m : ℤ) ≤ 2 * (last m + 1) by unfold last; omega)
    linarith [mul_le_mul_of_nonneg_left h hp.le]

lemma pitch_cap (hm : 2 ≤ m) (h : pitch m 0 q < π) : q ≤ last m := by
  by_contra! hn
  exact h.not_le ((last_bounds hm).2.2.trans
    ((mono_pitch hm).monotone (show last m + 1 ≤ q by omega)))

lemma low_neg (ha : 0 < a) (hb : a ≤ 1) {s : ℝ} (hs : s < 0)
    (hl : -π < s) : -1 - a * cos s < 0 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ -s)
    (le_refl π) (by linarith : -s < π)
  rw [cos_neg, cos_pi] at h
  linarith [mul_lt_mul_of_pos_left h ha]

def Nested (m : ℕ) (a : ℝ) :=
  ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → tags m a 0 v ⊆ tags m a 0 u

def Radius (m : ℕ) (a : ℝ) :=
  ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → ∀ i ∈ tags m a 0 v,
    ∃ j ∈ tags m a 0 u, |i| ≤ |j|

def CountMono (m : ℕ) (a : ℝ) :=
  ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → Nat.card (States m a 0 v) ≤ Nat.card (States m a 0 u)

theorem nesting (hm : 2 ≤ m) (ha : 0 < a) (hb : a ≤ 1)
    (h : 0 ≤ a + cos (pitch m 0 (last m))) : Nested m a := by
  intro u v hu huv q hq
  have hd : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  obtain ⟨hl, hr, _, ht⟩ := (mem_tags hm hd).mp hq
  apply (mem_tags hm hd).mpr
  refine ⟨hl, hr, ?_, huv.trans_lt ht⟩
  unfold lower
  split
  next hs =>
    have hc := cos_le_cos_of_nonneg_of_le_pi hs (last_bounds hm).2.1.le
      ((mono_pitch hm).monotone (pitch_cap hm hr))
    linarith
  next hs => exact (low_neg ha hb (lt_of_not_ge hs) hl).trans hu

lemma spare (S : Finset ℤ) (f : ℤ → ℝ) (h : ∀ i ∈ S, u < f i) :
    ∃ v, u < v ∧ ∀ i ∈ S, v < f i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨u+1, by linarith, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨w, hw, hS⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨v, hv, hv'⟩ := exists_between
      (lt_min hw (h j (Finset.mem_insert_self _ _)))
    refine ⟨v, hv, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (lt_min_iff.mp hv').2
    · exact (lt_min_iff.mp hv').1.trans (hS i hi)

theorem loss (hm : 2 ≤ m) (ha : 0 < a)
    (h : a + cos (pitch m 0 (last m)) < 0) :
    ∃ u v, 0 < u ∧ u < v ∧ tags m a 0 u ⊂ tags m a 0 v ∧
      last m ∈ tags m a 0 v ∧ ∀ i ∈ tags m a 0 u, |i| < |last m| := by
  have hd : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  obtain ⟨hz, hr, _⟩ := last_bounds hm
  have hl : -π < pitch m 0 (last m) := by linarith [pi_pos]
  let u := lower a (pitch m 0 (last m))
  have hu : 0 < u := by unfold u lower; rw [if_pos hz]; linarith
  let S := tags m a 0 u
  let f := fun i => upper a (pitch m 0 i)
  have lt : ∀ i ∈ insert (last m) S, u < f i := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ordered ha ⟨hl, hr⟩
    · exact ((mem_tags hm hd).mp hi).2.2.2
  obtain ⟨v, hv, hv'⟩ := spare _ _ lt
  have hvlast : last m ∈ tags m a 0 v :=
    (mem_tags hm hd).mpr ⟨hl, hr, hv, hv' _ (Finset.mem_insert_self _ _)⟩
  have hn : last m ∉ S := fun hi => (lt_irrefl u) (((mem_tags hm hd).mp hi).2.2.1)
  refine ⟨u, v, hu, hv, ⟨?_, fun hh => hn (hh hvlast)⟩, hvlast, ?_⟩
  · intro i hi
    obtain ⟨l, r, b, _⟩ := (mem_tags hm hd).mp hi
    exact (mem_tags hm hd).mpr ⟨l, r, b.trans hv, hv' i (Finset.mem_insert_of_mem hi)⟩
  · intro i hi
    obtain ⟨l, r, _, b⟩ := (mem_tags hm hd).mp hi
    have il := pitch_cap hm (show pitch m 0 (-i) < π by rw [pitch_neg]; linarith)
    have ir := pitch_cap hm r
    have hi₁ : i ≠ last m := fun e => hn (e ▸ hi)
    have hi₂ : i ≠ -last m := by
      intro e
      rw [e, pitch_neg] at b
      have hp : 0 < pitch m 0 (last m) := by
        rcases hz.eq_or_lt with hz | hz
        · rw [← hz, cos_zero] at h
          linarith
        · exact hz
      rw [upper, if_neg (by linarith : ¬ 0 ≤ -pitch m 0 (last m)), cos_neg] at b
      linarith
    exact abs_lt.mpr ⟨by have := le_abs_self (last m); omega, by have := le_abs_self (last m); omega⟩

theorem threshold (hm : 2 ≤ m) (ha : 0 < a) (hb : a ≤ 1) :
    (Nested m a ↔ 0 ≤ a + cos (pitch m 0 (last m))) ∧
    (CountMono m a ↔ 0 ≤ a + cos (pitch m 0 (last m))) ∧
    (Radius m a ↔ 0 ≤ a + cos (pitch m 0 (last m))) := by
  have hd : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  have nc : Nested m a → CountMono m a := by
    intro h u v hu hv
    rw [count hm ha hd, count hm ha hd]
    exact Finset.card_le_card (h hu hv)
  have cn : CountMono m a → 0 ≤ a + cos (pitch m 0 (last m)) := by
    intro h
    apply le_of_not_gt
    intro hh
    obtain ⟨u, v, hu, hv, hs, _⟩ := loss hm ha hh
    have he := h hu hv.le
    rw [count hm ha hd, count hm ha hd] at he
    exact (Finset.card_lt_card hs).not_le he
  refine ⟨⟨fun h => cn (nc h), nesting hm ha hb⟩,
    ⟨cn, fun h => nc (nesting hm ha hb h)⟩, ⟨?_, ?_⟩⟩
  · intro h
    apply le_of_not_gt
    intro hh
    obtain ⟨u, v, hu, hv, _, hi, hj⟩ := loss hm ha hh
    obtain ⟨j, h1, h2⟩ := h hu hv.le _ hi
    exact (hj j h1).not_le h2
  · intro h u v hu hv i hi
    exact ⟨i, nesting hm ha hb h hu hv hi, le_rfl⟩

end Alternating
end


noncomputable section
open Real Set
namespace Alternating
variable {m : ℕ} {a u v : ℝ} {q : ℤ}

def Valid (m : ℕ) (q : ℤ) := -π < pitch m 0 q ∧ pitch m 0 q < π
abbrev L (m : ℕ) (a : ℝ) (q : ℤ) := lower a (pitch m 0 q)
abbrev U (m : ℕ) (a : ℝ) (q : ℤ) := upper a (pitch m 0 q)

def Regular (m : ℕ) (a u : ℝ) :=
  ∀ i, Valid m i → L m a i ≠ u ∧ U m a i ≠ u

def Matched (m : ℕ) (a : ℝ) :=
  ∀ i, Valid m i → 0 < L m a i → ∃ j, Valid m j ∧ U m a j = L m a i

def RegularMono (m : ℕ) (a : ℝ) :=
  ∀ ⦃u v : ℝ⦄, 0 < u → u ≤ v → Regular m a u → Regular m a v →
    Nat.card (States m a 0 v) ≤ Nat.card (States m a 0 u)

lemma tag0 (hm : 2 ≤ m) :
    q ∈ tags m a 0 u ↔ Valid m q ∧ L m a q < u ∧ u < U m a q := by
  rw [mem_tags hm ⟨le_rfl, pi_pos.le⟩]
  simp only [Inside, Valid, L, U, and_assoc]

lemma exit_pos (ha : 0 < a) (hb : a ≤ 1) (hi : Valid m q) (h : 0 < L m a q) :
    0 ≤ pitch m 0 q := by
  apply le_of_not_gt
  intro hn
  rw [L, lower, if_neg hn.not_le] at h
  exact (low_neg ha hb hn hi.1).not_le h.le

lemma exit_lt_entry (ha : 0 < a) (hb : a ≤ 1) {i j : ℤ}
    (hi : Valid m i) (h : 0 < L m a i)
    (hj : Valid m j) (hp : 0 ≤ pitch m 0 j) :
    L m a i < U m a j := by
  have hn := exit_pos ha hb hi h
  have h1 := cos_lt_cos_of_nonneg_of_le_pi hn le_rfl hi.2
  have h2 := cos_lt_cos_of_nonneg_of_le_pi hp le_rfl hj.2
  rw [cos_pi] at h1 h2
  rw [L, lower, if_pos hn, U, upper, if_pos hp]
  linarith [mul_lt_mul_of_pos_left h2 ha]

lemma exit_unique (hm : 2 ≤ m) (ha : 0 < a) (hb : a ≤ 1) {i j : ℤ}
    (hi : Valid m i) (h : 0 < L m a i)
    (hj : Valid m j) (k : 0 < L m a j) (eq : L m a i = L m a j) : i = j := by
  have h1 := exit_pos ha hb hi h
  have h2 := exit_pos ha hb hj k
  rw [L, lower, if_pos h1, L, lower, if_pos h2] at eq
  rcases lt_trichotomy i j with lt | e | gt
  · linarith [cos_lt_cos_of_nonneg_of_le_pi h1 hj.2.le (mono_pitch hm lt)]
  · exact e
  · linarith [cos_lt_cos_of_nonneg_of_le_pi h2 hi.2.le (mono_pitch hm gt)]

lemma matched_suffices (hm : 2 ≤ m) (ha : 0 < a) (hb : a ≤ 1)
    (mat : Matched m a) : RegularMono m a := by
  intro u v hu huv hru _
  let S := tags m a 0 u
  let T := tags m a 0 v
  have gone : ∀ i ∈ T \ S, Valid m i ∧ u < L m a i ∧ L m a i < v := by
    intro i hi
    obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨ok, l, r⟩ := (tag0 hm).mp ht
    have k : ¬ L m a i < u := fun hh => hs ((tag0 hm).mpr ⟨ok, hh, huv.trans_lt r⟩)
    exact ⟨ok, lt_of_le_of_ne (le_of_not_gt k) (hru i ok).1.symm, l⟩
  have pick : ∀ i : ↥(T \ S), ∃ j : ↥(S \ T), U m a j.val = L m a i.val := by
    intro i
    obtain ⟨ok, hl, hr⟩ := gone i i.property
    obtain ⟨j, hj, eq⟩ := mat i ok (hu.trans hl)
    have hn : pitch m 0 j < 0 := by
      apply lt_of_not_ge
      intro hh
      exact (exit_lt_entry ha hb ok (hu.trans hl) hj hh).ne eq.symm
    have hl' : L m a j < u := by
      rw [L, lower, if_neg hn.not_le]
      exact (low_neg ha hb hn hj.1).trans hu
    have hs : j ∈ S := (tag0 hm).mpr ⟨hj, hl', eq.symm ▸ hl⟩
    have ht : j ∉ T := by
      intro ht
      have := ((tag0 hm).mp ht).2.2
      linarith
    exact ⟨⟨j, Finset.mem_sdiff.mpr ⟨hs, ht⟩⟩, eq⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j hij
    obtain ⟨oi, li, _⟩ := gone i i.property
    obtain ⟨oj, lj, _⟩ := gone j j.property
    apply Subtype.ext
    apply exit_unique hm ha hb oi (hu.trans li) oj (hu.trans lj)
    rw [← hf i, ← hf j, hij]
  have le := Finset.card_le_card_of_injective inj
  have he := Finset.card_sdiff_add_card T S
  have he' := Finset.card_sdiff_add_card S T
  rw [Finset.union_comm] at he'
  have hd : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  rw [count hm ha hd, count hm ha hd]
  change T.card ≤ S.card
  omega

lemma gap (F : Finset ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ u v, 0 < u ∧ u < t ∧ t < v ∧ ∀ z ∈ F, z < u ∨ z = t ∨ v < z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨t/2, t+1, by linarith, by linarith, by linarith, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨u, v, hu, h1, h2, hall⟩ := ih
    have step : ∀ r s, u ≤ r → r < t → t < s → s ≤ v →
        (x < r ∨ x = t ∨ s < x) →
        ∀ z ∈ insert x F, z < r ∨ z = t ∨ s < z := by
      intro r s hr _ _ hs hx z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      rcases hall z hz with h | h | h
      · exact .inl (h.trans_le hr)
      · exact .inr (.inl h)
      · exact .inr (.inr (hs.trans_lt h))
    rcases lt_trichotomy x t with h | h | h
    · obtain ⟨r, hl, hr⟩ := exists_between (max_lt h1 h)
      obtain ⟨k, k'⟩ := max_lt_iff.mp hl
      exact ⟨r, v, hu.trans k, hr, h2, step r v k.le hr h2 le_rfl (.inl k')⟩
    · exact ⟨u, v, hu, h1, h2, step u v le_rfl h1 h2 le_rfl (.inr (.inl h))⟩
    · obtain ⟨s, hl, hr⟩ := exists_between (lt_min h2 h)
      obtain ⟨k, k'⟩ := lt_min_iff.mp hr
      exact ⟨u, s, hu, h1, hl, step u s le_rfl h1 hl k.le (.inr (.inr k'))⟩

theorem regular_criterion (hm : 2 ≤ m) (ha : 0 < a) (hb : a ≤ 1) :
    RegularMono m a ↔ Matched m a := by
  refine ⟨?_, matched_suffices hm ha hb⟩
  intro h i hi ht
  by_contra hn
  let T := Finset.Icc (-(m : ℤ)) m
  let F := T.image (L m a) ∪ T.image (U m a)
  have inc : ∀ j, Valid m j → L m a j ∈ F ∧ U m a j ∈ F := by
    intro j hj
    have lo := pitch_cap hm (show pitch m 0 (-j) < π by rw [pitch_neg]; linarith [hj.1])
    have up := pitch_cap hm hj.2
    unfold last at lo up
    have jt : j ∈ T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ jt),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ jt)⟩
  obtain ⟨u, v, hu, l, r, hg⟩ := gap F ht
  have off : ∀ z ∈ F, z ≠ u ∧ z ≠ v := by
    intro z hz
    rcases hg z hz with h' | h' | h' <;> constructor <;> linarith
  have ru : Regular m a u := fun j hj =>
    ⟨(off _ (inc j hj).1).1, (off _ (inc j hj).2).1⟩
  have rv : Regular m a v := fun j hj =>
    ⟨(off _ (inc j hj).1).2, (off _ (inc j hj).2).2⟩
  have strict : tags m a 0 u ⊂ tags m a 0 v := by
    constructor
    · intro j hj
      obtain ⟨ok, hl, hr⟩ := (tag0 hm).mp hj
      apply (tag0 hm).mpr
      refine ⟨ok, hl.trans (l.trans r), ?_⟩
      rcases hg _ (inc j ok).2 with k | k | k
      · exact False.elim (hr.not_le k.le)
      · exact False.elim (hn ⟨j, ok, k⟩)
      · exact k
    · intro sub
      have hi' : v < U m a i := by
        have ord : L m a i < U m a i := ordered ha hi
        rcases hg _ (inc i hi).2 with k | k | k
        · exact False.elim (ord.not_le (k.trans l).le)
        · exact False.elim (ord.ne k.symm)
        · exact k
      exact l.not_le (((tag0 hm).mp (sub ((tag0 hm).mpr ⟨hi, r, hi'⟩))).2.1.le)
  have h' := h hu (l.trans r).le ru rv
  have hd : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, pi_pos.le⟩
  rw [count hm ha hd, count hm ha hd] at h'
  exact (Finset.card_lt_card strict).not_le h'

end Alternating
end

#print axioms Alternating.window
#print axioms Alternating.classification
#print axioms Alternating.unique
#print axioms Alternating.count
#print axioms Alternating.loss
#print axioms Alternating.threshold
#print axioms Alternating.regular_criterion

noncomputable section
open Real Set
namespace Alternating
variable {m : ℕ} {a d u v : ℝ} {q : ℤ}

def Orbits (m : ℕ) (a d u : ℝ) := {e : Edges m // ∃ q, Locked a u d q e}

theorem unlabelled (hm : 2 ≤ m) (ha : 0 < a) (hd : d ∈ Icc 0 π) :
    Nat.card (Orbits m a d u) = (tags m a d u).card := by
  let f : States m a d u → Orbits m a d u :=
    fun p => ⟨p.val.2, p.val.1, p.property⟩
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i, e⟩, hi⟩ ⟨⟨j, g⟩, hj⟩ he
      have he' : e = g := congrArg Subtype.val he
      subst g
      have heq : 2 * π * (i : ℝ) - m * d = 2 * π * (j : ℝ) - m * d :=
        hi.2.2.2.2.symm.trans hj.2.2.2.2
      have h : (i : ℝ) = j := mul_left_cancel₀ (by positivity : 2 * π ≠ 0)
        (sub_left_inj.mp heq)
      have hij : i = j := by exact_mod_cast h
      exact Subtype.ext (Prod.ext hij rfl)
    · rintro ⟨e, q, h⟩
      exact ⟨⟨⟨q, e⟩, h⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f b)).symm.trans (count hm ha hd)

theorem branch_order (hm : 2 ≤ m) (ha : 0 < a) (huv : u < v) {e g : Edges m}
    (he : Locked a u d q e) (hg : Locked a v d q g) (i : Fin m) :
    e.1 i < g.1 i ∧ g.2 i < e.2 i := by
  obtain ⟨x, hx, h, rfl⟩ := (reduce hm ha e).mp he
  obtain ⟨y, hy, k, rfl⟩ := (reduce hm ha g).mp hg
  have lt : x < y := by
    apply lt_of_not_ge
    intro hn
    have le := (flow_strict ha _).monotoneOn (Ioo_subset_Icc_self (acute_iff.mp hy))
      (Ioo_subset_Icc_self (acute_iff.mp hx)) hn
    rw [k, h] at le
    exact huv.not_le le
  exact ⟨lt, sub_lt_sub_left lt _⟩

theorem crossing {s x : ℝ} (ha : 0 < a) (hx : Acute x) (hy : Acute (s-x))
    (h : flow a s x = u) :
    (x = 0 ↔ Acute s ∧ u = -a * sin s) ∧
    (s-x = 0 ↔ Acute s ∧ u = sin s) := by
  have az : Acute 0 := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have mem : x ∈ Icc (left s) (right s) := Ioo_subset_Icc_self (acute_iff.mp ⟨hx, hy⟩)
  constructor
  · constructor
    · intro he
      subst x
      simp only [sub_zero] at hy
      exact ⟨hy, by rw [← h]; simp [flow]⟩
    · rintro ⟨hs, hu⟩
      have mz : (0 : ℝ) ∈ Icc (left s) (right s) :=
        Ioo_subset_Icc_self (acute_iff.mp ⟨az, by simpa using hs⟩)
      apply (flow_strict ha s).injOn mem mz
      rw [h, hu]
      simp [flow]
  · constructor
    · intro he
      have eq := sub_eq_zero.mp he
      subst x
      exact ⟨hx, by rw [← h]; simp [flow]⟩
    · rintro ⟨hs, hu⟩
      apply sub_eq_zero.mpr
      symm
      have ms : s ∈ Icc (left s) (right s) :=
        Ioo_subset_Icc_self (acute_iff.mp ⟨hs, by simpa using az⟩)
      apply (flow_strict ha s).injOn mem ms
      rw [h, hu]
      simp [flow]
end Alternating
end

#print axioms Alternating.unlabelled
#print axioms Alternating.branch_order
#print axioms Alternating.crossing
