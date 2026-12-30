import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open Real Finset
namespace Theta
structure Tri (α : Type) where
  x : α
  y : α
  z : α
deriving DecidableEq

def acute (x : ℝ) := -(π/2) < x ∧ x < π/2
def space (n : ℕ) : ℝ := 2 * π / (↑n + 1)
lemma sp (n : ℕ) : 0 < space n := by unfold space; positivity
def gap (h x y : ℝ) := ∃ k : ℤ, y = x + k*h
structure Good (h : ℝ) (t : Tri ℝ) : Prop where
  ax : acute t.x
  ay : acute t.y
  az : acute t.z
  xy : gap h t.x t.y
  xz : gap h t.x t.z
  bal : sin t.x + sin t.y + sin t.z = 0

abbrev Path (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}
def tot (p : Path n) := ∑ i, p i
def q (p u : Path n) := ∑ i, cos (p i) * (u i)^2
def regular (p : Path n) :=
  (∀ i, -π < p i ∧ p i ≤ π) ∧ ∀ i, sin (p i) = sin (p 0)
/-- Principal increments of the three labelled paths, each of length n+1.
The two congruences identify their terminal phases. Perturbation sums
agree over the reals. Strictness tests every nonzero such perturbation. -/
structure Locked (d : Tri (Path n)) : Prop where
  rx : regular d.x
  ry : regular d.y
  rz : regular d.z
  cy : gap (2*π) (tot d.x) (tot d.y)
  cz : gap (2*π) (tot d.x) (tot d.z)
  bal : sin (d.x 0) + sin (d.y 0) + sin (d.z 0) = 0
  strict : ∀ u v w : Path n, tot u = tot v → tot u = tot w →
    (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → 0 < q d.x u + q d.y v + q d.z w

@[simp] lemma tot0 : tot (0 : Path n) = 0 := by simp [tot]
@[simp] lemma q0 (p : Path n) : q p 0 = 0 := by simp [q]
lemma test {p : Path n} (r : regular p)
    (hp : ∀ u : Path n, tot u = 0 → u ≠ 0 → 0 < q p u)
    (one : n = 0 → 0 < cos (p 0)) (i : Fin (n+1)) : acute (p i) := by
  have hc : 0 < cos (p i) := by
    by_cases hn : n = 0
    · subst n
      rw [show i = 0 by omega]
      exact one rfl
    obtain ⟨j,hj⟩ : ∃ j : Fin (n+1), j ≠ i := by
      by_cases e : i = 0
      · exact ⟨⟨1,by omega⟩, by rw [e]; intro h; have := congrArg Fin.val h; simp at this⟩
      exact ⟨0,Ne.symm e⟩
    let u : Path n := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
    have hu : tot u = 0 := by simp [tot,u,sum_sub_distrib]
    have hne : u ≠ 0 := by
      intro e
      have := congrFun e i
      simp [u,Ne.symm hj] at this
    have he : q p u = cos (p i) + cos (p j) := by
      unfold q
      rw [← sum_subset (subset_univ ({i,j} : Finset (Fin (n+1))))]
      · simp [u,hj,Ne.symm hj]
      intro k _ hk
      simp at hk
      simp [u,hk.1,hk.2]
    have ht := hp u hu hne
    rw [he] at ht
    have s := sin_sq_add_cos_sq (p j)
    rw [r.2 j, ← r.2 i] at s
    by_contra hf
    have hh := le_of_not_gt hf
    nlinarith [sin_sq_add_cos_sq (p i),mul_pos ht (show 0 < cos (p j) - cos (p i) by linarith)]
  obtain ⟨hl,hr⟩ := r.1 i
  constructor
  · by_contra h0
    have h := le_of_not_gt h0
    have := cos_nonpos_of_pi_div_two_le_of_le (x := -p i) (by linarith) (by linarith [pi_pos])
    rw [cos_neg] at this
    linarith
  · by_contra h0
    have h := le_of_not_gt h0
    exact (not_le_of_gt hc) (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos]))

def flat (n : ℕ) (t : Tri ℝ) : Tri (Path n) := ⟨fun _ => t.x,fun _ => t.y,fun _ => t.z⟩
def first (d : Tri (Path n)) : Tri ℝ := ⟨d.x 0,d.y 0,d.z 0⟩
lemma total (x : ℝ) : tot (n := n) (fun _ => x) = (↑n+1)*x := by simp [tot]
lemma compat (x y : ℝ) : gap (2*π) ((↑n+1)*x) ((↑n+1)*y) ↔ gap (space n) x y := by
  unfold gap space
  apply exists_congr
  intro k
  have hn : (↑n+1 : ℝ) ≠ 0 := by positivity
  constructor
  · intro e
    field_simp
    linarith
  · intro e
    field_simp at e
    linarith

lemma reduce {d : Tri (Path n)} (l : Locked d) : flat n (first d) = d ∧ Good (space n) (first d) := by
  have single : n = 0 → 0 < cos (d.x 0) ∧ 0 < cos (d.y 0) ∧ 0 < cos (d.z 0) := by
    intro e
    subst n
    obtain ⟨k,hk⟩ := l.cy
    obtain ⟨j,hj⟩ := l.cz
    simp [tot] at hk hj
    have h := l.strict 1 1 1 rfl rfl (Or.inl one_ne_zero)
    simp [q,hk,hj,cos_add_int_mul_two_pi] at h
    rw [hk,hj,cos_add_int_mul_two_pi,cos_add_int_mul_two_pi]
    exact ⟨by linarith,by linarith,by linarith⟩
  have a := test l.rx (fun u hu ne => by simpa using l.strict u 0 0 (by simp [hu]) (by simp [hu]) (.inl ne)) (fun h => (single h).1)
  have b := test l.ry (fun u hu ne => by simpa using l.strict 0 u 0 (by simp [hu]) rfl (.inr (.inl ne))) (fun h => (single h).2.1)
  have c := test l.rz (fun u hu ne => by simpa using l.strict 0 0 u rfl (by simp [hu]) (.inr (.inr ne))) (fun h => (single h).2.2)
  have eq : ∀ p : Path n, regular p → (∀ i, acute (p i)) → (fun _ => p 0 : Path n) = p := by
    intro p r ac
    funext i
    exact strictMonoOn_sin.injOn ⟨(ac 0).1.le,(ac 0).2.le⟩ ⟨(ac i).1.le,(ac i).2.le⟩ (r.2 i).symm
  have f : flat n (first d) = d := by
    simp only [flat,first,eq d.x l.rx a,eq d.y l.ry b,eq d.z l.rz c]
  have lf : Locked (flat n (first d)) := f.symm ▸ l
  refine ⟨f,a 0,b 0,c 0,?_,?_,l.bal⟩
  · simpa only [flat,total,compat] using lf.cy
  · simpa only [flat,total,compat] using lf.cz

lemma expand {t : Tri ℝ} (g : Good (space n) t) : Locked (flat n t) := by
  have reg : ∀ x : ℝ, acute x → regular (n := n) (fun _ => x) := by
    intro x h
    exact ⟨fun _ => ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩,fun _ => rfl⟩
  refine ⟨reg _ g.ax,reg _ g.ay,reg _ g.az,?_,?_,g.bal,?_⟩
  · simpa only [flat,total,compat] using g.xy
  · simpa only [flat,total,compat] using g.xz
  intro u v w _ _ ne
  have nn (x : ℝ) (h : acute x) (p : Path n) : 0 ≤ q (fun _ => x) p :=
    sum_nonneg fun _ _ => mul_nonneg (cos_pos_of_mem_Ioo h).le (sq_nonneg _)
  have pos (x : ℝ) (h : acute x) (p : Path n) (hp : p ≠ 0) : 0 < q (fun _ => x) p := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    exact sum_pos' (fun _ _ => mul_nonneg (cos_pos_of_mem_Ioo h).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (cos_pos_of_mem_Ioo h) (sq_pos_of_ne_zero hi)⟩
  simp only [flat]
  have hx := nn _ g.ax u
  have hy := nn _ g.ay v
  have hz := nn _ g.az w
  rcases ne with e|e|e
  · linarith [pos _ g.ax u e]
  · linarith [pos _ g.ay v e]
  · linarith [pos _ g.az w e]

def reduction (n : ℕ) : {d : Tri (Path n) // Locked d} ≃ {t // Good (space n) t} where
  toFun d := ⟨first d.val,(reduce d.property).2⟩
  invFun t := ⟨flat n t.val,expand t.property⟩
  left_inv d := Subtype.ext (reduce d.property).1
  right_inv _ := rfl
end Theta
open Real
namespace Theta
variable {h : ℝ} {t : Tri ℝ}

def rot (a : Tri ℝ) : Tri ℝ := ⟨a.y,a.z,a.x⟩
def rev (a : Tri ℝ) : Tri ℝ := ⟨-a.x,-a.y,-a.z⟩
lemma Good.r (g : Good h t) : Good h (rot t) := by
  obtain ⟨i,hi⟩ := g.xy
  obtain ⟨j,hj⟩ := g.xz
  refine ⟨g.ay,g.az,g.ax,⟨j-i,?_⟩,⟨-i,?_⟩,?_⟩ <;> simp only [rot,Int.cast_sub,Int.cast_neg] <;>
    linarith [g.bal]
lemma Good.v (g : Good h t) : Good h (rev t) := by
  obtain ⟨i,hi⟩ := g.xy
  obtain ⟨j,hj⟩ := g.xz
  have neg (x : ℝ) (a : acute x) : acute (-x) := ⟨by linarith [a.2],by linarith [a.1]⟩
  refine ⟨neg _ g.ax,neg _ g.ay,neg _ g.az,⟨-i,?_⟩,⟨-j,?_⟩,?_⟩ <;>
    simp only [rev,Int.cast_neg,sin_neg] <;> linarith [g.bal]

def origin : Tri ℝ := ⟨0,0,0⟩
lemma center (h : ℝ) : Good h origin := by
  have a : acute 0 := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  exact ⟨a,a,a,⟨0,by simp [origin]⟩,⟨0,by simp [origin]⟩,by simp [origin]⟩
/-- A half-open sector. Rotations and sign reversal tile all noncentral states. -/
def Sector (h : ℝ) (a : Tri ℝ) := Good h a ∧ a.x ≤ a.y ∧ a.y < a.z
abbrev Piece (h : ℝ) := {t // Sector h t}
abbrev Code (h : ℝ) := Option (Fin 6 × Piece h)
def draw (a : Tri ℝ) : Fin 6 → Tri ℝ
  | 0 => a
  | 1 => rot a
  | 2 => rot (rot a)
  | 3 => rev a
  | 4 => rev (rot a)
  | 5 => rev (rot (rot a))
lemma drawn (g : Good h t) (i : Fin 6) : Good h (draw t i) := by
  fin_cases i
  · exact g
  · exact g.r
  · exact g.r.r
  · exact g.v
  · exact g.r.v
  · exact g.r.r.v

def paint : Code h → {a // Good h a}
  | none => ⟨origin,center h⟩
  | some (i,u) => ⟨draw u.val i,drawn u.property.1 i⟩

def tag (a : Tri ℝ) : Option (Fin 6) :=
  if a.x ≤ a.y ∧ a.y < a.z then some 0 else
  if a.z ≤ a.x ∧ a.x < a.y then some 1 else
  if a.y ≤ a.z ∧ a.z < a.x then some 2 else
  if a.y ≤ a.x ∧ a.z < a.y then some 3 else
  if a.x ≤ a.z ∧ a.y < a.x then some 4 else
  if a.z ≤ a.y ∧ a.x < a.z then some 5 else none

lemma mark (c : Code h) : tag (paint c).val = c.map Prod.fst := by
  rcases c with _|⟨i,u⟩
  · simp [paint,tag,origin]
  have a := u.property.2.1
  have b := u.property.2.2
  have d := lt_of_le_of_lt a b
  fin_cases i <;> simp [paint,draw,tag,rot,rev,a,b,d,not_lt_of_ge a,not_le_of_gt b,
    not_le_of_gt d,not_lt_of_ge b.le,not_lt_of_ge d.le]

lemma inject : Function.Injective (paint (h := h)) := by
  intro a b e
  have s := congrArg (fun z => tag z.val) e
  change tag (paint a).val = tag (paint b).val at s
  rw [mark,mark] at s
  rcases a with _|⟨i,u⟩ <;> rcases b with _|⟨j,v⟩ <;> simp at s
  · rfl
  subst j
  have eq := congrArg Subtype.val e
  have uv : u.val = v.val := by
    fin_cases i <;> simp [paint,draw,rot,rev] at eq <;>
      first | exact eq | (rcases u with ⟨⟨_,_,_⟩,_⟩; rcases v with ⟨⟨_,_,_⟩,_⟩; simp_all)
  rw [Subtype.ext uv]

lemma cover : Function.Surjective (paint (h := h)) := by
  rintro ⟨a,g⟩
  by_cases h0 : a.x ≤ a.y ∧ a.y < a.z
  · exact ⟨some (0,⟨a,g,h0⟩),rfl⟩
  by_cases h1 : a.z ≤ a.x ∧ a.x < a.y
  · exact ⟨some (1,⟨_,g.r.r,h1⟩),rfl⟩
  by_cases h2 : a.y ≤ a.z ∧ a.z < a.x
  · exact ⟨some (2,⟨_,g.r,h2⟩),rfl⟩
  by_cases h3 : a.y ≤ a.x ∧ a.z < a.y
  · refine ⟨some (3,⟨_,g.v,neg_le_neg h3.1,neg_lt_neg h3.2⟩),Subtype.ext ?_⟩
    simp [paint,draw,rev]
  by_cases h4 : a.x ≤ a.z ∧ a.y < a.x
  · refine ⟨some (4,⟨_,g.r.r.v,neg_le_neg h4.1,neg_lt_neg h4.2⟩),Subtype.ext ?_⟩
    simp [paint,draw,rev,rot]
  by_cases h5 : a.z ≤ a.y ∧ a.x < a.z
  · refine ⟨some (5,⟨_,g.r.v,neg_le_neg h5.1,neg_lt_neg h5.2⟩),Subtype.ext ?_⟩
    simp [paint,draw,rev,rot]
  have e : a.x = a.y ∧ a.y = a.z := by
    rcases lt_trichotomy a.x a.y with hxy|hxy|hxy
    · have h := lt_of_not_ge (show ¬ a.z ≤ a.x from fun l => h1 ⟨l,hxy⟩)
      exact (h5 ⟨le_of_not_gt (fun l => h0 ⟨hxy.le,l⟩),h⟩).elim
    · exact ⟨hxy,le_antisymm (le_of_not_gt fun l => h3 ⟨hxy.ge,l⟩)
        (le_of_not_gt fun l => h0 ⟨hxy.le,l⟩)⟩
    · have h := lt_of_not_ge (show ¬ a.x ≤ a.z from fun l => h4 ⟨l,hxy⟩)
      exact (h2 ⟨le_of_not_gt (fun l => h3 ⟨hxy.le,l⟩),h⟩).elim
  have b := g.bal
  rw [← e.2,← e.1] at b
  have z : a.x = 0 := strictMonoOn_sin.injOn ⟨g.ax.1.le,g.ax.2.le⟩
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ (by linarith [sin_zero])
  refine ⟨none,Subtype.ext ?_⟩
  change origin = a
  rw [show a = Tri.mk a.x a.y a.z from rfl]
  simp only [← e.2,← e.1,z,origin]

def sectors (h : ℝ) := Equiv.ofBijective (paint (h := h)) ⟨inject,cover⟩
end Theta
open Real
namespace Theta
def force (u v x : ℝ) := sin x + sin (x+u) + sin (x+v)
def Inside (u v x : ℝ) :=
  x ∈ Set.Ioo (-(π/2)) (π/2-v) ∧ force u v x = 0
def Pass (u v : ℝ) := 0 < 1 + cos u + cos v ∧ 0 < 1 + cos (v-u) + cos v
variable {u v x y : ℝ}
lemma rise (hu : 0 ≤ u) (hv : u < v) (hx : -(π/2) ≤ x) (hy : y ≤ π/2-v) (e : x < y) :
    force u v x < force u v y := by
  unfold force
  apply add_lt_add
  · apply add_lt_add
    · exact sin_lt_sin_of_lt_of_le_pi_div_two hx (by linarith) e
    · apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith
  · apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith

lemma low (u v : ℝ) : force u v (-(π/2)) = -(1 + cos u + cos v) := by
  unfold force
  rw [show -(π/2)+u = -(π/2-u) by ring,show -(π/2)+v = -(π/2-v) by ring,
    sin_neg,sin_neg,sin_neg,sin_pi_div_two,sin_pi_div_two_sub,sin_pi_div_two_sub]
  ring
lemma high (u v : ℝ) : force u v (π/2-v) = 1 + cos (v-u) + cos v := by
  unfold force
  rw [show π/2-v+u = π/2-(v-u) by ring,sub_add_cancel,sin_pi_div_two,
    sin_pi_div_two_sub,sin_pi_div_two_sub]
  ring

lemma check (hu : 0 ≤ u) (hv : u < v) (i : Inside u v x) : Pass u v := by
  have l := rise hu hv le_rfl i.1.2.le i.1.1
  have r := rise hu hv i.1.1.le le_rfl i.1.2
  rw [i.2,low] at l
  rw [i.2,high] at r
  exact ⟨by linarith,r⟩
lemma root (hp : v < π) (c : Pass u v) :
    ∃ x, Inside u v x := by
  have cont : Continuous (force u v) :=
    (continuous_sin.add (continuous_sin.comp (continuous_id.add continuous_const))).add
      (continuous_sin.comp (continuous_id.add continuous_const))
  have e : (0 : ℝ) ∈ Set.Ioo (force u v (-(π/2))) (force u v (π/2-v)) := by
    rw [low,high]
    exact ⟨neg_neg_of_pos c.1,c.2⟩
  exact intermediate_value_Ioo (by linarith) cont.continuousOn e
lemma unique (hu : 0 ≤ u) (hv : u < v) (i : Inside u v x) (j : Inside u v y) : x = y := by
  rcases lt_trichotomy x y with a|a|a
  · have := rise hu hv i.1.1.le j.1.2.le a
    linarith [i.2,j.2]
  · exact a
  · have := rise hu hv j.1.1.le i.1.2.le a
    linarith [i.2,j.2]

/-- First disallowed integer for the cosine test, restricted to gaps below pi. -/
def cutoff (h v : ℝ) : ℕ := ⌈arccos (max (-1) (-1-cos v)) / h⌉₊
lemma cut {h : ℝ} (p : 0 < h) (t : ℕ) (tv : t*h < π) :
    t < cutoff h v ↔ 0 < 1 + cos (t*h) + cos v := by
  unfold cutoff
  rw [Nat.lt_ceil,lt_div_iff₀ p]
  have ht : 0 ≤ (t:ℝ)*h := by positivity
  have l := cos_lt_cos_of_nonneg_of_le_pi ht le_rfl tv
  rw [cos_pi] at l
  have w : max (-1) (-1-cos v) ≤ 1 := max_le (by norm_num) (by linarith [neg_one_le_cos v])
  constructor
  · intro e
    have z := cos_lt_cos_of_nonneg_of_le_pi ht (arccos_le_pi _) e
    rw [cos_arccos (le_max_left _ _) w] at z
    linarith [lt_of_le_of_lt (le_max_right _ _) z]
  · intro e
    have z : max (-1) (-1-cos v) < cos (t*h) := max_lt l (by linarith)
    have := arccos_lt_arccos (le_max_left _ _) z (cos_le_one _)
    rwa [arccos_cos ht tv.le] at this

def K (n b : ℕ) := cutoff (space n) (b * space n)
def row (n b : ℕ) : Finset ℕ := Finset.Ico (b+1-K n b) (min b (K n b))
def width (n b : ℕ) := min b (2*K n b - (b+1))
lemma size (n b : ℕ) : (row n b).card = width n b := by
  unfold row width
  rw [Nat.card_Ico]
  omega
lemma limit (n b : ℕ) : b * space n < π ↔ b < n/2+1 := by
  unfold space
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < n+1)]
  rw [show (b:ℝ)*(2*π) = (2*b)*π by ring,mul_comm π, mul_lt_mul_right pi_pos]
  norm_cast
  omega
lemma ordered (n a b : ℕ) : a * space n < b * space n ↔ a < b := by
  rw [mul_lt_mul_right (sp n), Nat.cast_lt]
lemma interval {n a b : ℕ} (hb : b < n/2+1) :
    a ∈ row n b ↔ a < b ∧ Pass (a*space n) (b*space n) := by
  unfold row
  rw [Finset.mem_Ico]
  by_cases ab : a < b
  · have bp := (limit n b).2 hb
    have ap := lt_trans ((ordered n a b).2 ab) bp
    have dp : ((b-a:ℕ):ℝ)*space n < π := by
      rw [Nat.cast_sub ab.le,sub_mul]
      linarith [show 0 ≤ (a:ℝ)*space n from mul_nonneg (Nat.cast_nonneg _) (sp n).le]
    have d := cut (v := b*space n) (sp n) (b-a) dp
    rw [Nat.cast_sub ab.le,sub_mul] at d
    unfold Pass
    rw [← cut (sp n) a ap,← d]
    unfold K
    omega
  · omega
end Theta

open Real
namespace Theta
/-- Outer label b is the span in units of space n. The inner label a
is the distance to the middle increment in those same units. -/
abbrev Rows (n : ℕ) := Σ b : Fin (n/2+1), ↥(row n b.val)
variable {n : ℕ}
def Match (r : Rows n) (s : Piece (space n)) :=
  s.val.y = s.val.x + (r.2.val:ℝ)*space n ∧
  s.val.z = s.val.x + (r.1.val:ℝ)*space n

lemma make (r : Rows n) : ∃ s, Match r s := by
  rcases r with ⟨⟨b,hb⟩,⟨a,ha⟩⟩
  obtain ⟨hab,c⟩ := (interval (a := a) hb).mp ha
  have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sp n).le
  have hv := (ordered n a b).mpr hab
  obtain ⟨x,⟨xl,xr⟩,e⟩ := root ((limit n b).mpr hb) c
  let t : Tri ℝ := ⟨x,x + a*space n,x + b*space n⟩
  have g : Good (space n) t := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨(a:ℤ),?_⟩,⟨(b:ℤ),?_⟩,e⟩ <;>
      simp only [t,Int.cast_natCast] <;> linarith
  exact ⟨⟨t,g,le_add_of_nonneg_right hu,by dsimp [t]; linarith⟩,rfl,rfl⟩

lemma nonnegGap {x y : ℝ} (e : gap (space n) x y) (l : x ≤ y) :
    ∃ a : ℕ, y = x + a * space n := by
  obtain ⟨k,hk⟩ := e
  have z : 0 ≤ (k:ℝ) := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (k:ℝ)*space n) (sp n)
  have p : 0 ≤ k := by exact_mod_cast z
  refine ⟨k.toNat,?_⟩
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg p]

lemma read (s : Piece (space n)) : ∃ r : Rows n, Match r s := by
  obtain ⟨g,l,u⟩ := s.property
  obtain ⟨a,ha⟩ := nonnegGap g.xy l
  obtain ⟨b,hb⟩ := nonnegGap g.xz (l.trans u.le)
  have ab : (a:ℝ)*space n < (b:ℝ)*space n := by linarith
  have lim := (limit n b).mp (by linarith [g.ax.1,g.az.2])
  have i : Inside (a*space n) (b*space n) s.val.x := by
    refine ⟨⟨g.ax.1,by linarith [g.az.2]⟩,?_⟩
    unfold force
    rw [← ha,← hb]
    exact g.bal
  have mem := (interval (a := a) lim).mpr ⟨(ordered n a b).mp ab,
    check (mul_nonneg (Nat.cast_nonneg _) (sp n).le) ab i⟩
  exact ⟨⟨⟨b,lim⟩,⟨a,mem⟩⟩,ha,hb⟩

lemma inside_of {r : Rows n} {s : Piece (space n)} (h : Match r s) :
    Inside (r.2.val*space n) (r.1.val*space n) s.val.x := by
  have g := s.property.1
  refine ⟨⟨g.ax.1,by linarith [g.az.2,h.2]⟩,?_⟩
  unfold force
  rw [← h.1,← h.2]
  exact g.bal

lemma one_state {r : Rows n} {s t : Piece (space n)} (a : Match r s) (b : Match r t) : s = t := by
  have ab := ((interval (a := r.2.val) r.1.isLt).mp r.2.property).1
  have e := unique (mul_nonneg (Nat.cast_nonneg _) (sp n).le) ((ordered n _ _).mpr ab)
    (inside_of a) (inside_of b)
  apply Subtype.ext
  change Tri.mk s.val.x s.val.y s.val.z = Tri.mk t.val.x t.val.y t.val.z
  rw [a.1,a.2,b.1,b.2,e]

lemma one_row {r q : Rows n} {s : Piece (space n)} (a : Match r s) (b : Match q s) : r = q := by
  have inj (x y : ℕ) (e : s.val.x + x*space n = s.val.x + y*space n) : x = y := by
    have h := mul_right_cancel₀ (sp n).ne' (add_left_cancel e)
    exact_mod_cast h
  obtain ⟨i,u⟩ := r
  obtain ⟨j,v⟩ := q
  have e : i = j := Fin.ext (inj _ _ (a.2.symm.trans b.2))
  subst j
  have f : u = v := Subtype.ext (inj _ _ (a.1.symm.trans b.1))
  rw [f]

def assemble (n : ℕ) : Rows n ≃ Piece (space n) where
  toFun r := (make r).choose
  invFun s := (read s).choose
  left_inv r := one_row (read (make r).choose).choose_spec (make r).choose_spec
  right_inv s := one_state (make (read s).choose).choose_spec (read s).choose_spec

abbrev Labels (n : ℕ) := Option (Fin 6 × Rows n)
def classify (n : ℕ) : {d : Tri (Path n) // Locked d} ≃ Labels n :=
  ((reduction n).trans (sectors (space n)).symm).trans
    (Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) (assemble n).symm))

def number (n : ℕ) := 1 + 6 * ∑ b : Fin (n/2+1), width n b.val
/-- Finite cardinality in principal edge coordinates, modulo common phase. -/
theorem exact_count (n : ℕ) :
    Finite {d : Tri (Path n) // Locked d} ∧
    Nat.card {d : Tri (Path n) // Locked d} = number n := by
  refine ⟨Finite.of_injective _ (classify n).injective,?_⟩
  rw [Nat.card_congr (classify n),Nat.card_eq_fintype_card]
  simp only [Labels,Rows,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_sigma,Fintype.card_coe,size,number]
  omega

#print axioms Theta.classify
#print axioms Theta.exact_count
end Theta
