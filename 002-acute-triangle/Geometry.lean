
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Set.Card
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1800000

abbrev Triple := ℝ × ℝ × ℝ
def normalized (x y z : ℝ) := 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ (x=1 ∨ y=1 ∨ z=1)
def T (x y z : ℝ) := x^2*((y+z)*(y^2+z^2)-x^3)
def shape (A B C x y z : ℝ) := ∃ k : ℝ, 0 < k ∧
  A=k*T x y z ∧ B=k*T y x z ∧ C=k*T z x y
def normalizedShapes (A B C : ℝ) : Set Triple :=
  {p | normalized p.1 p.2.1 p.2.2 ∧ shape A B C p.1 p.2.1 p.2.2}

-- Barycentric coordinates relative to a noncollinear triangle.
def distSq (A B C v w : ℝ) := v*(v+w)*C+w*(v+w)*B-v*w*A
def force (A B C u v w : ℝ) :=
  0 < distSq A B C v w ∧ 0 < distSq B A C u w ∧ 0 < distSq C A B u v ∧
  ∃ a : ℝ, 0 < a ∧ u=a/(distSq A B C v w)^2 ∧
    v=a/(distSq B A C u w)^2 ∧ w=a/(distSq C A B u v)^2
def equilibria (A B C : ℝ) : Set Triple :=
  {p | p.1+p.2.1+p.2.2=1 ∧ force A B C p.1 p.2.1 p.2.2}
def mass (x y z : ℝ) := x^2+y^2+z^2
def point (p : Triple) : Triple :=
  let m := mass p.1 p.2.1 p.2.2
  (p.1^2/m,p.2.1^2/m,p.2.2^2/m)

variable {A B C x y z k : ℝ}

lemma distShape (h : 0 < x) (b : 0 < y) (c : 0 < z) (k : ℝ) :
    distSq (k*T x y z) (k*T y x z) (k*T z x y)
      (y^2/mass x y z) (z^2/mass x y z) = k*(x*y*z)^2/x := by
  have hm : 0 < mass x y z := by unfold mass; positivity
  unfold distSq
  field_simp
  unfold mass T
  ring

lemma recover (h : 0 < x) (b : 0 < y) (c : 0 < z)
    (d1 : distSq A B C (y^2/mass x y z) (z^2/mass x y z) = k/x)
    (d2 : distSq B A C (x^2/mass x y z) (z^2/mass x y z) = k/y)
    (d3 : distSq C A B (x^2/mass x y z) (y^2/mass x y z) = k/z) :
    A = k/(x*y*z)^2*T x y z := by
  have hm : 0 < mass x y z := by unfold mass; positivity
  have e : (x*y*z)^2*A =
      -(x^6)*distSq A B C (y^2/mass x y z) (z^2/mass x y z)
       + x^2*y^2*(y^2+z^2)*distSq B A C (x^2/mass x y z) (z^2/mass x y z)
       + x^2*z^2*(y^2+z^2)*distSq C A B (x^2/mass x y z) (y^2/mass x y z) := by
    unfold distSq
    field_simp
    unfold mass
    ring
  rw [d1,d2,d3] at e
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm A,e]
  unfold T
  field_simp
  ring

lemma shape_point (h : 0 < x) (b : 0 < y) (c : 0 < z) (hs : shape A B C x y z) :
    point (x,y,z) ∈ equilibria A B C := by
  obtain ⟨k,hk,rfl,rfl,rfl⟩ := hs
  have hm : 0 < mass x y z := by unfold mass; positivity
  have d1 := distShape h b c k
  have d2 := distShape b h c k
  have d3 := distShape c h b k
  rw [show mass y x z = mass x y z by unfold mass; ring,
      show T z y x = T z x y by unfold T; ring,
      show y*x*z = x*y*z by ring] at d2
  rw [show mass z x y = mass x y z by unfold mass; ring,
      show T x z y = T x y z by unfold T; ring,
      show T y z x = T y x z by unfold T; ring,
      show z*x*y = x*y*z by ring] at d3
  simp only [equilibria,mem_setOf_eq,point,force,d1,d2,d3]
  refine ⟨?_,by positivity,by positivity,by positivity,(k*(x*y*z)^2)^2/mass x y z,
    by positivity,?_,?_,?_⟩
  · field_simp
    unfold mass
    ring
  all_goals field_simp; ring
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 2000000

def ratios (i j l : ℝ) : Triple :=
  let k := max i (max j l)
  (k/i,k/j,k/l)
def back (A B C : ℝ) (p : Triple) : Triple :=
  ratios (distSq A B C p.2.1 p.2.2) (distSq B A C p.1 p.2.2) (distSq C A B p.1 p.2.1)
variable {A B C x y z k : ℝ}

lemma ratios_inv (hn : normalized x y z) (hk : 0 < k) :
    ratios (k/x) (k/y) (k/z) = (x,y,z) := by
  obtain ⟨hx,hy,hz,e⟩ := hn
  have h : 0 < x := by linarith
  have b : 0 < y := by linarith
  have c : 0 < z := by linarith
  have m : max (k/x) (max (k/y) (k/z)) = k := by
    apply le_antisymm
    · exact max_le (div_le_self hk.le hx) (max_le (div_le_self hk.le hy) (div_le_self hk.le hz))
    · rcases e with rfl|rfl|rfl <;> simp
  simp only [ratios,m,Prod.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

lemma back_point (p : Triple) (hp : p ∈ normalizedShapes A B C) :
    back A B C (point p) = p := by
  rcases p with ⟨x,y,z⟩
  change normalized x y z ∧ shape A B C x y z at hp
  obtain ⟨hn,k,hk,rfl,rfl,rfl⟩ := hp
  have h : 0 < x := by linarith [hn.1]
  have b : 0 < y := by linarith [hn.2.1]
  have c : 0 < z := by linarith [hn.2.2.1]
  have d1 := distShape h b c k
  have d2 := distShape b h c k
  have d3 := distShape c h b k
  rw [show mass y x z = mass x y z by unfold mass; ring,
      show T z y x = T z x y by unfold T; ring,
      show y*x*z = x*y*z by ring] at d2
  rw [show mass z x y = mass x y z by unfold mass; ring,
      show T x z y = T x y z by unfold T; ring,
      show T y z x = T y x z by unfold T; ring,
      show z*x*y = x*y*z by ring] at d3
  simp only [point,back,d1,d2,d3]
  exact ratios_inv hn (by positivity)

lemma force_normal {u v w i j l a : ℝ} (hi : 0 < i) (hj : 0 < j) (hl : 0 < l)
    (hu : u=a/i^2) (hv : v=a/j^2) (hw : w=a/l^2) (h : u+v+w=1) :
    ∃ x y z k : ℝ, normalized x y z ∧ 0 < k ∧ i=k/x ∧ j=k/y ∧ l=k/z ∧
      u=x^2/mass x y z ∧ v=y^2/mass x y z ∧ w=z^2/mass x y z := by
  let k := max i (max j l)
  have ki : i ≤ k := le_max_left _ _
  have kj : j ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have kl : l ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hk := hi.trans_le ki
  let x := k/i
  let y := k/j
  let z := k/l
  have hn : normalized x y z := by
    refine ⟨(one_le_div hi).mpr ki,(one_le_div hj).mpr kj,(one_le_div hl).mpr kl,?_⟩
    rcases max_choice i (max j l) with e|e
    · exact Or.inl ((div_eq_one_iff_eq hi.ne').mpr e)
    · rcases max_choice j l with f|f
      · exact Or.inr (Or.inl ((div_eq_one_iff_eq hj.ne').mpr (e.trans f)))
      · exact Or.inr (Or.inr ((div_eq_one_iff_eq hl.ne').mpr (e.trans f)))
  have hu' : u=a/k^2*x^2 := by rw [hu]; unfold x; field_simp
  have hv' : v=a/k^2*y^2 := by rw [hv]; unfold y; field_simp
  have hw' : w=a/k^2*z^2 := by rw [hw]; unfold z; field_simp
  have hm : a/k^2*mass x y z=1 := by unfold mass; rw [mul_add,mul_add,← hu',← hv',← hw',h]
  have hnz : mass x y z ≠ 0 := right_ne_zero_of_mul_eq_one hm
  refine ⟨x,y,z,k,hn,hk,?_,?_,?_,?_,?_,?_⟩
  · unfold x; field_simp
  · unfold y; field_simp
  · unfold z; field_simp
  · rw [hu',eq_div_iff hnz,mul_right_comm,hm,one_mul]
  · rw [hv',eq_div_iff hnz,mul_right_comm,hm,one_mul]
  · rw [hw',eq_div_iff hnz,mul_right_comm,hm,one_mul]

lemma eq_image (A B C : ℝ) : equilibria A B C = point '' normalizedShapes A B C := by
  ext p
  constructor
  · rcases p with ⟨u,v,w⟩
    simp only [equilibria,mem_setOf_eq,force]
    rintro ⟨h,hi,hj,hl,a,_,hu,hv,hw⟩
    obtain ⟨x,y,z,k,hn,hk,d1,d2,d3,rfl,rfl,rfl⟩ := force_normal hi hj hl hu hv hw h
    have hx : 0 < x := by linarith [hn.1]
    have hy : 0 < y := by linarith [hn.2.1]
    have hz : 0 < z := by linarith [hn.2.2.1]
    refine ⟨(x,y,z),⟨hn,k/(x*y*z)^2,by positivity,recover hx hy hz d1 d2 d3,?_,?_⟩,rfl⟩
    · have e := @recover B A C y x z k hy hx hz
      rw [show mass y x z = mass x y z by unfold mass; ring,
        show y*x*z=x*y*z by ring,
        show distSq C B A (y^2/mass x y z) (x^2/mass x y z) =
          distSq C A B (x^2/mass x y z) (y^2/mass x y z) by unfold distSq; ring] at e
      exact e d2 d1 d3
    · have e := @recover C A B z x y k hz hx hy
      rw [show mass z x y=mass x y z by unfold mass; ring,show z*x*y=x*y*z by ring,
        show distSq A C B (z^2/mass x y z) (y^2/mass x y z) =
          distSq A B C (y^2/mass x y z) (z^2/mass x y z) by unfold distSq; ring,
        show distSq B C A (z^2/mass x y z) (x^2/mass x y z) =
          distSq B A C (x^2/mass x y z) (z^2/mass x y z) by unfold distSq; ring] at e
      exact e d3 d1 d2
  · rintro ⟨⟨x,y,z⟩,⟨hn,hs⟩,rfl⟩
    change normalized x y z at hn
    exact shape_point (by linarith [hn.1] : 0 < x) (by linarith [hn.2.1] : 0 < y)
      (by linarith [hn.2.2.1] : 0 < z) hs

lemma physical_count (A B C : ℝ) :
    (equilibria A B C).encard = (normalizedShapes A B C).encard := by
  rw [eq_image]
  apply InjOn.encard_image
  intro x hx y hy he
  rw [← back_point x hx,← back_point y hy,he]
end Tri

