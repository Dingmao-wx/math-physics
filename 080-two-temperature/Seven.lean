import Response
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-! The sharp bound counts distinct real solutions using extended cardinality. -/
noncomputable section
open Real Set
open scoped ENat
namespace TwoTemp

def roots (q b h : ℝ) : Set ℝ :=
  {m | m = q * tanh (b*m) + (1-q)*(tanh (2*b*(m+h)) + tanh (2*b*(m-h)))/2}

def posRoots (q b h : ℝ) : Set ℝ := {m | 0 < m ∧ F q b h m = 0}

theorem root_iff (q b h m : ℝ) : m ∈ roots q b h ↔ F q b h m = 0 := by
  simp only [roots, mem_setOf_eq, F, sub_eq_zero]
  exact eq_comm

theorem count (q b h : ℝ) : (roots q b h).encard =
    (posRoots q b h).encard + (posRoots q b h).encard + 1 := by
  let s := posRoots q b h
  let t := Neg.neg '' s
  have tn : ∀ x ∈ t, x < 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact neg_neg_of_pos hx.1
  have dis : Disjoint s t :=
    disjoint_left.mpr (fun x hx ht => not_le_of_gt (tn x ht) hx.1.le)
  have out : (0:ℝ) ∉ s ∪ t := by
    rintro (hs|ht)
    · exact (lt_irrefl _) hs.1
    · exact (lt_irrefl _) (tn 0 ht)
  have decomp : roots q b h = insert 0 (s ∪ t) := by
    ext x
    rw [root_iff, mem_insert_iff, mem_union]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hn|hz|hp
      · exact Or.inr (Or.inr ⟨-x,⟨neg_pos.mpr hn, by rw [negF,hx,neg_zero]⟩,neg_neg x⟩)
      · exact Or.inl hz
      · exact Or.inr (Or.inl ⟨hp,hx⟩)
    · rintro (rfl|hs|⟨y,hy,rfl⟩)
      · exact zeroF q b h
      · exact hs.2
      · rw [negF,hy.2,neg_zero]
  rw [decomp, encard_insert_of_not_mem out, encard_union_eq dis,
    show t.encard = s.encard from (neg_injective.encard_image s)]

theorem atMostThree (q b h : ℝ) : (posRoots q b h).encard ≤ 3 := by
  by_contra! hgt
  have four : (↑(4 : ℕ) : ℕ∞) ≤ (posRoots q b h).encard :=
    (ENat.add_one_le_iff (by norm_num : (3 : ℕ∞) ≠ ⊤)).mpr hgt
  obtain ⟨s,hs,he⟩ := exists_subset_encard_eq four
  have hf := finite_of_encard_eq_coe he
  rw [hf.encard_eq_coe_toFinset_card] at he
  have hc : hf.toFinset.card = 4 := by exact_mod_cast he
  let e := hf.toFinset.orderEmbOfFin hc
  have mem (i : Fin 4) : e i ∈ posRoots q b h :=
    hs (hf.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hc i))
  exact noFour (mem 0).1 (e.strictMono (by decide : (0:Fin 4) < 1))
    (e.strictMono (by decide : (1:Fin 4) < 2)) (e.strictMono (by decide : (2:Fin 4) < 3))
    (mem 0).2 (mem 1).2 (mem 2).2 (mem 3).2

theorem upper (q b h : ℝ) : (roots q b h).encard ≤ 7 := by
  rw [count]
  have t := atMostThree q b h
  exact add_le_add (add_le_add t t) (le_refl 1)

lemma below (x : ℝ) : tanh x < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos x), one_mul]
  exact sub_pos.mp (by rw [cosh_sub_sinh]; exact exp_pos _)

lemma above {x : ℝ} (hx : 8 ≤ x) : 7/8 < tanh x := by
  have ht : 15 < exp (x+x) := by linarith [add_one_le_exp (x+x)]
  have he := mul_lt_mul_of_pos_right ht (exp_pos (-x))
  rw [← exp_add, show x+x + -x = x by ring] at he
  rw [tanh_eq_sinh_div_cosh, lt_div_iff₀ (cosh_pos x), cosh_eq, sinh_eq]
  linarith

lemma belowNeg {x : ℝ} (hx : x ≤ -8) : tanh x < -(7/8) := by
  have he := above (x := -x) (by linarith)
  rw [tanh_neg] at he
  linarith

lemma signs (b : ℝ) (hb : 48 ≤ b) :
    0 < F (1/3) b (2/3) (1/6) ∧ F (1/3) b (2/3) (1/2) < 0 ∧
    0 < F (1/3) b (2/3) (5/6) ∧ F (1/3) b (2/3) 1 < 0 := by
  unfold F
  refine ⟨?_,?_,?_,?_⟩
  · have l := below (-(2*b*(1/6-2/3)))
    rw [tanh_neg] at l
    linarith only [l, above (x := b*(1/6)) (by linarith),
      above (x := 2*b*(1/6+2/3)) (by linarith)]
  · linarith only [below (b*(1/2)), below (2*b*(1/2+2/3)),
      belowNeg (x := 2*b*(1/2-2/3)) (by linarith)]
  · linarith only [above (x := b*(5/6)) (by linarith),
      above (x := 2*b*(5/6+2/3)) (by linarith), above (x := 2*b*(5/6-2/3)) (by linarith)]
  · linarith only [below (b*1), below (2*b*(1+2/3)), below (2*b*(1-2/3))]

theorem sharp (b : ℝ) (hb : 48 ≤ b) : (roots (1/3) b (2/3)).encard = 7 := by
  let f := F (1/3) b (2/3)
  have cf : Continuous f := continuous_iff_continuousAt.mpr
    (fun m => (derivF (1/3) b (2/3) m).continuousAt)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signs b hb
  obtain ⟨x,hx,fx⟩ := intermediate_value_Ioo' (by norm_num : (1:ℝ)/6 ≤ 1/2)
    cf.continuousOn (show (0:ℝ) ∈ Ioo (f (1/2)) (f (1/6)) from ⟨h₂,h₁⟩)
  obtain ⟨y,hy,fy⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/2 ≤ 5/6)
    cf.continuousOn (show (0:ℝ) ∈ Ioo (f (1/2)) (f (5/6)) from ⟨h₂,h₃⟩)
  obtain ⟨z,hz,fz⟩ := intermediate_value_Ioo' (by norm_num : (5:ℝ)/6 ≤ 1)
    cf.continuousOn (show (0:ℝ) ∈ Ioo (f 1) (f (5/6)) from ⟨h₄,h₃⟩)
  have xy := hx.2.trans hy.1
  have yz := hy.2.trans hz.1
  have xp := lt_trans (by norm_num : (0:ℝ) < 1/6) hx.1
  have sub : ({x,y,z} : Set ℝ) ⊆ posRoots (1/3) b (2/3) :=
    insert_subset ⟨xp,fx⟩ (insert_subset ⟨xp.trans xy,fy⟩
      (singleton_subset_iff.mpr ⟨(xp.trans xy).trans yz,fz⟩))
  have hc : ({x,y,z} : Set ℝ).encard = 3 :=
    encard_eq_three.mpr ⟨x,y,z,xy.ne,(xy.trans yz).ne,yz.ne,rfl⟩
  have eq := le_antisymm (atMostThree _ _ _) (hc ▸ encard_mono sub : 3 ≤ (posRoots (1/3) b (2/3)).encard)
  rw [count,eq]
  rfl

#print axioms TwoTemp.upper
#print axioms TwoTemp.sharp

end TwoTemp
