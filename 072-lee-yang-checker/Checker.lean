import CrossModel
import CrossBlock1
import CrossBlock2
import CrossBlock3
import CrossBlock4
import CrossBlock5
import CrossBlock6
/-! ## Main result -/

namespace LY
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
lemma rep_ok (l : List ℕ) (h : l ∈ reps) :
    Good l ∧ ∃ e : l.length = 4, liftTest l e = true := by
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by simp [Good],rfl,lift0001⟩
  · exact ⟨by simp [Good],rfl,lift0003⟩
  · exact ⟨by simp [Good],rfl,lift0004⟩
  · exact ⟨by simp [Good],rfl,lift0005⟩
  · exact ⟨by simp [Good],rfl,lift0011⟩
  · exact ⟨by simp [Good],rfl,lift0012⟩
  · exact ⟨by simp [Good],rfl,lift0013⟩
  · exact ⟨by simp [Good],rfl,lift0014⟩
  · exact ⟨by simp [Good],rfl,lift0015⟩
  · exact ⟨by simp [Good],rfl,lift0016⟩
  · exact ⟨by simp [Good],rfl,lift0017⟩
  · exact ⟨by simp [Good],rfl,lift0018⟩
  · exact ⟨by simp [Good],rfl,lift0034⟩
  · exact ⟨by simp [Good],rfl,lift0035⟩
  · exact ⟨by simp [Good],rfl,lift0036⟩
  · exact ⟨by simp [Good],rfl,lift0037⟩
  · exact ⟨by simp [Good],rfl,lift0038⟩
  · exact ⟨by simp [Good],rfl,lift0044⟩
  · exact ⟨by simp [Good],rfl,lift0045⟩
  · exact ⟨by simp [Good],rfl,lift0047⟩
  · exact ⟨by simp [Good],rfl,lift0048⟩
  · exact ⟨by simp [Good],rfl,lift0055⟩
  · exact ⟨by simp [Good],rfl,lift0057⟩
  · exact ⟨by simp [Good],rfl,lift0101⟩
  · exact ⟨by simp [Good],rfl,lift0102⟩
  · exact ⟨by simp [Good],rfl,lift0103⟩
  · exact ⟨by simp [Good],rfl,lift0104⟩
  · exact ⟨by simp [Good],rfl,lift0105⟩
  · exact ⟨by simp [Good],rfl,lift0106⟩
  · exact ⟨by simp [Good],rfl,lift0107⟩
  · exact ⟨by simp [Good],rfl,lift0108⟩
  · exact ⟨by simp [Good],rfl,lift0123⟩
  · exact ⟨by simp [Good],rfl,lift0124⟩
  · exact ⟨by simp [Good],rfl,lift0125⟩
  · exact ⟨by simp [Good],rfl,lift0134⟩
  · exact ⟨by simp [Good],rfl,lift0135⟩
  · exact ⟨by simp [Good],rfl,lift0137⟩
  · exact ⟨by simp [Good],rfl,lift0138⟩
  · exact ⟨by simp [Good],rfl,lift0145⟩
  · exact ⟨by simp [Good],rfl,lift0146⟩
  · exact ⟨by simp [Good],rfl,lift0148⟩
  · exact ⟨by simp [Good],rfl,lift0158⟩
  · exact ⟨by simp [Good],rfl,lift0301⟩
  · exact ⟨by simp [Good],rfl,lift0302⟩
  · exact ⟨by simp [Good],rfl,lift0304⟩
  · exact ⟨by simp [Good],rfl,lift0305⟩
  · exact ⟨by simp [Good],rfl,lift0307⟩
  · exact ⟨by simp [Good],rfl,lift0308⟩
  · exact ⟨by simp [Good],rfl,lift0312⟩
  · exact ⟨by simp [Good],rfl,lift0315⟩
  · exact ⟨by simp [Good],rfl,lift0316⟩
  · exact ⟨by simp [Good],rfl,lift0318⟩
  · exact ⟨by simp [Good],rfl,lift0324⟩
  · exact ⟨by simp [Good],rfl,lift0326⟩
  · exact ⟨by simp [Good],rfl,lift0327⟩
  · exact ⟨by simp [Good],rfl,lift0378⟩
  · exact ⟨by simp [Good],rfl,lift0404⟩
  · exact ⟨by simp [Good],rfl,lift0405⟩
  · exact ⟨by simp [Good],rfl,lift0407⟩
  · exact ⟨by simp [Good],rfl,lift0408⟩
  · exact ⟨by simp [Good],rfl,lift0413⟩
  · exact ⟨by simp [Good],rfl,lift0415⟩
  · exact ⟨by simp [Good],rfl,lift0418⟩
  · exact ⟨by simp [Good],rfl,lift0426⟩
  · exact ⟨by simp [Good],rfl,lift0427⟩
  · exact ⟨by simp [Good],rfl,lift0505⟩
  · exact ⟨by simp [Good],rfl,lift0507⟩
  · exact ⟨by simp [Good],rfl,lift0513⟩
  · exact ⟨by simp [Good],rfl,lift0518⟩
theorem strictXY (a b c : Fin 9) (hc : a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t s, First (smallPartition x y) t ∧ First (largePartition x y [0,a,9+b.val,9+c.val]) s ∧ s < t := by
  have ht := total a b c hc
  obtain ⟨r,hr,l,hlr,he⟩ := sortedWitness ht
  obtain ⟨hg,eh,hv⟩ := rep_ok _ hr
  have hp := (preserved hg hlr).2
  have ee : gen [0,a.val,9+b.val,9+c.val] = gen r := by
    have h1 := gen_perm (List.perm_insertionSort (· ≤ ·) l)
    have h2 := gen_perm (List.perm_insertionSort (· ≤ ·) [0,a.val,9+b.val,9+c.val])
    unfold sortL at he
    exact h2.symm.trans ((congrArg gen he.symm).trans (h1.trans hp))
  rw [small_eq,large_eq _ _ _ rfl,same_lift ee rfl eh hx hy]
  exact compareAt baseCertificate hv hx hy

noncomputable def odds (J : ℝ) := Real.exp (-2*J)/(1-Real.exp (-2*J))
theorem odds_pos {J : ℝ} (h : 0 < J) : 0 < odds J :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))

theorem checkerTriple {J K : ℝ} (hJ : 0 < J) (hK : 0 < K)
    (a b c : Fin 9) (connected : a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0) :
    ∃ tG tH, First (smallPartition (odds K) (odds J)) tG ∧
      First (largePartition (odds K) (odds J) [0,a,9+b.val,9+c.val]) tH ∧ tH < tG :=
  strictXY a b c connected (odds_pos hK) (odds_pos hJ)
#print axioms checkerTriple
end LY
