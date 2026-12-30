import Basis
noncomputable section
open Matrix Complex Set
namespace Bond
variable {m : ℕ} {b Q q d : ℝ}

def P (m : ℕ) (b Q d t : ℝ) := ‖flow (H m b Q d) t 0 (R m)‖^2

theorem entries (m : ℕ) (b Q d t : ℝ) (i j : Site m) :
    flow (H m b Q d) t i j = flow (H m b Q d) t j i :=
  congrArg (fun A : Matrix (Site m) (Site m) ℂ => A j i) (symFlow m b Q d t)

theorem exchange (m : ℕ) (b Q d t : ℝ) (i j : Site m) :
    let U := flow (H m b Q d) t
    (H m b Q d *ᵥ (fun k => U k j)) i = (H m b Q d *ᵥ U i) j := by
  change (H m b Q d * flow (H m b Q d) t) i j = _
  rw [flow_comm]
  simp only [mul_apply,mulVec,dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [symH m b Q d k j,mul_comm]

variable (h : Valid m b Q q)
include h
def B (b q : ℝ) := 4*(1+b)*q

theorem interior (d t : ℝ) (j : Site m)
    (hj : j = R m ∨ (j = 0 ∧ Q/2 ≤ Q+d))
    (i : Site m) (hl : i ≠ 0) (hr : i ≠ R m) :
    ‖flow (H m b Q d) t i j‖ ≤ B b q := by
  let U := flow (H m b Q d) t
  have hb := h.pos
  have hq := h.small
  have hn : ∀ i j, ‖U i j‖ ≤ 1 := flow_bound _ (herm _ _ _ _) _
  have hQ : 0 < Q := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (big h)) hq.le
  have e : (H m b Q d *ᵥ (fun k => U k j)) i = (H m b Q d *ᵥ U i) j :=
    exchange m b Q d t i j
  rw [rowM _ _ _ _ _ hl hr] at e
  have ee : ‖(if prev i = 0 then (↑b : ℂ) else 1)‖ ≤ 1+b := by
    split <;> simp [abs_of_pos hb]
    linarith
  have hi : ‖(H m b Q d *ᵥ U i) j‖ ≤ 2+b := by
    rw [← e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [hn (nextS i hr) j, mul_le_mul ee (hn (prev i) j) (norm_nonneg _) (by positivity)]
  have he : Q/2 * ‖U i j‖ ≤ 2*(1+b) := by
    rcases hj with rfl | ⟨rfl,hd⟩
    · rw [rowR h.size] at hi
      have hh := (norm_sub_le ((Q:ℂ)*U i (R m)+U i (nearR m)) (U i (nearR m))).trans
        (add_le_add hi (hn i _))
      rw [add_sub_cancel_right,norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_pos hQ] at hh
      nlinarith [mul_nonneg hQ.le (norm_nonneg (U i (R m)))]
    · rw [rowL] at hi
      have hh := (norm_sub_le (((Q:ℂ)+↑d)*U i 0+↑b*U i (nearL m)) (↑b*U i (nearL m))).trans
        (add_le_add hi le_rfl)
      rw [add_sub_cancel_right,norm_mul,← ofReal_add,norm_mul,Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hb] at hh
      nlinarith [mul_le_mul_of_nonneg_right (hd.trans (le_abs_self _)) (norm_nonneg (U i 0)),
        mul_le_mul_of_nonneg_left (hn i (nearL m)) hb.le]
  change ‖U i j‖ ≤ _
  unfold B
  nlinarith only [mul_le_mul_of_nonneg_left he hq.le,
    mul_le_mul_of_nonneg_right (big h) (norm_nonneg (U i j))]

theorem leftEstimate (a : ℝ) (ha : 0 ≤ a) (hab : a ≤ 1+b) (z : Site m → ℂ)
    (hz : ∀ i, i ≠ 0 → i ≠ R m → ‖z i‖ ≤ B b q) :
    ‖L a q ⬝ᵥ z - z 0‖ ≤ err b q := by
  have hb := h.pos
  have hq := h.small
  have hB : 0 ≤ B b q := by unfold B; positivity
  rw [dotProduct,Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp only [L, ↓reduceIte, Fin.succ_ne_zero, one_mul,add_sub_cancel_left]
  have he : (Fin.last m).succ.val = m+1 := rfl
  simp only [he,fn,ofReal_zero,mul_zero,zero_mul,add_zero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin m, q^i.val * (2*(1+b)*q*B b q) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hz i.castSucc.succ (by simp) (by
        intro he'
        have hh := congrArg Fin.val he'
        simp [R] at hh
        omega)
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha]
      refine (mul_le_mul (mul_le_mul hab (fs h _ (by omega)) (abs_nonneg _) (by positivity))
        hi (norm_nonneg _) (by positivity)).trans ?_
      rw [Fin.val_succ,show i.castSucc.val = i.val from rfl,pow_succ]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine (mul_le_mul_of_nonneg_right (geom hq.le h.half m) (by positivity)).trans ?_
      unfold err B
      exact le_of_eq (by ring)

theorem close (z : Site m → ℂ) (hz : ∀ i, i ≠ 0 → i ≠ R m → ‖z i‖ ≤ B b q) :
    ‖L b q ⬝ᵥ z - z 0‖ ≤ err b q ∧ ‖Y q ⬝ᵥ z - z (R m)‖ ≤ err b q := by
  have hb := h.pos
  refine ⟨leftEstimate h b hb.le (by linarith) z hz,?_⟩
  have e0 : (0 : Site m).rev = R m := by simp [R]
  have eR : (R m).rev = 0 := by simp [R]
  have e : Y q ⬝ᵥ z = L 1 q ⬝ᵥ (fun i => z i.rev) := by
    rw [dotProduct,← Equiv.sum_comp Fin.revPerm,dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = 0 <;> simp [Fin.revPerm,Y,L,hi,f0 h]
  rw [e,← e0]
  exact leftEstimate h 1 (by norm_num) (by linarith) (fun i => z i.rev) (by
    intro i hl hr
    apply hz
    · exact fun he => hr (by simpa [e0] using congrArg Fin.rev he)
    · exact fun he => hl (by simpa [eR] using congrArg Fin.rev he))

theorem cross (c t : ℝ) :
    let U := flow (H m b Q (det m b q c)) t
    2*(c:ℂ)*(U *ᵥ Y q) 0 = (U *ᵥ L b q) 0 - (U *ᵥ Y q) (R m) := by
  let A := H m b Q (det m b q c)
  let U := flow A t
  have hu : Uᵀ = U := symFlow _ _ _ _ _
  have ha : Aᵀ = A := by ext i j : 1; exact symH _ _ _ _ j i
  have he : (A * U)ᵀ = A * U := by
    rw [transpose_mul, hu, ha, show A * U = U * A from flow_comm _ _]
  have swap (M : Matrix (Site m) (Site m) ℂ) (hs : Mᵀ = M) :
      L b q ⬝ᵥ (M *ᵥ Y q) = Y q ⬝ᵥ (M *ᵥ L b q) := by
    rw [dotProduct_mulVec, show (L b q) ᵥ* M = M *ᵥ L b q by
      simpa only [hs] using vecMul_transpose M (L b q), dotProduct_comm]
  have e := swap (A * U) he
  rw [← mulVec_mulVec,← mulVec_mulVec,show A = H m b Q (det m b q c) from rfl,
    testH (eigL h c), testH (eigY h c), swap U hu] at e
  simp only [ofReal_mul,ofReal_ofNat] at e
  apply mul_left_cancel₀ (show (↑(g m b q) : ℂ) ≠ 0 from ofReal_ne_zero.mpr (gp h).ne')
  change ↑(g m b q) * (2*(c:ℂ)*(U *ᵥ Y q) 0) = _ * ((U *ᵥ L b q) 0 - (U *ᵥ Y q) (R m))
  linear_combination e

omit h in
theorem ellipse {z D c ε : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hD : 0 ≤ D)
    (hD' : D^2 = 1-z^2) (hp : 0 ≤ ε) (he : |c| * z ≤ D+(1+|c|)*ε) :
    z^2 ≤ height c + 2*ε := by
  have h1 : D ≤ 1 := by nlinarith [sq_nonneg z]
  have ht : |c| * z + D ≤ 1 + |c| := by
    linarith [mul_le_of_le_one_right (abs_nonneg c) hz']
  have hh : (1+|c|)^2 ≤ 2*(1+c^2) := by nlinarith [sq_abs c, sq_nonneg (1-|c|)]
  have hb := mul_le_mul (show |c| *z-D ≤ (1+|c|)*ε by linarith) ht (by positivity) (by positivity)
  unfold height
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith [congrArg (fun x : ℝ => x*z^2) (sq_abs c), mul_le_mul_of_nonneg_right hh hp]

theorem cap (c t : ℝ) : P m b Q (det m b q c) t ≤ height c + 2*err b q := by
  let d := det m b q c
  let U := flow (H m b Q d) t
  let z := U 0 (R m)
  let D := Real.sqrt (1-‖z‖^2)
  have hb := h.pos
  have hq := h.small
  have hn : ∀ i j, ‖U i j‖ ≤ 1 := flow_bound _ (herm _ _ _ _) _
  have hz : ‖z‖ ≤ 1 := hn _ _
  have hD : D^2 = 1-‖z‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hp : 0 ≤ D := Real.sqrt_nonneg _
  have ez : z = U (R m) 0 := entries _ _ _ _ _ _ _
  change ‖z‖^2 ≤ _
  by_cases hd : Q/2 ≤ Q+d
  · have hl : ‖U 0 0‖ ≤ D := by
      apply (sq_le_sq₀ (norm_nonneg _) hp).mp
      rw [hD]
      exact le_sub_iff_add_le.mpr (row_pair t _ _ lne)
    have hr : ‖U (R m) (R m)‖ ≤ D := by
      apply (sq_le_sq₀ (norm_nonneg _) hp).mp
      rw [hD,ez]
      exact le_sub_iff_add_le.mpr (row_pair t _ _ rne)
    have hs (j : Site m) (hj : j = R m ∨ (j = 0 ∧ Q/2 ≤ Q+d)) :
        ‖(U *ᵥ L b q) j - U j 0‖ ≤ err b q ∧ ‖(U *ᵥ Y q) j - U j (R m)‖ ≤ err b q := by
      simp only [mulVec,dotProduct_comm (U j)]
      apply close h
      intro i hi hi'
      rw [show U j i = U i j from entries _ _ _ _ _ _ _]
      exact interior h d t j hj i hi hi'
    obtain ⟨hl0,hy⟩ := hs 0 (Or.inr ⟨rfl,hd⟩)
    have hr0 := (hs _ (Or.inl rfl)).2
    have e : 2*(c:ℂ)*(U *ᵥ Y q) 0 = (U *ᵥ L b q) 0 - (U *ᵥ Y q) (R m) := cross h c t
    have he := norm_sub_le ((U *ᵥ L b q) 0) ((U *ᵥ Y q) (R m))
    rw [← e,norm_mul,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs] at he
    apply ellipse (norm_nonneg z) hz hp hD (by unfold err; positivity)
    have hy' : ‖z‖ - ‖(U *ᵥ Y q) 0‖ ≤ err b q := by
      exact (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hy))
    linarith only [he,hl,hr,mul_le_mul_of_nonneg_left hy' (abs_nonneg c),
      (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans hl0),
      (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans hr0)]
  have e : (H m b Q d *ᵥ (fun k => U k (R m))) 0 = (H m b Q d *ᵥ U 0) (R m) :=
    exchange _ _ _ _ _ _ _
  rw [rowL,rowR h.size] at e
  have he : (d:ℂ)*z = U 0 (nearR m) - ↑b*U (nearL m) (R m) := by
    unfold z
    linear_combination e
  have ht := norm_sub_le (U 0 (nearR m)) (↑b*U (nearL m) (R m))
  rw [← he,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos hb] at ht
  have hh : Q/2*‖z‖ ≤ 1+b := by
    nlinarith [mul_le_mul_of_nonneg_right (show Q/2 ≤ |d| by linarith [neg_le_abs d]) (norm_nonneg z),
      hn 0 (nearR m), mul_le_mul_of_nonneg_left (hn (nearL m) (R m)) hb.le]
  have hz' : ‖z‖ ≤ 2*(1+b)*q := by
    nlinarith only [mul_le_mul_of_nonneg_left hh hq.le,
      mul_le_mul_of_nonneg_right (big h) (norm_nonneg z)]
  unfold height err
  nlinarith [show 0 < 1/(1+c^2) by positivity, sq_nonneg ((1+b)*q),norm_nonneg z,
    pow_le_pow_left₀ (norm_nonneg z) hz' 2]

end Bond
end

noncomputable section
open Matrix Complex Set
namespace Bond
variable {m : ℕ} {b Q q : ℝ}

def psi (m : ℕ) (b Q q c s : ℝ) :=
  wave (H m b Q (det m b q c)) (R m) (Q+x m q + c*g m b q) s

def probe (m : ℕ) (b Q q c t s : ℝ) :=
  let z := psi m b Q q c s
  u (-c) (g m b q) t s * (Y q ⬝ᵥ z) + v (-c) (g m b q) t s * (L b q ⬝ᵥ z)

def defect (m : ℕ) (b Q q c t s : ℝ) :=
  let z := psi m b Q q c s
  let A := Y q ⬝ᵥ z - z (R m)
  let Z := L b q ⬝ᵥ z - z 0
  I * g m b q * (u (-c) (g m b q) t s * Z + v (-c) (g m b q) t s * (A+2*c*Z))

variable (h : Valid m b Q q)
include h
theorem probe_deriv (c t s : ℝ) :
    HasDerivAt (probe m b Q q c t) (defect m b Q q c t s) s := by
  have dl := testDeriv (eigL h c) (c*g m b q) s
  have dr := testDeriv (eigY h c) (c*g m b q) s
  convert ((du (-c) (g m b q) t s).mul dr).add ((dv (-c) (g m b q) t s).mul dl) using 1
  simp only [defect,psi,ofReal_neg,ofReal_mul,ofReal_ofNat]
  ring

theorem psi_err (c s : ℝ) :
    let z := psi m b Q q c s
    ‖L b q ⬝ᵥ z-z 0‖ ≤ err b q ∧ ‖Y q ⬝ᵥ z-z (R m)‖ ≤ err b q := by
  apply close h
  intro i hl hr
  rw [psi,wave_norm]
  exact interior h _ _ _ (Or.inl rfl) i hl hr

theorem defect_le (c t s : ℝ) :
    ‖defect m b Q q c t s‖ ≤ 2*g m b q*(1+|c|)*err b q := by
  let z := psi m b Q q c s
  let A := Y q ⬝ᵥ z-z (R m)
  let Z := L b q ⬝ᵥ z-z 0
  have hZ : ‖Z‖ ≤ err b q := (psi_err h c s).1
  have hA : ‖A‖ ≤ err b q := (psi_err h c s).2
  have hz : ‖A + 2*(c:ℂ)*Z‖ ≤ err b q + 2*|c| *err b q := by
    refine (norm_add_le _ _).trans (add_le_add hA ?_)
    rw [norm_mul,norm_mul,norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZ (by positivity)
  have hg := gp h
  change ‖I * ↑(g m b q) * (u (-c) (g m b q) t s * Z + v (-c) (g m b q) t s * (A+2*c*Z))‖ ≤ _
  rw [norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hg.le).trans ?_
  rw [norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (u_bound _ _ _ _) hZ (norm_nonneg _) zero_le_one)
    (mul_le_mul (v_bound _ _ _ _) hz (norm_nonneg _) zero_le_one)) hg.le).trans
      (le_of_eq (by ring))

theorem amp (c t : ℝ) :
    ‖psi m b Q q c t 0 - u (-c) (g m b q) t 0‖ ≤
      err b q + 2*g m b q*(1+|c|)*err b q*|t| := by
  let F := probe m b Q q c t
  have e : ‖F t-F 0‖ ≤ 2*g m b q*(1+|c|)*err b q*|t| := by
    simpa only [F,sub_zero,Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ => (probe_deriv h c t x).hasDerivWithinAt)
        (fun x _ => defect_le h c t x) (Set.mem_univ 0) (Set.mem_univ t)
  have hinit : F 0 = u (-c) (g m b q) t 0 := by
    simp [F, probe,psi,wave,dotProduct,Matrix.one_apply,Y,L,Fin.val_rev,R,f0 h]
  have he : ‖psi m b Q q c t 0 - F t‖ ≤ err b q := by
    rw [norm_sub_rev]
    simpa only [F,probe,u_end,v_end,zero_mul,one_mul,zero_add] using (psi_err h c t).1
  rw [← hinit]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F t) _).trans (add_le_add he e)

def curve (m : ℕ) (b Q q c τ : ℝ) := P m b Q (det m b q c) (τ/g m b q)
theorem curve_bound (c τ : ℝ) :
    |curve m b Q q c τ - profile c τ| ≤ 2*(1+2*(1+|c|)*|τ|)*err b q := by
  have hg := gp h
  have e := sq_error (x := psi m b Q q c (τ/g m b q) 0)
    (by rw [psi,wave_norm]; exact flow_bound _ (herm _ _ _ _) _ _ _)
    (u_bound (-c) (g m b q) (τ/g m b q) 0) (amp h c (τ/g m b q))
  rw [psi,wave_norm,u,norm_mul,norm_neg,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sn,angle,sub_zero,mul_div_cancel₀ _ hg.ne',abs_div,abs_of_pos hg,
    show freq (-c) = freq c by simp [freq]] at e
  exact e.trans (by apply le_of_eq; field_simp; ring)


def K := 2*(1+4*Real.pi)
theorem lobe_error {c τ : ℝ} (hτ : τ ∈ lobe c) :
    |curve m b Q q c τ - profile c τ| ≤ K * err b q := by
  have hc : |c| ≤ freq c := by
    apply (sq_le_sq₀ (abs_nonneg _) (freq_pos _).le).mp
    rw [sq_abs,freq_sq]; linarith
  have hh : (1+|c|) * |τ| ≤ 2*Real.pi := by
    rw [abs_of_nonneg hτ.1]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1+|c| ≤ 2*freq c by linarith [freq_one c]) hτ.1,
      mul_le_mul_of_nonneg_left hτ.2 (freq_pos c).le,mid_eq c]
  exact (curve_bound h c τ).trans (mul_le_mul_of_nonneg_right (by unfold K; linarith)
    (by unfold err; positivity))

omit h in
theorem curve_cont (m : ℕ) (b Q q c : ℝ) : Continuous (curve m b Q q c) := by
  have ht : Continuous (fun t => flow (H m b Q (det m b q c)) t 0 (R m)) :=
    continuous_iff_continuousAt.mpr fun t => (flow_deriv _ t _ _).continuousAt
  exact (ht.comp (continuous_id.div_const (g m b q))).norm.pow 2

omit h in
theorem peak_exists (m : ℕ) (b Q q c : ℝ) :
    ∃ τ ∈ lobe c, ∀ s ∈ lobe c, curve m b Q q c s ≤ curve m b Q q c τ := by
  exact isCompact_Icc.exists_isMaxOn ⟨_, mid_mem c⟩ (curve_cont m b Q q c).continuousOn


omit h in
theorem earliest (m : ℕ) (b Q q c : ℝ) :
    ∃ τ ∈ lobe c, (∀ s ∈ lobe c, curve m b Q q c s ≤ curve m b Q q c τ) ∧
      ∀ r ∈ lobe c, (∀ s ∈ lobe c, curve m b Q q c s ≤ curve m b Q q c r) → τ ≤ r := by
  obtain ⟨t,ht,hm⟩ := peak_exists m b Q q c
  let F := curve m b Q q c
  let S := lobe c ∩ {x | F x = F t}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (curve_cont m b Q q c) continuous_const)
  have hne : S.Nonempty := ⟨t,ht,rfl⟩
  obtain ⟨τ,hτ,hle⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
  refine ⟨τ,hτ.1,?_,?_⟩
  · intro s hs
    change F s ≤ F τ
    rw [show F τ = F t from hτ.2]
    exact hm s hs
  · intro r hr h
    exact hle (show r ∈ S from ⟨hr, le_antisymm (hm r hr) (h t ht)⟩)


theorem peak_bound {c τ : ℝ} (hτ : τ ∈ lobe c)
    (hmax : ∀ s ∈ lobe c, curve m b Q q c s ≤ curve m b Q q c τ) :
    |curve m b Q q c τ - height c| ≤ K * err b q ∧
    |τ - mid c| ≤ Real.pi/2 * Real.sqrt (2*K*err b q) := by
  have hm' := hmax _ (mid_mem c)
  have e := lobe_error h hτ
  have e' := lobe_error h (mid_mem c)
  rw [profile_top] at e'
  have he := abs_le.mp e
  have he' := abs_le.mp e'
  have hp : profile c τ ≤ height c := by
    apply sub_nonneg.mp
    rw [profile_loss]
    positivity
  constructor
  · apply abs_le.mpr
    constructor <;> linarith
  · have ht : height c - profile c τ ≤ 2*K*err b q := by linarith
    rw [profile_loss] at ht
    refine (separation hτ).trans ?_
    apply mul_le_mul_of_nonneg_left _ (half_pos Real.pi_pos).le
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (by unfold K err; positivity)]
    exact ht

end Bond
end



noncomputable section
open Filter Topology Set
namespace Bond

def root (m : ℕ) (Q : ℝ) : ℝ :=
  if h : 3 ≤ m ∧ 4 ≤ Q then Classical.choose (calibrate h.1 zero_lt_one h.2) else 0

theorem root_spec {m : ℕ} {Q b : ℝ} (hm : 3 ≤ m) (hb : 0 < b) (hQ : 4 ≤ Q) :
    Valid m b Q (root m Q) ∧ root m Q ≤ 2/Q := by
  rw [root,dif_pos (And.intro hm hQ)]
  obtain ⟨h,he⟩ := Classical.choose_spec (calibrate hm zero_lt_one hQ)
  exact ⟨⟨hm,hb,h.small,h.half,h.eqn⟩,he⟩

theorem geomScale {r : ℝ} (hr : 1 ≤ r) (m : ℕ) :
    r^m - 1 ≤ (m:ℝ)*(r-1)*r^m := by
  have hp : 0 < r := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have ht : (m:ℝ)*(r-1)*r^m ≤ (m:ℝ)*(r-1)*r^m*r := by
      have := sub_nonneg.mpr hr
      exact le_mul_of_one_le_right (by positivity) hr
    have hh : (r-1)*r^m ≤ (r-1)*r^m*r :=
      le_mul_of_one_le_right (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) hr
    linarith only [ih,ht,hh]

theorem powerScale {m : ℕ} {Q b q : ℝ} (h : Valid m b Q q) :
    |y m q * Q^m - 1| ≤ 2*q^2 := by
  have hp := h.small
  have hs := h.half
  have hb := big h
  have hq1 : q ≤ 1 := by linarith
  have hm : (m:ℝ)*q^m ≤ 1 := by
    suffices hh : ∀ k : ℕ, ((k:ℝ)+1)*q^k ≤ 1 by
      linarith [hh m,pow_pos hp m]
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      have hv : q^k ≤ 1 := pow_le_one₀ hp.le hq1
      nlinarith only [ih,hv,mul_le_mul_of_nonneg_left hs
        (show 0 ≤ ((k:ℝ)+1+1)*q^k by positivity)]
  have hy := ybounds m hp hs
  have ha : (m:ℝ)*(Q*q-1) ≤ q^2 := by
    rw [h.eqn,field,add_mul,inv_mul_cancel₀ hp.ne',add_comm,add_sub_cancel_right,pow_succ]
    have hh := mul_le_one₀ hm hy.1.le (hy.2.trans (pow_le_one₀ hp.le hq1))
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg q)]
  have he := (geomScale hb m).trans (mul_le_mul_of_nonneg_right ha
    (pow_nonneg (zero_le_one.trans hb) _))
  have ht : (Q*q)^m ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show q^2 ≤ 1/4 by nlinarith)
      (pow_nonneg (zero_le_one.trans hb) m)]
  have hQ : 0 < Q := pos_of_mul_pos_left (zero_lt_one.trans_le hb) hp.le
  apply abs_le.mpr
  constructor
  · have hd : den m q ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hd' : 0 < den m q := by linarith [(dlow m hp hs).2]
    have hh : q^m*(1-q^2) ≤ y m q := by
      rw [y,le_div_iff₀ hd']
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) (by nlinarith)) hd
    have hl := one_le_pow₀ hb (n := m)
    rw [mul_pow] at hl
    nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1-q^2 by nlinarith),
      mul_le_mul_of_nonneg_right hh (pow_pos hQ m).le,sq_nonneg q]
  · have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg q)
    rw [mul_pow] at hh he
    nlinarith only [hh,he,mul_le_mul_of_nonneg_right hy.2 (pow_pos hQ m).le]

theorem shift {m : ℕ} {Q b q : ℝ} (h : Valid m b Q q) :
    (x m q - 1/Q)*Q^m = -(q^(m+1)*(y m q*Q^m)*(1-q/Q)) := by
  have hp := h.small
  have hQ : 0 < Q := pos_of_mul_pos_left (zero_lt_one.trans_le (big h)) hp.le
  have he : Q*q=1+q^(m+1)*y m q*q := by rw [h.eqn,field,add_mul,inv_mul_cancel₀ hp.ne']
  unfold x
  rw [sub_mul,sub_mul]
  have hh : q-1/Q = q^(m+1)*y m q*(q/Q) := by
    field_simp
    linarith
  linear_combination Q^m * hh

variable {M : ℝ → ℕ}
def r (M : ℝ → ℕ) (Q : ℝ) := root (M Q) Q
def gain (M : ℝ → ℕ) (Q : ℝ) := y (M Q) (r M Q)*Q^(M Q)
variable (hm : ∀ Q, 3 ≤ M Q)
include hm

theorem r_zero : Tendsto (r M) atTop (𝓝 0) := by
  have h2 : Tendsto (fun Q : ℝ => 2/Q) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2:ℝ))).mul
      (tendsto_inv_atTop_zero : Tendsto (fun Q : ℝ => Q⁻¹) atTop (𝓝 0))
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
    exact (root_spec (hm Q) zero_lt_one hQ).1.small.le
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
    exact (root_spec (hm Q) zero_lt_one hQ).2

theorem gain_one : Tendsto (gain M) atTop (𝓝 1) := by
  have he : Tendsto (fun Q => 2*(r M Q)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul ((r_zero hm).pow 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun Q => norm_nonneg _) ?_ he
  filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
  rw [Real.norm_eq_abs]
  exact powerScale (root_spec (hm Q) zero_lt_one hQ).1

theorem shift_zero :
    Tendsto (fun Q => (x (M Q) (r M Q) - 1/Q)*Q^(M Q)) atTop (𝓝 0) := by
  have ht : Tendsto (fun Q => (r M Q)^(M Q+1)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (r_zero hm)
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      exact (pow_pos (root_spec (hm Q) zero_lt_one hQ).1.small _).le
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      have h := (root_spec (hm Q) zero_lt_one hQ).1
      exact pow_le_of_le_one h.small.le (by unfold r; linarith [h.half]) (by omega)
  have he := ((ht.mul (gain_one hm)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((r_zero hm).mul (tendsto_inv_atTop_zero : Tendsto (fun Q : ℝ => Q⁻¹) atTop (𝓝 0))))).neg
  simp only [zero_mul,neg_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
  simp only [← div_eq_mul_inv]
  exact (shift (root_spec (hm Q) zero_lt_one hQ).1).symm
end Bond
end

noncomputable section
open Filter Topology Set
namespace Bond
def cval (m : ℕ) (b Q d : ℝ) :=
  (d-offset m b (root m Q))/(2*g m b (root m Q))

def success (M : ℝ → ℕ) (b d : ℝ → ℝ) :=
  ∃ t : ℝ → ℝ, (∀ᶠ Q in atTop, 0 ≤ t Q) ∧
    Tendsto (fun Q => P (M Q) (b Q) Q (d Q) (t Q)) atTop (𝓝 1)

def C (M : ℝ → ℕ) (b d : ℝ → ℝ) (Q : ℝ) := cval (M Q) (b Q) Q (d Q)
def first (m : ℕ) (b Q q c : ℝ) := Classical.choose (earliest m b Q q c)
def peak (M : ℝ → ℕ) (b d : ℝ → ℝ) (Q : ℝ) :=
  first (M Q) (b Q) Q (r M Q) (C M b d Q)
def peakTime (M : ℝ → ℕ) (b d : ℝ → ℝ) (Q : ℝ) :=
  peak M b d Q / g (M Q) (b Q) (r M Q)

theorem det_id {m : ℕ} {b Q : ℝ} (h : Valid m b Q (root m Q)) (d : ℝ) :
    det m b (root m Q) (cval m b Q d) = d := by
  have hg := gp h
  unfold det cval
  field_simp
  ring

theorem zeroHeight {c : ℝ → ℝ}
    (hc : Tendsto (fun Q => height (c Q)) atTop (𝓝 1)) :
    Tendsto c atTop (𝓝 0) := by
  have hh : Tendsto (fun Q => (c Q)^2) atTop (𝓝 0) := by
    simpa [height] using (hc.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1:ℝ)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using hh.sqrt

theorem compare {a b E : ℝ → ℝ} {l : ℝ}
    (he : Tendsto E atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 l))
    (ha : ∀ᶠ Q in atTop, |a Q-b Q| ≤ E Q) : Tendsto a atTop (𝓝 l) := by
  have ht : Tendsto (fun Q => a Q-b Q) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun Q => norm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using ha) he
  simpa using ht.add hb

variable {M : ℝ → ℕ} {b : ℝ → ℝ} (hm : ∀ Q, 3 ≤ M Q)
  (hb : ∀ Q, 0 < b Q) (hs : Tendsto (fun Q => b Q / Q) atTop (𝓝 0))

include hm hb hs
theorem err_zero : Tendsto (fun Q => err (b Q) (r M Q)) atTop (𝓝 0) := by
  have ht : Tendsto (fun Q => b Q*r M Q) atTop (𝓝 0) := by
    have he : Tendsto (fun Q => 2*(b Q / Q)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ))).mul hs
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      exact (mul_pos (hb Q) (root_spec (hm Q) (hb Q) hQ).1.small).le
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      exact (mul_le_mul_of_nonneg_left (root_spec (hm Q) (hb Q) hQ).2 (hb Q).le).trans
        (le_of_eq (by ring))
  have hu := (tendsto_const_nhds (x := (16:ℝ))).mul (((r_zero hm).add ht).pow 2)
  simp only [add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  exact hu.congr' (Eventually.of_forall fun Q => by unfold err; ring)

theorem peak_law (d : ℝ → ℝ) {a : ℝ} (hc : Tendsto (C M b d) atTop (𝓝 a)) :
    Tendsto (fun Q => P (M Q) (b Q) Q (d Q) (peakTime M b d Q)) atTop (𝓝 (height a)) ∧
    Tendsto (fun Q => peakTime M b d Q * b Q / Q^(M Q)) atTop (𝓝 (mid a)) := by
  have he := err_zero hm hb hs
  have hK : Tendsto (fun Q => K*err (b Q) (r M Q)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul he
  have hT : Tendsto (fun Q => Real.pi/2*Real.sqrt (2*K*err (b Q) (r M Q))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi/2)).mul
      (((tendsto_const_nhds (x := 2*K)).mul he).sqrt)
  have hf : Tendsto (fun Q => freq (C M b d Q)) atTop (𝓝 (freq a)) :=
    (tendsto_const_nhds.add (hc.pow 2)).sqrt
  have hmid : Tendsto (fun Q => mid (C M b d Q)) atTop (𝓝 (mid a)) :=
    tendsto_const_nhds.div hf (freq_pos a).ne'
  have hh : Tendsto (fun Q => height (C M b d Q)) atTop (𝓝 (height a)) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (hc.pow 2)) (by positivity)
  have hh' (Q : ℝ) (hQ : 4 ≤ Q) :=
    peak_bound (root_spec (hm Q) (hb Q) hQ).1
      (Classical.choose_spec (earliest (M Q) (b Q) Q (r M Q) (C M b d Q))).1
      (Classical.choose_spec (earliest (M Q) (b Q) Q (r M Q) (C M b d Q))).2.1
  constructor
  · apply compare hK hh
    filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
    have e := (hh' Q hQ).1
    change |P (M Q) (b Q) Q (det (M Q) (b Q) (root (M Q) Q) (cval (M Q) (b Q) Q (d Q)))
        (peakTime M b d Q) - height (C M b d Q)| ≤ K * err (b Q) (r M Q) at e
    rw [det_id (root_spec (hm Q) (hb Q) hQ).1] at e
    exact e
  · have ht : Tendsto (peak M b d) atTop (𝓝 (mid a)) := by
      apply compare hT hmid
      filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      exact (hh' Q hQ).2
    have hz := ht.div (gain_one hm) one_ne_zero
    rw [div_one] at hz
    apply hz.congr'
    filter_upwards with Q
    have hne := (hb Q).ne'
    rw [Pi.div_apply]
    unfold peakTime gain g
    rw [div_mul_eq_mul_div, mul_comm (peak M b d Q),mul_div_mul_left _ _ hne]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem exact_iff (d : ℝ → ℝ) :
    success M b d ↔ Tendsto (C M b d) atTop (𝓝 0) := by
  constructor
  · rintro ⟨t,_,ht⟩
    apply zeroHeight
    have he := ht.sub ((tendsto_const_nhds (x := (2:ℝ))).mul (err_zero hm hb hs))
    rw [mul_zero,sub_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      have h := (root_spec (hm Q) (hb Q) hQ).1
      have hh := cap h (cval (M Q) (b Q) Q (d Q)) (t Q)
      rw [det_id h] at hh
      exact sub_le_iff_le_add.mpr hh
    · filter_upwards with Q
      exact (div_le_iff₀ (show 0 < 1+(C M b d Q)^2 by positivity)).mpr (by nlinarith)
  · intro hc
    refine ⟨peakTime M b d,?_,?_⟩
    · filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
      exact div_nonneg (Classical.choose_spec
        (earliest (M Q) (b Q) Q (r M Q) (C M b d Q))).1.1
        (gp (root_spec (hm Q) (hb Q) hQ).1).le
    · simpa [height] using (peak_law hm hb hs d hc).1

omit hb hs in
theorem fixed_calibration {β : ℝ} (hβ : 0 < β) (d : ℝ → ℝ) {a : ℝ} :
    Tendsto (C M (fun _ => β) d) atTop (𝓝 a) ↔
    Tendsto (fun Q => (d Q-(1-β^2)/Q)*Q^(M Q)) atTop (𝓝 (2*β*a)) := by
  have hw := (tendsto_const_nhds (x := 1-β^2)).mul (shift_zero hm)
  rw [mul_zero] at hw
  have hg := (tendsto_const_nhds (x := 2*β)).mul (gain_one hm)
  rw [mul_one] at hg
  have e (Q : ℝ) (hQ : 4 ≤ Q) :
      (d Q-(1-β^2)/Q)*Q^(M Q) = 2*β*gain M Q*C M (fun _ => β) d Q +
        (1-β^2)*((x (M Q) (r M Q) - 1/Q)*Q^(M Q)) := by
    have h := (root_spec (hm Q) hβ hQ).1
    have he := det_id h (d Q)
    unfold det offset g at he
    unfold gain C r
    linear_combination -(Q^(M Q)) * he
  constructor
  · intro hc
    have hh := (hg.mul hc).add hw
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
    exact (e Q hQ).symm
  · intro hd
    have hn : 2*β ≠ 0 := by positivity
    have hh := (hd.sub hw).div hg hn
    rw [sub_zero,mul_div_cancel_left₀ _ hn] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (4:ℝ)] with Q hQ
    simp only [Pi.div_apply]
    rw [e Q hQ,add_sub_cancel_right,mul_div_cancel_left₀]
    have h := (root_spec (hm Q) hβ hQ).1
    have hy : 0 < y (M Q) (r M Q) := (ybounds _ h.small h.half).1
    have hQ' : 0 < Q := by linarith
    unfold gain
    positivity

omit hm hb hs in
theorem fixed_small (β : ℝ) : Tendsto (fun Q : ℝ => β/Q) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := β)).mul
    (tendsto_inv_atTop_zero : Tendsto (fun Q : ℝ => Q⁻¹) atTop (𝓝 0))

omit hb hs in
theorem threshold {β : ℝ} (hβ : 0 < β) (d : ℝ → ℝ) :
    success M (fun _ => β) d ↔
      Tendsto (fun Q => (d Q-(1-β^2)/Q)*Q^(M Q)) atTop (𝓝 0) := by
  rw [exact_iff hm (fun _ => hβ) (fixed_small β),fixed_calibration hm hβ,mul_zero]

omit hb hs in
theorem first_peak {β : ℝ} (hβ : 0 < β) (d : ℝ → ℝ) {a : ℝ}
    (hd : Tendsto (fun Q => (d Q-(1-β^2)/Q)*Q^(M Q)) atTop (𝓝 (2*β*a))) :
    Tendsto (fun Q => P (M Q) β Q (d Q) (peakTime M (fun _ => β) d Q)) atTop
      (𝓝 (1/(1+a^2))) ∧
    Tendsto (fun Q => peakTime M (fun _ => β) d Q * β / Q^(M Q)) atTop
      (𝓝 ((Real.pi/2)/Real.sqrt (1+a^2))) :=
  peak_law hm (fun _ => hβ) (fixed_small β) d ((fixed_calibration hm hβ d).mpr hd)
end Bond
end
