import FiveFields.Cusp

-- RowsCurv
noncomputable section
open Real Set
namespace Five

def shifted (k b a : ℝ) := tanh (k*a+b)
def sd (k b a : ℝ) := k*D (k*a+b)
def sdd (k b a : ℝ) := -2*k^2*phi (k*a+b)
lemma shifted_d (k b a : ℝ) : HasDerivAt (shifted k b) (sd k b a) a := by
  convert (dT (k*a+b)).comp a (((hasDerivAt_id' a).const_mul k).add_const b) using 1
  unfold sd
  ring
lemma sd_d (k b a : ℝ) : HasDerivAt (sd k b) (sdd k b a) a := by
  convert ((dD (k*a+b)).comp a (((hasDerivAt_id' a).const_mul k).add_const b)).const_mul k using 1
  unfold sdd
  ring

def PS (f : ℝ → ℝ → ℝ → ℝ) (b a : ℝ) :=
   f (-1) b a + f 0 b a + f 1 b a + f 2 b a + f 3 b a
def ZS (f : ℝ → ℝ → ℝ → ℝ) (y a : ℝ) :=
   f 0 (-y) a + f 1 (-y) a + f 2 (-y) a + f 3 (-y) a + f 4 (-y) a
def VS (f : ℝ → ℝ → ℝ → ℝ) (a : ℝ) := f 4 (-36/100) a + f 1 (36/100) a
lemma psd {f g : ℝ → ℝ → ℝ → ℝ} (df : ∀ k b a, HasDerivAt (f k b) (g k b a) a)
    (b a : ℝ) : HasDerivAt (PS f b) (PS g b a) a :=
  ((((df (-1) b a).add (df 0 b a)).add (df 1 b a)).add (df 2 b a)).add (df 3 b a)
lemma zsd {f g : ℝ → ℝ → ℝ → ℝ} (df : ∀ k b a, HasDerivAt (f k b) (g k b a) a)
    (b a : ℝ) : HasDerivAt (ZS f b) (ZS g b a) a :=
  ((((df 0 (-b) a).add (df 1 (-b) a)).add (df 2 (-b) a)).add (df 3 (-b) a)).add (df 4 (-b) a)
lemma vsd {f g : ℝ → ℝ → ℝ → ℝ} (df : ∀ k b a, HasDerivAt (f k b) (g k b a) a)
    (a : ℝ) : HasDerivAt (VS f) (VS g a) a :=
  (df 4 _ a).add (df 1 _ a)

lemma PS_eq (a b : ℝ) : S a (a+b) = PS shifted b a := by
  unfold PS shifted S sum5
  rw [show a+b-2*a = -1*a+b by ring,show a+b-a = 0*a+b by ring,
    show a+b+a = 2*a+b by ring,show a+b+2*a = 3*a+b by ring,one_mul]
lemma ZS_eq (a y : ℝ) : ZZ a y = ZS shifted y a := by
  unfold ZZ ZS shifted S sum5
  rw [show 2*a-y-2*a = 0*a+ -y by ring,show 2*a-y-a = 1*a+ -y by ring,
    show 2*a-y+a = 3*a+ -y by ring,show 2*a-y+2*a = 4*a+ -y by ring,sub_eq_add_neg]

lemma D124 {x : ℝ} (hx : 124/100 ≤ x) : D x ≤ 29/100 := by
  have h := (T_grid (n := 124) (l := 8450000000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D296 {x : ℝ} (hx : 296/100 ≤ x) : D x ≤ 11/1000 := by
  have h := (T_grid (n := 296) (l := 9945000000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D468 {x : ℝ} (hx : 468/100 ≤ x) : D x ≤ 4/10000 := by
  have h := (T_grid (n := 468) (l := 9998000000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D_even (x : ℝ) : D (-x) = D x := by simp [D,tanh_neg]

lemma PS_bound {a b : ℝ} (h : 172/100 ≤ a) (l : -(48/100) ≤ b) (r : b ≤ 48/100) :
    -(3/10) ≤ PS sd b a ∧ PS sd b a ≤ 32/100 ∧
    -(68/100) ≤ PS sdd b a ∧ PS sdd b a ≤ 6/10 := by
  have hp := D124 (show 124/100 ≤ a+b by linarith)
  have hn := D124 (show 124/100 ≤ a-b by linarith)
  have h2 := D296 (show 296/100 ≤ 2*a+b by linarith)
  have h3 := D468 (show 468/100 ≤ 3*a+b by linarith)
  unfold PS sd sdd
  simp only [one_mul,neg_one_mul,show -a+b = -(a-b) by ring,D_even,phi_neg]
  have g1 := phi_pos (show 0 < a+b by linarith)
  have g2 := phi_pos (show 0 < 2*a+b by linarith)
  have g3 := phi_pos (show 0 < 3*a+b by linarith)
  have gn := phi_pos (show 0 < a-b by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith [phi_lt_D (a+b),phi_lt_D (2*a+b),phi_lt_D (3*a+b),phi_lt_D (a-b)]

lemma ZS_bound {a y : ℝ} (h : 172/100 ≤ a) (hy : y ≤ 36/100) :
    ZS sd y a ≤ 33/100 ∧ ZS sdd y a ≤ 0 := by
  have p := D124 (show 124/100 ≤ a+ -y by linarith)
  have q := D296 (show 296/100 ≤ 2*a+ -y by linarith)
  have r := D468 (show 468/100 ≤ 3*a+ -y by linarith)
  have s := D4 (show 640/100 ≤ 4*a+ -y by linarith)
  unfold ZS sd sdd
  simp only [one_mul]
  constructor
  · linarith
  · linarith [phi_pos (show 0 < a+ -y by linarith),phi_pos (show 0 < 2*a+ -y by linarith),
      phi_pos (show 0 < 3*a+ -y by linarith),phi_pos (show 0 < 4*a+ -y by linarith)]

lemma VS_bound {a : ℝ} (h : 172/100 ≤ a) : VS sd a ≤ 3/10 ∧ VS sdd a ≤ 0 := by
  have p := D124 (show 124/100 ≤ a+36/100 by linarith)
  have q := D4 (show 640/100 ≤ 4*a+ -36/100 by linarith)
  unfold VS sd sdd
  simp only [one_mul]
  constructor
  · linarith
  · linarith [phi_pos (show 0 < a+36/100 by linarith),phi_pos (show 0 < 4*a+ -36/100 by linarith)]

end Five

end

-- RowD
noncomputable section
open Real Set
namespace Five

lemma productD {f g h : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (h x) x) (k b : ℝ) :
    (∀ x, HasDerivAt (fun z => (k*z-b)*f z) (k*f x+(k*x-b)*g x) x) ∧
    (∀ x, HasDerivAt (fun z => k*f z+(k*z-b)*g z) (2*k*g x+(k*x-b)*h x) x) := by
  constructor
  · intro x
    convert ((((hasDerivAt_id' x).const_mul k).sub_const b).mul (df x)) using 1
    ring
  intro x
  convert ((df x).const_mul k).add ((((hasDerivAt_id' x).const_mul k).sub_const b).mul (dg x)) using 1
  ring

lemma BB_a {y : ℝ} (hy : y ∈ Icc (0:ℝ) (36/100)) :
    Curved (fun a => BB a y) 7 (172/100) (250/100) := by
  obtain ⟨g,h⟩ := productD (zsd shifted_d y) (zsd sd_d y) 1 (48/100)
  obtain ⟨i,j⟩ := productD (psd shifted_d (-48/100)) (psd sd_d (-48/100)) 2 y
  have e : (fun a => BB a y) = fun a =>
      (1*a-48/100)*ZS shifted y a - (2*a-y)*PS shifted (-48/100) a := by
    funext a
    rw [BB,PP,ZS_eq,sub_eq_add_neg a,← neg_div,PS_eq,one_mul,sub_eq_add_neg a,neg_div]
  rw [e]
  refine ⟨_,_,fun a => (g a).sub (i a),fun a => (h a).sub (j a),?_⟩
  rintro a ⟨al,au⟩
  obtain ⟨yl,yu⟩ := hy
  obtain ⟨p,_,q,_⟩ := PS_bound (b := -48/100) al (by norm_num) (by norm_num)
  obtain ⟨s,t⟩ := ZS_bound al yu
  have u := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a-48/100 by linarith) t
  have v := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*a-y by linarith)
  linarith

lemma CC_a : Curved CC 7 (172/100) (250/100) := by
  obtain ⟨g,h⟩ := productD (vsd shifted_d) (vsd sd_d) 1 (48/100)
  obtain ⟨i,j⟩ := productD (psd shifted_d (-48/100)) (psd sd_d (-48/100)) 1 0
  have e : CC = fun a => (1*a-48/100)*VS shifted a - (1*a-0)*PS shifted (-48/100) a := by
    funext a
    unfold CC VV PP VS shifted
    rw [one_mul,sub_zero,sub_eq_add_neg a,← neg_div,PS_eq]
    simp only [sub_eq_add_neg,neg_div,shifted]
    rfl
  rw [e]
  refine ⟨_,_,fun a => (g a).sub (i a),fun a => (h a).sub (j a),?_⟩
  rintro a ⟨al,au⟩
  obtain ⟨p,_,q,_⟩ := PS_bound (b := -48/100) al (by norm_num) (by norm_num)
  obtain ⟨s,t⟩ := VS_bound al
  have u := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a-48/100 by linarith) t
  have v := mul_le_mul_of_nonneg_left q (show 0 ≤ a by linarith)
  linarith

lemma UU_a : Curved UU 7 (172/100) (250/100) := by
  obtain ⟨g,h⟩ := productD (psd shifted_d (34/100)) (psd sd_d (34/100)) 1 0
  have e : UU = fun a => (1*a-0)*PS shifted (34/100) a - 2*(a+34/100) := by
    funext a
    rw [UU,PS_eq,one_mul,sub_zero]
  rw [e]
  refine ⟨_,_,fun a => (g a).sub (((hasDerivAt_id' a).add_const (34/100)).const_mul 2),
    fun a => (h a).sub_const (2*1),?_⟩
  rintro a ⟨al,au⟩
  obtain ⟨_,p,_,q⟩ := PS_bound (b := 34/100) al (by norm_num) (by norm_num)
  have v := mul_le_mul_of_nonneg_left q (show 0 ≤ a by linarith)
  linarith

lemma BB_y {a : ℝ} (ha : a ∈ Icc (172/100:ℝ) (250/100)) :
    Curved (BB a) 2 0 (36/100) := by
  have g (y : ℝ) : HasDerivAt (BB a) (-(a-48/100)*G a (2*a-y)+PP a) y := by
    convert (((dS a (2*a-y)).comp y ((hasDerivAt_id' y).const_sub (2*a))).const_mul (a-48/100)).sub
      (((hasDerivAt_id' y).const_sub (2*a)).mul_const (PP a)) using 1
    ring
  have h (y : ℝ) : HasDerivAt (fun z => -(a-48/100)*G a (2*a-z)+PP a)
      (-2*(a-48/100)*HJ a y) y := by
    convert ((((dG a (2*a-y)).comp y ((hasDerivAt_id' y).const_sub (2*a))).const_mul
      (-(a-48/100))).add_const (PP a)) using 1
    rw [J_eq]
    ring
  refine ⟨_,_,g,h,?_⟩
  obtain ⟨al,au⟩ := ha
  rintro y ⟨yl,yu⟩
  have t : -(2/5) ≤ HJ a y := by
    unfold HJ
    linarith [neg_phi_lower (-y),phi_pos (show 0 < a-y by linarith),
      phi_pos (show 0 < 2*a-y by linarith),phi_pos (show 0 < 3*a-y by linarith),
      phi_pos (show 0 < 4*a-y by linarith)]
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ a-48/100 by linarith)]
end Five



end

-- ContinuousRows
noncomputable section
open Real Set
namespace Five

lemma at_row {i e : ℕ} (hi : 172 ≤ i) (hu : i ≤ 250) (he : checkRow i e = true)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) (36/100)) :
    (e:ℝ)/1000000 - 9/10000 ≤ BB (i/100) y ∧ (e:ℝ)/1000000 ≤ CC (i/100) ∧
      (e:ℝ)/1000000 ≤ UU (i/100) := by
  have ha : 48 ≤ i := by omega
  have hia : (i:ℝ)/100 ∈ Icc (172/100:ℝ) (250/100) := by
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num),
      div_le_div_of_nonneg_right (by exact_mod_cast hu) (by norm_num)⟩
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨uu,cc⟩,bb⟩ := he
  refine ⟨?_,(C_node ha cc).le,(U_node ha uu).le⟩
  have g : ∀ j : ℕ, j ∈ [0,6,12,18,24,30,36] → (e:ℝ)/1000000 ≤ BB (i/100) (j/100) := by
    intro j hj
    have h := of_decide_eq_true (List.all_eq_true.mp bb j hj)
    exact (B_node ha (by simp at hj; omega) h).le
  have h := mesh_bound (f := BB (i/100)) (b := 2)
    (by norm_num) 6 0 36 [6,12,18,24,30,36] (by simp [Mesh]) (by simp)
    (by have k := BB_y hia; norm_num at k ⊢; exact k)
    (by intro j hj; simp at hj; omega) g
    (x := y) (by norm_num at hy ⊢; exact hy)
  linarith

lemma row_interpolation {f : ℝ → ℝ} (hc : Curved f 7 (172/100) (250/100))
    (g : ∀ i e : ℕ, 172 ≤ i → i ≤ 250 → checkRow i e = true →
      (e:ℝ)/1000000 - 9/10000 ≤ f (i/100))
    {a : ℝ} (ha : a ∈ Icc (172/100:ℝ) (250/100)) : 0 < f a := by
  obtain ⟨al,au⟩ := ha
  rcases le_total a (180/100) with l|l
  · have h : ∀ i : ℕ, i ∈ [172,176,180] → (2500:ℝ)/1000000 - 9/10000 ≤ f (i/100) := by
      intro i hi
      rcases List.mem_cons.mp hi with h|h
      · subst i
        simpa only [Nat.cast_ofNat] using (g 172 2500 (by decide) (by decide)
          (List.all_eq_true.mp B_table.1 172 (by simp)))
      rcases List.mem_cons.mp h with h|h
      · subst i
        simpa only [Nat.cast_ofNat] using (g 176 2500 (by decide) (by decide)
          (List.all_eq_true.mp B_table.1 176 (by simp)))
      simp at h
      subst i
      have k := g 180 18000 (by decide) (by decide) (List.all_eq_true.mp B_table.2 180 (by simp))
      push_cast at k
      linarith
    have r := mesh_bound (f := f) (b := 7) (by norm_num) 4 172 180 [176,180]
      (by simp [Mesh]) (by simp) (subrange hc (by norm_num) (by norm_num))
      (by intro i hi; simp at hi; omega) h (x := a)
      (by simp only [Nat.cast_ofNat]; exact ⟨al,l⟩)
    linarith
  have h : ∀ i : ℕ, i ∈ [180,190,200,210,220,230,240,250] →
      (18000:ℝ)/1000000 - 9/10000 ≤ f (i/100) := by
    intro i hi
    have k := g i 18000 (by simp at hi; omega) (by simp at hi; omega)
      (List.all_eq_true.mp B_table.2 i hi)
    simpa only [Nat.cast_ofNat] using k
  have r := mesh_bound (f := f) (b := 7) (by norm_num) 10 180 250 [190,200,210,220,230,240,250]
    (by simp [Mesh]) (by simp) (subrange hc (by norm_num) (by norm_num))
    (by intro i hi; simp at hi; omega) h (x := a)
    (by simp only [Nat.cast_ofNat]; exact ⟨l,au⟩)
  linarith

theorem comparison_rows {a : ℝ} (ha : a ∈ Icc (172/100:ℝ) (250/100)) :
    0 < UU a ∧ 0 < CC a ∧ ∀ y ∈ Icc (0:ℝ) (36/100), 0 < BB a y := by
  have z : (0:ℝ) ∈ Icc (0:ℝ) (36/100) := by norm_num
  refine ⟨row_interpolation UU_a ?_ ha,row_interpolation CC_a ?_ ha,?_⟩
  · intro i e hi hu h
    linarith only [(at_row hi hu h z).2.2]
  · intro i e hi hu h
    linarith only [(at_row hi hu h z).2.1]
  intro y hy
  exact row_interpolation (BB_a hy) (fun _ _ hi hu h => (at_row hi hu h hy).1) ha

end Five

end

-- Witness
noncomputable section
open Set Real
namespace Five

lemma t_large {x : ℝ} (hx : 250/100 ≤ x) : 98/100 < tanh x := by
  have h := (T_grid (n := 250) (l := 9850000000) (u := M) (by decide +kernel)).1
  norm_num [M] at h
  apply lt_of_lt_of_le _ (incT.monotone hx)
  norm_num
  linarith

lemma v_eq (a : ℝ) : V a (a-36/100) = VV a := by
  rw [V,VV,show a-36/100+3*a = 4*a-36/100 by ring,
    show a-36/100-2*a = -(a+36/100) by ring,tanh_neg,sub_neg_eq_add]

lemma large_p {a : ℝ} (h : 250/100 ≤ a) : a*R a (a-48/100) < V a a := by
  have hl := (T_grid (n := 48) (l := 4400000000) (u := M) (by decide +kernel)).1
  norm_num [M] at hl
  have hs : S a (a-48/100) < 156/100 := by
    unfold S sum5
    rw [show a-48/100-2*a = -(a+48/100) by ring,show a-48/100-a = -(48/100) by ring,
      tanh_neg,tanh_neg]
    have z := incT (show a-48/100 < a+48/100 by linarith)
    have e : 44/100 ≤ tanh (48/100) := by norm_num; exact hl
    linarith [smallT (a-48/100+a),smallT (a-48/100+2*a)]
  have hv : 196/100 < V a a := by
    rw [V,show a-2*a = -a by ring,tanh_neg]
    linarith [t_large h,t_large (show 250/100 ≤ a+3*a by linarith)]
  rw [R,← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < a-48/100)]
  linarith [mul_lt_mul_of_pos_left hs (show 0 < a by linarith),
    mul_lt_mul_of_pos_right hv (show 0 < a-48/100 by linarith)]

lemma large_u {a : ℝ} (h : 250/100 ≤ a) : 0 < UU a := by
  have ht := (T_grid (n := 34) (l := 3260000000) (u := M) (by decide +kernel)).1
  have hn := (T_grid (n := 284) (l := 9900000000) (u := M) (by decide +kernel)).1
  norm_num [M] at ht hn
  have g : 229/100 < S a (a+34/100) := by
    unfold S sum5
    rw [show a+34/100-2*a = -(a-34/100) by ring,show a+34/100-a = 34/100 by ring,tanh_neg]
    have p : 326/1000 ≤ tanh (34/100) := by norm_num; exact ht
    have q : 99/100 ≤ tanh (a+34/100) :=
      hn.trans (incT.monotone (by linarith))
    linarith [smallT (a-34/100),q.trans (incT.monotone
      (show a+34/100 ≤ a+34/100+a by linarith)),q.trans (incT.monotone
      (show a+34/100 ≤ a+34/100+2*a by linarith))]
  unfold UU
  linarith [mul_lt_mul_of_pos_left g (show 0 < a by linarith)]

lemma witnesses {a : ℝ} (h : 172/100 ≤ a) :
    2 < a*R a (a+34/100) ∧ a*R a (a-48/100) < V a (a-36/100) := by
  have ha : 0 < a := by linarith
  have hu : 0 < UU a := by
    rcases le_total a (250/100) with l|l
    · exact (comparison_rows ⟨h,l⟩).1
    exact large_u l
  constructor
  · unfold UU at hu
    rw [R,← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < a+34/100)]
    linarith
  rcases le_total a (250/100) with l|l
  · have e := (comparison_rows ⟨h,l⟩).2.1
    unfold CC PP at e
    rw [R,← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < a-48/100),v_eq]
    linarith
  exact (large_p l).trans (V_anti ha (show 0 ≤ a-36/100 by linarith) ha.le (by linarith))

theorem outer_lower {a b : ℝ} (ha : 172/100 ≤ a)
    (h : ∀ z ∈ Icc (a/2) a, b ≤ R a z) {x : ℝ} (hx : x ∈ Icc (3*a/2) (2*a)) :
    b < R a x := by
  have ap : 0 < a := by linarith
  obtain ⟨xl,xu⟩ := hx
  have t := h (a-48/100) ⟨by linarith,by linarith⟩
  have u := mul_le_mul_of_nonneg_left t ap.le
  have step (l : a*R a (a-48/100) < V a (x-a)) : b < R a x := by
    simpa using compare_lower ap (show 0 < x-a by linarith)
      (h (x-a) ⟨by linarith,by linarith⟩) (u.trans_lt l)
  rcases le_total (x-a) (a-36/100) with k|k
  · exact step ((witnesses ha).2.trans_le
      ((V_anti ap).antitoneOn (show 0 ≤ x-a by linarith) (show 0 ≤ a-36/100 by linarith) k))
  rcases le_total (250/100) a with l|l
  · exact step ((large_p l).trans_le
      ((V_anti ap).antitoneOn (show 0 ≤ x-a by linarith) ap.le (by linarith)))
  have p := (comparison_rows ⟨ha,l⟩).2.2 (2*a-x) ⟨by linarith,by linarith⟩
  rw [BB,ZZ,PP,sub_sub_cancel] at p
  apply lt_of_le_of_lt t
  rw [R,R,div_lt_div_iff₀ (by linarith : 0 < a-48/100) (by linarith : 0 < x)]
  linarith

end Five

end

-- Pattern
open Real Set
noncomputable section
namespace Five

lemma halfR {a : ℝ} (ha : 0 < a) : a*R a (a/2) = 2*tanh (5*a/2) := by
  unfold R S sum5
  rw [show a/2-2*a = -(a/2+a) by ring,show a/2-a = -(a/2) by ring,
    show a/2+2*a = 5*a/2 by ring,tanh_neg,tanh_neg]
  field_simp
  ring

lemma left_side {a : ℝ} (ha : 172/100 ≤ a) : R a (a-48/100) < R a (a/2) := by
  have ap : 0 < a := by linarith
  have m : StrictAntiOn (V a) (Ici (-a/2)) := by
    have aux (z : ℝ) : HasDerivAt (V a) (D (z+3*a) - D (z-2*a)) z := by
      simpa only [mul_one,Function.comp_def] using
        ((dT (z+3*a)).comp z ((hasDerivAt_id' z).add_const (3*a))).sub
          ((dT (z-2*a)).comp z ((hasDerivAt_id' z).sub_const (2*a)))
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (continuous_iff_continuousAt.mpr fun z => (aux z).continuousAt).continuousOn
    intro z hz
    rw [interior_Ici,mem_Ioi] at hz
    rw [(aux z).deriv,sub_neg]
    apply D_order
    rw [abs_of_pos (by linarith : 0 < z+3*a),abs_lt]
    constructor <;> linarith
  have k := m (le_refl (-a/2)) (show -a/2 ≤ a-36/100 by linarith) (by linarith)
  have h := (witnesses ha).2.trans k
  rw [V,show -a/2+3*a=5*a/2 by ring,show -a/2-2*a= -(5*a/2) by ring,tanh_neg] at h
  apply lt_of_mul_lt_mul_left _ ap.le
  rw [halfR ap]
  linarith

lemma midR {a : ℝ} (ha : 0 < a) : a*R a (3*a/2) < 2 := by
  rw [R,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  have h : S a (3*a/2) < 3 := by
    unfold S sum5
    rw [show 3*a/2-2*a= -(3*a/2-a) by ring,tanh_neg]
    linarith [smallT (3*a/2),smallT (3*a/2+a),smallT (3*a/2+2*a)]
  linarith [mul_lt_mul_of_pos_left h ha]

lemma R_cont {a x y : ℝ} (hx : 0 < x) : ContinuousOn (R a) (Icc x y) :=
  fun z hz => (dR a z (hx.trans_le hz.1).ne').continuousAt.continuousWithinAt

lemma K_slope {a x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ t ∈ Ioo x y, K a t / t^2 = (R a y - R a x)/(y-x) :=
  exists_hasDerivAt_eq_slope _ _ h (R_cont hx) fun t ht => dR a t (hx.trans ht.1).ne'

lemma neg_between {a x y : ℝ} (hx : 0 < x) (h : x < y) (e : R a y < R a x) :
    ∃ t ∈ Ioo x y, K a t < 0 := by
  obtain ⟨t,ht,et⟩ := K_slope (a := a) hx h
  exact ⟨t,ht,lt_of_not_ge (fun g => not_lt_of_ge (div_nonneg g (sq_nonneg _))
    (et.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr e) (sub_pos.mpr h))))⟩

lemma pos_between {a x y : ℝ} (hx : 0 < x) (h : x < y) (e : R a x < R a y) :
    ∃ t ∈ Ioo x y, 0 < K a t := by
  obtain ⟨t,ht,et⟩ := K_slope (a := a) hx h
  exact ⟨t,ht,lt_of_not_ge (fun g => not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg g (sq_nonneg _))
    (et.symm ▸ div_pos (sub_pos.mpr e) (sub_pos.mpr h) : 0 < K a t / t^2))⟩

lemma right_neg {a z : ℝ} (hz : 0 < z) : ∃ t, z < t ∧ K a t < 0 := by
  obtain ⟨u,zu,h⟩ := tail (a := a) (R_pos a hz) z
  obtain ⟨t,ht,et⟩ := neg_between hz zu ((negTest (hz.trans zu)).mp h)
  exact ⟨t,ht.1,et⟩

lemma K2 {a : ℝ} (ha : 2 ≤ a) : 0 < K a (2*a) := by
  have g : 1 < G a (2*a) := by
    unfold G sum5
    rw [sub_self,show D 0 = 1 by simp [D]]
    linarith [D_pos (2*a-a),D_pos (2*a),D_pos (2*a+a),D_pos (2*a+2*a)]
  have e : S a (2*a) < 4 := by
    unfold S sum5
    rw [sub_self,tanh_zero]
    linarith [smallT (2*a-a),smallT (2*a),smallT (2*a+a),smallT (2*a+2*a)]
  unfold K
  linarith [mul_lt_mul_of_pos_left g (show 0 < 2*a by linarith)]

lemma peak_pos {p : ℝ × ℝ} (hp : cusp p) {a : ℝ} (h : p.1 < a) : 0 < peak a := by
  rcases le_total a 2 with l|l
  · have h1 := hp.1.1
    have h2 := hp.1.2
    have e := increasing_peak (show p.1 ∈ Icc (165/100:ℝ) 2 from ⟨by linarith,by linarith⟩)
      (show a ∈ Icc (165/100:ℝ) 2 from ⟨by linarith,l⟩) h
    rwa [peak_value (by linarith : 165/100 ≤ p.1) hp.2.1 hp.2.2.2,hp.2.2.1] at e
  have k := peak_ge a (show (0:ℝ) ∈ Icc 0 (1/5) by norm_num)
  rw [F,sub_zero] at k
  exact (K2 l).trans_le k

structure Pattern (a : ℝ) where
  u : ℝ
  v : ℝ
  w : ℝ
  z : ℝ
  t : ℝ
  order : a/2 < u ∧ u < v ∧ v < w ∧ w < 3*a/2 ∧ 3*a/2 < z ∧ z < 2*a ∧ z < t
  signs : K a u < 0 ∧ 0 < K a v ∧ K a w < 0 ∧ 0 < K a z ∧ K a t < 0

theorem pattern {p : ℝ × ℝ} (hp : cusp p) {a : ℝ} (h : p.1 < a) :
    Nonempty (Pattern a) := by
  have ha := (hp.1.1.trans h).le
  have ap : 0 < a := by linarith
  obtain ⟨l,r⟩ := witnesses ha
  have e : R a (a-48/100) < R a (a+34/100) :=
    lt_of_mul_lt_mul_left (r.trans ((V_two _ _).trans l)) ap.le
  obtain ⟨u,⟨hu,hu'⟩,eu⟩ := neg_between (by linarith) (by linarith) (left_side ha)
  obtain ⟨v,⟨hv,hv'⟩,ev⟩ := pos_between (by linarith) (by linarith) e
  have b := lt_of_mul_lt_mul_left ((midR ap).trans l) ap.le
  obtain ⟨w,⟨hw,hw'⟩,ew⟩ := neg_between (by linarith) (by linarith) b
  obtain ⟨_,z,_,_,hz,hz',_,j⟩ := outsidePair (show 165/100 ≤ a by linarith)
  have ez := peak_pos hp h
  rw [peak_value (by linarith) ⟨hz,hz'⟩ j] at ez
  obtain ⟨t,ht,et⟩ := right_neg (a := a) (show 0 < z by linarith)
  exact ⟨⟨u,v,w,z,t,⟨hu,hu'.trans hv,hv'.trans hw,hw',by linarith,hz',ht⟩,eu,ev,ew,ez,et⟩⟩

end Five

end
