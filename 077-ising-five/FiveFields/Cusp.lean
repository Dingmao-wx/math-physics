import FiveFields.Nodes
import Mathlib.Topology.Order.Compact

-- Curvature
noncomputable section
open Real Set
namespace Five

def psi (x : ℝ) := D x * (1-3*tanh x^2)
lemma dphi (x : ℝ) : HasDerivAt phi (psi x) x := by
  convert (dT x).mul (dD x) using 1
  unfold psi phi D
  ring

lemma phi_small (x : ℝ) : phi x ≤ 2/5 := by
  rcases le_total (tanh x) 0 with h|h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h (D_pos x).le) (by norm_num)
  unfold phi D
  have e := mul_nonneg (sq_nonneg (tanh x-29/50)) (show 0 ≤ tanh x+29/25 by linarith)
  linarith [smallT x]

lemma psi_one (x : ℝ) : psi x ≤ 1 := by
  unfold psi
  have h : D x ≤ 1 := by unfold D; linarith [sq_nonneg (tanh x)]
  exact (mul_le_of_le_one_right (D_pos _).le (by linarith [sq_nonneg (tanh x)])).trans h

lemma psi_nonpos {x : ℝ} (h : 7/10 ≤ x) : psi x ≤ 0 := by
  have b : 3/5 ≤ tanh ((70:ℕ)/100) := by
    have hh := T_grid (n := 70) (l := 6000000000) (u := M) (by decide +kernel)
    apply le_trans _ hh.1
    norm_num [M]
  have m : StrictMono tanh := strictMono_of_deriv_pos (fun t => by rw [(dT t).deriv]; exact D_pos t)
  have hx := b.trans (m.monotone (show ((70:ℕ):ℝ)/100 ≤ x by norm_num; linarith))
  exact mul_nonpos_of_nonneg_of_nonpos (D_pos x).le (by nlinarith [sq_nonneg (tanh x-3/5)])

lemma neg_phi_lower (x : ℝ) : -(2/5) ≤ phi x := by
  have h := phi_small (-x)
  rw [phi_neg] at h
  linarith

def HJ (a y : ℝ) := phi (-y) + phi (a-y) + phi (2*a-y) + phi (3*a-y) + phi (4*a-y)
def HP (a y : ℝ) := psi (-y) + psi (a-y) + psi (2*a-y) + psi (3*a-y) + psi (4*a-y)

lemma J_eq (a y : ℝ) : J a (2*a-y) = HJ a y := by
  unfold J sum5 HJ
  rw [show 2*a-y-2*a = -y by ring,show 2*a-y-a = a-y by ring,
    show 2*a-y+a = 3*a-y by ring,show 2*a-y+2*a = 4*a-y by ring]

lemma dHJ (a y : ℝ) : HasDerivAt (HJ a) (-HP a y) y := by
  have d (k : ℝ) : HasDerivAt (fun z => phi (k-z)) (psi (k-y) * -1) y :=
    (dphi (k-y)).comp y ((hasDerivAt_id' y).const_sub k)
  have e := d 0
  simp only [zero_sub] at e
  convert ((((e.add (d a)).add (d (2*a))).add (d (3*a))).add (d (4*a))) using 1
  unfold HP
  ring

lemma dFy (a y : ℝ) : HasDerivAt (fun z => -F a z) (-2*(2*a-y)*HJ a y) y := by
  convert ((dK a (2*a-y)).comp y ((hasDerivAt_id' y).const_sub (2*a))).neg using 1
  rw [J_eq]
  ring

lemma dFyy (a y : ℝ) : HasDerivAt (fun z => -2*(2*a-z)*HJ a z)
    (2*HJ a y + 2*(2*a-y)*HP a y) y := by
  convert ((((hasDerivAt_id' y).const_sub (2*a)).const_mul (-2)).mul (dHJ a y)) using 1
  ring

lemma hj_upper (a y : ℝ) : HJ a y ≤ 2 := by
  unfold HJ
  linarith [phi_small (-y),phi_small (a-y),phi_small (2*a-y),phi_small (3*a-y),phi_small (4*a-y)]

lemma rectangle_y {a : ℝ} (ha : a ∈ Icc (13/10 : ℝ) (165/100)) :
    Curved (fun y => -F a y) 18 0 (9/10) := by
  refine ⟨_,_,dFy a,dFyy a,?_⟩
  rintro y ⟨yl,yu⟩
  obtain ⟨al,au⟩ := ha
  have e : HP a y ≤ 2 := by
    unfold HP
    linarith [psi_one (-y),psi_one (a-y),psi_nonpos (show 7/10 ≤ 2*a-y by linarith),
      psi_nonpos (show 7/10 ≤ 3*a-y by linarith),psi_nonpos (show 7/10 ≤ 4*a-y by linarith)]
  have d := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(2*a-y) by linarith)
  linarith [hj_upper a y]

lemma slice_y_aux {a : ℝ} (al : 17/10 < a) (au : a < 173/100) : Curved (fun y => -F a y) 11 0 (1/5) := by

  refine ⟨_,_,dFy a,dFyy a,?_⟩
  rintro y ⟨yl,yu⟩


  have e : HP a y ≤ 1 := by
    unfold HP
    linarith [psi_one (-y),psi_nonpos (show 7/10 ≤ a-y by linarith),
      psi_nonpos (show 7/10 ≤ 2*a-y by linarith),psi_nonpos (show 7/10 ≤ 3*a-y by linarith),
      psi_nonpos (show 7/10 ≤ 4*a-y by linarith)]
  have d := mul_le_mul_of_nonneg_left e (show 0 ≤ 2*(2*a-y) by linarith)
  linarith [hj_upper a y]

end Five



noncomputable section
open Real Set
namespace Five
def term (k y a : ℝ) := tanh (k*a-y) - (2*a-y)*D (k*a-y)
def first (k y a : ℝ) := (k-2)*D (k*a-y)+2*(2*a-y)*k*phi (k*a-y)
def second (k y a : ℝ) := 2*k*(4-k)*phi (k*a-y)+2*(2*a-y)*k^2*psi (k*a-y)

lemma dterm (k y a : ℝ) : HasDerivAt (term k y) (first k y a) a := by
  have h (c : ℝ) := ((hasDerivAt_id' a).const_mul c).sub_const y
  convert ((dT (k*a-y)).comp a (h k)).sub ((h 2).mul ((dD (k*a-y)).comp a (h k))) using 1
  unfold first
  simp only [Function.comp_apply]
  ring

lemma dfirst (k y a : ℝ) : HasDerivAt (first k y) (second k y a) a := by
  have h (c : ℝ) := ((hasDerivAt_id' a).const_mul c).sub_const y
  convert (((dD (k*a-y)).comp a (h k)).const_mul (k-2)).add
    ((((h 2).const_mul 2).mul_const k).mul ((dphi (k*a-y)).comp a (h k))) using 1
  unfold second
  simp only [Function.comp_apply]
  ring

def fiveTerm (f : ℝ → ℝ → ℝ → ℝ) (y a : ℝ) :=
  f 0 y a + f 1 y a + f 2 y a + f 3 y a + f 4 y a

lemma dfive {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ k y a, HasDerivAt (f k y) (g k y a) a)
    (y a : ℝ) : HasDerivAt (fiveTerm f y) (fiveTerm g y a) a :=
  ((((h 0 y a).add (h 1 y a)).add (h 2 y a)).add (h 3 y a)).add (h 4 y a)

lemma rectangle_a {y : ℝ} (hy : y ∈ Icc (0:ℝ) (9/10)) :
    Curved (fun a => -F a y) 18 (13/10) (165/100) := by
  have eq : (fun a => -F a y) = fiveTerm term y := by
    funext a
    unfold F K S G sum5 fiveTerm term
    rw [show 2*a-y-2*a = 0*a-y by ring,show 2*a-y-a = 1*a-y by ring,
      show 2*a-y+a = 3*a-y by ring,show 2*a-y+2*a = 4*a-y by ring]
    ring
  rw [eq]
  refine ⟨_,_,dfive dterm y,dfive dfirst y,?_⟩
  rintro a ⟨al,au⟩
  obtain ⟨yl,yu⟩ := hy
  have h : 0 ≤ 2*(2*a-y) := by linarith
  have q := mul_le_mul_of_nonneg_left (psi_one (a-y)) h
  have b (x : ℝ) (e : 7/10 ≤ x) : 2*(2*a-y)*psi x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h (psi_nonpos e)
  unfold fiveTerm second
  rw [one_mul a]
  linarith [phi_small (a-y),phi_small (2*a-y),phi_small (3*a-y),
    b (2*a-y) (by linarith),b (3*a-y) (by linarith),b (4*a-y) (by linarith)]

lemma mesh_bound {f : ℝ → ℝ} {b e : ℝ} (hb : 0 ≤ b)
    (d l u : ℕ) (zs : List ℕ) (hm : Mesh d (l::zs)) (hu : u ∈ l::zs)
    (hc : Curved f b (l/100) (u/100))
    (domain : ∀ j ∈ l::zs, l ≤ j ∧ j ≤ u)
    (hf : ∀ j ∈ l::zs, e ≤ f (j/100))
    {x : ℝ} (hx : x ∈ Icc (l/100 : ℝ) (u/100)) :
    e - b*((d:ℝ)/100)^2/8 ≤ f x := by
  obtain ⟨i,hi,j,hj,hij,h⟩ := cover d l zs hm u hu hx
  have p : (l:ℝ) ≤ i := by exact_mod_cast (domain i hi).1
  have q : (j:ℝ) ≤ u := by exact_mod_cast (domain j hj).2
  have z : (j:ℝ) ≤ i+d := by exact_mod_cast h
  have e' := interpolate (subrange hc (div_le_div_of_nonneg_right p (by norm_num))
    (div_le_div_of_nonneg_right q (by norm_num))) hb (hf i hi) (hf j hj) hij
  have r : (j:ℝ)/100-i/100 ≤ d/100 := by linarith
  have t := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr (hij.1.trans hij.2)) r 2) hb
  linarith

lemma slice_neg {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/5)) : F (172/100) y < 0 := by
  have e : ∀ j : ℕ, j ∈ [0,4,8,12,16,20] → (5800:ℝ)/1000000 ≤ -F (172/100) (j/100) := by
    intro j hj
    have u := List.all_eq_true.mp F_table.2 j hj
    have l : j ≤ 172 := by simp at hj; omega
    have r := F_node l u
    push_cast at r
    linarith
  have h := mesh_bound (f := fun y => -F (172/100) y) (b := 11)
    (by norm_num) 4 0 20 [4,8,12,16,20] (by simp [Mesh]) (by simp)
    (by norm_num; exact slice_y_aux (by norm_num) (by norm_num)) (by intro j hj; simp at hj; omega) e
    (x := y) (by norm_num; exact hy)
  linarith

end Five


end
end

-- Rectangle
noncomputable section
open Real Set
namespace Five

theorem rectangle_neg {a y : ℝ} (ha : a ∈ Icc (13/10 : ℝ) (165/100))
    (hy : y ∈ Icc (0:ℝ) (9/10)) : F a y < 0 := by
  have e : ∀ i : ℕ, i ∈ [130,140,150,160,165] → (52:ℝ)/1000 ≤ -F (i/100) y := by
    intro i hi
    have ia : (i:ℝ)/100 ∈ Icc (13/10:ℝ) (165/100) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> norm_num [Set.mem_Icc]
    have g : ∀ j : ℕ, j ∈ [0,10,20,30,40,50,60,70,80,90] →
        (75000:ℝ)/1000000 ≤ -F (i/100) (j/100) := by
      intro j hj
      have r := List.all_eq_true.mp (List.all_eq_true.mp F_table.1 i hi) j hj
      have d : j ≤ i := by simp at hi hj; omega
      have s := F_node d r
      push_cast at s
      linarith
    have h := mesh_bound (f := fun z => -F (i/100) z) (b := 18)
      (by norm_num) 10 0 90 [10,20,30,40,50,60,70,80,90] (by simp [Mesh]) (by simp)
      (by norm_num; exact rectangle_y ia) (by intro j hj; simp at hj; omega) g
      (x := y) (by norm_num; exact hy)
    linarith
  have h := mesh_bound (f := fun z => -F z y) (b := 18)
    (by norm_num) 10 130 165 [140,150,160,165] (by simp [Mesh]) (by simp)
    (by have k := rectangle_a hy; norm_num at k ⊢; exact k) (by intro i hi; simp at hi; omega) e
    (x := a) (by norm_num at ha ⊢; exact ha)
  linarith

theorem exclude_rectangle {β h : ℝ} (hb : 0 < β)
    (ha : β*|h| ∈ Icc (13/10:ℝ) (165/100)) : ¬ Eleven β h := by
  intro hh
  have u := (criterion (by positivity : 0 < 5/β)).mpr ((original hb h).mp hh)
  obtain ⟨_,w,z,hw,wz,hz,_,_,hk⟩ := outer_peak (by positivity) u
  have r := rectangle_neg ha (y := 2*(β*|h|)-z)
    ⟨by linarith, by linarith [ha.2]⟩
  rw [F,sub_sub_cancel] at r
  exact not_lt_of_ge hk.le r

end Five

end

-- Small
noncomputable section
open Real Set
namespace Five

lemma incT : StrictMono tanh := strictMono_of_deriv_pos fun x => by
  rw [(dT x).deriv]
  exact D_pos x

lemma addT (x y : ℝ) : tanh x+tanh y = tanh (x+y)*(1+tanh x*tanh y) := by
  simp only [tanh_eq_sinh_div_cosh]
  have h₁ := cosh_pos x
  have h₂ := cosh_pos y
  have h₃ := cosh_pos (x+y)
  field_simp
  rw [sinh_add,cosh_add]
  ring

lemma compare_phi {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hs : x+y ≤ 13/10) :
    phi x ≤ phi y := by
  have u := T_pos hx
  have v := T_pos (hx.trans hxy)
  have q := incT hxy
  have h : tanh (x+y) ≤ 863/1000 := by
    have e := (T_grid (n := 130) (l := 0) (u := 8630000000) (by decide +kernel)).2
    norm_num [M] at e
    exact (incT.monotone hs).trans e
  have g : (tanh x+tanh y)^2 ≤ 3/4*(1+tanh x*tanh y)^2 := by
    rw [addT,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have k := T_pos (show 0 < x+y by linarith)
    nlinarith
  have p := mul_pos u v
  have l : tanh x*tanh y < 1 := by
    nlinarith [smallT x,smallT y]
  have m : tanh x*tanh y ≤ 1/3 := by
    by_contra! hm
    have hh := mul_neg_of_pos_of_neg (sub_pos.mpr hm) (show tanh x*tanh y-3 < 0 by linarith)
    linarith [sq_nonneg (tanh x-tanh y)]
  have b : tanh x^2+tanh x*tanh y+tanh y^2 ≤ 1 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*tanh x*tanh y+3 by linarith)
      (sub_nonpos.mpr m)]
  unfold phi D
  linarith [mul_nonneg (sub_nonneg.mpr q.le) (sub_nonneg.mpr b)]

lemma noSmall {a c : ℝ} (ha : 0 ≤ a) (hs : a ≤ 13/10) : ¬hasFive a c := by
  intro h
  obtain ⟨_,w,z,hw,wz,hz,_,e,_⟩ := outer_peak ha h
  let y := 2*a-z
  have j : J a (2*a-y) = 0 := by unfold y; rwa [sub_sub_cancel]
  rw [J_eq,HJ,phi_neg] at j
  have hy : 0 < y := sub_pos.mpr hz
  have hy' : y < a-y := by unfold y; linarith
  have b := compare_phi hy hy' (by linarith)
  linarith [phi_pos (show 0 < 2*a-y by linarith),phi_pos (show 0 < 3*a-y by linarith),
    phi_pos (show 0 < 4*a-y by linarith)]

theorem spacing {β h : ℝ} (hb : 0 < β) (he : Eleven β h) : 165/100 < β*|h| := by
  by_contra! hd
  rcases le_total (β*|h|) (13/10) with hs|hs
  · exact noSmall (by positivity) hs ((criterion (by positivity : 0 < 5/β)).mpr ((original hb h).mp he))
  exact exclude_rectangle hb ⟨hs,hd⟩ he

end Five

end

-- Peak
noncomputable section
open Real Set
namespace Five

lemma D_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : D y ≤ D x := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (D_order (show |x| < |y| by rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans e.le)])).le

lemma phi_lt_D (x : ℝ) : phi x < D x := mul_lt_of_lt_one_left (D_pos x) (smallT x)

lemma phi_anti : AntitoneOn phi (Ici (7/10)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun x => (dphi x).continuousAt).continuousOn
    (fun x _ => (dphi x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(dphi x).deriv]
  exact psi_nonpos (interior_subset hx)

lemma central {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/5)) : 96/100 ≤ D (-y) := by
  have h := T_grid (n := 20) (l := 1973000000) (u := 1974000000) (by decide +kernel)
  norm_num [M] at h
  have e : 96/100 ≤ D (1/5) := by unfold D; nlinarith [h.1,h.2]
  have g := e.trans (D_anti hy.1 hy.2)
  simpa [D,tanh_neg] using g

lemma D1 {x : ℝ} (hx : 145/100 ≤ x) : D x ≤ 2/10 := by
  have h := (T_grid (n := 145) (l := 8956000000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D2 {x : ℝ} (hx : 310/100 ≤ x) : D x ≤ 82/10000 := by
  have h := (T_grid (n := 310) (l := 9959000000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D3 {x : ℝ} (hx : 475/100 ≤ x) : D x ≤ 32/100000 := by
  have h := (T_grid (n := 475) (l := 9998400000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith
lemma D4 {x : ℝ} (hx : 640/100 ≤ x) : D x ≤ 2/100000 := by
  have h := (T_grid (n := 640) (l := 9999900000) (u := M) (by decide +kernel)).1
  apply le_trans (D_anti (by norm_num) hx)
  norm_num [M,D] at h ⊢
  nlinarith

lemma HJ_neg {a : ℝ} (ha : 165/100 ≤ a) : HJ a (1/5) < 0 := by
  have h := T_grid (n := 20) (l := 1973000000) (u := 1974000000) (by decide +kernel)
  have g := T_grid (n := 145) (l := 8956000000) (u := 8958000000) (by decide +kernel)
  norm_num [M] at h g
  have p : 189/1000 < phi (1/5) := by
    have e := central (y := 1/5) ⟨by norm_num,le_rfl⟩
    simp [D,tanh_neg] at e
    unfold phi D
    nlinarith [h.1]
  have q : phi (145/100) < 178/1000 := by
    norm_num [phi,D]
    have d : 1-tanh (29/20)^2 ≤ 198/1000 := by nlinarith [g.1]
    nlinarith [g.1,g.2]
  have r := (phi_anti (show 145/100 ∈ Ici (7/10:ℝ) by norm_num)
    (show a-1/5 ∈ Ici (7/10:ℝ) from by change 7/10 ≤ a-1/5; linarith) (by linarith)).trans_lt q
  unfold HJ
  rw [phi_neg]
  linarith [(phi_lt_D _).trans_le (D2 (show 310/100 ≤ 2*a-1/5 by linarith)),
    (phi_lt_D _).trans_le (D3 (show 475/100 ≤ 3*a-1/5 by linarith)),
    (phi_lt_D _).trans_le (D4 (show 640/100 ≤ 4*a-1/5 by linarith))]

lemma fast {a y : ℝ} (ha : a ∈ Icc (165/100 : ℝ) 2) (hy : y ∈ Icc (0:ℝ) (1/5)) :
    fiveTerm first y a < 0 := by
  have c := central hy
  obtain ⟨al,au⟩ := ha
  obtain ⟨yl,yu⟩ := hy
  have d := D1 (show 145/100 ≤ a-y by linarith)
  have e := D2 (show 310/100 ≤ 2*a-y by linarith)
  have f := D3 (show 475/100 ≤ 3*a-y by linarith)
  have g := D4 (show 640/100 ≤ 4*a-y by linarith)
  have h : 0 ≤ 2*a-y := by linarith
  have aux {x b : ℝ} (hd : D x ≤ b) := mul_le_mul_of_nonneg_left ((phi_lt_D x).le.trans hd) h
  unfold fiveTerm first
  simp only [zero_mul,zero_sub,one_mul]
  linarith [aux d,aux e,aux f,aux g,D_pos (a-y)]

lemma F_strict {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/5)) :
    StrictMonoOn (fun a => F a y) (Icc (165/100:ℝ) 2) := by
  have eq : (fun a => -F a y) = fiveTerm term y := by
    funext a
    unfold F K S G sum5 fiveTerm term
    rw [show 2*a-y-2*a = 0*a-y by ring,show 2*a-y-a = 1*a-y by ring,
      show 2*a-y+a = 3*a-y by ring,show 2*a-y+2*a = 4*a-y by ring]
    ring
  have m : StrictAntiOn (fun a => -F a y) (Icc (165/100:ℝ) 2) := by
    rw [eq]
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun x => (dfive dterm y x).continuousAt).continuousOn
    intro x hx
    rw [(dfive dterm y x).deriv]
    exact fast (interior_subset hx) hy
  exact fun _ hx _ hu h => neg_lt_neg_iff.mp (m hx hu h)

end Five


end

-- Spacing
noncomputable section
open Real Set
namespace Five

lemma J_cont (a : ℝ) : Continuous (J a) := by
  have cp : Continuous phi := continuous_iff_continuousAt.mpr fun r =>
    ((dT r).mul (dD r)).continuousAt
  unfold J sum5
  fun_prop

lemma outsidePair {a : ℝ} (h : 165/100 ≤ a) :
    ∃ x z, 3*a/2 < x ∧ x < 2*a-1/5 ∧ 2*a-1/5 < z ∧ z < 2*a ∧
    J a x = 0 ∧ J a z = 0 := by
  have ha : 0 < a := by linarith
  have b : J a (2*a-1/5) < 0 := by rw [J_eq]; exact HJ_neg h
  obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo' (show 3*a/2 ≤ 2*a-1/5 by linarith)
    (J_cont a).continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨b,J_edge ha⟩)
  obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo (show 2*a-1/5 ≤ 2*a by linarith)
    (J_cont a).continuousOn (show (0:ℝ) ∈ Ioo _ _ from
      ⟨b,J_far ha.le (by linarith) le_rfl⟩)
  exact ⟨x,z,hx.1,hx.2,hz.1,hz.2,ex,ez⟩

lemma pairRight {a u v : ℝ} (h : 165/100 ≤ a) (hu : 3*a/2 < u) (uv : u < v)
    (hv : v < 2*a) (eu : J a u = 0) (ev : J a v = 0) : 2*a-1/5 < v := by
  obtain ⟨_,z,_,_,hz,hz',_,ez⟩ := outsidePair h
  by_contra! e
  exact outer_bound (by linarith) hu uv (e.trans_lt hz) hz' eu ev ez

theorem necessary_peak {β h : ℝ} (hb : 0 < β) (he : Eleven β h) :
    ∃ y ∈ Ioo (0:ℝ) (1/5), HJ (β*|h|) y = 0 ∧ 0 < F (β*|h|) y := by
  obtain ⟨_,w,z,hw,wz,hz,ew,ez,hk⟩ := outer_peak (by positivity)
    ((criterion (by positivity : 0 < 5/β)).mpr ((original hb h).mp he))
  have g := pairRight (spacing hb he).le hw wz hz ew ez
  refine ⟨2*(β*|h|)-z,⟨by linarith,by linarith⟩,?_,?_⟩
  · rwa [← J_eq,sub_sub_cancel]
  · rwa [F,sub_sub_cancel]

theorem spacing72 {β h : ℝ} (hb : 0 < β) (he : Eleven β h) : 172/100 < β*|h| := by
  obtain ⟨y,hy,_,hk⟩ := necessary_peak hb he
  have v := Ioo_subset_Icc_self hy
  by_contra! l
  have e := (F_strict v).monotoneOn
    (show β*|h| ∈ Icc (165/100:ℝ) 2 from ⟨(spacing hb he).le,by linarith⟩)
    (show 172/100 ∈ Icc (165/100:ℝ) 2 by norm_num [mem_Icc]) l
  exact (not_lt_of_ge (hk.le.trans e)) (slice_neg v)

end Five

end

-- Cusp

open Real Set
noncomputable section
namespace Five

def peak (a : ℝ) := sSup (F a '' Icc 0 (1/5))

lemma F_cont : Continuous (Function.uncurry F) := by
  have ct : Continuous tanh := continuous_iff_continuousAt.mpr fun x => (dT x).continuousAt
  have cd : Continuous D := continuous_iff_continuousAt.mpr fun x => (dD x).continuousAt
  change Continuous (fun w : ℝ × ℝ => F w.1 w.2)
  unfold F K G S sum5
  fun_prop

lemma peak_cont : Continuous peak := isCompact_Icc.continuous_sSup (f := F) F_cont

lemma attained (a : ℝ) : ∃ y ∈ Icc (0:ℝ) (1/5), peak a = F a y ∧
    ∀ t ∈ Icc (0:ℝ) (1/5), F a t ≤ F a y :=
  isCompact_Icc.exists_sSup_image_eq_and_ge (nonempty_Icc.mpr (by norm_num))
    (show Continuous (F a) from continuous_iff_continuousAt.mpr fun y =>
      (show ContinuousAt (F a) y by simpa using (dFy a y).neg.continuousAt)).continuousOn

lemma peak_ge (a : ℝ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/5)) : F a y ≤ peak a := by
  obtain ⟨t,_,e,h⟩ := attained a
  rw [e]
  exact h y hy

lemma increasing_peak : StrictMonoOn peak (Icc (165/100:ℝ) 2) := by
  intro a ha b hb h
  obtain ⟨y,hy,e,_⟩ := attained a
  rw [e]
  exact ((F_strict hy) ha hb h).trans_le (peak_ge b hy)

lemma F_positive : 0 < F (173/100) (16/100) := by
  have scaled := scaledF (a := 173) (y := 16) (by decide)
  have lower : (157:ℝ)/1000 ≤ Tn 16 := by
    have h := (T_grid (n := 16) (l := 1570000000) (u := M) (by decide +kernel)).1
    norm_num [M] at h
    norm_num [Tn]
    exact h
  have a0 := (intervalN 16).2
  have a1 := (intervalN (173-16)).2
  have a2 := (intervalN (2*173-16)).2
  have a3 := (intervalN (3*173-16)).2
  have a4 := (intervalN (4*173-16)).2
  have aux (n : ℕ) : Tn n ^2 ≤ un n ^2 := by
    have p : 0 ≤ ln n := by unfold ln; positivity
    exact pow_le_pow_left₀ (p.trans (intervalN n).1) (intervalN n).2 2
  have e : 0 < ((2*(173:ℝ)-16)/100) * (5-(un 16^2+un (173-16)^2+
        un (2*173-16)^2+un (3*173-16)^2+un (4*173-16)^2)) + 157/1000 -
      (un (173-16)+un (2*173-16)+un (3*173-16)+un (4*173-16)) := by
    have h : high 16 ≤ 1586500000 ∧ high (173-16) ≤ 9170400000 ∧
        high (2*173-16) ≤ 9972900000 ∧ high (3*173-16) ≤ 9999200000 ∧
        high (4*173-16) ≤ 10000000000 := by decide +kernel
    obtain ⟨v,w,x,y,z⟩ := h
    have b {i j : ℕ} (h : high i ≤ j) : un i ≤ (j:ℝ)/10000000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    have c {i j : ℕ} (h : high i ≤ j) : un i ^ 2 ≤ ((j:ℝ)/10000000000)^2 :=
      pow_le_pow_left₀ (by unfold un; positivity) (b h) 2
    linarith only [b w,b x,b y,b z,c v,c w,c x,c y,c z]
  simp only [Nat.cast_ofNat] at scaled
  rw [scaled]
  linarith only [e,lower,a1,a2,a3,a4,aux 16,aux (173-16),aux (2*173-16),aux (3*173-16),aux (4*173-16)]

theorem uniquePeak : ∃! a ∈ Ioo (172/100:ℝ) (173/100), peak a = 0 := by
  have neg : peak (172/100) < 0 := by
    obtain ⟨y,hy,e,_⟩ := attained (172/100)
    rw [e]
    exact slice_neg hy
  have pos := F_positive.trans_le (peak_ge (173/100) (by norm_num [mem_Icc]))
  obtain ⟨a,ha,e⟩ := intermediate_value_Ioo (show (172:ℝ)/100 ≤ 173/100 by norm_num)
    peak_cont.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨neg,pos⟩)
  refine ⟨a,⟨ha,e⟩,?_⟩
  rintro b ⟨hb,eb⟩
  obtain ⟨l,r⟩ := hb
  obtain ⟨p,q⟩ := ha
  exact increasing_peak.injOn ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (eb.trans e.symm)

theorem necessary_spacing {a β h : ℝ} (ha : a ∈ Ioo (172/100:ℝ) (173/100))
    (e : peak a = 0) (hb : 0 < β) (he : Eleven β h) : a < β*|h| := by
  obtain ⟨y,hy,_,hk⟩ := necessary_peak hb he
  have p := hk.trans_le (peak_ge _ (Ioo_subset_Icc_self hy))
  obtain ⟨l,r⟩ := ha
  by_contra! w
  have m := increasing_peak.monotoneOn
    (show β*|h| ∈ Icc (165/100:ℝ) 2 from ⟨(spacing hb he).le,by linarith⟩)
    (show a ∈ Icc (165/100:ℝ) 2 from ⟨by linarith,by linarith⟩) w
  linarith

end Five

end

-- Unique

noncomputable section
open Real Set
namespace Five

lemma only_right {a u v : ℝ} (ha : 165/100 ≤ a)
    (hu : u ∈ Ioo (2*a-1/5) (2*a)) (hv : v ∈ Ioo (2*a-1/5) (2*a))
    (eu : J a u = 0) (ev : J a v = 0) : u = v := by
  obtain ⟨x,_,hx,hx',_,_,ex,_⟩ := outsidePair ha
  rcases lt_trichotomy u v with h|h|h
  · exact (outer_bound (by linarith) hx (hx'.trans hu.1) h hv.2 ex eu ev).elim
  · exact h
  exact (outer_bound (by linarith) hx (hx'.trans hv.1) h hu.2 ex ev eu).elim

lemma K_cont (a : ℝ) : Continuous (K a) :=
  continuous_iff_continuousAt.mpr fun x => (dK a x).continuousAt

lemma peak_value {a z : ℝ} (ha : 165/100 ≤ a)
    (hz : z ∈ Ioo (2*a-1/5) (2*a)) (ez : J a z = 0) : peak a = K a z := by
  have hn : J a (2*a-1/5) < 0 := by rw [J_eq]; exact HJ_neg ha
  have hp := J_far (a := a) (x := 2*a) (by linarith) (by linarith) le_rfl
  obtain ⟨l,r⟩ := hz
  have ml : StrictMonoOn (K a) (Icc (2*a-1/5) z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (K_cont a).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨p,q⟩ := hx
    have n : J a x < 0 := by
      by_contra! h
      obtain ⟨w,⟨i,j⟩,e⟩ := intermediate_value_Icc p.le (J_cont a).continuousOn
        (show (0:ℝ) ∈ Icc _ _ from ⟨hn.le,h⟩)
      have k := i.lt_of_ne fun ee => hn.ne (ee.symm ▸ e)
      exact (j.trans_lt q).ne (only_right ha ⟨k,j.trans_lt (q.trans r)⟩ ⟨l,r⟩ e ez)
    rw [(dK a x).deriv]
    exact mul_pos_of_neg_of_neg (by linarith) n
  have mr : StrictAntiOn (K a) (Icc z (2*a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (K_cont a).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨p,q⟩ := hx
    have n : 0 < J a x := by
      by_contra! h
      obtain ⟨w,⟨i,j⟩,e⟩ := intermediate_value_Icc q.le (J_cont a).continuousOn
        (show (0:ℝ) ∈ Icc _ _ from ⟨h,hp.le⟩)
      have k := j.lt_of_ne fun ee => hp.ne' (ee ▸ e)
      exact (p.trans_le i).ne (only_right ha ⟨l,r⟩ ⟨(l.trans p).trans_le i,k⟩ ez e)
    rw [(dK a x).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) n
  apply le_antisymm
  · obtain ⟨y,⟨i,j⟩,e,_⟩ := attained a
    rw [e,F]
    rcases le_total (2*a-y) z with h|h
    · exact ml.monotoneOn ⟨by linarith,h⟩ ⟨l.le,le_rfl⟩ h
    exact mr.antitoneOn ⟨le_rfl,r.le⟩ ⟨h,by linarith⟩ h
  · have g := peak_ge a (show 2*a-z ∈ Icc (0:ℝ) (1/5) from ⟨by linarith,by linarith⟩)
    rwa [F,sub_sub_cancel] at g

def cusp (p : ℝ × ℝ) : Prop :=
  p.1 ∈ Ioo (172/100:ℝ) (173/100) ∧ p.2 ∈ Ioo (2*p.1-1/5) (2*p.1) ∧
  K p.1 p.2 = 0 ∧ J p.1 p.2 = 0

theorem unique_cusp : ∃! p : ℝ × ℝ, cusp p := by
  obtain ⟨a,⟨⟨al,ar⟩,e⟩,un⟩ := uniquePeak
  have ha : 165/100 ≤ a := by linarith
  obtain ⟨_,z,_,_,l,r,_,ez⟩ := outsidePair ha
  refine ⟨(a,z),⟨⟨al,ar⟩,⟨l,r⟩,(peak_value ha ⟨l,r⟩ ez).symm.trans e,ez⟩,?_⟩
  rintro ⟨b,w⟩ h
  change b ∈ Ioo (172/100:ℝ) (173/100) ∧ w ∈ Ioo (2*b-1/5) (2*b) ∧
    K b w = 0 ∧ J b w = 0 at h
  obtain ⟨⟨bl,br⟩,hw,ew,gw⟩ := h
  have be := un b ⟨⟨bl,br⟩,(peak_value (by linarith) hw gw).trans ew⟩
  subst b
  exact Prod.ext rfl (only_right ha hw ⟨l,r⟩ gw ez)

theorem cusp_bound {p : ℝ × ℝ} (hp : cusp p) {β h : ℝ}
    (hb : 0 < β) (e : Eleven β h) : p.1 < β*|h| :=
  necessary_spacing hp.1 ((peak_value (by linarith [hp.1.1]) hp.2.1 hp.2.2.2).trans hp.2.2.1) hb e

end Five

end
