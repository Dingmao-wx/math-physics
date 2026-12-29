import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card

noncomputable section

/-! ## Reduction -/


open scoped ComplexConjugate
namespace Cross

/-- The conjugated lens equation, including all five exclusions. -/
def images (a m g : ℝ) : Set ℂ := {z |
  z ≠ 0 ∧ z - a ≠ 0 ∧ z + a ≠ 0 ∧ z - a * Complex.I ≠ 0 ∧ z + a * Complex.I ≠ 0 ∧
  conj z = g * z + m / z + (1/(z-a) + 1/(z+a) + 1/(z-a*Complex.I) + 1/(z+a*Complex.I))}

def T (z : ℂ) := z.re^2 + z.im^2
def U (z : ℂ) := z.re^2 - z.im^2
def P (A m b t : ℝ) := (b*t-m)*(t^2-A)-4*t^2
def H (A m t : ℝ) := (t-m)*(t^2+A)-4*t^2
def B (A m g t u : ℝ) := 2*u*(t-m-4)-g*(4*u^2-t^2-A)
def D (A m g t u : ℝ) := 2*g*u*t^2-H A m t
def F (A m g t : ℝ) := A*(t-m)*H A m t - g^2*t^4*(t^2+A)
def good (A m g t : ℝ) := m < t ∧ F A m g t = 0 ∧ g*t*(t^2+A) < 2*A*(t-m)
def angle (A m g t : ℝ) := g*t^2*(t^2+A)/(2*A*(t-m))

private lemma poles (z : ℂ) (a : ℝ) :
    z^4 - (↑(a^4) : ℂ) =
    (z-a)*(z+a)*(z-a*Complex.I)*(z+a*Complex.I) := by
  rw [Complex.ofReal_pow]
  linear_combination (a:ℂ)^2 * (z^2-a^2) * Complex.I_sq

private lemma pair (z p : ℂ) (h : z-p ≠ 0) (k : z+p ≠ 0) :
    (1/(z-p) + 1/(z+p)) * ((z-p)*(z+p)) = 2*z := by
  linear_combination (z+p) * (div_mul_cancel₀ (1:ℂ) h) +
    (z-p) * (div_mul_cancel₀ (1:ℂ) k)

theorem clear {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (z : ℂ) :
    z ∈ images a m g ↔
    (conj z*z - m - g*z^2)*(z^4 - (↑(a^4) : ℂ)) - 4*z^4 = 0 := by
  have eq (hz : z ≠ 0) (h : z-a ≠ 0) (k : z+a ≠ 0)
      (p : z-a*Complex.I ≠ 0) (q : z+a*Complex.I ≠ 0) :
      (conj z - (g*z + m/z + (1/(z-a)+1/(z+a)+1/(z-a*Complex.I)+1/(z+a*Complex.I)))) *
        (z*(z^4 - (↑(a^4) : ℂ))) =
      (conj z*z - m - g*z^2)*(z^4 - (↑(a^4) : ℂ)) - 4*z^4 := by
    rw [poles]
    let b := (a:ℂ)*Complex.I
    have hb : b^2 = -(a:ℂ)^2 := by simp [b, mul_pow, Complex.I_sq]
    have e := pair z b p q
    unfold b at e hb
    linear_combination
      -((z-a)*(z+a)*(z-a*Complex.I)*(z+a*Complex.I)) * (div_mul_cancel₀ (m:ℂ) hz)
      - z*(z-a*Complex.I)*(z+a*Complex.I) * (pair z a h k)
      - z*(z-a)*(z+a) * e + 2*z^2 * hb
  constructor
  · rintro ⟨hz,h,k,p,q,he⟩
    rw [← eq hz h k p q, he, sub_self, zero_mul]
  · intro he
    have hA := Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 ha.ne')
    have hz : z ≠ 0 := by
      intro h
      subst z
      simp [ha.ne', hm.ne'] at he
    have hw : z^4 - (↑(a^4) : ℂ) ≠ 0 := by
      intro h
      rw [h] at he
      simp [hz] at he
    have hh := hw
    rw [poles] at hh
    simp only [ne_eq, mul_eq_zero, not_or] at hh
    obtain ⟨⟨⟨h,k⟩,p⟩,q⟩ := hh
    exact ⟨hz,h,k,p,q, sub_eq_zero.mp
      ((mul_eq_zero.mp ((eq hz h k p q).trans he)).resolve_right (mul_ne_zero hz hw))⟩

theorem components {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (z : ℂ) :
    z ∈ images a m g ↔
    B (a^4) m g (T z) (U z) * U z + D (a^4) m g (T z) (U z) = 0 ∧
    B (a^4) m g (T z) (U z) * (2*z.re*z.im) = 0 := by
  rw [clear ha hm, Complex.ext_iff]
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  unfold B D H T U
  apply and_congr <;> apply Iff.of_eq <;> congr 1 <;> ring

private def L (A m g t u : ℝ) := g*t^2*(t^2+A)-u*(2*A*(t-m))

theorem radial {A m g t u : ℝ} (hA : 0 < A)
    (ht : 0 < t) (hl : -t < u) (hr : u < t) :
    B A m g t u = 0 ∧ D A m g t u = 0 ↔ good A m g t ∧ u = angle A m g t := by
  have e : L A m g t u = t^2*B A m g t u + 2*u*D A m g t u := by
    unfold L B D H
    ring
  have f : A*(t-m)*D A m g t u + g*t^2*L A m g t u = - F A m g t := by
    unfold L D F
    ring
  have k (h : m < t) : L A m g t u = 0 ↔ u = angle A m g t := by
    have hp := sub_pos.mpr h
    unfold L angle
    rw [eq_div_iff (by positivity : 2*A*(t-m) ≠ 0), sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨hb,hd⟩
    have he : L A m g t u = 0 := by rw [e,hb,hd]; ring
    have hu : 0 < t^2-u^2 := by nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < t+u by linarith)]
    have hi : (t-m)*((t^2-A)^2+4*A*(t^2-u^2)) = 4*t^2*(t^2+A) := by
      unfold L at he
      unfold D H at hd
      linear_combination 2*u*he - (t^2+A)*hd
    have hm : m < t := sub_pos.mp (pos_of_mul_pos_left
      (hi.symm ▸ (by positivity : 0 < 4*t^2*(t^2+A))) (by positivity))
    have hau := (k hm).mp he
    rw [he,hd] at f
    refine ⟨⟨hm,by linarith,?_⟩,hau⟩
    have hp := sub_pos.mpr hm
    rw [hau, angle, div_lt_iff₀ (by positivity : 0 < 2*A*(t-m))] at hr
    apply lt_of_mul_lt_mul_left _ ht.le
    linear_combination hr
  · rintro ⟨⟨hm,hf,_⟩,hu⟩
    have he := (k hm).mpr hu
    rw [he,hf,mul_zero,add_zero,neg_zero] at f
    have hd := (mul_eq_zero.mp f).resolve_left (mul_ne_zero hA.ne' (sub_pos.mpr hm).ne')
    rw [he,hd,mul_zero,add_zero] at e
    exact ⟨(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 ht.ne'),hd⟩

end Cross

/-! ## Roots -/


namespace Cross

lemma rise {f : ℝ → ℝ} (hc : Continuous f) {l r : ℝ} (h : l < r)
    (hl : f l < 0) (hr : 0 < f r) :
    ∃ t, (l < t ∧ t < r) ∧ f t = 0 :=
  intermediate_value_Ioo h.le hc.continuousOn (show 0 ∈ Set.Ioo (f l) (f r) from ⟨hl,hr⟩)

lemma fall {f : ℝ → ℝ} (hc : Continuous f) {l r : ℝ} (h : l < r)
    (hl : 0 < f l) (hr : f r < 0) :
    ∃ t, (l < t ∧ t < r) ∧ f t = 0 :=
  intermediate_value_Ioo' h.le hc.continuousOn (show 0 ∈ Set.Ioo (f r) (f l) from ⟨hr,hl⟩)

open Polynomial in
private lemma zeros {f : ℝ → ℝ} {n : ℕ} (p : ℝ[X]) (h0 : 0 < f 0)
    (he : ∀ t, p.eval t = f t) (hd : p.natDegree ≤ n) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ f t = 0) ∧ s.card ≤ n := by
  classical
  have hp : p ≠ 0 := by
    intro h
    rw [← he,h,eval_zero] at h0
    exact (lt_irrefl _) h0
  refine ⟨p.roots.toFinset, ?_, ?_⟩
  · intro t
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, he]
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd)

open Polynomial in
theorem axialRoots {A m b : ℝ} (hA : 0 < A) (hm : 0 < m) (hb : 0 < b) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ 0 < t ∧ P A m b t = 0) ∧ s.card = 2 := by
  classical
  have hc : Continuous (P A m b) := by unfold P; fun_prop
  have h0 : 0 < P A m b 0 := by simpa [P] using mul_pos hm hA
  let r := Real.sqrt A
  have hr : 0 < r := Real.sqrt_pos.mpr hA
  have hr2 : r^2 = A := Real.sq_sqrt hA.le
  have hrp : P A m b r < 0 := by unfold P; rw [hr2]; linarith
  let x := 2*r + (m+8)/b
  have hx : 2*r < x := lt_add_of_pos_right _ (by positivity)
  have hx2 : 2*A < x^2 := by nlinarith
  have hx3 : 8 < b*x-m := by
    unfold x
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
    nlinarith
  have hp : 0 < P A m b x := by
    unfold P
    nlinarith only [hx2, mul_pos (sub_pos.mpr hx3) (show 0 < x^2-A by linarith)]
  have hn : P A m b (-x) < 0 := by
    unfold P
    rw [neg_sq]
    have h1 : b*(-x)-m < 0 := sub_neg.mpr ((mul_neg_of_pos_of_neg hb
      (neg_neg_of_pos (by linarith : 0 < x))).trans hm)
    exact sub_neg.mpr ((mul_neg_of_neg_of_pos h1 (show 0 < x^2-A by linarith)).trans_le (by positivity))
  obtain ⟨n,⟨_,hn0⟩,hen⟩ := rise hc (show -x < 0 by linarith) hn h0
  obtain ⟨u,⟨hu,hur⟩,heu⟩ := fall hc hr h0 hrp
  obtain ⟨v,⟨hrv,_⟩,hev⟩ := rise hc (show r < x by linarith) hrp hp
  obtain ⟨s,hs,hs3⟩ := zeros ((C b * X - C m)*(X^2 - C A) - 4*X^2)
    (n := 3) h0 (by intro t; simp [P]) (by compute_degree!)
  let w := s.filter (fun t => 0 < t)
  have hw (t : ℝ) : t ∈ w ↔ 0 < t ∧ P A m b t = 0 := by
    rw [Finset.mem_filter,hs,and_comm]
  refine ⟨w,hw,le_antisymm ?_ ?_⟩
  · have hsub : insert n w ⊆ s := Finset.insert_subset ((hs n).mpr hen) (Finset.filter_subset _ _)
    have hnw : n ∉ w := fun h => not_le_of_gt hn0 ((hw n).mp h).1.le
    have h := (Finset.card_le_card hsub).trans hs3
    rw [Finset.card_insert_of_not_mem hnw] at h
    omega
  · have hsub : ({u,v} : Finset ℝ) ⊆ w := by
      exact Finset.insert_subset ((hw u).mpr ⟨hu,heu⟩) (Finset.singleton_subset_iff.mpr ((hw v).mpr ⟨hr.trans hrv,hev⟩))
    simpa [ne_of_lt (hur.trans hrv)] using Finset.card_le_card hsub

private lemma leftSign {A m g : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g) :
    ∃ t, t < 0 ∧ F A m g t < 0 := by
  let r := 1+m+12*A/g^2
  have hd : 0 < 12*A/g^2 := by positivity
  have h1 : 1 < r := by unfold r; linarith
  have hr : 0 < r := by linarith
  have hm' : m < r := by unfold r; linarith
  have hr2 : 12*A < g^2*r^2 := by
    have h : 12*A/g^2 < r^2 := by
      have hl : 12*A/g^2 < r := by unfold r; linarith
      nlinarith
    rw [mul_comm (g^2)]
    exact (div_lt_iff₀ (by positivity : 0 < g^2)).mp h
  have h2 : (r+m)^2 + 4*(r+m) < 12*r^2 := by nlinarith
  have h3 : (r+m)^2*(r^2+A)+4*(r+m)*r^2 < 12*r^2*(r^2+A) := by
    nlinarith only [mul_lt_mul_of_pos_right h2 (show 0 < r^2+A by positivity),
      mul_pos (add_pos hr hm) hA]
  refine ⟨-r,by linarith,?_⟩
  unfold F H
  linear_combination A*h3 + (r^2*(r^2+A))*hr2

open Polynomial in
theorem radii {A m g : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ good A m g t) ∧ s.card ≤ 4 := by
  classical
  have hc : Continuous (F A m g) := by unfold F H; fun_prop
  have h0 : 0 < F A m g 0 := by
    convert (show 0 < A^2*m^2 by positivity) using 1
    unfold F H
    ring
  have h1 : F A m g m < 0 := by
    unfold F
    rw [sub_self,mul_zero,zero_mul,zero_sub]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨l,hl,hfl⟩ := leftSign hA hm hg
  obtain ⟨u,⟨_,hu⟩,heu⟩ := rise hc hl hfl h0
  obtain ⟨v,⟨hv,hvm⟩,hev⟩ := fall hc hm h0 h1
  obtain ⟨s,hs,hs6⟩ := zeros
    (C A*(X-C m)*((X-C m)*(X^2+C A)-4*X^2)-C g^2*X^4*(X^2+C A))
    (n := 6) h0 (by intro t; simp [F,H]) (by compute_degree!)
  let w := s.filter (good A m g)
  have hw (t : ℝ) : t ∈ w ↔ good A m g t := by
    rw [Finset.mem_filter, hs]
    exact and_iff_right_of_imp fun h => h.2.1
  have hvw : v ∉ w := fun h => not_le_of_gt hvm ((hw v).mp h).1.le
  have huw : u ∉ insert v w := by
    rw [Finset.mem_insert,hw]
    exact not_or.mpr ⟨ne_of_lt (hu.trans hv),fun h => not_le_of_gt hu (hm.trans h.1).le⟩
  have hsub : insert u (insert v w) ⊆ s := Finset.insert_subset ((hs u).mpr heu)
    (Finset.insert_subset ((hs v).mpr hev) (Finset.filter_subset _ _))
  have h := (Finset.card_le_card hsub).trans hs6
  rw [Finset.card_insert_of_not_mem huw,Finset.card_insert_of_not_mem hvw] at h
  exact ⟨w,hw,by omega⟩

end Cross

/-! ## Witness -/


namespace Cross

/-- A sufficient condition for the strict angular cut on [l,r]. -/
def cut (A m g l r : ℝ) := g*l*(r^2+A) < 2*A*(l-m)

private lemma allowed {A m g l r t : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g)
    (hl : m < l) (h : cut A m g l r) (ht : l < t) (hr : t < r) :
    g*t*(t^2+A) < 2*A*(t-m) := by
  have h1 := hm.trans hl
  have h2 := h1.trans ht
  have h3 : t^2 < r^2 := by nlinarith
  unfold cut at h
  apply lt_of_mul_lt_mul_left _ h1.le
  linear_combination t*h + (g*l*t)*h3 + (2*A*m)*ht

/-- Strict inequalities defining a region of maximal imaging. -/
def region (A m g : ℝ) :=
  m < 6/25 ∧
  F A m g (6/25) < 0 ∧ 0 < F A m g (1/2) ∧ F A m g (7/3) < 0 ∧
  0 < F A m g 4 ∧ F A m g (28/5) < 0 ∧
  cut A m g (6/25) (1/2) ∧ cut A m g (1/2) 4 ∧ cut A m g 4 (28/5)

theorem witness : region ((Real.sqrt (7/3))^4) (1/5) (1/4) := by
  rw [show Real.sqrt (7/3)^4 = (7/3:ℝ)^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]]
  norm_num [region,cut,F,H]

theorem four {A m g : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g)
    (h : region A m g) {s : Finset ℝ} (hs : ∀ t, t ∈ s ↔ good A m g t)
    (hc : s.card ≤ 4) : s.card = 4 := by
  classical
  obtain ⟨hm0,h0,h1,h2,h3,h4,k0,k1,k2⟩ := h
  have cont : Continuous (F A m g) := by unfold F H; fun_prop
  obtain ⟨x,⟨xl,xr⟩,fx⟩ := rise cont (by norm_num : (6/25:ℝ) < 1/2) h0 h1
  obtain ⟨y,⟨yl,yr⟩,fy⟩ := fall cont (by norm_num : (1/2:ℝ) < 7/3) h1 h2
  obtain ⟨z,⟨zl,zr⟩,fz⟩ := rise cont (by norm_num : (7/3:ℝ) < 4) h2 h3
  obtain ⟨w,⟨wl,wr⟩,fw⟩ := fall cont (by norm_num : (4:ℝ) < 28/5) h3 h4
  have hx := (hs x).mpr ⟨by linarith,fx,allowed hA hm hg hm0 k0 xl xr⟩
  have hy := (hs y).mpr ⟨by linarith,fy,allowed hA hm hg (by linarith) k1 yl (by linarith)⟩
  have hz := (hs z).mpr ⟨by linarith,fz,allowed hA hm hg (by linarith) k1 (by linarith) zr⟩
  have hw := (hs w).mpr ⟨by linarith,fw,allowed hA hm hg (by linarith) k2 wl wr⟩
  have hsub : ({x,y,z,w} : Finset ℝ) ⊆ s := by
    exact Finset.insert_subset hx (Finset.insert_subset hy (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr hw)))
  have hxy := xr.trans yl
  have hyz := yr.trans zl
  have hzw := zr.trans wl
  apply le_antisymm hc
  simpa [hxy.ne,hyz.ne,hzw.ne,(hxy.trans hyz).ne,(hyz.trans hzw).ne,
    ((hxy.trans hyz).trans hzw).ne] using Finset.card_le_card hsub

end Cross

/-! ## Fibers -/


namespace Cross

def axial (z : ℂ) := z.re = 0 ∨ z.im = 0

private lemma packets {s : Finset ℝ} (p : ℝ → Finset ℂ) (n : ℕ)
    (hr : ∀ t ∈ s, ∀ z ∈ p t, T z = t) (hc : ∀ t ∈ s, (p t).card = n) :
    ∃ w : Finset ℂ, (∀ z, z ∈ w ↔ ∃ t ∈ s, z ∈ p t) ∧ w.card = s.card*n := by
  classical
  have hd : (s : Set ℝ).PairwiseDisjoint p := by
    intro t ht u hu hne
    exact Finset.disjoint_left.mpr fun z hz hw => hne ((hr t ht z hz).symm.trans (hr u hu z hw))
  refine ⟨s.biUnion p,fun _ => Finset.mem_biUnion,?_⟩
  rw [Finset.card_biUnion hd,Finset.sum_congr rfl hc]
  simp

private def two (r : ℝ) : Finset ℂ := by
  classical
  exact {⟨Real.sqrt r,0⟩,⟨-Real.sqrt r,0⟩}

private lemma memTwo {r : ℝ} (hr : 0 < r) (z : ℂ) :
    z ∈ two r ↔ z.im = 0 ∧ z.re^2 = r := by
  have h : z.re^2 = r ↔ z.re = Real.sqrt r ∨ z.re = -Real.sqrt r := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg,Real.sq_sqrt hr.le]
  rw [h]
  simp only [two,Finset.mem_insert,Finset.mem_singleton,Complex.ext_iff,or_and_right]
  rw [← or_and_right, and_comm]

private lemma horizontal {A m b : ℝ} (hA : 0 < A) (hm : 0 < m) (hb : 0 < b) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z.im = 0 ∧ P A m b (z.re^2) = 0) ∧ s.card = 4 := by
  classical
  obtain ⟨u,hu,cu⟩ := axialRoots hA hm hb
  have hc (r : ℝ) (h : r ∈ u) : (two r).card = 2 := by
    have hr := Real.sqrt_pos.mpr ((hu r).mp h).1
    have hne : Real.sqrt r ≠ -Real.sqrt r := by linarith
    simp [two,Complex.ext_iff,hne]
  have hr (t : ℝ) (ht : t ∈ u) (z : ℂ) (hz : z ∈ two t) : T z = t := by
    obtain ⟨h,k⟩ := (memTwo ((hu t).mp ht).1 z).mp hz
    simp [T,h,k]
  obtain ⟨s,hs,cs⟩ := packets two 2 hr hc
  refine ⟨s,?_,by rw [cs,cu]⟩
  intro z
  rw [hs]
  constructor
  · rintro ⟨r,hr',h⟩
    obtain ⟨hp,he⟩ := (hu r).mp hr'
    obtain ⟨hy,hx⟩ := (memTwo hp z).mp h
    exact ⟨hy,by rw [hx,he]⟩
  · rintro ⟨hy,hx⟩
    have hp : 0 < z.re^2 := by
      refine lt_of_le_of_ne (sq_nonneg _) ?_
      intro h
      rw [← h] at hx
      simp [P,hm.ne',hA.ne'] at hx
    exact ⟨_,(hu _).mpr ⟨hp,hx⟩,(memTwo hp z).mpr ⟨hy,rfl⟩⟩

private def flip (z : ℂ) : ℂ := ⟨z.im,z.re⟩

theorem axes {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (hg : 0 < g) (hg' : g < 1) :
    ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z ∈ images a m g ∧ axial z) ∧ s.card = 8 := by
  classical
  have hA := pow_pos ha 4
  obtain ⟨s,hs,cs⟩ := horizontal hA hm (sub_pos.mpr hg')
  obtain ⟨u,hu,cu⟩ := horizontal hA hm (show 0 < 1+g by positivity)
  let w := u.image flip
  have hw (z : ℂ) : z ∈ w ↔ z.re = 0 ∧ P (a^4) m (1+g) (z.im^2) = 0 := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (hu p).mp hp
    · intro h
      exact ⟨flip z,(hu _).mpr h,rfl⟩
  have inj : Function.Injective flip := fun x y h => congrArg flip h
  have cw : w.card = 4 := (Finset.card_image_of_injective _ inj).trans cu
  have hd : Disjoint s w := by
    apply Finset.disjoint_left.mpr
    intro z hz hk
    have h := ((hs z).mp hz).2
    rw [((hw z).mp hk).1] at h
    simp [P,hA.ne',hm.ne'] at h
  refine ⟨s ∪ w,?_,by rw [Finset.card_union_of_disjoint hd,cs,cw]⟩
  intro z
  rw [Finset.mem_union,hs,hw,components ha hm]
  unfold axial T U
  by_cases hx : z.re = 0
  · have e : B (a^4) m g (0^2+z.im^2) (0^2-z.im^2)*(0^2-z.im^2) +
        D (a^4) m g (0^2+z.im^2) (0^2-z.im^2) = P (a^4) m (1+g) (z.im^2) := by
      unfold B D H P
      ring
    rw [hx,e]
    have hn : P (a^4) m (1-g) (0^2) ≠ 0 := by simp [P,hm.ne',hA.ne']
    simp only [hn,and_false,false_or,true_and,mul_zero,zero_mul,and_true,true_or]
  by_cases hy : z.im = 0
  · have e : B (a^4) m g (z.re^2+0^2) (z.re^2-0^2)*(z.re^2-0^2) +
        D (a^4) m g (z.re^2+0^2) (z.re^2-0^2) = P (a^4) m (1-g) (z.re^2) := by
      unfold B D H P
      ring
    rw [hy,e]
    simp [hx]
  simp [hx,hy]

def Xcoord (A m g t : ℝ) := (t+angle A m g t)/2
def Ycoord (A m g t : ℝ) := (t-angle A m g t)/2

lemma positive {A m g t : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g)
    (h : good A m g t) : 0 < Xcoord A m g t ∧ 0 < Ycoord A m g t := by
  have ht := hm.trans h.1
  have hp := sub_pos.mpr h.1
  have hu : angle A m g t < t := by
    rw [angle,div_lt_iff₀ (by positivity : 0 < 2*A*(t-m))]
    linear_combination t*h.2.2
  exact ⟨by unfold Xcoord angle; positivity, half_pos (sub_pos.mpr hu)⟩

theorem off {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (hg : 0 < g) (z : ℂ) :
    z ∈ images a m g ∧ ¬ axial z ↔
    ∃ t, good (a^4) m g t ∧ z.re^2 = Xcoord (a^4) m g t ∧ z.im^2 = Ycoord (a^4) m g t := by
  have hA := pow_pos ha 4
  rw [components ha hm]
  constructor
  · rintro ⟨⟨he,hb⟩,hn⟩
    obtain ⟨hx,hy⟩ := not_or.mp hn
    have h1 := (mul_eq_zero.mp hb).resolve_right
      (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)
    rw [h1,zero_mul,zero_add] at he
    have h2 := sq_pos_of_ne_zero hx
    have h3 := sq_pos_of_ne_zero hy
    obtain ⟨ht,hu⟩ := (radial (t := T z) (u := U z) hA (by unfold T; linarith)
      (by unfold T U; linarith) (by unfold T U; linarith)).mp ⟨h1,he⟩
    refine ⟨T z,ht,?_,?_⟩ <;> simp only [Xcoord,Ycoord] <;> rw [← hu] <;> unfold T U <;> ring
  · rintro ⟨t,ht,hx,hy⟩
    obtain ⟨hp,hq⟩ := positive hA hm hg ht
    rw [← hx] at hp
    rw [← hy] at hq
    have hT : T z = t := by unfold T; rw [hx,hy]; unfold Xcoord Ycoord; ring
    have hU : U z = angle (a^4) m g t := by unfold U; rw [hx,hy]; unfold Xcoord Ycoord; ring
    obtain ⟨hb,hd⟩ := (radial (t := T z) (u := U z) hA (by unfold T; linarith)
      (by unfold T U; linarith) (by unfold T U; linarith)).mpr (by rw [hT]; exact ⟨ht,hU⟩)
    refine ⟨by simp [hb,hd],?_⟩
    rintro (h|h)
    · simp [h] at hp
    · simp [h] at hq

private def grid (x y : ℝ) : Finset ℂ := by
  classical
  exact {⟨x,y⟩,⟨x,-y⟩,⟨-x,y⟩,⟨-x,-y⟩}

private def orbit (A m g t : ℝ) :=
  grid (Real.sqrt (Xcoord A m g t)) (Real.sqrt (Ycoord A m g t))

private lemma memOrbit {A m g t : ℝ} (hA : 0 < A) (hm : 0 < m) (hg : 0 < g)
    (h : good A m g t) (z : ℂ) :
    z ∈ orbit A m g t ↔ z.re^2 = Xcoord A m g t ∧ z.im^2 = Ycoord A m g t := by
  obtain ⟨hp,hq⟩ := positive hA hm hg h
  have eq (x r : ℝ) (hr : 0 < r) : x^2 = r ↔ x = Real.sqrt r ∨ x = -Real.sqrt r := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg,Real.sq_sqrt hr.le]
  rw [eq _ _ hp,eq _ _ hq]
  simp only [orbit,grid,Finset.mem_insert,Finset.mem_singleton,Complex.ext_iff,
    or_and_right,and_or_left,or_assoc]
  exact or_congr Iff.rfl or_left_comm

theorem count {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    {s : Finset ℝ} (hs : ∀ t, t ∈ s ↔ good (a^4) m g t) :
    (images a m g).Finite ∧ (images a m g).ncard = 8+s.card*4 := by
  classical
  have hA := pow_pos ha 4
  obtain ⟨ax,hax,cax⟩ := axes ha hm hg hg'
  have rad (t : ℝ) (ht : t ∈ s) (z : ℂ) (hz : z ∈ orbit (a^4) m g t) : T z = t := by
    obtain ⟨hx,hy⟩ := (memOrbit hA hm hg ((hs t).mp ht) z).mp hz
    unfold T
    rw [hx,hy]
    unfold Xcoord Ycoord
    ring
  have card (t : ℝ) (ht : t ∈ s) : (orbit (a^4) m g t).card = 4 := by
    obtain ⟨hx,hy⟩ := positive hA hm hg ((hs t).mp ht)
    have ne (r : ℝ) (hr : 0 < r) : Real.sqrt r ≠ -Real.sqrt r := by
      linarith [Real.sqrt_pos.mpr hr]
    simp [orbit,grid,Complex.ext_iff,ne _ hx,ne _ hy]
  obtain ⟨b,hb,cb⟩ := packets _ 4 rad card
  have ih (z : ℂ) : z ∈ b ↔ z ∈ images a m g ∧ ¬ axial z := by
    rw [hb,off ha hm hg]
    constructor
    · rintro ⟨t,ht,hz⟩
      have h := (hs t).mp ht
      exact ⟨t,h,(memOrbit hA hm hg h z).mp hz⟩
    · rintro ⟨t,ht,hz⟩
      exact ⟨t,(hs t).mpr ht,(memOrbit hA hm hg ht z).mpr hz⟩
  have hd : Disjoint ax b := Finset.disjoint_left.mpr fun z h k =>
    ((ih z).mp k).2 ((hax z).mp h).2
  have eq : images a m g = ↑(ax ∪ b : Finset ℂ) := by
    ext z
    rw [Finset.mem_coe,Finset.mem_union,hax,ih]
    by_cases h : axial z <;> simp [h]
  rw [eq]
  refine ⟨Finset.finite_toSet _,?_⟩
  rw [Set.ncard_eq_toFinset_card _ (Finset.finite_toSet _)]
  simp only [Finset.finite_toSet_toFinset,Finset.card_union_of_disjoint hd,cax,cb]

end Cross

/-! ## Cross -/


namespace Cross

theorem formula {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (hg : 0 < g) (hg' : g < 1) :
    ∃ s : Finset ℝ, (∀ t, t ∈ s ↔ good (a^4) m g t) ∧ s.card ≤ 4 ∧
    (images a m g).Finite ∧ (images a m g).ncard = 8+s.card*4 := by
  obtain ⟨s,hs,hc⟩ := radii (pow_pos ha 4) hm hg
  exact ⟨s,hs,hc,count ha hm hg hg' hs⟩

theorem maximal {a m g : ℝ} (ha : 0 < a) (hm : 0 < m) (hg : 0 < g) (hg' : g < 1)
    (hr : region (a^4) m g) : (images a m g).Finite ∧ (images a m g).ncard = 24 := by
  obtain ⟨s,hs,hc,hf,he⟩ := formula ha hm hg hg'
  rw [four (pow_pos ha 4) hm hg hr hs hc] at he
  exact ⟨hf,he⟩

theorem sharp :
    (∀ a m g : ℝ, 0 < a → 0 < m → 0 < g → g < 1 →
      (images a m g).Finite ∧ (images a m g).ncard ≤ 24) ∧
    (∃ a m g : ℝ, 0 < a ∧ 0 < m ∧ 0 < g ∧ g < 1 ∧
      (images a m g).Finite ∧ (images a m g).ncard = 24) := by
  constructor
  · intro a m g ha hm hg hg'
    obtain ⟨s,_,hc,hf,he⟩ := formula ha hm hg hg'
    exact ⟨hf,by omega⟩
  · have ha : 0 < Real.sqrt (7/3) := by positivity
    refine ⟨Real.sqrt (7/3),1/5,1/4,ha,by norm_num,by norm_num,by norm_num,
      maximal ha (by norm_num) (by norm_num) (by norm_num) witness⟩

end Cross
end

#print axioms Cross.formula
#print axioms Cross.maximal
#print axioms Cross.sharp

