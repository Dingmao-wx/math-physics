import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

def Q (n p : ℝ) := n*(3*p^2-2)*p^3+(2-n)*(2-p^2)^3
def L (n p : ℝ) := p^3*(p^2+2)/Q n p
def Z (n p : ℝ) := p^2*L n p
def F (n p : ℝ) := Z n p - n*(p^2-1)*L n p^2
def P (w : ℝ) := w^11+w^10-47*w^9-243*w^8-390*w^7+186*w^6+1362*w^5+
  1674*w^4+693*w^3-43*w^2+269*w-7
def dp (w : ℝ) := 11*w^10+10*w^9-423*w^8-1944*w^7-2730*w^6+1116*w^5+
  6810*w^4+6696*w^3+2079*w^2-86*w+269
def ray (n : ℝ) := n = 1 ∨ n = 2
def cap := √2
lemma cap2 : cap^2 = 2 := Real.sq_sqrt (by norm_num)
lemma bounds : 7/5 < cap ∧ cap < 3/2 := by
  have : 0 ≤ cap := Real.sqrt_nonneg _
  constructor <;> nlinarith [cap2]
variable {n p w : ℝ}
lemma qpos (hn : ray n) (hp : p ∈ Icc 1 cap) : 0 < Q n p := by
  have h : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have a : 0 < 3*p^2-2 := by nlinarith [hp.1]
  have b : 0 ≤ 2-p^2 := by nlinarith [hp.2,cap2]
  have i : 0 < n := by rcases hn with rfl|rfl <;> norm_num
  have j : 0 ≤ 2-n := by rcases hn with rfl|rfl <;> norm_num
  unfold Q
  positivity

lemma dP (w : ℝ) : HasDerivAt P (dp w) w := by
  have h := hasDerivAt_id' w
  have a := ((((h.pow 11).add (h.pow 10)).sub ((h.pow 9).const_mul 47)).sub
    ((h.pow 8).const_mul 243)).sub ((h.pow 7).const_mul 390)
  have b := (((a.add ((h.pow 6).const_mul 186)).add ((h.pow 5).const_mul 1362)).add
    ((h.pow 4).const_mul 1674)).add ((h.pow 3).const_mul 693)
  convert ((b.sub ((h.pow 2).const_mul 43)).add (h.const_mul 269)).sub_const 7 using 1
  unfold dp
  ring

lemma dp_pos (hw : w ∈ Icc 0 (1/2)) : 0 < dp w := by
  have hw0 := hw.1
  have hw1 : w ≤ 1 := by linarith [hw.2]
  have h (i : ℕ) (hi : 4 ≤ i) : w^i ≤ w^4 :=
    pow_le_pow_of_le_one hw0 hw1 hi
  unfold dp
  linarith only [h 8 (by decide),h 7 (by decide),h 6 (by decide),hw.2,
    pow_nonneg hw0 10,pow_nonneg hw0 9,pow_nonneg hw0 5,pow_nonneg hw0 4,
    pow_nonneg hw0 3,pow_nonneg hw0 2]

def slope (n p : ℝ) := if n=1 then
  -(p^4*(2-p^2)*(p+1)*P (p-1))/Q n p^3
  else 16*p^10*(p^2-2)*(3*p^4+4)/Q n p^3

lemma dF (hn : ray n) (hp : p ∈ Icc 1 cap) : HasDerivAt (F n) (slope n p) p := by
  have h := hasDerivAt_id' p
  have q := (qpos hn hp).ne'
  have a := (((((h.pow 2).const_mul 3).sub_const 2).const_mul n).mul (h.pow 3)).add
    ((((h.pow 2).const_sub 2).pow 3).const_mul (2-n))
  have b := ((h.pow 3).mul ((h.pow 2).add_const 2)).div a q
  have c := ((h.pow 2).mul b).sub (((((h.pow 2).sub_const 1).const_mul n)).mul (b.pow 2))
  convert c using 1
  change slope n p = _
  unfold slope
  rcases hn with rfl|rfl
  · rw [if_pos rfl]
    unfold Q at q ⊢
    generalize hy : 1 * (3 * p ^ 2 - 2) * p ^ 3 + (2 - 1) * (2 - p ^ 2) ^ 3 = y at q ⊢
    unfold P
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    <;> rw [← hy] <;> ring
  · rw [if_neg (by norm_num : (2:ℝ) ≠ 1)]
    unfold Q at q ⊢
    generalize hy : 2 * (3 * p ^ 2 - 2) * p ^ 3 + (2 - 2) * (2 - p ^ 2) ^ 3 = y at q ⊢
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    <;> rw [← hy] <;> ring


lemma monoP : StrictMonoOn P (Icc 0 (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun w _ => (dP w).continuousAt.continuousWithinAt)
  intro w hw
  rw [(dP w).deriv]
  exact dp_pos (interior_subset hw)

lemma rootP : ∃ c ∈ Ioo 1 cap, P (c-1) = 0 := by
  have h : (0:ℝ) ∈ Icc (P 0) (P (1/30)) := by
    norm_num [P,mem_Icc]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/30)
    (fun x _ => (dP x).continuousAt.continuousWithinAt) h
  have hh : 0 < w := hw.1.lt_of_ne (by intro e; rw [← e] at he; norm_num [P] at he)
  exact ⟨w+1,⟨by linarith,by linarith [hw.2,bounds.1]⟩,by simpa using he⟩

lemma rangeP (hp : p ∈ Icc 1 cap) : p-1 ∈ Icc 0 (1/2) :=
  ⟨by linarith [hp.1], by linarith [hp.2,bounds.2]⟩

lemma s1 (hp : p ∈ Ico 1 cap) :
    ∃ k : ℝ, 0 < k ∧ slope 1 p = -k * P (p-1) := by
  have a : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have b : 0 < 2-p^2 := by nlinarith [cap2,hp.2]
  have q := qpos (Or.inl rfl : ray 1) (Ico_subset_Icc_self hp)
  refine ⟨p^4*(2-p^2)*(p+1)/Q 1 p^3,by positivity,?_⟩
  simp only [slope,if_true]
  ring

lemma s2 (hp : p ∈ Ico 1 cap) : slope 2 p < 0 := by
  have a : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have b : p^2-2 < 0 := by nlinarith [cap2,hp.2]
  have q := qpos (Or.inr rfl : ray 2) (Ico_subset_Icc_self hp)
  rw [slope,if_neg (by norm_num : (2:ℝ) ≠ 1)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) b) (by positivity)) (by positivity)

lemma endpoints : F 1 1 = 3/2 ∧ F 2 1 = 3/2 ∧ F 1 cap = 1 ∧ F 2 cap = 1/2 := by
  have h : cap^3 = 2*cap := by rw [pow_succ,cap2]
  have a : 0 < cap := by linarith [bounds.1]
  norm_num [F,Z,L,Q,cap2,h]
  <;> field_simp <;> ring <;> trivial

def once (f : ℝ → ℝ) (a b D : ℝ) := ∃! p, p ∈ Ioo a b ∧ f p = D
lemma incCount {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) (D : ℝ) :
    (once f a b D ↔ f a < D ∧ D < f b) ∧
    (∀ p ∈ Ioo a b, f p = D → once f a b D) := by
  have u (x : ℝ) (hx : x ∈ Ioo a b) (e : f x = D) : once f a b D := by
    refine ⟨x,⟨hx,e⟩,fun y hy => hm.injOn (Ioo_subset_Icc_self hy.1)
      (Ioo_subset_Icc_self hx) (hy.2.trans e.symm)⟩
  refine ⟨⟨?_,?_⟩,u⟩
  · rintro ⟨x,⟨hx,rfl⟩,_⟩
    exact ⟨hm (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hx) hx.1,
      hm (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr hab.le) hx.2⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc hab.le hc (show D ∈ Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
    exact u x ⟨hx.1.lt_of_ne (fun t => ha.ne (by rw [t,e])),
      hx.2.lt_of_ne (fun t => hb.ne (by rw [← t,e]))⟩ e

end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {c p n : ℝ}
def Cut (c : ℝ) := c ∈ Ioo 1 cap ∧ P (c-1) = 0
lemma cuts : ∃ c, Cut c := by
  obtain ⟨c,h,e⟩ := rootP
  exact ⟨c,h,e⟩

lemma leftSign (hc : Cut c) (hp : p ∈ Ico 1 c) : 0 < slope 1 p := by
  have h : p ∈ Ico 1 cap := ⟨hp.1,hp.2.trans hc.1.2⟩
  obtain ⟨k,hk,e⟩ := s1 h
  have z := monoP (rangeP (Ico_subset_Icc_self h)) (rangeP (Ioo_subset_Icc_self hc.1))
    (sub_lt_sub_right hp.2 1)
  rw [hc.2] at z
  rw [e]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hk) z

lemma rightSign (hc : Cut c) (hp : p ∈ Ioo c cap) : slope 1 p < 0 := by
  have h : p ∈ Ico 1 cap := ⟨(hc.1.1.trans hp.1).le,hp.2⟩
  obtain ⟨k,hk,e⟩ := s1 h
  have z := monoP (rangeP (Ioo_subset_Icc_self hc.1)) (rangeP (Ico_subset_Icc_self h))
    (sub_lt_sub_right hp.1 1)
  rw [hc.2] at z
  rw [e]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hk) z

lemma foldSign (hc : Cut c) :
    slope 1 c = 0 ∧ ∃ v < 0, HasDerivAt (slope 1) v c := by
  have hp := hc.1
  have a : 0 < c := lt_of_lt_of_le zero_lt_one hp.1.le
  have b : 0 < 2-c^2 := by nlinarith [cap2,hp.2]
  have q := qpos (Or.inl rfl : ray 1) (Ioo_subset_Icc_self hp)
  have h := hasDerivAt_id' c
  have v := (dP (c-1)).comp c (h.sub_const 1)
  have dq := (((((h.pow 2).const_mul 3).sub_const 2).const_mul 1).mul (h.pow 3)).add
    ((((h.pow 2).const_sub 2).pow 3).const_mul (2-1))
  have der := (((((h.pow 4).mul ((h.pow 2).const_sub 2)).mul (h.add_const 1)).mul v).neg).div
    (dq.pow 3) (pow_ne_zero 3 q.ne')
  constructor
  · simp [slope,hc.2]
  · rw [show slope 1 = fun p => -(p^4*(2-p^2)*(p+1)*P (p-1))/Q 1 p^3 by funext p; simp [slope]]
    refine ⟨_,?_,der⟩
    have dz := dp_pos (rangeP (Ioo_subset_Icc_self hp))
    simp only [Function.comp_apply,hc.2,mul_zero,zero_add,zero_mul,sub_zero,neg_zero]
    apply div_neg_of_neg_of_pos
    · apply mul_neg_of_neg_of_pos
      · apply neg_neg_of_pos
        positivity
      · exact pow_pos q _
    · exact pow_pos (pow_pos q _) _

lemma contF (hn : ray n) : ContinuousOn (F n) (Icc 1 cap) :=
  fun _ h => (dF hn h).continuousAt.continuousWithinAt

lemma increasing (hc : Cut c) : StrictMonoOn (F 1) (Icc 1 c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((contF (Or.inl rfl)).mono
    (Icc_subset_Icc_right hc.1.2.le))
  intro p hp
  rw [interior_Icc] at hp
  rw [(dF (Or.inl rfl) (show p ∈ Icc 1 cap from ⟨hp.1.le,(hp.2.trans hc.1.2).le⟩)).deriv]
  exact leftSign hc ⟨hp.1.le,hp.2⟩

lemma decreasing (hc : Cut c) : StrictAntiOn (F 1) (Icc c cap) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((contF (Or.inl rfl)).mono
    (Icc_subset_Icc_left hc.1.1.le))
  intro p hp
  rw [interior_Icc] at hp
  rw [(dF (Or.inl rfl) (show p ∈ Icc 1 cap from ⟨(hc.1.1.trans hp.1).le,hp.2.le⟩)).deriv]
  exact rightSign hc hp

lemma edges : StrictAntiOn (F 2) (Icc 1 cap) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (contF (Or.inr rfl))
  intro p hp
  rw [interior_Icc] at hp
  rw [(dF (Or.inr rfl) (Ioo_subset_Icc_self hp)).deriv]
  exact s2 ⟨hp.1.le,hp.2⟩

def Counts (f : ℝ → ℝ) (a b D : ℝ) (cond : Prop) :=
  (once f a b D ↔ cond) ∧ (∀ p ∈ Ioo a b, f p = D → once f a b D)

lemma decCount {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (h : ContinuousOn f (Icc a b))
    (hm : StrictAntiOn f (Icc a b)) (D : ℝ) : Counts f a b D (f b < D ∧ D < f a) := by
  have g : StrictMonoOn (fun x => -f x) (Icc a b) :=
    fun _ hx _ hy hxy => neg_lt_neg (hm hx hy hxy)
  simpa only [Counts,once,neg_inj,neg_lt_neg_iff,and_comm] using incCount hab h.neg g (-D)

theorem diagram (hc : Cut c) (D : ℝ) :
    3/2 < F 1 c ∧
    Counts (F 1) 1 c D (3/2 < D ∧ D < F 1 c) ∧
    Counts (F 1) c cap D (1 < D ∧ D < F 1 c) ∧
    Counts (F 2) 1 cap D (1/2 < D ∧ D < 3/2) := by
  obtain ⟨a,b,d,e⟩ := endpoints
  have h := hc.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [← a]
    exact increasing hc (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1
  · rw [← a]
    exact incCount h.1 ((contF (Or.inl rfl)).mono (Icc_subset_Icc_right h.2.le)) (increasing hc) D
  · have l := decCount h.2 ((contF (Or.inl rfl)).mono (Icc_subset_Icc_left h.1.le)) (decreasing hc) D
    rwa [d] at l
  · have l := decCount (h.1.trans h.2) (contF (Or.inr rfl)) edges D
    rwa [b,e] at l
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

def T (p : ℝ) := (p^2-1)/p^4
def J (u : ℝ) := √(2/(1+√(1-4*u)))
def K (u : ℝ) := 2*J u/(2-J u^2)
def H (u : ℝ) := J u^5*(J u^2+2)/(2-J u^2)^3
def S (u : ℝ) := K u + 4*u*H u
variable {p u v x d : ℝ}
lemma j0 : J 0 = 1 := by norm_num [J]
lemma k0 : K 0 = 2 := by norm_num [K,j0]
lemma h0 : H 0 = 3 := by norm_num [H,j0]
lemma s0 : S 0 = 2 := by norm_num [S,k0]

lemma jpos (u : ℝ) : 0 < J u := by unfold J; positivity
lemma j2 (u : ℝ) : J u^2 = 2/(1+√(1-4*u)) := Real.sq_sqrt (by positivity)
lemma jlt (h : u < 1/4) : 0 < 2-J u^2 := by
  have a := Real.sqrt_pos.mpr (by linarith : 0 < 1-4*u)
  rw [j2,sub_pos,div_lt_iff₀ (by positivity)]
  linarith

lemma tj (h : u < 1/4) : T (J u) = u := by
  have a := Real.sq_sqrt (by linarith : 0 ≤ 1-4*u)
  rw [T,show (4:ℕ) = 2*2 by decide,pow_mul,j2]
  field_simp
  <;> nlinarith

lemma dT (h : 0 < p) : HasDerivAt T (2*(2-p^2)/p^5) p := by
  have a := hasDerivAt_id' p
  convert ((a.pow 2).sub_const 1).div (a.pow 4) (by positivity) using 1
  field_simp
  <;> ring

lemma dJ (h : u < 1/4) : HasDerivAt J (2*(2-J u^2)/J u^5)⁻¹ u := by
  have a := jlt h
  have b := jpos u
  apply HasDerivAt.of_local_left_inverse _ (dT b) (by positivity)
  · filter_upwards [gt_mem_nhds h] with y hy using tj hy
  · unfold J
    fun_prop (disch := positivity)

lemma dK (h : u < 1/4) : HasDerivAt K (H u) u := by
  have a := dJ h
  have b := jlt h
  have c := jpos u
  convert (a.const_mul 2).div ((a.pow 2).const_sub 2) b.ne' using 1
  unfold H
  field_simp
  <;> ring

lemma dH (h : u < 1/4) : ∃ k > 0, HasDerivAt H k u := by
  have a := dJ h
  have b := jlt h
  have c := jpos u
  have e := ((a.pow 5).mul ((a.pow 2).add_const 2)).div
    (((a.pow 2).const_sub 2).pow 3) (pow_ne_zero _ b.ne')
  refine ⟨_,?_,e⟩
  apply div_pos _ (by positivity)
  apply sub_pos.mpr
  refine lt_trans (b := (0:ℝ)) ?_ (by positivity)
  have neg : -(↑(2:ℕ)*J u^(2-1)*(2*(2-J u^2)/J u^5)⁻¹) < 0 :=
    neg_neg_of_pos (by positivity)
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) neg)

lemma Hmono (h : u < v) (hv : v < 1/4) : H u < H v := by
  have m : StrictMonoOn H (Iio (1/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio _)
    · intro t ht
      obtain ⟨_,_,a⟩ := dH (show t < 1/4 from ht)
      exact a.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,b,a⟩ := dH (show t < 1/4 from (show t ∈ Iio (1/4:ℝ) from interior_subset ht))
      rwa [a.deriv]
  exact m (h.trans hv) hv h

lemma jrange (h : u ∈ Ico 0 (1/4)) : J u ∈ Ico 1 cap := by
  have hh := tj h.2
  have a := jpos u
  rw [T,div_eq_iff (by positivity)] at hh
  constructor
  · nlinarith [mul_nonneg h.1 (pow_nonneg a.le 4)]
  · nlinarith [cap2,bounds.1,jlt h.2]

lemma jint (h : u ∈ Ioo 0 (1/4)) : J u ∈ Ioo 1 cap := by
  refine ⟨?_,(jrange (Ioo_subset_Ico_self h)).2⟩
  have a := jpos u
  have hh := tj h.2
  rw [T,div_eq_iff (by positivity)] at hh
  nlinarith [mul_pos h.1 (pow_pos a 4)]

lemma Tmono : StrictMonoOn T (Ico 1 cap) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro p hp
    exact (dT (zero_lt_one.trans_le hp.1)).continuousAt.continuousWithinAt
  · intro p hp
    have h : p ∈ Ico 1 cap := interior_subset hp
    have a := zero_lt_one.trans_le h.1
    have b : 0 < 2-p^2 := by nlinarith [h.2,cap2]
    rw [(dT a).deriv]
    positivity

lemma jt (hp : p ∈ Ico 1 cap) (ht : T p ∈ Ico 0 (1/4)) : J (T p) = p :=
  Tmono.injOn (jrange ht) hp (tj ht.2)

lemma Sp (h : u < 1/4) :
    S u = 2*J u^3*(3*J u^2-2)/(2-J u^2)^3 := by
  have a := jpos u
  have b := jlt h
  unfold S K H
  conv_lhs => arg 2; arg 1; arg 2; rw [← tj h]
  unfold T
  field_simp
  <;> ring

def pair (d x : ℝ) := 1/√(d-2*x) + 1/√(d+2*x)
lemma pair_eq (hd : 0 < d) (hu : x^2/d^2 < 1/4) :
    pair d x = K (x^2/d^2) / √d := by
  have r : 4*x^2 < d^2 := by
    rw [div_lt_iff₀ (by positivity)] at hu
    linarith
  have m : 0 < d-2*x := by nlinarith
  have n : 0 < d+2*x := by nlinarith
  let u := x^2/d^2
  have a := jpos u
  have b : 0 < 2-J u^2 := jlt hu
  have t : (J u^2-1)*d^2 = x^2*J u^4 := by
    have h : T (J u) = x^2/d^2 := tj hu
    rw [T,div_eq_div_iff (by positivity) (by positivity)] at h
    exact h
  have pr : √(d-2*x)*√(d+2*x) = d*(2-J u^2)/J u^2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt m.le,Real.sq_sqrt n.le,div_pow]
    rw [eq_div_iff (by positivity)]
    linear_combination 4*t
  have su : √(d-2*x)+√(d+2*x) = 2*√d/J u := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [add_sq,Real.sq_sqrt m.le,Real.sq_sqrt n.le,mul_assoc,pr,div_pow,mul_pow,
      Real.sq_sqrt hd.le]
    field_simp
    <;> ring
  unfold pair K
  change _ = (2*J u/(2-J u^2))/√d
  rw [div_add_div _ _ (by positivity : √(d-2*x) ≠ 0) (by positivity : √(d+2*x) ≠ 0),one_mul,mul_one,add_comm,pr,su]
  have k := Real.sq_sqrt hd.le
  have l := Real.sqrt_pos.mpr hd
  generalize √d = r at k l ⊢
  field_simp
  <;> rw [← k] <;> ring

def U (D x y : ℝ) :=
  pair (D+x^2+y^2) x + pair (D+x^2+y^2) y
def V (D s z : ℝ) :=
  (K (s/(D+s+z)^2) + K (z/(D+s+z)^2)) / √(D+s+z)
def Good (D s z : ℝ) :=
  0 < D+s+z ∧ s/(D+s+z)^2 < 1/4 ∧ z/(D+s+z)^2 < 1/4

lemma actual {D x y : ℝ} (h : Good D (x^2) (y^2)) :
    U D x y = V D (x^2) (y^2) := by
  rw [U,V,pair_eq h.1 h.2.1,pair_eq h.1 h.2.2,add_div]

lemma good_swap {D s z : ℝ} (h : Good D s z) : Good D z s := by
  unfold Good
  rw [add_right_comm]
  exact ⟨h.1,h.2.2,h.2.1⟩

lemma swap (D s z : ℝ) : V D s z = V D z s := by
  unfold V
  rw [add_right_comm D s z,add_comm (K _)]

lemma good_soft {D s z : ℝ} (h : 1 < D) (a : 0 ≤ s) (b : 0 ≤ z) : Good D s z := by
  have d : 0 < D+s+z := by linarith
  refine ⟨d,?_,?_⟩ <;> rw [div_lt_iff₀ (by positivity)] <;> nlinarith [sq_nonneg (D+s+z-2)]

end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

def A (D s z : ℝ) :=
  let d := D+s+z
  let u := s/d^2
  let v := z/d^2
  (2*H u-d*(S u+S v))/(2*d^2*√d)

variable {D s z x y : ℝ}
lemma dV (h : Good D s z) : HasDerivAt (fun t => V D t z) (A D s z) s := by
  have b := h.1
  have r := hasDerivAt_id' s
  have d := (r.const_add D).add_const z
  have u := (dK h.2.1).comp (h := fun t => t/(D+t+z)^2) s (r.div (d.pow 2) (pow_ne_zero _ b.ne'))
  have v := (dK h.2.2).comp (h := fun t => z/(D+t+z)^2) s ((hasDerivAt_const s z).div (d.pow 2) (pow_ne_zero _ b.ne'))
  convert (u.add v).div (d.sqrt b.ne') (Real.sqrt_pos.mpr b).ne' using 1
  dsimp [A,S]
  generalize D+s+z = t at b ⊢
  have k := Real.sq_sqrt b.le
  have l := Real.sqrt_pos.mpr b
  generalize √t = r at k l ⊢
  field_simp
  <;> rw [← k]

  <;> ring

lemma openGood (h : Good D (x^2) (y^2)) : ∀ᶠ t in 𝓝 x, Good D (t^2) (y^2) := by
  have a : ContinuousAt (fun t => D+t^2+y^2) x := by fun_prop
  have b := (a.pow 2)
  have c : ContinuousAt (fun t => t^2/(D+t^2+y^2)^2) x :=
    (continuousAt_id.pow 2).div b (pow_ne_zero _ h.1.ne')
  have e : ContinuousAt (fun t => y^2/(D+t^2+y^2)^2) x :=
    continuousAt_const.div b (pow_ne_zero _ h.1.ne')
  exact (a.eventually (lt_mem_nhds h.1)).and
    ((c.eventually (gt_mem_nhds h.2.1)).and (e.eventually (gt_mem_nhds h.2.2)))

lemma dx (h : Good D (x^2) (y^2)) :
    HasDerivAt (fun t => U D t y) (A D (x^2) (y^2) * (2*x)) x := by
  have r := (dV h).comp (h := fun t : ℝ => t^2) x ((hasDerivAt_id' x).pow 2)
  have v : HasDerivAt (fun t => V D (t^2) (y^2)) (A D (x^2) (y^2) * (2*x)) x := by
    convert r using 1
    norm_num
  exact v.congr_of_eventuallyEq ((openGood h).mono fun _ ht => actual ht)

lemma symmetric (D x y : ℝ) : U D x y = U D y x := by
  rw [U,U,add_right_comm D (x^2),add_comm (pair _ _)]

def Critical (D x y : ℝ) :=
  deriv (fun t => U D t y) x = 0 ∧ deriv (U D x) y = 0

lemma crit (h : Good D (x^2) (y^2)) : Critical D x y ↔
    (A D (x^2) (y^2) = 0 ∨ x = 0) ∧ (A D (y^2) (x^2) = 0 ∨ y = 0) := by
  have e : U D x = fun t => U D t x := funext (symmetric D x)
  unfold Critical
  rw [e,(dx h).deriv,(dx (good_swap h)).deriv]
  simp [mul_eq_zero]

lemma orderA (h : Good D s z) (hz : z < s) : A D z s < A D s z := by
  have d := h.1
  have k := Hmono (div_lt_div_of_pos_right hz (pow_pos d 2)) h.2.1
  dsimp [A]
  rw [add_right_comm D z s,add_comm (S (z / _))]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem axes (h : Good D (x^2) (y^2)) (e : Critical D x y) :
    x = 0 ∨ y = 0 ∨ x^2 = y^2 := by
  rw [crit h] at e
  by_cases a : x = 0
  · exact Or.inl a
  by_cases b : y = 0
  · exact Or.inr (Or.inl b)
  have u := e.1.resolve_right a
  have v := e.2.resolve_right b
  exact Or.inr (Or.inr (le_antisymm
    (le_of_not_gt (fun l => (orderA h l).ne (v.trans u.symm)))
    (le_of_not_gt (fun l => (orderA (good_swap h) l).ne (u.trans v.symm)))))
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

def R (n p : ℝ) := (p^2-1)*L n p^2
def G (n D s : ℝ) := J (s/(D+n*s)^2)
def E (n D s : ℝ) := Z n (G n D s) - (D+n*s)
def W (n u : ℝ) := n*S u + (2-n)*2
def AtRay (n D s : ℝ) := Good D s ((n-1)*s)
variable {n p D s u : ℝ}
lemma Wspec (hn : ray n) (hu : u ∈ Ico 0 (1/4)) :
    0 < W n u ∧ 2*H u = W n u * Z n (J u) := by
  have a := jlt hu.2
  have b := qpos hn (Ico_subset_Icc_self (jrange hu))
  have w : W n u = 2*Q n (J u)/(2-J u^2)^3 := by
    rw [W,Sp hu.2,Q]
    field_simp
    <;> ring
  rw [w]
  refine ⟨by positivity,?_⟩
  unfold H Z L
  field_simp
  <;> ring

lemma reduced (hn : ray n) (h : AtRay n D s) (hs : 0 ≤ s) :
    ∃ k > 0, A D s ((n-1)*s) = k * E n D s := by
  have e : D+s+(n-1)*s = D+n*s := by ring
  unfold AtRay Good at h
  rw [e] at h
  have a := h.1
  have b := Wspec hn (show s/(D+n*s)^2 ∈ Ico 0 (1/4) from ⟨by positivity,h.2.1⟩)
  have c : S (s/(D+n*s)^2) + S ((n-1)*s/(D+n*s)^2) = W n (s/(D+n*s)^2) := by
    rcases hn with rfl|rfl <;> norm_num [W,s0] <;> ring
  refine ⟨W n (s/(D+n*s)^2)/(2*(D+n*s)^2*√(D+n*s)),
    div_pos b.1 (by positivity),?_⟩
  dsimp [A,E,G]
  rw [e,c,b.2]
  ring

lemma tz (hp : 0 < p) (n : ℝ) : T p * Z n p^2 = R n p := by
  unfold T Z R
  field_simp
  <;> ring

lemma fromRay (h : AtRay n D s) (hs : 0 < s) (he : E n D s = 0) :
    G n D s ∈ Ioo 1 cap ∧ F n (G n D s) = D ∧ R n (G n D s) = s := by
  unfold AtRay Good at h
  rw [show D+s+(n-1)*s = D+n*s by ring] at h
  have a := h.1
  have hp : G n D s ∈ Ioo 1 cap := jint ⟨by positivity,h.2.1⟩
  have e := sub_eq_zero.mp he
  change Z n (G n D s) = D+n*s at e
  have k : R n (G n D s) = s := by
    rw [← tz (zero_lt_one.trans hp.1),e,G,tj h.2.1]
    field_simp
  refine ⟨hp,?_,k⟩
  rw [show F n (G n D s) = Z n (G n D s)-n*R n (G n D s) by unfold F R; ring,e,k]
  ring

lemma Tbound (hp : p ∈ Ioo 1 cap) : T p ∈ Ioo 0 (1/4) := by
  have a := zero_lt_one.trans hp.1
  have b : 0 < 2-p^2 := by nlinarith [hp.2,cap2]
  unfold T
  constructor
  · exact div_pos (by nlinarith [hp.1]) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos b]

lemma toRay (hn : ray n) (hp : p ∈ Ioo 1 cap) (he : F n p = D) :
    0 < R n p ∧ AtRay n D (R n p) ∧ G n D (R n p) = p ∧ E n D (R n p) = 0 := by
  have a := zero_lt_one.trans hp.1
  have b := qpos hn (Ioo_subset_Icc_self hp)
  have z : 0 < Z n p := by unfold Z L; positivity
  have v : D+n*R n p = Z n p := by rw [← he]; unfold F R; ring
  have t := Tbound hp
  have rt : R n p/(D+n*R n p)^2 = T p := by
    rw [v,div_eq_iff (by positivity),tz a]
  have j : G n D (R n p) = p := by
    rw [G,rt,jt (Ioo_subset_Ico_self hp) (Ioo_subset_Ico_self t)]
  refine ⟨by rw [← tz a]; exact mul_pos t.1 (pow_pos z 2),?_,j,by rw [E,j,v,sub_self]⟩
  unfold AtRay Good
  rw [show D+R n p+(n-1)*R n p = D+n*R n p by ring,rt]
  refine ⟨v.symm ▸ z,t.2,?_⟩
  rcases hn with rfl|rfl
  · norm_num
  · rw [show (2:ℝ)-1 = 1 by norm_num,one_mul,rt]
    exact t.2

end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {n D s p : ℝ}

lemma lower (hn : ray n) (hp : p ∈ Ico 1 cap) : 0 < 1-2*n*T p*Z n p := by
  have hp0 := zero_lt_one.trans_le hp.1
  have q := qpos hn (Ico_subset_Icc_self hp)
  have b : 0 < 2-p^2 := by nlinarith [cap2,hp.2]
  have a : 0 < n := by rcases hn with rfl|rfl <;> norm_num
  have c : 0 ≤ 2-n := by rcases hn with rfl|rfl <;> norm_num
  rw [show 1-2*n*T p*Z n p = (n*p*(2-p^2)^2+(2-n)*(2-p^2)^3)/Q n p by
        unfold T Z L
        field_simp
        <;> unfold Q <;> ring]
  positivity

def B (n D s : ℝ) :=
  1-n*(s/(D+n*s)^2)*(Z n (G n D s)+(D+n*s))
def factor (n D s : ℝ) :=
  W n (s/(D+n*s)^2)/(2*(D+n*s)^2*√(D+n*s))/B n D s

lemma chartId (h : AtRay n D s) :
    F n (G n D s) - D = E n D s * B n D s := by
  unfold AtRay Good at h
  rw [show D+s+(n-1)*s = D+n*s by ring] at h
  have a := h.1
  have z : T (G n D s) * Z n (G n D s)^2 = R n (G n D s) :=
    tz (jpos _) _
  have e : F n (G n D s) = Z n (G n D s) - n*R n (G n D s) := by
    unfold F R
    ring
  rw [e,← z, E,B,G,tj h.2.1]
  field_simp
  <;> ring

lemma regular (hn : ray n) (h : AtRay n D s) (hs : 0 ≤ s) (he : E n D s = 0) :
    0 < B n D s ∧ 0 < D-n*s ∧ ∃ k > 0, HasDerivAt (G n D) k s := by
  unfold AtRay Good at h
  rw [show D+s+(n-1)*s = D+n*s by ring] at h
  have a := h.1
  have j : G n D s ∈ Ico 1 cap := jrange ⟨by positivity,h.2.1⟩
  have b := lower hn j
  have e : Z n (G n D s) = D+n*s := sub_eq_zero.mp he
  have z : T (G n D s) = s/(D+n*s)^2 := tj h.2.1
  rw [e,z] at b
  have w : 0 < D-n*s := by
    have eq : 1-2*n*(s/(D+n*s)^2)*(D+n*s) = (D-n*s)/(D+n*s) := by
      field_simp
      <;> ring
    rw [eq] at b
    exact (div_pos_iff_of_pos_right a).mp b
  refine ⟨by rw [B,e]; linarith,w,?_⟩
  have r := hasDerivAt_id' s
  have d : HasDerivAt (fun t => t/(D+n*t)^2) ((D-n*s)/(D+n*s)^3) s := by
    convert r.div (((r.const_mul n).const_add D).pow 2) (pow_ne_zero _ a.ne') using 1
    field_simp
    <;> ring
  have j1 := jlt h.2.1
  have j2 := jpos (s/(D+n*s)^2)
  exact ⟨_,mul_pos (by positivity) (by positivity),(dJ h.2.1).comp s d⟩

lemma normal (hn : ray n) (h : AtRay n D s) (hs : 0 ≤ s) (hb : 0 < B n D s) :
    0 < factor n D s ∧ A D s ((n-1)*s) = factor n D s * (F n (G n D s) - D) := by
  rw [chartId h]
  have e : D+s+(n-1)*s = D+n*s := by ring
  unfold AtRay Good at h
  rw [e] at h
  have a := h.1
  have b := Wspec hn (show s/(D+n*s)^2 ∈ Ico 0 (1/4) from ⟨by positivity,h.2.1⟩)
  have c : S (s/(D+n*s)^2) + S ((n-1)*s/(D+n*s)^2) = W n (s/(D+n*s)^2) := by
    rcases hn with rfl|rfl <;> norm_num [W,s0] <;> ring
  refine ⟨div_pos (div_pos b.1 (by positivity)) hb,?_⟩
  dsimp only [A,factor,E]
  rw [e,c,b.2]
  unfold G
  field_simp
  <;> ring
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {D s z t : ℝ}

def arc (D t x : ℝ) := (K (x/(D+t)^2) + K ((t-x)/(D+t)^2))/√(D+t)
lemma arc_V (D t x : ℝ) : arc D t x = V D x (t-x) := by
  rw [V,show D+x+(t-x) = D+t by ring,arc]

lemma arcRise (h : 0 < D+t) (a : t/2 ≤ s) (b : s < z) (c : z/(D+t)^2 < 1/4) :
    arc D t s < arc D t z := by
  have d := pow_pos h 2
  have der (x : ℝ) (hx : x ∈ Icc s z) :
      HasDerivAt (arc D t)
        ((H (x/(D+t)^2)-H ((t-x)/(D+t)^2))/((D+t)^2*√(D+t))) x := by
    have u := lt_of_le_of_lt (div_le_div_of_nonneg_right hx.2 d.le) c
    have v := lt_of_le_of_lt (div_le_div_of_nonneg_right
      (show t-x ≤ z by linarith [hx.1]) d.le) c
    have i := hasDerivAt_id' x
    convert (((dK u).comp x (i.div_const ((D+t)^2))).add
      ((dK v).comp x ((i.const_sub t).div_const ((D+t)^2)))).div_const (√(D+t)) using 1
    rw [← div_div] <;> ring
  have m : StrictMonoOn (arc D t) (Icc s z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(der x (Ioo_subset_Icc_self hx)).deriv]
    exact div_pos (sub_pos.mpr (Hmono
      (div_lt_div_of_pos_right (by linarith [hx.1]) d)
      ((div_lt_div_of_pos_right hx.2 d).trans c))) (by positivity)
  exact m (left_mem_Icc.mpr b.le) (right_mem_Icc.mpr b.le) b

def Peak (D s z : ℝ) := ∃ ε > 0, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    |a-s| < ε → |b-z| < ε → V D a b ≤ V D s z
def Radial (D s : ℝ) := ∃ ε > 0, ∀ a : ℝ, 0 ≤ a → |a-s| < ε → V D a 0 ≤ V D s 0

lemma noInterior (h : Good D s z) (a : z ≤ s) (b : 0 < z) : ¬ Peak D s z := by
  rintro ⟨ε,e,m⟩
  have k : 0 < D+(s+z) := by rw [← add_assoc]; exact h.1
  have w : 0 < (D+(s+z))^2/4-s := by
    have c := h.2.1
    rw [add_assoc,div_lt_iff₀ (by positivity)] at c
    linarith
  obtain ⟨u,hu,v⟩ := exists_between (lt_min (lt_min e b) w)
  obtain ⟨v1,v2⟩ := lt_min_iff.mp v
  obtain ⟨ue,uz⟩ := lt_min_iff.mp v1
  have l := arcRise k (show (s+z)/2 ≤ s by linarith) (show s < s+u by linarith)
    (by rw [div_lt_iff₀ (by positivity)]; linarith)
  rw [arc_V,arc_V,show s+z-s=z by ring,show s+z-(s+u)=z-u by ring] at l
  exact (not_le.mpr l) (m (s+u) (z-u) (by linarith) (by linarith)
    (abs_lt.mpr ⟨by linarith,by linarith⟩) (abs_lt.mpr ⟨by linarith,by linarith⟩))

lemma upper (a : 0 ≤ s) (b : 0 ≤ z) (h : Good D (s+z) 0) :
    V D s z ≤ V D (s+z) 0 := by
  have k := h.1
  have j := h.2.1
  rw [add_zero] at k j
  have aux (x : ℝ) (l : (s+z)/2 ≤ x) (r : x ≤ s+z) :
      V D x (s+z-x) ≤ V D (s+z) 0 := by
    rcases r.eq_or_lt with e|e
    · rw [e,sub_self]
    have q := arcRise k l e j
    rw [arc_V,arc_V,sub_self] at q
    exact q.le
  rcases le_total z s with e|e
  · simpa using aux s (by linarith) (by linarith)
  · rw [swap]
    simpa using aux z (by linarith) (by linarith)

end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {D s z a b : ℝ}
lemma nearGood (h : Good D s 0) : ∀ᶠ t in 𝓝 s, Good D t 0 := by
  simp only [Good,add_zero,zero_div] at h ⊢
  have r : ContinuousAt (fun t => D+t) s := by fun_prop
  have q : ContinuousAt (fun t => t/(D+t)^2) s := continuousAt_id.div (r.pow 2) (pow_ne_zero _ h.1.ne')
  filter_upwards [r.eventually (lt_mem_nhds h.1),q.eventually (gt_mem_nhds h.2.1)]
    with t ht hu using ⟨ht,hu,by norm_num⟩

lemma peak_iff (h : Good D s 0) : Peak D s 0 ↔ Radial D s := by
  constructor
  · rintro ⟨r,hr,f⟩
    exact ⟨r,hr,fun a ha he => f a 0 ha le_rfl he (by simpa using hr)⟩
  · rintro ⟨r,hr,f⟩
    obtain ⟨δ,hd,hd'⟩ := Metric.eventually_nhds_iff.mp (nearGood h)
    refine ⟨min r δ/2,by positivity,?_⟩
    intro a b ha hb u v
    have l : |a+b-s| < min r δ := by
      rw [sub_zero] at v
      rw [show a+b-s=a-s+b by ring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
    have m := lt_min_iff.mp l
    exact (upper ha hb (hd' (by rw [Real.dist_eq]; exact m.2))).trans
      (f _ (by positivity) m.1)

lemma sec (l : a < b) (h : ∀ t ∈ Icc a b, Good D t 0) :
    ∃ t ∈ Ioo a b, V D b 0-V D a 0 = A D t 0*(b-a) := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope (fun x => V D x 0) (fun x => A D x 0) l
    (fun x hx => (dV (h x hx)).continuousAt.continuousWithinAt)
    (fun x hx => dV (h x (Ioo_subset_Icc_self hx)))
  exact ⟨t,ht,((eq_div_iff (sub_pos.mpr l).ne').mp e).symm⟩

def Crest (D s : ℝ) :=
  ∀ᶠ t in 𝓝 s, 0 ≤ t → (t < s → 0 < A D t 0) ∧ (s < t → A D t 0 < 0)
def Rise (D s : ℝ) := ∀ᶠ t in 𝓝 s, s < t → 0 < A D t 0
def Fall (D s : ℝ) := ∀ᶠ t in 𝓝 s, 0 ≤ t → t < s → A D t 0 < 0

lemma crest (h : Good D s 0) (hs : 0 ≤ s) (f : Crest D s) : Radial D s := by
  obtain ⟨r,hr,m⟩ := Metric.eventually_nhds_iff.mp ((nearGood h).and f)
  simp only [Real.dist_eq,abs_lt] at m
  refine ⟨r,hr,?_⟩
  intro a ha he
  rw [abs_lt] at he
  rcases lt_trichotomy a s with l|l|l
  · have k (x : ℝ) (hx : x ∈ Icc a s) := m (y := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    obtain ⟨t,ht,e⟩ := sec l (fun x hx => (k x hx).1)
    have p := ((k t (Ioo_subset_Icc_self ht)).2 (ha.trans ht.1.le)).1 ht.2
    exact sub_nonneg.mp (by rw [e]; exact (mul_pos p (sub_pos.mpr l)).le)
  · rw [l]
  · have k (x : ℝ) (hx : x ∈ Icc s a) := m (y := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    obtain ⟨t,ht,e⟩ := sec l (fun x hx => (k x hx).1)
    have p := ((k t (Ioo_subset_Icc_self ht)).2 (hs.trans ht.1.le)).2 ht.1
    exact sub_nonpos.mp (by rw [e]; exact (mul_neg_of_neg_of_pos p (sub_pos.mpr l)).le)

lemma rise (h : Good D s 0) (hs : 0 ≤ s) (f : Rise D s) : ¬ Radial D s := by
  rintro ⟨ε,he,u⟩
  obtain ⟨r,hr,m⟩ := Metric.eventually_nhds_iff.mp ((nearGood h).and f)
  simp only [Real.dist_eq,abs_lt] at m
  obtain ⟨v,hv,w⟩ := exists_between (lt_min he hr)
  obtain ⟨j,k⟩ := lt_min_iff.mp w
  have t (x : ℝ) (hx : x ∈ Icc s (s+v)) := m (y := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have l : s < s+v := by linarith
  obtain ⟨x,hx,e⟩ := sec l (fun y hy => (t y hy).1)
  have p := (t x (Ioo_subset_Icc_self hx)).2 hx.1
  have q := mul_pos p (sub_pos.mpr l)
  linarith [u (s+v) (by linarith) (abs_lt.mpr ⟨by linarith,by linarith⟩)]

lemma fall (h : Good D s 0) (hs : 0 < s) (f : Fall D s) : ¬ Radial D s := by
  rintro ⟨ε,he,u⟩
  obtain ⟨r,hr,m⟩ := Metric.eventually_nhds_iff.mp ((nearGood h).and f)
  simp only [Real.dist_eq,abs_lt] at m
  obtain ⟨v,hv,w⟩ := exists_between (lt_min (lt_min he hr) hs)
  obtain ⟨i,b⟩ := lt_min_iff.mp w
  obtain ⟨j,k⟩ := lt_min_iff.mp i
  have t (x : ℝ) (hx : x ∈ Icc (s-v) s) := m (y := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have l : s-v < s := by linarith
  obtain ⟨x,hx,e⟩ := sec l (fun y hy => (t y hy).1)
  have p := (t x (Ioo_subset_Icc_self hx)).2 (by linarith [hx.1]) hx.2
  have q := mul_neg_of_neg_of_pos p (sub_pos.mpr l)
  linarith [u (s-v) (by linarith) (abs_lt.mpr ⟨by linarith,by linarith⟩)]
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {D s c : ℝ}

lemma atOne : AtRay 1 D s ↔ Good D s 0 := by simp [AtRay]
lemma eZero (h : Good D s 0) (hs : 0 ≤ s) : A D s 0 = 0 ↔ E 1 D s = 0 := by
  obtain ⟨k,hk,e⟩ := reduced (Or.inl rfl) (atOne.mpr h) hs
  simpa [hk.ne'] using (show A D s ((1-1)*s) = 0 ↔ E 1 D s = 0 by rw [e]; simp [hk.ne'])

lemma ordered (h : Good D s 0) (hs : 0 ≤ s) (he : E 1 D s = 0) :
    ∀ᶠ t in 𝓝 s, 0 ≤ t →
    G 1 D t ∈ Ico 1 cap ∧ (t < s → G 1 D t < G 1 D s) ∧ (s < t → G 1 D s < G 1 D t) ∧
    0 < factor 1 D t ∧ A D t 0 = factor 1 D t * (F 1 (G 1 D t) - D) := by
  obtain ⟨hb,hd,k,hk,g⟩ := regular (Or.inl rfl) (atOne.mpr h) hs he
  have d : 0 < D+1*s := by simpa using h.1
  have u : s/(D+1*s)^2 < 1/4 := by simpa using h.2.1
  have p : G 1 D s ∈ Ico 1 cap := jrange ⟨by positivity,u⟩
  have q := qpos (Or.inl rfl : ray 1) (Ico_subset_Icc_self p)
  have a := g.continuousAt
  have b : ContinuousAt (B 1 D) s := by
    unfold B Z L
    have v : ContinuousAt (fun t => Q 1 (G 1 D t)) s := by unfold Q; fun_prop
    fun_prop (disch := first | exact q.ne' | exact pow_ne_zero 2 d.ne' | positivity)
  have r : ∀ᶠ t in 𝓝 s, 0 < D^2-t*s :=
    (show ContinuousAt (fun t => D^2-t*s) s by fun_prop).eventually
      (lt_mem_nhds (show 0 < D^2-s*s by nlinarith))
  filter_upwards [nearGood h,b.eventually (lt_mem_nhds hb),r] with t ht bt rt
  intro z
  have f : 0 < D+1*t := by simpa using ht.1
  have v : t/(D+1*t)^2 < 1/4 := by simpa using ht.2.1
  have m : G 1 D t ∈ Ico 1 cap := jrange ⟨by positivity,v⟩
  have w := normal (Or.inl rfl) (atOne.mpr ht) z bt
  refine ⟨m,?_,?_,by simpa using w⟩
  · intro l
    apply (Tmono.lt_iff_lt m p).mp
    rw [G,G,tj v,tj u,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr l) rt]
  · intro l
    apply (Tmono.lt_iff_lt p m).mp
    rw [G,G,tj u,tj v,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr l) rt]
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {D s c x y : ℝ}
lemma dAtOrigin (_h : 0 < D) :
    A D 0 0 = (6-4*D)/(2*D^2*√D) := by
  simp only [A,add_zero,zero_div,h0,s0]
  ring

lemma peakCentre (hc : Cut c) (h : 0 < D) : Peak D 0 0 ↔ 3/2 < D := by
  have b : Good D 0 0 := by norm_num [Good,h]
  rw [peak_iff b]
  have ea : ContinuousAt (fun t => A D t 0) 0 := by
    have l : ContinuousAt (fun t => t/(D+t+0)^2) 0 := by fun_prop (disch := positivity)
    have w : (0:ℝ)/(D+0+0)^2 < 1/4 := by norm_num
    obtain ⟨_,_,a⟩ := dH w
    have i := a.continuousAt.comp (f := fun t => t/(D+t+0)^2) l
    have j := (dK w).continuousAt.comp (f := fun t => t/(D+t+0)^2) l
    simp only [Function.comp_def] at i j
    simp only [A,S,zero_div]
    fun_prop (disch := positivity)
  rcases lt_trichotomy D (3/2) with l|l|l
  · have p : 0 < A D 0 0 := by rw [dAtOrigin h]; exact div_pos (by linarith) (by positivity)
    have r : Rise D 0 := by
      filter_upwards [ea.eventually (lt_mem_nhds p)] with t ht using fun _ => ht
    exact iff_of_false (rise b le_rfl r) (not_lt.mpr l.le)
  · have j : G 1 D 0 = 1 := by simp [G,j0]
    have z : E 1 D 0 = 0 := by rw [E,j]; norm_num [Z,L,Q,l]
    obtain ⟨_,_,_,_,g⟩ := regular (Or.inl rfl) (atOne.mpr b) le_rfl z
    have r : Rise D 0 := by
      filter_upwards [ordered b le_rfl z,
        g.continuousAt.eventually (gt_mem_nhds (show G 1 D 0 < c by rw [j]; exact hc.1.1))]
        with t ht htc
      intro u
      obtain ⟨m,_,i,k,e⟩ := ht u.le
      have p := i u
      rw [j] at p
      rw [e]
      apply mul_pos k
      rw [sub_pos]
      apply lt_of_eq_of_lt (l.trans endpoints.1.symm)
      exact increasing hc (left_mem_Icc.mpr hc.1.1.le) ⟨m.1,htc.le⟩ p
    exact iff_of_false (rise b le_rfl r) (not_lt.mpr l.le)
  · have p : A D 0 0 < 0 := by rw [dAtOrigin h]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
    have r : Crest D 0 := by
      filter_upwards [ea.eventually (gt_mem_nhds p)] with t ht
      exact fun ht' => ⟨fun t0 => False.elim (not_lt.mpr ht' t0),fun _ => ht⟩
    exact iff_of_true (crest b le_rfl r) l

lemma peakRay (hc : Cut c) (h : Good D s 0) (hs : 0 < s) (he : E 1 D s = 0) :
    Peak D s 0 ↔ c < G 1 D s := by
  have o := ordered h hs.le he
  obtain ⟨_,_,_,_,g⟩ := regular (Or.inl rfl) (atOne.mpr h) hs.le he
  obtain ⟨p,e,_⟩ := fromRay (atOne.mpr h) hs he
  rw [peak_iff h]
  rcases lt_trichotomy (G 1 D s) c with l|l|l
  · have r : Rise D s := by
      filter_upwards [o,g.continuousAt.eventually (gt_mem_nhds l)] with t ht htc
      intro u
      obtain ⟨m,_,i,k,w⟩ := ht (hs.trans u).le
      rw [w]
      apply mul_pos k
      rw [sub_pos]
      apply lt_of_eq_of_lt e.symm
      exact increasing hc ⟨p.1.le,l.le⟩ ⟨m.1,htc.le⟩ (i u)
    exact iff_of_false (rise h hs.le r) (not_lt.mpr l.le)
  · have f : Fall D s := by
      filter_upwards [o] with t ht
      intro t0 u
      obtain ⟨m,i,_,k,w⟩ := ht t0
      have r := i u
      rw [l] at r
      rw [w]
      apply mul_neg_of_pos_of_neg k
      rw [sub_neg]
      apply lt_of_lt_of_eq _ e
      rw [l]
      exact increasing hc ⟨m.1,r.le⟩ (right_mem_Icc.mpr hc.1.1.le) r
    exact iff_of_false (fall h hs f) (not_lt.mpr l.le)
  · have f : Crest D s := by
      filter_upwards [o,g.continuousAt.eventually (lt_mem_nhds l)] with t ht htc
      intro t0
      obtain ⟨m,i,j,k,w⟩ := ht t0
      have a : G 1 D s ∈ Icc c cap := ⟨l.le,p.2.le⟩
      have b : G 1 D t ∈ Icc c cap := ⟨htc.le,m.2.le⟩
      rw [w]
      constructor
      · intro u
        apply mul_pos k
        rw [sub_pos]
        apply lt_of_eq_of_lt e.symm
        exact decreasing hc b a (i u)
      · intro u
        apply mul_neg_of_pos_of_neg k
        rw [sub_neg]
        apply lt_of_lt_of_eq _ e
        exact decreasing hc a b (j u)
    exact iff_of_true (crest h hs.le f) l

lemma peakStationary (hs : 0 < s) (h : Good D s 0) (m : Peak D s 0) : E 1 D s = 0 := by
  rw [← eZero h hs.le]
  apply IsLocalMax.hasDerivAt_eq_zero _ (dV h)
  obtain ⟨r,hr,f⟩ := (peak_iff h).mp m
  filter_upwards [lt_mem_nhds hs,Metric.ball_mem_nhds s hr] with t ht hb
  exact f t ht.le (by rw [← Real.dist_eq]; exact hb)
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

variable {n D x y c s : ℝ}

def Branch (n D s : ℝ) := ∃ p ∈ Ioo 1 cap, F n p = D ∧ R n p = s
lemma branch (hn : ray n) (hs : 0 < s) (h : AtRay n D s) :
    A D s ((n-1)*s) = 0 ↔ Branch n D s := by
  obtain ⟨k,hk,w⟩ := reduced hn h hs.le
  rw [w,mul_eq_zero,or_iff_right hk.ne']
  constructor
  · intro he
    exact ⟨G n D s, fromRay h hs he⟩
  · rintro ⟨p,hp,e,rfl⟩
    exact (toRay hn hp e).2.2.2

lemma vertex (h : Good D (x^2) 0) (hx : x ≠ 0) :
    Critical D x 0 ↔ Branch 1 D (x^2) := by
  have b := branch (Or.inl rfl) (sq_pos_of_ne_zero hx) (atOne.mpr h)
  rw [crit (by simpa using h)]
  simpa [hx] using b

lemma edge (h : Good D (x^2) (y^2)) (hx : x ≠ 0) (e : x^2 = y^2) :
    Critical D x y ↔ Branch 2 D (x^2) := by
  have i : AtRay 2 D (x^2) := by
    rw [← e] at h
    norm_num [AtRay,h]
  have b := branch (Or.inr rfl) (sq_pos_of_ne_zero hx) i
  rw [crit h,← e]
  norm_num [hx] at b ⊢
  tauto

lemma peakSwap (D s z : ℝ) : Peak D s z ↔ Peak D z s := by
  have aux (s z : ℝ) (m : Peak D s z) : Peak D z s := by
    obtain ⟨ε,h,f⟩ := m
    refine ⟨ε,h,?_⟩
    intro a b ha hb u v
    rw [swap D a b,swap D z s]
    exact f b a hb ha v u
  exact ⟨aux s z,aux z s⟩

theorem modes (hc : Cut c) (hd : 1 ≤ D) (hs : 0 ≤ s) (hz : 0 ≤ y)
    (hy : y ≤ s) (h : Good D s y) :
    Peak D s y ↔ y = 0 ∧ ((s = 0 ∧ 3/2 < D) ∨
      ∃ p ∈ Ioo c cap, F 1 p = D ∧ R 1 p = s) := by
  rcases hz.eq_or_lt with e|e
  · subst y
    rw [and_iff_right rfl]
    constructor
    · intro m
      rcases hs.eq_or_lt with u|u
      · subst s
        exact Or.inl ⟨rfl,(peakCentre hc (by linarith)).mp m⟩
      have z := peakStationary u h m
      obtain ⟨p,l,r⟩ := fromRay (atOne.mpr h) u z
      exact Or.inr ⟨_,⟨(peakRay hc h u z).mp m,p.2⟩,l,r⟩
    · rintro (⟨rfl,l⟩|⟨p,hp,e,rfl⟩)
      · exact (peakCentre hc (by linarith)).mpr l
      obtain ⟨u,_,j,z⟩ := toRay (Or.inl rfl) ⟨hc.1.1.trans hp.1,hp.2⟩ e
      exact (peakRay hc h u z).mpr (by rw [j]; exact hp.1)
  · exact iff_of_false (noInterior h hy e) (fun v => e.ne' v.1)

theorem classification :
    ∃ c, Cut c ∧ 3/2 < F 1 c ∧
      (∀ D, Counts (F 1) 1 c D (3/2 < D ∧ D < F 1 c) ∧
        Counts (F 1) c cap D (1 < D ∧ D < F 1 c) ∧
        Counts (F 2) 1 cap D (1/2 < D ∧ D < 3/2)) ∧
      (∀ D s y, 1 ≤ D → 0 ≤ s → 0 ≤ y → y ≤ s → Good D s y →
        (Peak D s y ↔ y = 0 ∧ ((s = 0 ∧ 3/2 < D) ∨
          ∃ p ∈ Ioo c cap, F 1 p = D ∧ R 1 p = s))) ∧
      (∀ D x y, Good D (x^2) (y^2) → Critical D x y →
        x = 0 ∨ y = 0 ∨ x^2 = y^2) ∧
      (slope 1 c = 0 ∧ ∃ v < 0, HasDerivAt (slope 1) v c) ∧
      0 < slope 1 1 ∧ slope 2 1 < 0 := by
  obtain ⟨c,hc⟩ := cuts
  exact ⟨c,hc,(diagram hc 0).1,fun D => (diagram hc D).2,fun _ _ _ => modes hc,
    fun _ _ _ => axes,foldSign hc,leftSign hc ⟨le_rfl,hc.1.1⟩,
    s2 ⟨le_rfl,hc.1.1.trans hc.1.2⟩⟩
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

lemma dH0 : HasDerivAt H (35/2) 0 := by
  have a := dJ (by norm_num : (0:ℝ) < 1/4)
  have b := jlt (by norm_num : (0:ℝ) < 1/4)
  convert ((a.pow 5).mul ((a.pow 2).add_const 2)).div
    (((a.pow 2).const_sub 2).pow 3) (pow_ne_zero _ b.ne') using 1
  norm_num [j0]

lemma dS0 : HasDerivAt S 15 0 := by
  have a := dK (by norm_num : (0:ℝ) < 1/4)
  convert a.add (((hasDerivAt_id' (0:ℝ)).const_mul 4).mul dH0) using 1
  norm_num [h0]

lemma central (a b : ℝ) :
    HasDerivAt (fun t => A (3/2) (a*t) (b*t))
      ((14/9)*(a-9*b)/(2*(3/2)^2*√(3/2))) 0 := by
  let d := fun t : ℝ => 3/2+a*t+b*t
  have u : d 0 = 3/2 := by norm_num [d]
  have v : 0 < d 0 := by rw [u]; norm_num
  have i := hasDerivAt_id' (0:ℝ)
  have r : HasDerivAt d (a+b) 0 := by
    convert ((i.const_mul a).const_add (3/2)).add (i.const_mul b) using 1
    ring
  have g (c : ℝ) : HasDerivAt (fun t => c*t/d t^2) (c/(3/2)^2) 0 := by
    convert (i.const_mul c).div (r.pow 2) (pow_ne_zero 2 v.ne') using 1
    norm_num [u]
    <;> ring
  have h : HasDerivAt H (35/2) (a*0/d 0^2) := by simpa using dH0
  have j (c : ℝ) : HasDerivAt S 15 (c*0/d 0^2) := by simpa using dS0
  have num := ((h.comp 0 (g a)).const_mul 2).sub
    (r.mul (((j a).comp 0 (g a)).add ((j b).comp 0 (g b))))
  have den := ((r.pow 2).const_mul 2).mul (r.sqrt v.ne')
  have e : 2*d 0^2*√(d 0) ≠ 0 := by positivity
  convert num.div den e using 1
  simp only [Function.comp_apply,mul_zero,zero_div,s0,h0,u]
  have hp : 0 < √((3:ℝ)/2) := by positivity
  generalize √((3:ℝ)/2) = y at hp ⊢
  field_simp
  <;> ring

theorem cubic (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    x*(x^2-9*y^2) ≠ 0 ∨ y*(y^2-9*x^2) ≠ 0 := by
  by_contra! m
  rcases mul_eq_zero.mp m.1 with a|a <;> rcases mul_eq_zero.mp m.2 with b|b
  · exact h.elim (fun f => f a) (fun f => f b)
  · subst x
    norm_num at b
    exact h.elim (fun f => f rfl) (fun f => f b)
  · subst y
    norm_num at a
    exact h.elim (fun f => f a) (fun f => f rfl)
  · rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h]

lemma transverse {D s : ℝ} (h : Good D s s) :
    ∃ k > 0, HasDerivAt (fun t => A D (s+t) (s-t)-A D (s-t) (s+t)) k 0 := by
  let d := D+s+s
  have p : 0 < d := h.1
  obtain ⟨k,hk,r⟩ := dH h.2.1
  have r1 : HasDerivAt H k ((s+0)/d^2) := by simpa [d] using r
  have r2 : HasDerivAt H k ((s-0)/d^2) := by simpa [d] using r
  have i := hasDerivAt_id' (0:ℝ)
  have a := r1.comp 0 ((i.const_add s).div_const (d^2))
  have b := r2.comp 0 ((i.const_sub s).div_const (d^2))
  have f : (fun t => A D (s+t) (s-t)-A D (s-t) (s+t)) =
      fun t => (H ((s+t)/d^2)-H ((s-t)/d^2))/(d^2*√d) := by
    funext t
    dsimp [A]
    rw [show D+(s+t)+(s-t)=d by unfold d; ring,show D+(s-t)+(s+t)=d by unfold d; ring]
    ring
  rw [f]
  refine ⟨2*k/d^2/(d^2*√d),by positivity,?_⟩
  convert (a.sub b).div_const (d^2*√d) using 1
  ring
end Square
end
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1500000

/-- A local equation up to a positive continuous factor and
an orientation-preserving regular change of variable. -/
def QuadraticZero (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ a g w : ℝ → ℝ, ContinuousAt a s ∧ 0 < a s ∧
    (∃ k > 0, HasDerivAt g k s) ∧ w (g s) = 0 ∧
    HasDerivAt w 0 (g s) ∧ (∃ v < 0, HasDerivAt (deriv w) v (g s)) ∧
    ∀ᶠ t in 𝓝 s, f t = a t * w (g t)

theorem foldOrder {c : ℝ} (hc : Cut c) :
    QuadraticZero (fun t => A (F 1 c) t 0) (R 1 c) := by
  let D := F 1 c
  let s := R 1 c
  obtain ⟨hs,h,j,z⟩ := toRay (Or.inl rfl) hc.1 (rfl : F 1 c = D)
  change 0 < s at hs
  change AtRay 1 D s at h
  change G 1 D s = c at j
  change E 1 D s = 0 at z
  obtain ⟨hb,_,k,hk,g⟩ := regular (Or.inl rfl) h hs.le z
  have hx := atOne.mp h
  have d : 0 < D+1*s := by simpa using hx.1
  have u : s/(D+1*s)^2 < 1/4 := by simpa using hx.2.1
  have q := qpos (Or.inl rfl : ray 1) (Ioo_subset_Icc_self hc.1)
  rw [← j] at q
  have r : ContinuousAt (fun t => t/(D+1*t)^2) s :=
    continuousAt_id.div (by fun_prop) (pow_ne_zero _ d.ne')
  have p : ContinuousAt (B 1 D) s := by
    have a := g.continuousAt
    unfold B Z L
    have v : ContinuousAt (fun t => Q 1 (G 1 D t)) s := by unfold Q; fun_prop
    fun_prop (disch := first | exact q.ne' | exact pow_ne_zero 2 d.ne' | positivity)
  have m : ContinuousAt (factor 1 D) s := by
    obtain ⟨_,_,e⟩ := dH u
    have wc : ContinuousAt (W 1) (s/(D+1*s)^2) := by
      have a := e.continuousAt
      have b := (dK u).continuousAt
      unfold W S
      fun_prop
    have wc' : ContinuousAt (fun t => W 1 (t/(D+1*t)^2)) s :=
      wc.comp (f := fun t => t/(D+1*t)^2) r
    have den : ContinuousAt (fun t => 2*(D+1*t)^2*√(D+1*t)) s := by fun_prop
    exact (wc'.div den (show 2*(D+1*s)^2*√(D+1*s) ≠ 0 by positivity)).div p hb.ne'
  let w := fun t => F 1 t - D
  have l (x : ℝ) (e : x ∈ Icc 1 cap) : HasDerivAt w (slope 1 x) x :=
    (dF (Or.inl rfl) e).sub_const D
  obtain ⟨a,v,b,dv⟩ := foldSign hc
  refine ⟨factor 1 D,G 1 D,w,m,(normal (Or.inl rfl) h hs.le hb).1,⟨k,hk,g⟩,?_,?_,?_,?_⟩
  · rw [j]
    exact sub_self _
  · rw [j,← a]
    exact l c (Ioo_subset_Icc_self hc.1)
  · rw [j]
    refine ⟨v,b,dv.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioo_mem_nhds hc.1.1 hc.1.2] with t ht using (l t (Ioo_subset_Icc_self ht)).deriv
  · filter_upwards [ordered hx hs.le z,lt_mem_nhds hs] with t ht hts using
      (ht hts.le).2.2.2.2
end Square

end

/-! Local maxima in the original plane, and the full parameter diagram. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
variable {D x y c : ℝ}

def plane (D : ℝ) (z : ℝ × ℝ) := U D z.1 z.2

lemma nearby (h : Good D (x^2) (y^2)) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), Good D (z.1^2) (z.2^2) := by
  have a : ContinuousAt (fun z : ℝ × ℝ => D+z.1^2+z.2^2) (x,y) := by fun_prop
  have b : ContinuousAt (fun z : ℝ × ℝ => z.1^2/(D+z.1^2+z.2^2)^2) (x,y) :=
    (continuousAt_fst.pow 2).div (a.pow 2) (pow_ne_zero _ h.1.ne')
  have e : ContinuousAt (fun z : ℝ × ℝ => z.2^2/(D+z.1^2+z.2^2)^2) (x,y) :=
    (continuousAt_snd.pow 2).div (a.pow 2) (pow_ne_zero _ h.1.ne')
  exact (a.eventually (lt_mem_nhds h.1)).and
    ((b.eventually (gt_mem_nhds h.2.1)).and (e.eventually (gt_mem_nhds h.2.2)))

def liftAt (x t : ℝ) := if x < 0 then -√t else √t
lemma lift_sq (x : ℝ) : liftAt x (x^2) = x := by
  unfold liftAt
  rw [Real.sqrt_sq_eq_abs]
  split
  · next l => rw [abs_of_neg l,neg_neg]
  · next l => rw [abs_of_nonneg (not_lt.mp l)]
lemma sq_lift (x : ℝ) {t : ℝ} (h : 0 ≤ t) : (liftAt x t)^2 = t := by
  unfold liftAt
  split <;> simp [Real.sq_sqrt h]

theorem local_iff (h : Good D (x^2) (y^2)) :
    IsLocalMax (plane D) (x,y) ↔ Peak D (x^2) (y^2) := by
  change (∀ᶠ z in 𝓝 (x,y), plane D z ≤ U D x y) ↔ _
  rw [actual h]
  constructor
  · intro m
    let g : ℝ × ℝ → ℝ × ℝ := fun z => (liftAt x z.1,liftAt y z.2)
    have k : Continuous g := by
      unfold g liftAt
      split_ifs <;> fun_prop
    have w : Tendsto g (𝓝 (x^2,y^2)) (𝓝 (x,y)) := by
      have r := k.tendsto (x^2,y^2)
      rw [show g (x^2,y^2) = (x,y) by simp [g,lift_sq]] at r
      exact r
    obtain ⟨δ,hd,u⟩ := Metric.eventually_nhds_iff.mp (w.eventually (m.and (nearby h)))
    refine ⟨δ,hd,?_⟩
    intro a b ha hb ra rb
    obtain ⟨i,j⟩ := u (y := (a,b)) (by simpa [Prod.dist_eq,Real.dist_eq] using And.intro ra rb)
    change U D (liftAt x a) (liftAt y b) ≤ _ at i
    rw [actual j] at i
    simpa [g,sq_lift x ha,sq_lift y hb] using i
  · rintro ⟨δ,hd,m⟩
    have a : ContinuousAt (fun z : ℝ × ℝ => z.1^2) (x,y) := by fun_prop
    have b : ContinuousAt (fun z : ℝ × ℝ => z.2^2) (x,y) := by fun_prop
    filter_upwards [nearby h,a.eventually (Metric.ball_mem_nhds _ hd),
      b.eventually (Metric.ball_mem_nhds _ hd)] with z hz za zb
    rw [plane,actual hz]
    exact m _ _ (sq_nonneg _) (sq_nonneg _) (by rw [← Real.dist_eq]; exact za)
      (by rw [← Real.dist_eq]; exact zb)

def Outer (c D s : ℝ) := ∃ p ∈ Ioo c cap, F 1 p = D ∧ R 1 p = s

theorem outer_iff (hc : Cut c) (D : ℝ) :
    ((∃ s, Outer c D s) ↔ 1 < D ∧ D < F 1 c) ∧
    (∀ s, Outer c D s → 0 < s ∧ ∀ t, Outer c D t → s = t) := by
  have u := (diagram hc D).2.2.1
  constructor
  · constructor
    · rintro ⟨_,p,hp,e,_⟩
      exact u.1.mp (u.2 p hp e)
    · intro l
      obtain ⟨p,⟨hp,e⟩,_⟩ := u.1.mpr l
      exact ⟨_,p,hp,e,rfl⟩
  · rintro _ ⟨p,hp,e,rfl⟩
    refine ⟨(toRay (Or.inl rfl) ⟨hc.1.1.trans hp.1,hp.2⟩ e).1,?_⟩
    rintro _ ⟨q,hq,v,rfl⟩
    exact congrArg (R 1) ((decreasing hc).injOn (Ioo_subset_Icc_self hp)
      (Ioo_subset_Icc_self hq) (e.trans v.symm))

theorem planeModes (hc : Cut c) (hd : 1 ≤ D) (h : Good D (x^2) (y^2)) :
    IsLocalMax (plane D) (x,y) ↔
      (x = 0 ∧ y = 0 ∧ 3/2 < D) ∨
      ((x = 0 ∨ y = 0) ∧ Outer c D (x^2+y^2)) := by
  rw [local_iff h]
  by_cases a : x = 0
  · subst x
    rw [peakSwap,modes hc hd (sq_nonneg _) (sq_nonneg _) (by simp; positivity) (good_swap h)]
    simp [Outer]
  by_cases b : y = 0
  · subst y
    rw [modes hc hd (sq_nonneg _) (sq_nonneg _) (by simp; positivity) h]
    simp [a,Outer]
  have f : ¬Peak D (x^2) (y^2) := by
    rcases le_total (x^2) (y^2) with v|v
    · rw [peakSwap]
      exact noInterior (good_swap h) v (sq_pos_of_ne_zero a)
    · exact noInterior h v (sq_pos_of_ne_zero b)
  simp [a,b,f]

theorem squareDiagram :
    ∃ c, Cut c ∧ (∀ t, Cut t → t = c) ∧ 3/2 < F 1 c ∧
    (∀ D, ((∃ s, Outer c D s) ↔ 1 < D ∧ D < F 1 c) ∧
      (∀ s, Outer c D s → 0 < s ∧ ∀ t, Outer c D t → s = t)) ∧
    (∀ D x y, 1 ≤ D → Good D (x^2) (y^2) →
      (IsLocalMax (plane D) (x,y) ↔
        (x = 0 ∧ y = 0 ∧ 3/2 < D) ∨ ((x = 0 ∨ y = 0) ∧ Outer c D (x^2+y^2)))) ∧
    (∀ D x y, Good D (x^2) (y^2) → Critical D x y → x = 0 ∨ y = 0 ∨ x^2 = y^2) ∧
    QuadraticZero (fun t => A (F 1 c) t 0) (R 1 c) := by
  obtain ⟨c,hc⟩ := cuts
  refine ⟨c,hc,?_,(diagram hc 0).1,outer_iff hc,fun _ _ _ => planeModes hc,
    fun _ _ _ => axes,foldOrder hc⟩
  intro t ht
  have e := monoP.injOn (rangeP (Ioo_subset_Icc_self ht.1))
    (rangeP (Ioo_subset_Icc_self hc.1)) (ht.2.trans hc.2.symm)
  linarith

end Square

end

/-! The height comparison on the outer branch. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
set_option maxHeartbeats 1200000

def M (w : ℝ) := 3*w^7+16*w^6-4*w^5-169*w^4-327*w^3-80*w^2+184*w-7
lemma Mmono : StrictMonoOn M (Icc 0 (1/10)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold M; fun_prop)
  intro w hw
  rw [interior_Icc] at hw
  have i := hasDerivAt_id' w
  have r := ((((i.pow 7).const_mul 3).add ((i.pow 6).const_mul 16)).sub
    ((i.pow 5).const_mul 4)).sub ((i.pow 4).const_mul 169)
  have e := ((((r.sub ((i.pow 3).const_mul 327)).sub ((i.pow 2).const_mul 80)).add
    (i.const_mul 184)).sub_const 7)
  unfold M
  rw [e.deriv]
  norm_num
  have l (n : ℕ) := pow_le_pow_left₀ hw.1.le hw.2.le n
  linarith only [l 4,l 3,l 2,hw.2,pow_pos hw.1 6,pow_pos hw.1 5]

lemma Mpos {w : ℝ} (a : 1/10 ≤ w) (b : w ≤ 5/12) : 0 < M w := by
  have j : 0 < w := by linarith
  have l (n : ℕ) := pow_le_pow_left₀ j.le b n
  have k : 80 < 184-80*w-327*w^2-169*w^3-4*w^4 := by
    linarith [l 2,l 3,l 4]
  unfold M
  linarith only [a,mul_lt_mul_of_pos_left k j,pow_pos j 6,pow_pos j 7]

lemma Mroot : ∃ g ∈ Ioo (1/30:ℝ) (1/23), M g = 0 := by
  have j : M (1/30) < 0 ∧ 0 < M (1/23) := by norm_num [M]
  have c : Continuous M := by unfold M; fun_prop
  obtain ⟨g,hg,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/30 ≤ 1/23)
    c.continuousOn (show (0:ℝ) ∈ Icc (M (1/30)) (M (1/23)) from ⟨j.1.le,j.2.le⟩)
  exact ⟨g,⟨hg.1.lt_of_ne (by intro t; rw [← t] at e; exact j.1.ne e),
    hg.2.lt_of_ne (by intro t; rw [t] at e; exact j.2.ne' e)⟩,e⟩

lemma heightIdentity {p D : ℝ} (hp : p ∈ Ioo 1 cap) (e : F 1 p = D) :
    ∃ k > 0, D * V D (R 1 p) 0 ^ 2 - 16 = k*M (p-1) := by
  obtain ⟨_,h,j,z⟩ := toRay (Or.inl rfl) hp e
  have a := zero_lt_one.trans hp.1
  have b : 0 < 2-p^2 := by nlinarith [hp.2,cap2]
  have q := qpos (Or.inl rfl : ray 1) (Ioo_subset_Icc_self hp)
  have l : 0 < L 1 p := by unfold L; positivity
  have d : D + R 1 p = p^2 * L 1 p := by rw [← e,F,Z,R]; ring
  have r : 0 < D + R 1 p := by rw [d]; positivity
  have k : K (R 1 p/(D+R 1 p)^2) = 2*p/(2-p^2) := by
    simp only [G,one_mul] at j
    rw [K,j]
  refine ⟨4*(p-1)^2*(p+1)/((2-p^2)^2*Q 1 p),?_,?_⟩
  · have w := sub_pos.mpr hp.1
    positivity
  rw [V,add_zero,zero_div,k,k0,div_pow,Real.sq_sqrt r.le,d]
  have t : D/(p^2*L 1 p) = 1-(p^2-1)*L 1 p/p^2 := by
    rw [← e,F,Z]
    field_simp
    <;> ring
  rw [← mul_div_assoc, mul_comm D, mul_div_assoc, t]
  rw [L]
  field_simp
  <;> unfold Q M <;> ring

theorem exchange {c : ℝ} (hc : Cut c) :
    ∃ g ∈ Ioo c cap, 3/2 < F 1 g ∧ F 1 g < F 1 c ∧
      ∀ p ∈ Ioo c cap, ∀ D, F 1 p = D →
        ∃ k > 0, D * V D (R 1 p) 0 ^ 2 - 16 = k * (F 1 g - D) := by
  obtain ⟨w,h,e⟩ := Mroot
  have a : c < 1+1/30 := by
    have l := rangeP (Ioo_subset_Icc_self hc.1)
    have k := (monoP.lt_iff_lt l (show (1:ℝ)/30 ∈ Icc 0 (1/2) by norm_num [mem_Icc])).mp
      (show P (c-1) < P (1/30) by rw [hc.2]; norm_num [P])
    linarith
  have b : 1+1/23 < cap := by linarith [bounds.1]
  have i : 1+w ∈ Ioo c cap := ⟨by linarith [h.1],by linarith [h.2]⟩
  have j := Ioo_subset_Icc_self i
  have v : 3/2 < F 1 (1+1/23) := by norm_num [F,Z,L,Q]
  refine ⟨1+w,i,v.trans (decreasing hc j ⟨by linarith,b.le⟩ (by linarith [h.2])),
    decreasing hc (left_mem_Icc.mpr hc.1.2.le) j i.1,?_⟩
  intro p hp D he
  obtain ⟨k,hk,r⟩ := heightIdentity ⟨hc.1.1.trans hp.1,hp.2⟩ he
  rw [r]
  have m : w ∈ Icc 0 (1/10) := ⟨by linarith [h.1],by linarith [h.2]⟩
  have z : 0 < p-1 := sub_pos.mpr (hc.1.1.trans hp.1)
  have f := Ioo_subset_Icc_self hp
  rcases lt_trichotomy p (1+w) with u|u|u
  · have y := Mmono (show p-1 ∈ Icc 0 (1/10) from ⟨z.le,by linarith [m.2]⟩) m (by linarith)
    rw [e] at y
    have l := decreasing hc f j u
    rw [he] at l
    exact ⟨_,div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk y) (sub_neg.mpr l),
      (div_mul_cancel₀ _ (sub_neg.mpr l).ne).symm⟩
  · subst p
    refine ⟨1,by norm_num,?_⟩
    rw [he,show 1+w-1=w by ring,e]
    ring
  · have y : 0 < M (p-1) := by
      rcases le_total (1/10) (p-1) with t|t
      · have l : cap < 17/12 := by nlinarith [cap2]
        exact Mpos t (by linarith [hp.2])
      · exact lt_of_eq_of_lt e.symm (Mmono m ⟨z.le,t⟩ (by linarith))
    have l := decreasing hc j f u
    rw [he] at l
    exact ⟨_,div_pos (mul_pos hk y) (sub_pos.mpr l),
      (div_mul_cancel₀ _ (sub_pos.mpr l).ne').symm⟩
end Square

end

-- Environment and proof dependencies
#eval Lean.versionString
#print axioms Square.squareDiagram
#print axioms Square.classification
#print axioms Square.diagram
#print axioms Square.axes
#print axioms Square.vertex
#print axioms Square.edge
#print axioms Square.toRay
#print axioms Square.fromRay
#print axioms Square.regular
#print axioms Square.normal
#print axioms Square.orderA
#print axioms Square.transverse
#print axioms Square.central
#print axioms Square.cubic
#print axioms Square.foldOrder
#print axioms Square.exchange
