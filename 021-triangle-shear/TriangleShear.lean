import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The three physical poles, written in the conjugated lens equation. -/
noncomputable section
open scoped ComplexConjugate
namespace Triangle

def height (a : ℝ) : ℂ := (a : ℂ) * ↑(Real.sqrt 3) * Complex.I
def L (a : ℝ) (z : ℂ) := z + a / 2 - height a / 2
def R (a : ℝ) (z : ℂ) := z + a / 2 + height a / 2

def images (a g : ℝ) : Set ℂ := {z |
  z - a ≠ 0 ∧ L a z ≠ 0 ∧ R a z ≠ 0 ∧
  conj z - g*z = (1/3 : ℂ) * (1/(z-a) + 1/L a z + 1/R a z)}

private lemma height_sq (a : ℝ) : height a ^ 2 = -3 * (a : ℂ)^2 := by
  have e : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [height, mul_pow, mul_pow, e, Complex.I_sq]
  ring

private lemma factor (a : ℝ) (z : ℂ) :
    z^3 - (↑(a^3) : ℂ) = (z-a)*L a z*R a z := by
  rw [Complex.ofReal_pow]
  unfold L R
  linear_combination (z-a)/4 * height_sq a

private lemma deflect {a : ℝ} {z : ℂ} (h : z-a ≠ 0) (l : L a z ≠ 0) (r : R a z ≠ 0) :
    (1/3 : ℂ) * (1/(z-a) + 1/L a z + 1/R a z) * (z^3 - (↑(a^3) : ℂ)) = z^2 := by
  have p : L a z * R a z + (z-a)*R a z + (z-a)*L a z = 3*z^2 := by
    unfold L R
    linear_combination -1/4 * height_sq a
  rw [factor]
  linear_combination L a z * R a z / 3 * div_mul_cancel₀ (1 : ℂ) h +
    (z-a) * R a z / 3 * div_mul_cancel₀ (1 : ℂ) l +
    (z-a) * L a z / 3 * div_mul_cancel₀ (1 : ℂ) r + 1/3 * p

lemma cleared {a g : ℝ} (ha : 0 < a) (z : ℂ) :
    z ∈ images a g ↔ (conj z - g*z)*(z^3 - (↑(a^3) : ℂ)) - z^2 = 0 := by
  constructor
  · rintro ⟨h,l,r,e⟩
    rw [e, deflect h l r, sub_self]
  · intro e
    have hn : z^3 - (↑(a^3) : ℂ) ≠ 0 := by
      intro he
      rw [he, mul_zero, zero_sub, neg_eq_zero, sq_eq_zero_iff] at e
      rw [e, zero_pow (by decide : 3 ≠ 0), zero_sub, neg_eq_zero] at he
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 ha.ne') he
    have hp := hn
    simp only [factor, ne_eq, mul_eq_zero, not_or] at hp
    obtain ⟨⟨h,l⟩,r⟩ := hp
    refine ⟨h,l,r,mul_right_cancel₀ hn ?_⟩
    rw [deflect h l r]
    exact sub_eq_zero.mp e

def f (b g x : ℝ) := (1-g)*(x^3-b)-x
def B (b g s x : ℝ) := s*(1-(1+g)*s+4*g*x^2)-2*b*x
def C (b g s x : ℝ) := 2*x*((1+2*g)*s-1-4*g*x^2)+(1+g)*b
def D (g u : ℝ) := (1+g-g*u)*(u-(1+g))+g*u
def K (b g u : ℝ) := b^2 * D g u ^ 3 - g^2*u*(u-(1+g))
def good (b g u : ℝ) := 0 < u ∧ u < 4 ∧ K b g u = 0

theorem components {a g : ℝ} (ha : 0 < a) (x y : ℝ) :
    (⟨x,y⟩ : ℂ) ∈ images a g ↔
      x*C (a^3) g (x^2+y^2) x + B (a^3) g (x^2+y^2) x = 0 ∧
      y*C (a^3) g (x^2+y^2) x = 0 := by
  rw [cleared ha, Complex.ext_iff]
  simp only [pow_succ, pow_zero, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold C B
  constructor <;> rintro ⟨h,k⟩ <;> constructor
  · linear_combination h
  · linear_combination k
  · linear_combination h
  · linear_combination k

theorem axial {a g : ℝ} (ha : 0 < a) (x : ℝ) :
    (⟨x,0⟩ : ℂ) ∈ images a g ↔ x = 0 ∨ f (a^3) g x = 0 := by
  rw [components ha, ← mul_eq_zero]
  simp only [zero_mul, and_true]
  unfold C B f
  ring_nf

end Triangle
end

/-! A finite set separating all root pairs gives a cardinal bound. -/
noncomputable section
namespace Triangle
open Set

private theorem separate (p : ℝ → Prop) (t : Finset ℝ)
    (h : ∀ x y, p x → p y → x < y → ∃ z ∈ t, x < z ∧ z < y) :
    ∃ r : Finset ℝ, (∀ x, x ∈ r ↔ p x) ∧ r.card ≤ t.card+1 := by
  classical
  let rank (x : ℝ) := (t.filter (· < x)).card
  have mono : StrictMonoOn rank {x | p x} := by
    intro x hx y hy e
    obtain ⟨z,hz,hxz,hzy⟩ := h x y hx hy e
    apply Finset.card_lt_card
    constructor
    · intro w hw
      obtain ⟨hw,hwx⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw,hwx.trans e⟩
    · intro he
      exact not_le_of_gt hxz (Finset.mem_filter.mp (he
        (Finset.mem_filter.mpr ⟨hz,hzy⟩))).2.le
  have bound (x : ℝ) : rank x ∈ Finset.range (t.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have hf : {x | p x}.Finite := by
    apply Set.Finite.of_finite_image _ mono.injOn
    exact (Finset.finite_toSet (Finset.range (t.card+1))).subset
      (by rintro _ ⟨x,_,rfl⟩; exact bound x)
  refine ⟨hf.toFinset,fun x => hf.mem_toFinset,?_⟩
  have hi : Set.InjOn rank (hf.toFinset : Set ℝ) := by
    rw [hf.coe_toFinset]
    exact mono.injOn
  simpa using Finset.card_le_card_of_injOn rank (fun x _ => bound x) hi

private theorem two (p : ℝ → Prop)
    (h : ∀ x y z, p x → p y → p z → x ≠ y → x ≠ z → y ≠ z → False) :
    ∃ t : Finset ℝ, t.card ≤ 2 ∧ ∀ x, p x → x ∈ t := by
  classical
  by_cases a : ∃ x, p x
  · obtain ⟨x,hx⟩ := a
    by_cases b : ∃ y, p y ∧ x ≠ y
    · obtain ⟨y,hy,e⟩ := b
      refine ⟨{x,y},Finset.card_le_two,fun z hz => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact Classical.byContradiction fun hn =>
        h x y z hx hy hz e (Ne.symm (not_or.mp hn).1) (Ne.symm (not_or.mp hn).2)
    · refine ⟨{x},by simp,fun y hy => Finset.mem_singleton.mpr ?_⟩
      exact Classical.byContradiction fun hn => b ⟨y,hy,Ne.symm hn⟩
  · exact ⟨∅,by simp,fun x hx => (a ⟨x,hx⟩).elim⟩

theorem axis_roots (b : ℝ) {g : ℝ} (hg : g < 1) :
    ∃ r : Finset ℝ, (∀ x, x ∈ r ↔ f b g x = 0) ∧ r.card ≤ 3 := by
  let d (x : ℝ) := (1-g)*(3*x^2)-1
  have aux (x y : ℝ) (hx : d x = 0) (hy : d y = 0) (hne : x ≠ y) : x+y = 0 := by
    apply (mul_eq_zero.mp (show (3*(1-g)*(x-y))*(x+y) = 0 by
      unfold d at hx hy
      linear_combination hx - hy)).resolve_left
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hg.ne')) (sub_ne_zero.mpr hne)
  obtain ⟨t,ht,hm⟩ := two (fun x => d x = 0) (by
    intro x y z hx hy hz hxy hxz hyz
    exact hyz (add_left_cancel ((aux x y hx hy hxy).trans (aux x z hx hz hxz).symm)))
  have hd (x : ℝ) : HasDerivAt (f b g) (d x) x := by
    unfold d f
    convert (((hasDerivAt_pow 3 x).sub_const b).const_mul (1-g)).sub (hasDerivAt_id' x) using 1
  obtain ⟨r,hr,hc⟩ := separate (fun x => f b g x = 0) t (by
    intro x y hx hy hxy
    obtain ⟨z,hz,h₀⟩ := exists_hasDerivAt_eq_zero hxy
      (show ContinuousOn (f b g) (Icc x y) from fun u _ => (hd u).continuousAt.continuousWithinAt)
      (hx.trans hy.symm) (fun u _ => hd u)
    exact ⟨z,hm z h₀,hz⟩)
  exact ⟨r,hr,hc.trans (Nat.succ_le_succ ht)⟩


def slope (g u : ℝ) := 1+3*g+g^2-2*g*u
def P (g u : ℝ) := (2*u-(1+g))*D g u - 3*u*(u-(1+g))*slope g u
def F (g u : ℝ) := g^2*u*(u-(1+g))/D g u^3

set_option maxHeartbeats 500000 in
private lemma crit {g : ℝ} (hg : 0 < g) :
    ∃ t : Finset ℝ, t.card ≤ 2 ∧ ∀ x, 0 < x ∧ P g x = 0 → x ∈ t := by
  apply two
  rintro x y z ⟨xp,hx⟩ ⟨yp,hy⟩ ⟨zp,hz⟩ hxy hxz hyz
  have e : (x-y)*(x-z)*(y-z)*((1+g)^3+4*g*x*y*z) = 0 := by
    unfold P D slope at hx hy hz
    linear_combination y*z*(y-z)*hx - x*z*(x-z)*hy + x*y*(x-y)*hz
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy)
    (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz)) (by positivity) e

private lemma derivF {g u : ℝ} (hd : D g u ≠ 0) :
    HasDerivAt (F g) (g^2*P g u/D g u^4) u := by
  have i := hasDerivAt_id' u
  have j : HasDerivAt (D g) (slope g u) u := by
    unfold D slope
    convert ((((i.const_mul g).const_sub (1+g)).mul (i.sub_const (1+g))).add
      (i.const_mul g)) using 1
    ring
  have k := ((i.const_mul (g^2)).mul (i.sub_const (1+g))).div (j.pow 3) (pow_ne_zero 3 hd)
  unfold F P
  convert k using 1
  norm_num
  field_simp
  ring

private lemma side {b g u : ℝ} (hb : 0 < b) (hg : 0 < g) (hu : good b g u) :
    (u < 1+g ∧ D g u < 0) ∨ (1+g < u ∧ 0 < D g u) := by
  have k : b^2*D g u^3 = g^2*u*(u-(1+g)) := sub_eq_zero.mp hu.2.2
  have hp := mul_pos (pow_pos hg 2) hu.1
  rcases lt_trichotomy u (1+g) with h|h|h
  · refine Or.inl ⟨h,lt_of_not_ge fun e => ?_⟩
    apply not_le_of_gt (mul_neg_of_pos_of_neg hp (sub_neg.mpr h))
    rw [← k]
    exact mul_nonneg (sq_nonneg b) (pow_nonneg e 3)
  · rw [h] at k
    simp only [D,sub_self,mul_zero,zero_add] at k
    exact ((show 0 < b^2*(g*(1+g))^3 by positivity).ne' k).elim
  · refine Or.inr ⟨h,lt_of_not_ge fun e => ?_⟩
    have l : D g u^3 ≤ 0 := by
      rw [pow_succ]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) e
    apply not_le_of_gt (mul_pos hp (sub_pos.mpr h))
    rw [← k]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) l

private lemma no_pole {b g x y : ℝ} (hb : 0 < b) (hg : 0 < g) (hg' : g < 1)
    (hx : good b g x) (hy : good b g y) (hxy : x < y)
    (hn : ¬ (x < 1+g ∧ 1+g < y)) : ∀ u ∈ Icc x y, D g u ≠ 0 := by
  rintro u ⟨hxu,huy⟩
  rcases side hb hg hy with ⟨yl,yd⟩|⟨yr,yd⟩
  · have hpos : 0 < 1+3*g+g^2-g*(y+u) := by
      nlinarith [mul_lt_mul_of_pos_left yl hg, mul_le_mul_of_nonneg_left huy hg.le,
        mul_lt_mul_of_pos_left hg' hg]
    have h : D g y - D g u = (y-u)*(1+3*g+g^2-g*(y+u)) := by unfold D; ring
    have le : D g u ≤ D g y := by
      rw [← sub_nonneg,h]
      exact mul_nonneg (sub_nonneg.mpr huy) hpos.le
    exact (le.trans_lt yd).ne
  · rcases side hb hg hx with ⟨xl,_⟩|⟨_,xd⟩
    · exact (hn ⟨xl,yr⟩).elim
    have h : (y-x)*D g u = (y-u)*D g x + (u-x)*D g y + g*(u-x)*(y-u)*(y-x) := by
      unfold D
      ring
    have hp : 0 < (y-u)*D g x + (u-x)*D g y := by
      rcases huy.eq_or_lt with e|e
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr huy) xd.le)
          (mul_pos (sub_pos.mpr (e.symm ▸ hxy : x < u)) yd)
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) xd)
          (mul_nonneg (sub_nonneg.mpr hxu) yd.le)
    apply ne_of_gt
    apply pos_of_mul_pos_right _ (sub_nonneg.mpr hxy.le)
    rw [h]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg (mul_nonneg (mul_nonneg hg.le
      (sub_nonneg.mpr hxu)) (sub_nonneg.mpr huy)) (sub_nonneg.mpr hxy.le))

theorem angular_roots {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hg' : g < 1) :
    ∃ r : Finset ℝ, (∀ x, x ∈ r ↔ good b g x) ∧ r.card ≤ 4 := by
  obtain ⟨t,ht,hm⟩ := crit hg
  obtain ⟨r,hr,hc⟩ := separate (good b g) (insert (1+g) t) (by
    intro x y hx hy hxy
    by_cases h : x < 1+g ∧ 1+g < y
    · exact ⟨_,Finset.mem_insert_self _ _,h⟩
    have nz := no_pole hb hg hg' hx hy hxy h
    have eq (u : ℝ) (hu : good b g u) (hm : u ∈ Icc x y) : F g u = b^2 :=
      (div_eq_iff (pow_ne_zero 3 (nz u hm))).mpr (sub_eq_zero.mp hu.2.2).symm
    have con : ContinuousOn (F g) (Icc x y) := fun u hu =>
      (derivF (nz u hu)).continuousAt.continuousWithinAt
    obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_zero (f' := fun u => g^2*P g u/D g u^4)
      hxy con ((eq x hx (left_mem_Icc.mpr hxy.le)).trans
        (eq y hy (right_mem_Icc.mpr hxy.le)).symm)
      (fun u hu => derivF (nz u (Ioo_subset_Icc_self hu)))
    have pz := (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
      (pow_ne_zero 4 (nz z (Ioo_subset_Icc_self hz))))).resolve_left (pow_ne_zero 2 hg.ne')
    exact ⟨z,Finset.mem_insert_of_mem (hm z ⟨hx.1.trans hz.1,pz⟩),hz⟩)
  have hi := Finset.card_insert_le (1+g) t
  exact ⟨r,hr,by omega⟩

end Triangle
end

/-! Exact reconstruction of an off-axis conjugate pair. -/
noncomputable section
namespace Triangle

def S (g u : ℝ) := (u-(1+g))/D g u
def X (b g u : ℝ) := b*D g u/(2*g)
def Y (b g u : ℝ) := Real.sqrt (S g u - X b g u ^ 2)
def angle (z : ℂ) := 4*z.re^2/(z.re^2+z.im^2)
def pair (b g u : ℝ) : Finset ℂ :=
  {⟨X b g u,Y b g u⟩, ⟨X b g u,-Y b g u⟩}

variable {b g u x y s : ℝ}

lemma root_ne (hb : 0 < b) (hg : 0 < g) (hu : good b g u) :
    u ≠ 1+g ∧ D g u ≠ 0 := by
  have k := hu.2.2
  unfold K at k
  have h : u ≠ 1+g := by
    intro e
    rw [e] at k
    simp only [D, sub_self, mul_zero, zero_add, sub_zero] at k
    exact (show 0 < b^2*(g*(1+g))^3 by positivity).ne' k
  refine ⟨h,fun e => ?_⟩
  rw [e, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub, neg_eq_zero] at k
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg.ne') hu.1.ne') (sub_ne_zero.mpr h) k

lemma root_form (hb : 0 < b) (hg : 0 < g) (hu : good b g u) :
    0 < S g u ∧ u*S g u = 4*X b g u^2 ∧
    2*g*X b g u*S g u = b*(u-(1+g)) := by
  have hd := (root_ne hb hg hu).2
  have k : b^2*D g u^3 = g^2*u*(u-(1+g)) := sub_eq_zero.mp hu.2.2
  have h : u*S g u = 4*X b g u^2 := by
    unfold S X
    field_simp
    nlinarith only [k]
  refine ⟨?_,h,?_⟩
  · have hn : X b g u ≠ 0 :=
      div_ne_zero (mul_ne_zero hb.ne' hd) (by positivity)
    exact pos_of_mul_pos_right (h.symm ▸ (show 0 < 4*X b g u^2 from
      mul_pos (by norm_num) (sq_pos_of_ne_zero hn)) : 0 < u*S g u) hu.1.le
  · unfold X S
    field_simp
    ring

private lemma lin (hu : u*s = 4*x^2) :
    s*C b g s x + 2*x*B b g s x = s*(2*g*x*s-b*(u-(1+g))) := by
  unfold B C
  linear_combination b * hu

private lemma red (hu : u*s = 4*x^2) (hx : 2*g*x*s = b*(u-(1+g))) :
    (u-(1+g))*B b g s x = s*(u-(1+g)-s*D g u) := by
  unfold B D
  linear_combination 2*x * hx + g*s*(1-(u-(1+g))) * hu

private lemma extract (hb : 0 < b) (hg : 0 < g) (hs : 0 < s)
    (hu : u*s = 4*x^2) (hB : B b g s x = 0) (hC : C b g s x = 0) :
    0 < u ∧ K b g u = 0 ∧ s = S g u ∧ x = X b g u := by
  have xn : x ≠ 0 := by
    intro e
    simp only [C,e,mul_zero,zero_mul,zero_add] at hC
    exact (show 0 < (1+g)*b by positivity).ne' hC
  have up : 0 < u := by
    apply pos_of_mul_pos_left _ hs.le
    rw [hu]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero xn)
  have hx : 2*g*x*s = b*(u-(1+g)) := by
    have e := lin (b:=b) (g:=g) hu
    rw [hC,hB,mul_zero,mul_zero,add_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hs.ne')
  have ht : u-(1+g) = s*D g u := by
    have e := red hu hx
    rw [hB,mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left hs.ne')
  have d : 2*g*x = b*D g u := by
    apply mul_right_cancel₀ hs.ne'
    rw [hx,ht]
    ring
  have hd : D g u ≠ 0 := by
    intro e
    rw [e,mul_zero] at d
    exact mul_ne_zero (by positivity) xn d
  refine ⟨up,?_,(eq_div_iff hd).mpr ht.symm,(eq_div_iff (by positivity : 2*g ≠ 0)).mpr ?_⟩
  · unfold K
    rw [ht]
    linear_combination -(2*g*x+b*D g u)*D g u * d - g^2*D g u * hu
  · rw [mul_comm]
    exact d

variable {a : ℝ}

lemma off_to_root (ha : 0 < a) (hg : 0 < g) (hy : y ≠ 0)
    (hz : (⟨x,y⟩ : ℂ) ∈ images a g) :
    ∃ u, good (a^3) g u ∧ (⟨x,y⟩ : ℂ) ∈ pair (a^3) g u := by
  obtain ⟨h,k⟩ := (components ha x y).mp hz
  have hc := (mul_eq_zero.mp k).resolve_left hy
  rw [hc,mul_zero,zero_add] at h
  have hs : 0 < x^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hy)
  let u := 4*x^2/(x^2+y^2)
  have hu : u*(x^2+y^2) = 4*x^2 := div_mul_cancel₀ _ hs.ne'
  obtain ⟨up,ke,se,xe⟩ := extract (pow_pos ha 3) hg hs hu h hc
  have uy : u < 4 := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith [sq_pos_of_ne_zero hy]
  have e : Y (a^3) g u ^ 2 = y^2 := by
    unfold Y
    rw [← se, ← xe, add_sub_cancel_left, Real.sq_sqrt (sq_nonneg y)]
  refine ⟨u, ⟨up,uy,ke⟩, ?_⟩
  simp only [pair, Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with p|p
  · exact Or.inl ⟨xe,p⟩
  · exact Or.inr ⟨xe,p⟩

private lemma restore (ha : 0 < a) (hg : 0 < g) (hu : good (a^3) g u)
    (he : X (a^3) g u ^ 2 + y^2 = S g u) :
    (⟨X (a^3) g u,y⟩ : ℂ) ∈ images a g ∧ y ≠ 0 ∧
      angle ⟨X (a^3) g u,y⟩ = u := by
  have hb := pow_pos ha 3
  obtain ⟨hn,hd⟩ := root_ne hb hg hu
  obtain ⟨hs,hv,hx⟩ := root_form hb hg hu
  have hb' := red hv hx
  rw [show S g u * D g u = u-(1+g) from div_mul_cancel₀ _ hd,
    sub_self,mul_zero] at hb'
  have eb := (mul_eq_zero.mp hb').resolve_left (sub_ne_zero.mpr hn)
  have ec := lin (b:=a^3) (g:=g) hv
  rw [eb,mul_zero,add_zero,hx,sub_self,mul_zero] at ec
  have cz := (mul_eq_zero.mp ec).resolve_left hs.ne'
  refine ⟨?_,?_,?_⟩
  · rw [components ha,he,cz,eb]
    simp
  · intro hy
    rw [hy] at he
    nlinarith [mul_lt_mul_of_pos_right hu.2.1 hs]
  · change 4*X (a^3) g u ^ 2 / (X (a^3) g u ^ 2 + y^2) = u
    rw [he,div_eq_iff hs.ne']
    exact hv.symm

theorem pair_spec (ha : 0 < a) (hg : 0 < g) (hu : good (a^3) g u) :
    (pair (a^3) g u).card = 2 ∧
    ∀ z ∈ pair (a^3) g u, z ∈ images a g ∧ z.im ≠ 0 ∧ angle z = u := by
  obtain ⟨hs,hv,_⟩ := root_form (pow_pos ha 3) hg hu
  have hy : 0 < S g u - X (a^3) g u ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hu.2.1 hs]
  have e : X (a^3) g u ^ 2 + Y (a^3) g u ^ 2 = S g u := by
    rw [Y,Real.sq_sqrt hy.le]
    ring
  constructor
  · have p : 0 < Y (a^3) g u := Real.sqrt_pos.mpr hy
    have ne : (⟨X (a^3) g u,Y (a^3) g u⟩ : ℂ) ≠ ⟨X (a^3) g u,-Y (a^3) g u⟩ :=
      fun eq => (ne_of_gt (lt_trans (neg_neg_of_pos p) p)) (congrArg Complex.im eq)
    simp [pair, ne]
  · intro z hz
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact restore ha hg hu e
    · exact restore ha hg hu (by rw [neg_sq,e])

end Triangle
end

/-! Counting distinct images and proving sharpness on an explicit open set. -/
noncomputable section
namespace Triangle
open Set

def axisPoint (x : ℝ) : ℂ := ⟨x,0⟩

theorem count {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hg' : g < 1)
    (r t : Finset ℝ) (hr : ∀ x, x ∈ r ↔ f (a^3) g x = 0)
    (ht : ∀ u, u ∈ t ↔ good (a^3) g u) :
    (images a g).Finite ∧ (images a g).ncard = r.card + 1 + t.card * 2 := by
  classical
  let A := (insert 0 r).image axisPoint
  let T := t.biUnion (pair (a^3) g)
  have ax (x : ℝ) : axisPoint x ∈ A ↔ axisPoint x ∈ images a g := by
    have inj : Function.Injective axisPoint := fun _ _ he => congrArg Complex.re he
    change axisPoint x ∈ (insert 0 r).image axisPoint ↔ (⟨x,0⟩ : ℂ) ∈ images a g
    rw [Finset.mem_image, axial ha]
    simp only [inj.eq_iff, exists_eq_right, Finset.mem_insert, hr]
  have spec (u : ℝ) (hu : u ∈ t) := pair_spec ha hg ((ht u).mp hu)
  have off (z : ℂ) (hz : z ∈ T) : z ∈ images a g ∧ z.im ≠ 0 := by
    obtain ⟨u,hu,hzu⟩ := Finset.mem_biUnion.mp hz
    have h := (spec u hu).2 z hzu
    exact ⟨h.1,h.2.1⟩
  have dis : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro z hz h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact (off _ h).2 rfl
  have eq : images a g = ↑(A ∪ T : Finset ℂ) := by
    ext z
    rw [Finset.mem_coe,Finset.mem_union]
    constructor
    · rcases z with ⟨x,y⟩
      intro h
      by_cases hy : y = 0
      · subst y
        exact Or.inl ((ax x).mpr h)
      · obtain ⟨u,hu,hz⟩ := off_to_root ha hg hy h
        exact Or.inr (Finset.mem_biUnion.mpr ⟨u,(ht u).mpr hu,hz⟩)
    · rintro (h|h)
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        exact (ax x).mp (Finset.mem_image_of_mem _ hx)
      · exact (off _ h).1
  have ac : A.card = r.card+1 := by
    have hn : (0 : ℝ) ∉ r := by
      rw [hr]
      unfold f
      rw [zero_pow (by decide : 3 ≠ 0),zero_sub,sub_zero]
      exact mul_ne_zero (sub_ne_zero.mpr hg'.ne') (neg_ne_zero.mpr (pow_ne_zero 3 ha.ne'))
    exact (Finset.card_image_of_injective _ (show Function.Injective axisPoint from
      fun _ _ he => congrArg Complex.re he)).trans (Finset.card_insert_of_not_mem hn)
  have pd : t.toSet.PairwiseDisjoint (pair (a^3) g) := by
    intro u hu v hv hne
    change Disjoint (pair (a^3) g u) (pair (a^3) g v)
    rw [Finset.disjoint_left]
    intro z zu zv
    exact hne (((spec u hu).2 z zu).2.2.symm.trans ((spec v hv).2 z zv).2.2)
  have tc : T.card = t.card * 2 := by
    unfold T
    rw [Finset.card_biUnion pd]
    calc
      _ = ∑ _u ∈ t, (2 : ℕ) := Finset.sum_congr rfl (fun u hu => (spec u hu).1)
      _ = _ := by simp
  rw [eq, Set.ncard_coe_Finset, Finset.card_union_of_disjoint dis, ac, tc]
  exact ⟨Finset.finite_toSet _, rfl⟩

theorem upper {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hg' : g < 1) :
    (images a g).Finite ∧ (images a g).ncard ≤ 12 := by
  obtain ⟨r,hr,rc⟩ := axis_roots (a^3) hg'
  obtain ⟨t,ht,tc⟩ := angular_roots (pow_pos ha 3) hg hg'
  obtain ⟨hf,hc⟩ := count ha hg hg' r t hr ht
  exact ⟨hf,by omega⟩


def region : Set (ℝ × ℝ) := {p |
  0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
  f (p.1^3) p.2 (-2) < 0 ∧ 0 < f (p.1^3) p.2 (-1) ∧
  f (p.1^3) p.2 0 < 0 ∧ 0 < f (p.1^3) p.2 2 ∧
  K (p.1^3) p.2 0 < 0 ∧ 0 < K (p.1^3) p.2 (6/5) ∧
  K (p.1^3) p.2 (7/5) < 0 ∧ 0 < K (p.1^3) p.2 3 ∧ K (p.1^3) p.2 4 < 0}

private lemma both {p q : ℝ × ℝ → Prop} (hp : IsOpen {x | p x}) (hq : IsOpen {x | q x}) :
    IsOpen {x | p x ∧ q x} := hp.inter hq

set_option maxHeartbeats 500000 in
theorem region_open : IsOpen region := by
  unfold region
  repeat' apply both
  all_goals apply isOpen_lt <;> (try simp only [f,K,D]) <;> fun_prop

set_option maxHeartbeats 500000 in
theorem witness : (3/5,1/5) ∈ region := by
  norm_num [region,f,K,D]

set_option maxHeartbeats 500000 in
theorem attained {a g : ℝ} (hp : (a,g) ∈ region) :
    0 < a ∧ 0 < g ∧ g < 1 ∧ (images a g).Finite ∧ (images a g).ncard = 12 := by
  simp only [region, Set.mem_setOf_eq] at hp
  obtain ⟨ha,hg,hg',f₀,f₁,f₂,f₃,k₀,k₁,k₂,k₃,k₄⟩ := hp
  obtain ⟨r,hr,rc⟩ := axis_roots (a^3) hg'
  obtain ⟨t,ht,tc⟩ := angular_roots (pow_pos ha 3) hg hg'
  obtain ⟨hf,hc⟩ := count ha hg hg' r t hr ht
  have cf : Continuous (f (a^3) g) := by unfold f; fun_prop
  have ck : Continuous (K (a^3) g) := by unfold K D; fun_prop
  have rlo : 3 ≤ r.card := by
    obtain ⟨x,⟨xl,xr⟩,fx⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1)
      cf.continuousOn (show 0 ∈ Ioo _ _ from ⟨f₀,f₁⟩)
    obtain ⟨y,⟨yl,yr⟩,fy⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 0)
      cf.continuousOn (show 0 ∈ Ioo _ _ from ⟨f₂,f₁⟩)
    obtain ⟨z,⟨zl,zr⟩,fz⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2)
      cf.continuousOn (show 0 ∈ Ioo _ _ from ⟨f₂,f₃⟩)
    have sub : ({x,y,z} : Finset ℝ) ⊆ r := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rw [hr]
      rcases hu with rfl|rfl|rfl <;> assumption
    have xy := xr.trans yl
    have yz := yr.trans zl
    simpa [xy.ne,yz.ne,(xy.trans yz).ne] using Finset.card_le_card sub
  have tlo : 4 ≤ t.card := by
    obtain ⟨x,⟨xl,xr⟩,kx⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 6/5)
      ck.continuousOn (show 0 ∈ Ioo _ _ from ⟨k₀,k₁⟩)
    obtain ⟨y,⟨yl,yr⟩,ky⟩ := intermediate_value_Ioo' (by norm_num : (6/5 : ℝ) ≤ 7/5)
      ck.continuousOn (show 0 ∈ Ioo _ _ from ⟨k₂,k₁⟩)
    obtain ⟨z,⟨zl,zr⟩,kz⟩ := intermediate_value_Ioo (by norm_num : (7/5 : ℝ) ≤ 3)
      ck.continuousOn (show 0 ∈ Ioo _ _ from ⟨k₂,k₃⟩)
    obtain ⟨w,⟨wl,wr⟩,kw⟩ := intermediate_value_Ioo' (by norm_num : (3 : ℝ) ≤ 4)
      ck.continuousOn (show 0 ∈ Ioo _ _ from ⟨k₄,k₃⟩)
    have xy := xr.trans yl
    have yz := yr.trans zl
    have zw := zr.trans wl
    have xz := xy.trans yz
    have yw := yz.trans zw
    have xw := xz.trans zw
    have sub : ({x,y,z,w} : Finset ℝ) ⊆ t := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rw [ht]
      rcases hu with rfl|rfl|rfl|rfl
      · exact ⟨xl,xw.trans wr,kx⟩
      · exact ⟨xl.trans xy,yw.trans wr,ky⟩
      · exact ⟨xl.trans xz,zw.trans wr,kz⟩
      · exact ⟨xl.trans xw,wr,kw⟩
    simpa [xy.ne,yz.ne,zw.ne,xz.ne,yw.ne,xw.ne] using Finset.card_le_card sub
  refine ⟨ha,hg,hg',hf,?_⟩
  exact hc.trans (by rw [le_antisymm rc rlo,le_antisymm tc tlo])

theorem sharp :
    (∀ a g : ℝ, 0 < a → 0 < g → g < 1 → (images a g).Finite ∧ (images a g).ncard ≤ 12) ∧
    IsOpen region ∧ (3/5,1/5) ∈ region ∧
    ∀ p ∈ region, 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
      (images p.1 p.2).Finite ∧ (images p.1 p.2).ncard = 12 :=
  ⟨fun _ _ => upper,region_open,witness,fun _ hp => attained hp⟩

#print axioms Triangle.count
#print axioms Triangle.sharp
end Triangle
end
