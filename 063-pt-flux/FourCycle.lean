import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A detuned four-cycle with magnetic flux
We work in units of the common hopping. The spectral coordinate is
energy minus the passive potential. Real splitting is a monic
factorization identity, so repeated eigenvalues are retained.
-/
noncomputable section
namespace Flux

def P (v t s x : ℝ) := (x^2 + v*x - 2)^2 + t*x^2 + s - 4

def RealSplit (v t s : ℝ) : Prop :=
  ∃ a b c d : ℝ, ∀ x : ℝ, P v t s x = (x-a)*(x-b)*(x-c)*(x-d)

lemma sumZero {v t s a b c d : ℝ}
    (h : ∀ x, P v t s x = (x-a)*(x-b)*(x-c)*(x-d)) :
    a+b+c+d = -2*v := by
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  unfold P at *
  linear_combination (h₃ - h₄ - 2*h₁ + 2*h₂)/12

lemma splitTwo {v t s a b : ℝ} (hs : 0 ≤ s) (ha : a < 0) (hb : 0 < b)
    (ea : P v t s a = 0) (eb : P v t s b = 0) : RealSplit v t s := by
  let m := 2*v + a+b
  let n := v^2+t-4+(a+b)*m-a*b
  let r := -4*v+(a+b)*n-a*b*m
  have eqn (x : ℝ) :
      P v t s x = (x-a)*(x-b)*(x^2+m*x+n) + r*x + (s-a*b*n) := by
    unfold P r n m
    ring
  rw [eqn, sub_self, zero_mul, zero_mul, zero_add] at ea
  rw [eqn, sub_self, mul_zero, zero_mul, zero_add] at eb
  have hr : r = 0 := (mul_eq_zero.mp (show r * (b-a) = 0 by
    linear_combination eb - ea)).resolve_right (sub_ne_zero.mpr (ne_of_gt (ha.trans hb)))
  rw [hr, zero_mul, zero_add] at ea
  have hn : n ≤ 0 := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hn
    linarith
  have sq := Real.sq_sqrt (show 0 ≤ m^2-4*n by nlinarith [sq_nonneg m])
  refine ⟨a,b,(-m+√(m^2-4*n))/2,(-m-√(m^2-4*n))/2,fun x => ?_⟩
  rw [eqn, hr, zero_mul, ea, add_zero, add_zero]
  linear_combination ((x-a)*(x-b)/4)*sq

lemma cross {v t s z : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : 0 < z)
    (h : P v t s z ≤ 0) : ∃ x, 0 < x ∧ P v t s x = 0 := by
  let R := |v| + z + 4
  have hr : z ≤ R := by unfold R; linarith [abs_nonneg v]
  have hh : 4 ≤ R+v := by unfold R; linarith [neg_le_abs v]
  have hh' : 4 ≤ R := by unfold R; linarith [abs_nonneg v]
  have H : 2 ≤ R^2+v*R-2 := by nlinarith [mul_le_mul hh hh' (by norm_num) (by linarith)]
  have H' : 0 ≤ P v t s R := by
    unfold P
    nlinarith [mul_nonneg ht (sq_nonneg R)]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc hr
    (show ContinuousOn (P v t s) _ by unfold P; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h,H'⟩)
  exact ⟨x,hz.trans_le hx.1,e⟩

lemma witness {v t s y : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hy : 0 < y)
    (e : P v t s (-y) ≤ 0) : ∃ z, 0 < z ∧ P v t s z ≤ 0 := by
  unfold P at *
  by_cases h : y^2+v*y ≤ 2
  · refine ⟨y,hy,?_⟩
    have : y^2 ≤ 2 := by nlinarith
    nlinarith only [e, mul_nonneg (mul_nonneg hv hy.le) (sub_nonneg.mpr this)]
  · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hy.le
      (show ContinuousOn (fun x : ℝ => x^2+v*x) _ by fun_prop)
      (show (2:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, le_of_not_ge h⟩)
    change z^2 + v*z = 2 at hz'
    have hp : 0 < z := lt_of_le_of_ne hz.1 (by intro he; subst z; norm_num at hz')
    refine ⟨z,hp,?_⟩
    rw [hz',sub_self]
    nlinarith only [e, sq_nonneg ((-y)^2+v*(-y)-2),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hz.2 2) ht]

theorem splitWitness {v t s y : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hy : 0 < y) (e : P v t s (-y) ≤ 0) : RealSplit v t s := by
  obtain ⟨z,hz,ez⟩ := witness hv ht hy e
  obtain ⟨b,hb,eb⟩ := cross ht hs hz ez
  have neg (x : ℝ) : P (-v) t s x = P v t s (-x) := by unfold P; ring
  obtain ⟨a,ha,ea⟩ := cross ht hs hy (by rw [neg]; exact e : P (-v) t s y ≤ 0)
  rw [neg] at ea
  exact splitTwo hs (neg_lt_zero.mpr ha) hb ea eb
end Flux




namespace Flux

/-- Positive critical point and its level. Use -v for the negative branch. -/
structure Peak (v s y b : ℝ) : Prop where
  pos : 0 < y
  eqn : y^4+v*y^3+2*v*y = s
  level : b*y = (2-v*y-y^2)*(2*y+v)

def Bound (v s b : ℝ) := (v = 0 ∧ s = 0 ∧ b = 4) ∨ ∃ y, Peak (-v) s y b

variable {v s y z b c t : ℝ}

lemma Peak.side (h : Peak v s y b) (hs : 0 ≤ s) : 0 < y+v := by
  by_contra! hn
  have hy := h.pos
  have hv : v < 0 := by linarith
  nlinarith only [hs,h.eqn,mul_neg_of_neg_of_pos hv hy,
    mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ y^3 by positivity)]

lemma Peak.nn (h : Peak v s y b) (hs : 0 ≤ s) (hs' : s ≤ 4) : 0 ≤ b := by
  have hy := h.pos
  have hd : 0 ≤ 2-v*y-y^2 := by
    by_contra! hn
    nlinarith only [h.eqn,hs',mul_neg_of_neg_of_pos hn (show 0 < y^2+2 by positivity)]
  exact nonneg_of_mul_nonneg_left (h.level.symm ▸
    mul_nonneg hd (show 0 ≤ 2*y+v by linarith [h.side hs]) : 0 ≤ b*y) hy

lemma Peak.factor (h : Peak v s y b) (t z : ℝ) :
    P v t s z * y^2 =
    (z-y)^2*(y^2*(z^2+2*(y+v)*z)+s)+(t-b)*z^2*y^2 := by
  unfold P
  linear_combination (2*z*y-z^2)*(-h.eqn) + z^2*y*h.level

lemma Peak.test (h : Peak v s y b) (t : ℝ) :
    P v t s y = (t-b)*y^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h.pos.ne')
  simpa using h.factor t y

lemma Peak.upper (h : Peak v s y b) (hs : 0 ≤ s) (hz : 0 < z)
    (he : P v t s z ≤ 0) : t ≤ b := by
  by_contra! hn
  have hy := h.pos
  have H := h.side hs
  have m := mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg y)
  rw [h.factor] at m
  exact (not_lt_of_ge m) (add_pos_of_nonneg_of_pos (by positivity)
    (by have := sub_pos.mpr hn; positivity))

lemma Peak.unique (h : Peak v s y b) (g : Peak v s z c) (hs : 0 ≤ s) :
    y = z ∧ b = c := by
  have e := le_antisymm (g.upper hs h.pos (by rw [h.test]; simp))
    (h.upper hs g.pos (by rw [g.test]; simp))
  subst c
  refine ⟨?_, rfl⟩
  have f := h.factor b z
  rw [g.test, sub_self, zero_mul, zero_mul, add_zero] at f
  have hy := h.pos
  have hz := g.pos
  have hh := h.side hs
  by_contra hn
  have : 0 < (z-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn))
  exact (ne_of_lt (mul_pos this (by positivity))) f

lemma peakExists (hv : v < 0 ∨ 0 < s) (hs : 0 ≤ s) (hs' : s ≤ 4) :
    ∃ y b, Peak v s y b := by
  let a := max (-v) 0
  let R := |v|+4
  let f := fun x : ℝ => x^4+v*x^3+2*v*x
  have ha : 0 ≤ a := le_max_right _ _
  have hR : 4 ≤ R := by unfold R; linarith [abs_nonneg v]
  have harr : a ≤ R := max_le (by unfold R; linarith [neg_le_abs v]) (by linarith)
  have hl : f a < s := by
    rcases le_or_gt 0 v with h|h
    · have hh := hv.resolve_left (not_lt.mpr h)
      simp [f,a,max_eq_right (neg_nonpos.mpr h),hh]
    · unfold f a
      rw [max_eq_left (by linarith : 0 ≤ -v)]
      nlinarith [sq_pos_of_neg h]
  have hr : s ≤ f R := by
    have hp : 0 ≤ R^3+2*R := by
      have h0 : 0 ≤ R := by linarith
      positivity
    have hm := mul_nonneg (show 0 ≤ R+v-4 by unfold R; linarith [neg_le_abs v]) hp
    have hq : 0 ≤ (4*R-2)*R^2 := mul_nonneg (by linarith) (sq_nonneg R)
    unfold f
    nlinarith only [hm,hq,hR,hs']
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc harr
    (show ContinuousOn f _ by unfold f; fun_prop) (show s ∈ Set.Icc _ _ from ⟨hl.le,hr⟩)
  have hpos := ha.trans_lt (lt_of_le_of_ne hy.1 (by intro e; rw [e,he] at hl; exact lt_irrefl _ hl))
  exact ⟨y,_,hpos,he,div_mul_cancel₀ _ hpos.ne'⟩

theorem boundExists (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 4) :
    ∃ b, Bound v s b := by
  by_cases h : v = 0 ∧ s = 0
  · exact ⟨4,Or.inl ⟨h.1,h.2,rfl⟩⟩
  have hh : -v < 0 ∨ 0 < s := by
    by_contra! h'
    exact h ⟨by linarith [h'.1],by linarith [h'.2]⟩
  obtain ⟨y,b,g⟩ := peakExists hh hs hs'
  exact ⟨b,Or.inr ⟨y,g⟩⟩

lemma negativeRoot (hv : 0 ≤ v) (hn : v ≠ 0 ∨ s ≠ 0)
    (h : RealSplit v t s) : ∃ y, 0 < y ∧ P (-v) t s y = 0 := by
  obtain ⟨i,j,k,l,f⟩ := h
  have q := sumZero f
  have hh : i < 0 ∨ j < 0 ∨ k < 0 ∨ l < 0 := by
    by_contra! w
    rcases w with ⟨wi,wj,wk,wl⟩
    have hi : i = 0 := by linarith
    have h0 := f 0
    simp [P,hi] at h0
    exact hn.elim (fun h' => h' (by linarith)) (fun h' => h' (by linarith))
  have rr (x : ℝ) (hx : x < 0) (e : P v t s x = 0) :
      ∃ y, 0 < y ∧ P (-v) t s y = 0 := by
    refine ⟨-x,neg_pos.mpr hx,?_⟩
    unfold P at *
    linear_combination e
  rcases hh with h|h|h|h
  · exact rr i h (by simp [f])
  · exact rr j h (by simp [f])
  · exact rr k h (by simp [f])
  · exact rr l h (by simp [f])

lemma origin : RealSplit 0 t 0 ↔ t ≤ 4 := by
  constructor
  · rintro ⟨i,j,k,l,f⟩
    by_contra! h
    have z (x : ℝ) (e : P 0 t 0 x = 0) : x = 0 := by
      by_contra hn
      unfold P at e
      nlinarith only [e,mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hn),sq_nonneg (x^2)]
    have hi := z i (by simp [f])
    have hj := z j (by simp [f])
    have hk := z k (by simp [f])
    have hl := z l (by simp [f])
    have := f 1
    unfold P at this
    rw [hi,hj,hk,hl] at this
    linarith
  · intro h
    refine ⟨0,0,√(4-t),-√(4-t),fun x => ?_⟩
    unfold P
    linear_combination x^2 * Real.sq_sqrt (sub_nonneg.mpr h)

theorem window (hv : 0 ≤ v) (ht : 0 ≤ t) (hs : 0 ≤ s) (H : Bound v s b) :
    RealSplit v t s ↔ t ≤ b := by
  rcases H with ⟨rfl,rfl,rfl⟩|⟨y,g⟩
  · exact origin
  constructor
  · intro h
    have hn : v ≠ 0 ∨ s ≠ 0 := by
      by_contra! hh
      have he := g.eqn
      rw [hh.1,hh.2] at he
      nlinarith only [he, pow_pos g.pos 4]
    obtain ⟨z,hz,ez⟩ := negativeRoot hv hn h
    exact g.upper hs hz ez.le
  · intro h
    apply splitWitness hv ht hs g.pos
    have e := g.test t
    unfold P at *
    nlinarith only [e,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg y)]

theorem strictFlux {s' : ℝ} (hs : 0 ≤ s) (h : s < s') (g : Bound v s b)
    (g' : Bound v s' c) : c < b := by
  have hpos := hs.trans_lt h
  rcases g' with ⟨_,he,_⟩|⟨z,k⟩
  · linarith
  have m := k.test c
  rw [sub_self,zero_mul] at m
  have n : P (-v) c s z < 0 := by unfold P at *; linarith
  rcases g with ⟨rfl,rfl,rfl⟩|⟨y,j⟩
  · by_contra! hh
    unfold P at n
    nlinarith only [n,mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg z),sq_nonneg (z^2)]
  · refine lt_of_le_of_ne (j.upper hs k.pos n.le) ?_
    rintro rfl
    have a := mul_neg_of_neg_of_pos n (pow_pos j.pos 2)
    rw [j.factor,sub_self,zero_mul,zero_mul,add_zero] at a
    have := j.side hs
    have := k.pos
    exact (not_lt_of_ge (by positivity)) a

theorem half (H : Bound v 4 b) : b = 0 := by
  rcases H with ⟨_,h,_⟩|⟨y,g⟩
  · norm_num at h
  have e : 2- -v*y-y^2 = 0 := by
    apply mul_right_cancel₀ (show y^2+2 ≠ 0 by positivity)
    linear_combination -g.eqn
  exact (mul_eq_zero.mp (g.level.trans (by rw [e,zero_mul]))).resolve_right g.pos.ne'

theorem reflect : RealSplit (-v) t s ↔ RealSplit v t s := by
  have f (w : ℝ) (h : RealSplit w t s) : RealSplit (-w) t s := by
    obtain ⟨i,j,k,l,h⟩ := h
    refine ⟨-i,-j,-k,-l,fun x => ?_⟩
    have := h (-x)
    unfold P at *
    linear_combination this
  exact ⟨fun h => by simpa using f _ h, f _⟩

theorem realWindow (ht : 0 ≤ t) (hs : 0 ≤ s) (H : Bound |v| s b) :
    RealSplit v t s ↔ t ≤ b := by
  have e := window (abs_nonneg v) ht hs H
  rcases le_total 0 v with h|h
  · rwa [abs_of_nonneg h] at e
  · rwa [abs_of_nonpos h,reflect] at e
end Flux


namespace Flux
open Complex

def F (v t s : ℝ) (x : ℂ) := (x^2+v*x-2)^2+t*x^2+s-4
def D (v t : ℝ) (x : ℂ) := (x^2+v*x-2)*(2*x+v)+t*x
def E (v t : ℝ) (x : ℂ) := 6*x^2+6*v*x+(v:ℂ)^2+t-4
/-- The first two Taylor coefficients vanish. See expand. -/
def Multiple (v t s : ℝ) (x : ℂ) := F v t s x = 0 ∧ D v t x = 0

variable {v t s y : ℝ} {x : ℂ}

theorem expand (v t s : ℝ) (x h : ℂ) :
    F v t s (x+h) = F v t s x + 2*D v t x*h + E v t x*h^2 +
    (4*x+2*v)*h^3+h^4 := by unfold F D E; ring

theorem realPeak (hy : 0 < y) : Multiple v t s y ↔ Peak v s y t := by
  have f : F v t s y = ↑(P v t s y) := by unfold F P; push_cast; rfl
  have d : D v t y = ↑((y^2+v*y-2)*(2*y+v)+t*y : ℝ) := by unfold D; push_cast; rfl
  rw [Multiple,f,d,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
  unfold P
  constructor
  · rintro ⟨a,b⟩
    exact ⟨hy,by linear_combination y*b - a,by linear_combination b⟩
  · intro h
    exact ⟨by linear_combination y*h.level - h.eqn,by linear_combination h.level⟩

theorem flip (v t s : ℝ) (x : ℂ) : Multiple v t s (-x) ↔ Multiple (-v) t s x := by
  have f : F v t s (-x) = F (-v) t s x := by unfold F; push_cast; ring
  have d : D v t (-x) = -D (-v) t x := by unfold D; push_cast; ring
  rw [Multiple,Multiple,f,d,neg_eq_zero]

theorem exactTwo (hs : 0 ≤ s) (h : Peak v s y t) : E v t y ≠ 0 := by
  have hy := h.pos
  have hq := h.side hs
  have a : 0 < y^2*(y^2+2*(y+v)*y)+s := by positivity
  have eq : (6*y^2+6*v*y+v^2+t-4)*y^2 = y^2*(y^2+2*(y+v)*y)+s := by
    linear_combination y*h.level + h.eqn
  have b : (6*y^2+6*v*y+v^2+t-4) ≠ 0 := by
    intro he
    rw [he,zero_mul] at eq
    linarith
  unfold E
  exact_mod_cast b

theorem atZero : Multiple v t s 0 ↔ v = 0 ∧ s = 0 := by
  have e : F v t s 0 = s := by unfold F; ring
  have d : D v t 0 = -2*v := by unfold D; ring
  rw [Multiple,e,d,mul_eq_zero,Complex.ofReal_eq_zero,Complex.ofReal_eq_zero]
  norm_num [and_comm]

theorem offAxis (hb : x.im ≠ 0) :
    Multiple v t s x ↔ v = 0 ∧ x.re = 0 ∧ t = 4+2*x.im^2 ∧ s = x.im^4 := by
  constructor
  · rintro ⟨he,hd⟩
    have a := congrArg Complex.im he
    have b := congrArg Complex.re hd
    have c := congrArg Complex.im hd
    have d := congrArg Complex.re he
    simp [F,D,pow_two] at a b c d
    have q : 2*x.re+v = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hb)
      linear_combination (a-2*x.im*b)/4
    have r : t*x.re = 0 := by
      linear_combination b - (x.re^2-3*x.im^2+v*x.re-2)*q
    have u : t = 4+2*x.im^2+2*x.re^2 := by
      apply mul_left_cancel₀ hb
      linear_combination c - x.im*(4*x.re+v)*q
    have j : x.re = 0 := (mul_eq_zero.mp r).resolve_left (by nlinarith [sq_nonneg x.im,sq_nonneg x.re])
    have k : v = 0 := by linarith
    rw [k,j] at d
    rw [j] at u
    refine ⟨k,j,by linarith,?_⟩
    rw [u] at d
    linarith
  · rintro ⟨rfl,hr,rfl,rfl⟩
    constructor <;> apply Complex.ext <;> simp [F,D,pow_two,hr,show x.im^4 = x.im*x.im*x.im*x.im by ring] <;> ring

theorem orderTwo (hs : 0 ≤ s) (hx : x ≠ 0) (h : Multiple v t s x) : E v t x ≠ 0 := by
  by_cases hi : x.im = 0
  · obtain ⟨y,rfl⟩ : ∃ y : ℝ, (y:ℂ) = x := ⟨x.re,by apply Complex.ext <;> simp [hi]⟩
    rcases lt_or_gt_of_ne (show y ≠ 0 by exact_mod_cast hx) with hy|hy
    · have h' : Multiple (-v) t s (↑(-y : ℝ)) := by
        rw [← flip,Complex.ofReal_neg,neg_neg]
        exact h
      have e := exactTwo hs ((realPeak (neg_pos.mpr hy)).mp h')
      rwa [show E v t y = E (-v) t (↑(-y : ℝ)) by unfold E; push_cast; ring]
    exact exactTwo hs ((realPeak hy).mp h)
  · obtain ⟨rfl,hx',rfl,_⟩ := (offAxis hi).mp h
    intro he
    have := congrArg Complex.re he
    simp [E,pow_two,hx'] at this
    nlinarith [sq_pos_of_ne_zero hi]

end Flux


open Matrix Complex
namespace Flux

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

/-- The shifted spectral pencil, with the phase on a single edge. -/
def L (v d w r x : ℂ) : Mat :=
  !![x+v-d, 0, -1, -1; 0, x+v+d, -1, -w; -1, -1, x, 0; -1, -r, 0, x]

variable {v t s : ℝ} {x d w r : ℂ}

structure Data (t s : ℝ) (d w r : ℂ) : Prop where
  gain : d^2 = -↑t
  unit : w*r = 1
  flux : ↑s = (2:ℂ)-w-r

set_option maxHeartbeats 800000 in
theorem determinant (h : Data t s d w r) (v : ℝ) (x : ℂ) :
    (L v d w r x).det = F v t s x := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  let a := x+(v:ℂ)-d
  let b := x+(v:ℂ)+d
  simp only [det_fin_three,Matrix.submatrix_apply]
  let m := fun i j k l p q c e f : ℂ =>
    i*p*f-i*q*e-j*l*f+j*q*c+k*l*e-k*p*c
  change (-1:ℂ)^0*a*m b (-1) (-w) (-1) x 0 (-r) 0 x +
    (-1:ℂ)^1*0*m 0 (-1) (-w) (-1) x 0 (-1) 0 x +
    (-1:ℂ)^2*(-1)*m 0 b (-w) (-1) (-1) 0 (-1) (-r) x +
    (-1:ℂ)^3*(-1)*m 0 b (-1) (-1) (-1) x (-1) (-r) 0 = _
  unfold m a b
  unfold F
  rw [h.flux]
  linear_combination -x^2*h.gain + (1-x*(x+v-d))*h.unit

theorem spectrum (h : Data t s d w r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    {b : ℝ} (g : Bound |v| s b) :
    (∃ i j k l : ℝ, ∀ z : ℝ, (L v d w r z).det =
      (↑z-i)*(↑z-j)*(↑z-k)*(↑z-l)) ↔ t ≤ b := by
  rw [← realWindow ht hs g]
  have e (z : ℝ) : (L v d w r z).det = ↑(P v t s z) := by
    rw [determinant h]
    unfold F P
    push_cast
    rfl
  simp only [e,RealSplit,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_inj]

theorem minors (v d w r x : ℂ) :
    (L v d w r x).adjugate 1 0 = x*(1+w) ∧
    (L v d w r x).adjugate 0 0 = x*((x+v+d)*x-1-w*r) ∧
    (L v d w r x).adjugate 1 1 = x*((x+v-d)*x-2) := by
  simp [Matrix.adjugate_fin_succ_eq_det_submatrix,L,det_fin_three,Fin.succAbove,Fin.lt_def]
  constructor <;> first | ring1 | constructor <;> ring

theorem defect (h : Data t s d w r) (v : ℝ) (hx : x ≠ 0)
    (hn : t ≠ 0 ∨ s ≠ 4) : (L v d w r x).adjugate ≠ 0 := by
  intro he
  obtain ⟨a,b,c⟩ := minors v d w r x
  rw [he,Matrix.zero_apply] at a b c
  rw [h.unit] at b
  have ha := (mul_eq_zero.mp a.symm).resolve_left hx
  have hb := (mul_eq_zero.mp b.symm).resolve_left hx
  have hc := (mul_eq_zero.mp c.symm).resolve_left hx
  have hd : d = 0 := by
    apply mul_right_cancel₀ hx
    linear_combination (hb-hc)/2
  have hw : w = -1 := by linear_combination ha
  have hr : r = -1 := by linear_combination r*ha - h.unit
  rcases hn with hn|hn
  · have := h.gain
    simp [hd] at this
    exact hn this
  · have := h.flux
    rw [hw,hr] at this
    exact hn (by exact_mod_cast (show (s:ℂ) = 4 by linear_combination this))

set_option maxHeartbeats 1200000 in
theorem nilCertificate (d : ℂ) :
    L 0 d 1 1 0 ^ 3 = (4+d^2) • L 0 d 1 1 0 ∧
    (L 0 d 1 1 0 ^ 2) 2 2 = 2 := by
  constructor
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,L] <;> ring
  · simp [pow_two,Matrix.mul_apply,Fin.sum_univ_succ,L]
    ring

set_option maxHeartbeats 800000 in
theorem halfCertificate (v : ℂ) :
    L v 0 (-1) (-1) 0 ^ 2 - v • L v 0 (-1) (-1) 0 = (2:ℂ) • (1 : Mat) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_succ,L,Matrix.one_apply] <;> ring

end Flux

namespace Flux
open Complex

variable {v t s a b y z : ℝ} {d w r x : ℂ}

theorem boundUnique (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : s ≤ 4)
    (h : Bound v s b) (g : Bound v s a) : b = a := by
  have nn (c : ℝ) (e : Bound v s c) : 0 ≤ c := by
    rcases e with ⟨_,_,rfl⟩|⟨y,j⟩
    · norm_num
    exact j.nn hs hs'
  exact le_antisymm ((window hv (nn b h) hs g).mp ((window hv (nn b h) hs h).mpr le_rfl))
    ((window hv (nn a g) hs h).mp ((window hv (nn a g) hs g).mpr le_rfl))

theorem secondCollision (hv : 0 < v) (hs : 0 ≤ s) (hs' : s < 4)
    (g : Peak (-v) s y b) (h : Peak v s z a) : b < a := by
  obtain ⟨c,k⟩ := boundExists hv.le (show (0:ℝ) ≤ 4 by norm_num) le_rfl
  have hb := strictFlux hs hs' (Or.inr ⟨y,g⟩ : Bound v s b) k
  rw [half k] at hb
  have hy := g.pos
  have m := g.test b
  rw [sub_self,zero_mul] at m
  have strict (u : ℝ) (hu : 0 < u) (e : P v b s u < 0) : b < a := by
    refine lt_of_le_of_ne (h.upper hs hu e.le) ?_
    rintro rfl
    have p := mul_neg_of_neg_of_pos e (pow_pos h.pos 2)
    rw [h.factor,sub_self,zero_mul,zero_mul,add_zero] at p
    have := h.side hs
    exact (not_lt_of_ge (by positivity)) p
  by_cases hc : y^2 < 2
  · apply strict y hy
    unfold P at *
    nlinarith only [m,mul_pos (mul_pos hv hy) (sub_pos.mpr hc)]
  · have hl : 2 < y^2+v*y := by linarith [mul_pos hv hy]
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hy.le
      (show ContinuousOn (fun x : ℝ => x^2+v*x) _ by fun_prop)
      (show (2:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num,hl.le⟩)
    change u^2+v*u = 2 at he
    have hp : 0 < u := lt_of_le_of_ne hu.1 (by intro e; subst u; norm_num at he)
    have hq : u < y := lt_of_le_of_ne hu.2 (by intro e; subst u; linarith)
    apply strict u hp
    unfold P at *
    rw [he,sub_self]
    nlinarith only [m,sq_nonneg (y^2+ -v*y-2),
      mul_pos hb (show 0 < y^2-u^2 by nlinarith)]

theorem physical (γ p q : ℝ) (h : p^2+q^2 = 1) :
    Data (γ^2) (2-2*p) (γ*I) (p+q*I) (p-q*I) ∧
    0 ≤ 2-2*p ∧ 2-2*p ≤ 4 := by
  refine ⟨⟨?_,?_,?_⟩,by nlinarith [sq_nonneg q],by nlinarith [sq_nonneg q]⟩
  · rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  · have he : (p:ℂ)^2+(q:ℂ)^2 = 1 := by exact_mod_cast h
    linear_combination he - (q:ℂ)^2*Complex.I_sq
  · push_cast
    ring

theorem corner (H : Data 0 4 d w r) :
    d = 0 ∧ w = -1 ∧ r = -1 := by
  have e := H.flux
  norm_num at e
  have m : (w+1)^2 = 0 := by linear_combination w*e - H.unit
  have n : (r+1)^2 = 0 := by linear_combination r*e - H.unit
  have a := H.gain
  norm_num at a
  exact ⟨a,by linear_combination (sq_eq_zero_iff.mp m),by linear_combination (sq_eq_zero_iff.mp n)⟩

theorem trivial (H : Data t 0 d w r) :
    w = 1 ∧ r = 1 := by
  have e := H.flux
  rw [Complex.ofReal_zero] at e
  have m : (w-1)^2 = 0 := by linear_combination w*e - H.unit
  have n : (r-1)^2 = 0 := by linear_combination r*e - H.unit
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp m),sub_eq_zero.mp (sq_eq_zero_iff.mp n)⟩

end Flux

namespace Flux
open Matrix Complex
variable {v t s : ℝ} {d w r x : ℂ}

theorem nonzeroEP (h : Data t s d w r) (hs : 0 ≤ s) (hx : x ≠ 0)
    (hm : Multiple v t s x) (hn : t ≠ 0 ∨ s ≠ 4) :
    (L v d w r x).adjugate ≠ 0 ∧ E v t x ≠ 0 ∧
    ∀ u : ℂ, (L v d w r (x+u)).det = u^2*(E v t x + (4*x+2*v)*u+u^2) := by
  refine ⟨defect h v hx hn,orderTwo hs hx hm,fun u => ?_⟩
  rw [determinant h,expand,hm.1,hm.2]
  ring

theorem originOrder (h : Data t 0 d w r) :
    (∀ z : ℂ, (L 0 d w r z).det = z^2*(z^2+(t:ℂ)-4)) ∧
    L 0 d w r 0 ^ 3 = (4-(t:ℂ)) • L 0 d w r 0 ∧
    (L 0 d w r 0 ^ 2) 2 2 = 2 := by
  obtain ⟨rfl,rfl⟩ := trivial h
  refine ⟨fun z => ?_,?_⟩
  · rw [← Complex.ofReal_zero,determinant h]
    unfold F
    push_cast
    ring
  · simpa [h.gain,sub_eq_add_neg] using nilCertificate d

theorem halfOrder (h : Data 0 4 d w r) (v : ℝ) :
    (∀ z : ℂ, (L v d w r z).det = (z^2+v*z-2)^2) ∧
    L v d w r 0 ^ 2 - (v:ℂ) • L v d w r 0 = (2:ℂ) • (1 : Mat) := by
  obtain ⟨rfl,rfl,rfl⟩ := corner h
  refine ⟨fun z => ?_,halfCertificate v⟩
  rw [determinant h]
  unfold F
  push_cast
  ring
end Flux

namespace Flux
open Complex

theorem classification (v γ p q : ℝ) (circle : p^2+q^2=1) :
    ∃! b : ℝ, Bound |v| (2-2*p) b ∧
    ((∃ i j k l : ℝ, ∀ z : ℝ,
      (L v (γ*I) (p+q*I) (p-q*I) z).det = (↑z-i)*(↑z-j)*(↑z-k)*(↑z-l)) ↔ γ^2 ≤ b) := by
  obtain ⟨h,hs,hs'⟩ := physical γ p q circle
  obtain ⟨b,g⟩ := boundExists (abs_nonneg v) hs hs'
  exact ⟨b,⟨g,spectrum h (sq_nonneg γ) hs g⟩,
    fun _ j => boundUnique (abs_nonneg v) hs hs' j.1 g⟩

theorem branches {v s : ℝ} (hv : 0 < v) (hs : 0 < s) (hs' : s < 4) :
    ∃ y z b a, Peak (-v) s y b ∧ Peak v s z a ∧ b < a ∧
      (∀ t u : ℝ, 0 < u → (Multiple v t s (-(u:ℂ)) ↔ y = u ∧ b = t)) ∧
      (∀ t u : ℝ, 0 < u → (Multiple v t s u ↔ z = u ∧ a = t)) := by
  obtain ⟨y,b,g⟩ := peakExists (v := -v) (.inr hs) hs.le hs'.le
  obtain ⟨z,a,h⟩ := peakExists (v := v) (.inr hs) hs.le hs'.le
  refine ⟨y,z,b,a,g,h,secondCollision hv hs.le hs' g h,?_,?_⟩
  · intro t u hu
    rw [flip,realPeak hu]
    exact ⟨fun k => g.unique k hs.le,by rintro ⟨rfl,rfl⟩; exact g⟩
  · intro t u hu
    rw [realPeak hu]
    exact ⟨fun k => h.unique k hs.le,by rintro ⟨rfl,rfl⟩; exact h⟩

theorem noPositive {v t y : ℝ} (hv : 0 ≤ v) (hy : 0 < y) :
    ¬ Multiple v t 0 y := by
  rw [realPeak hy]
  intro h
  exact (ne_of_gt (by positivity : 0 < y^4+v*y^3+2*v*y)) h.eqn

theorem symmetric {s k y : ℝ} (hy : 0 < y) (he : y^2 = k)
    (hs : s = k^2) : Peak 0 s y (4-2*k) := by
  subst s k
  exact ⟨hy,by ring,by ring⟩
end Flux

#print axioms Flux.classification
#print axioms Flux.spectrum
#print axioms Flux.boundExists
#print axioms Flux.boundUnique
#print axioms Flux.strictFlux
#print axioms Flux.half
#print axioms Flux.branches
#print axioms Flux.realPeak
#print axioms Flux.flip
#print axioms Flux.Peak.unique
#print axioms Flux.noPositive
#print axioms Flux.symmetric
#print axioms Flux.atZero
#print axioms Flux.offAxis
#print axioms Flux.expand
#print axioms Flux.nonzeroEP
#print axioms Flux.halfOrder
#print axioms Flux.originOrder
#print axioms Flux.physical
#print axioms Flux.determinant

