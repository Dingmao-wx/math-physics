import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace Axial
/-! Exact counting for the square lens. The main results are count and first.
The variables A, t and v denote a^4, x^2+y^2 and 2(x^2-y^2). -/
def L (A t : ℝ) := t^2-t+A
def P (A t : ℝ) := (t^2+A)*L A t
def D (A t v : ℝ) := t*(t^2+A)+A*v
def N (A t v : ℝ) := A*(L A t+(t-1)*v)
def W (A t v : ℝ) := N A t v/(N A t v+D A t v)
def H (A t v : ℝ) := A*(v^2+v)=P A t
def T (A : ℝ) := 4*(A+1)
def Good (A t v : ℝ) := H A t v ∧ -2*t<v ∧ v<2*t
def pairs (A h : ℝ) : Set (ℝ × ℝ) := {p | Good A p.1 p.2 ∧ W A p.1 p.2 = h}
def level (s : ℝ) := s^2/(1+s^2)
def dist (h : ℝ) := Real.sqrt (h/(1-h))

variable {A t v s h : ℝ}
lemma lev (hs : 0<s) : 0<level s ∧ level s<1 := by
  unfold level
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma lev_dist (hp : 0<h) (hl : h<1) : 0<dist h ∧ level (dist h)=h := by
  have h1 : 0<1-h := by linarith
  unfold level dist
  rw [Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  field_simp


lemma lev_strict {r : ℝ} (hs : 0<s) (hr : s<r) : level s < level r := by
  unfold level
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0<r+s by linarith)]

lemma norm_id (e : H A t v) :
    D A t v = (t^2-A)^2+A*((2*t-v)*(2*t+v)) := by
  unfold H P L at e
  unfold D
  linear_combination e

lemma prod_id (e : H A t v) :
    N A t v * D A t v = A^2*(v+2*t)*v^2 := by
  unfold H P L at e
  unfold N L D
  linear_combination -A*(t+v)*e

lemma dpos (ha : 0<A) (g : Good A t v) : 0<D A t v := by
  rw [norm_id g.1]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha
    (mul_pos (by linarith [g.2.2]) (by linarith [g.2.1])))

lemma bound (ha : 0<A) (g : Good A t v) : 0<t ∧ t<T A := by
  obtain ⟨e,l,r⟩ := g
  have ht : 0<t := by linarith
  refine ⟨ht, ?_⟩
  by_contra! big
  unfold T at big
  have ht4 : 4<t := by linarith
  have hv : v^2+v ≤ 6*t^2 := by nlinarith [mul_pos (sub_pos.mpr r) (show 0<2*t+v by linarith)]
  have hb : 12*A<t^2 := by nlinarith [sq_nonneg (t-2)]
  have hl : t^2/2<L A t := by unfold L; nlinarith
  have hm := mul_lt_mul_of_pos_left hl (show 0<t^2+A by positivity)
  unfold H P at e
  nlinarith only [e,hm,mul_le_mul_of_nonneg_left hv ha.le,
    mul_lt_mul_of_pos_right hb (show 0<t^2 by positivity), mul_pos ha (show 0<t^2 by positivity)]

lemma closed (ha : 0<A) (e : H A t v) (l : -2*t≤v) (r : v≤2*t) :
    0≤N A t v ∧ 0≤D A t v ∧ 0<N A t v+D A t v := by
  have ht : 0≤t := by linarith
  have q := mul_nonneg (sub_nonneg.mpr r) (show 0≤2*t+v by linarith)
  have hd : 0≤D A t v := by rw [norm_id e]; positivity
  rcases hd.eq_or_lt with h|h
  · have ht2 : t^2=A := by
      rw [norm_id e] at h
      nlinarith [mul_nonneg ha.le q]
    have hv : v= -2*t := by
      unfold D at h
      apply mul_left_cancel₀ ha.ne'
      rw [ht2] at h
      linarith
    have hn : N A t v = A*t := by
      rw [hv]; unfold N L
      linear_combination -A*ht2
    have tp : 0<t := ht.lt_of_ne (by intro hh; rw [← hh] at ht2; nlinarith)
    rw [hn, ← h]
    exact ⟨by positivity, le_rfl, by positivity⟩
  · have hn : 0≤N A t v := by
      apply nonneg_of_mul_nonneg_left _ h
      rw [prod_id e]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
    exact ⟨hn,h.le,by linarith⟩

lemma interior (ha : 0<A) (g : Good A t v) (hv : v≠0) :
    0<W A t v ∧ W A t v<1 := by
  have hd := dpos ha g
  have hn : 0<N A t v := by
    apply pos_of_mul_pos_left _ hd.le
    rw [prod_id g.1]
    exact mul_pos (mul_pos (by positivity) (by linarith [g.2.1])) (sq_pos_of_ne_zero hv)
  unfold W
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
end Axial


noncomputable section
namespace Axial
open Set
/-! The two real rows and a polynomial detecting stationary levels. -/
def delta (A t : ℝ) := 1+4*P A t/A
def sign (b : Bool) : ℝ := if b then 1 else -1
def row (A : ℝ) (b : Bool) (t : ℝ) := (sign b * Real.sqrt (delta A t)-1)/2
def val (A : ℝ) (b : Bool) (t : ℝ) := W A t (row A b t)
def valid (A : ℝ) (b : Bool) (t : ℝ) :=
  0<delta A t ∧ -2*t<row A b t ∧ row A b t<2*t
def Pd (A t : ℝ) := 2*t*L A t+(t^2+A)*(2*t-1)
def M (A t : ℝ) := t^3-A*t
def C (A t : ℝ) := -2*t^3+3*t^2+2*A*t-A
def K (A t : ℝ) := t^3*(t-1)-A^2
def U (A t : ℝ) := A*M A t+2*C A t*P A t+Pd A t*K A t
def V (A t : ℝ) := A*(2*M A t-C A t)
def R (A t : ℝ) := A*U A t*(U A t-V A t)-P A t*V A t^2
def cut (A t : ℝ) := (A+4*P A t)*(P A t-A*(4*t^2-2*t))*(P A t-A*(4*t^2+2*t))*R A t

variable {A t v l r : ℝ} {b : Bool}

lemma row_cont (A : ℝ) (b : Bool) : Continuous (row A b) := by
  unfold row delta P L
  fun_prop

lemma row_H (ha : 0<A) (b : Bool) (hd : 0≤delta A t) : H A t (row A b t) := by
  have sq := Real.sq_sqrt hd
  have e : A*delta A t=A+4*P A t := by unfold delta; field_simp
  unfold H row
  cases b <;> norm_num [sign] <;> linear_combination A/4*sq + e/4

lemma valid.good (ha : 0<A) (g : valid A b t) : Good A t (row A b t) :=
  ⟨row_H ha b g.1.le,g.2⟩

lemma val_cont (ha : 0<A) (hd : 0≤delta A t) (hl : -2*t≤row A b t)
    (hr : row A b t≤2*t) : ContinuousAt (val A b) t := by
  have hv := row_cont A b
  have hn := (closed ha (row_H ha b hd) hl hr).2.2
  unfold val W
  apply ContinuousAt.div
  · unfold N L; fun_prop
  · unfold N L D; fun_prop
  · exact hn.ne'

lemma pderiv (A t : ℝ) : HasDerivAt (P A) (Pd A t) t := by
  have i := hasDerivAt_id' t
  have c := hasDerivAt_const t A
  convert ((i.pow 2).add c).mul (((i.pow 2).sub i).add c) using 1
  unfold Pd L
  ring

lemma row_deriv (ha : 0<A) (b : Bool) (hd : 0<delta A t) :
    ∃ w, HasDerivAt (row A b) w t ∧ A*(2*row A b t+1)*w=Pd A t := by
  have d : HasDerivAt (delta A) (0+4*Pd A t/A) t :=
    (hasDerivAt_const t (1:ℝ)).add (((pderiv A t).const_mul 4).div_const A)
  refine ⟨_, (((d.sqrt hd.ne').const_mul (sign b)).sub_const 1).div_const 2, ?_⟩
  have hs := Real.sqrt_pos.mpr hd
  unfold row
  cases b <;> norm_num [sign] <;> field_simp <;> ring

lemma critical {w : ℝ} (e : H A t v) (dw : A*(2*v+1)*w=Pd A t)
    (z : A*(2*t-1+v+(t-1)*w)*D A t v-N A t v*(3*t^2+A+A*w)=0) :
    R A t = 0 := by
  have f : (2*t-1+v)*D A t v-(L A t+(t-1)*v)*(3*t^2+A)=M A t+C A t*v := by
    unfold D M C L
    unfold H P L at e
    linear_combination e
  have k : (t-1)*D A t v-N A t v=K A t := by unfold D N L K; ring
  have g : A*(M A t+C A t*v)+A*w*K A t=0 := by
    rw [← f, ← k]
    unfold N at z ⊢
    linear_combination z
  have u : U A t+V A t*v=0 := by
    unfold U V
    unfold H at e
    linear_combination (2*v+1)*g - K A t*dw - 2*C A t*e
  unfold R
  unfold H at e
  linear_combination A*(U A t-V A t-V A t*v)*u + V A t^2*e

lemma regular (ha : 0<A) (g : valid A b t) (hr : R A t ≠ 0) : deriv (val A b) t ≠ 0 := by
  obtain ⟨w,hw,dw⟩ := row_deriv ha b g.1
  have i := hasDerivAt_id' t
  have n : HasDerivAt (fun x => N A x (row A b x))
      (A*(2*t-1+row A b t+(t-1)*w)) t := by
    convert ((((i.pow 2).sub i).add_const A).add ((i.sub_const 1).mul hw)).const_mul A using 1
    ring
  have d : HasDerivAt (fun x => D A x (row A b x)) (3*t^2+A+A*w) t := by
    convert (i.mul ((i.pow 2).add_const A)).add (hw.const_mul A) using 1
    ring
  have hn := (closed ha (g.good ha).1 g.2.1.le g.2.2.le).2.2
  intro z
  unfold val W at z
  rw [(n.div (n.add d) hn.ne').deriv] at z
  apply hr
  apply critical (g.good ha).1 dw
  have zz := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero 2 hn.ne')

  linear_combination zz
end Axial

noncomputable section
namespace Axial
open Set
variable {A l r t x y : ℝ} {b : Bool}
/-! A finite radial partition. Extra cuts outside the feasible range are harmless. -/
def grid (A : ℝ) : Set ℝ := insert 0 (insert (T A) {t | cut A t = 0})
open Polynomial in
def poly (a : ℝ) : ℝ[X] :=
  let A := Polynomial.C a
  let t := X
  let L := t^2-t+A
  let P := (t^2+A)*L
  let Pd := 2*t*L+(t^2+A)*(2*t-1)
  let M := t^3-A*t
  let C := -2*t^3+3*t^2+2*A*t-A
  let K := t^3*(t-1)-A^2
  let U := A*M+2*C*P+Pd*K
  let V := A*(2*M-C)
  let R := A*U*(U-V)-P*V^2
  (A+4*P)*(P-A*(4*t^2-2*t))*(P-A*(4*t^2+2*t))*R

lemma grid_fin (ha : 0<A) : (grid A).Finite := by
  have ev (t : ℝ) : (poly A).eval t = cut A t := by
    simp [poly,cut,P,L,R,U,V,Pd,M,C,K]
  have ne : poly A ≠ 0 := by
    intro e
    have z := ev 0
    rw [e,Polynomial.eval_zero] at z
    have h : cut A 0 = (A+4*A^2)*A^4*A^7 := by
      unfold cut R U V M C K Pd P L
      ring
    rw [h] at z
    exact (show 0 < (A+4*A^2)*A^4*A^7 by positivity).ne z
  exact ((Polynomial.finite_setOf_isRoot ne).subset
    (show {t | cut A t = 0} ⊆ _ from fun t ht => (ev t).trans ht)).insert _ |>.insert _

def Gap (E : Set ℝ) (l r : ℝ) := l ∈ E ∧ r ∈ E ∧ l<r ∧ ∀ t ∈ Ioo l r, t ∉ E

lemma gap_exists {E : Set ℝ} (fe : E.Finite) (hl : l ∈ E) (hr : r ∈ E)
    (lt : l<t) (tr : t<r) (ht : t ∉ E) : ∃ x y, Gap E x y ∧ t ∈ Ioo x y := by
  obtain ⟨x,⟨xe,xt⟩,hx⟩ := Set.exists_max_image _ id (fe.inter_of_left (Iic t)) ⟨l,hl,lt.le⟩
  obtain ⟨y,⟨ye,ty⟩,hy⟩ := Set.exists_min_image _ id (fe.inter_of_left (Ici t)) ⟨r,hr,tr.le⟩
  have a : x<t := lt_of_le_of_ne xt (by rintro rfl; contradiction)
  have b : t<y := lt_of_le_of_ne ty (by rintro rfl; contradiction)
  refine ⟨x,y,⟨xe,ye,a.trans b,?_⟩,a,b⟩
  rintro u ⟨xu,uy⟩ hu
  rcases le_total u t with h|h
  · exact (not_le_of_gt xu) (hx u ⟨hu,h⟩)
  · exact (not_le_of_gt uy) (hy u ⟨hu,h⟩)

lemma gap_unique {E : Set ℝ} (g : Gap E l r) (f : Gap E x y)
    (a : t ∈ Ioo l r) (c : t ∈ Ioo x y) : l=x ∧ r=y := by
  constructor
  · exact le_antisymm (le_of_not_gt fun h => f.2.2.2 l ⟨h,a.1.trans c.2⟩ g.1)
      (le_of_not_gt fun h => g.2.2.2 x ⟨h,c.1.trans a.2⟩ f.1)
  · exact le_antisymm (le_of_not_gt fun h => g.2.2.2 y ⟨a.1.trans c.2,h⟩ f.2.1)
      (le_of_not_gt fun h => f.2.2.2 r ⟨c.1.trans a.2,h⟩ g.2.1)

end Axial

noncomputable section
namespace Axial
open Set
variable {A l r t x y : ℝ} {b : Bool}

lemma nz (g : Gap (grid A) l r) (ht : t ∈ Ioo l r) :
    A+4*P A t ≠ 0 ∧ P A t-A*(4*t^2-2*t) ≠ 0 ∧
    P A t-A*(4*t^2+2*t) ≠ 0 ∧ R A t ≠ 0 := by
  have h : cut A t ≠ 0 := fun e => g.2.2.2 t ht (Or.inr (Or.inr e))
  simpa only [cut,ne_eq,mul_eq_zero,not_or,and_assoc] using h

lemma stable {f : ℝ → ℝ} (c : Continuous f) (n : ∀ u ∈ Ioo l r, f u ≠ 0)
    (a : x ∈ Ioo l r) (p : 0<f x) (d : y ∈ Ioo l r) : 0<f y := by
  by_contra! h
  obtain ⟨z,hz,e⟩ := isPreconnected_Ioo.intermediate_value d a c.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f x) from ⟨h,p.le⟩)
  exact n z hz e

lemma spread (ha : 0<A) (g : Gap (grid A) l r) (a : x ∈ Ioo l r)
    (p : valid A b x) (d : y ∈ Ioo l r) : valid A b y := by
  have cd : Continuous (delta A) := by unfold delta P L; fun_prop
  have hd (u : ℝ) (hu : u ∈ Ioo l r) : 0<delta A u := by
    refine stable cd ?_ a p.1 hu
    intro z hz h
    apply (nz g hz).1
    unfold delta at h
    field_simp at h
    linarith
  have cv := row_cont A b
  refine ⟨hd y d, sub_pos.mp (stable (f:=fun u => row A b u - -2*u) (by fun_prop) ?_ a
    (sub_pos.mpr p.2.1) d), sub_pos.mp (stable (f:=fun u => 2*u-row A b u) (by fun_prop) ?_ a
    (sub_pos.mpr p.2.2) d)⟩
  · intro z hz h
    have e := row_H ha b (hd z hz).le
    unfold H at e
    rw [sub_eq_zero.mp h] at e
    apply (nz g hz).2.1
    linear_combination -e
  · intro z hz h
    have e := row_H ha b (hd z hz).le
    unfold H at e
    rw [← sub_eq_zero.mp h] at e
    apply (nz g hz).2.2.1
    linear_combination -e

lemma arc (ha : 0<A) (g : Gap (grid A) l r) (a : x ∈ Ioo l r)
    (p : valid A b x) : ContinuousOn (val A b) (Icc l r) ∧ InjOn (val A b) (Icc l r) := by
  have cv := row_cont A b
  have cd : Continuous (delta A) := by unfold delta P L; fun_prop
  have c : ContinuousOn (val A b) (Icc l r) := by
    have e : IsClosed {u | 0≤delta A u ∧ -2*u≤row A b u ∧ row A b u≤2*u} :=
      (isClosed_le continuous_const cd).inter ((isClosed_le (by fun_prop) cv).inter
        (isClosed_le cv (by fun_prop)))
    have sub : Ioo l r ⊆ {u | 0≤delta A u ∧ -2*u≤row A b u ∧ row A b u≤2*u} := by
      intro u hu
      obtain ⟨i,j,k⟩ := spread ha g a p hu
      exact ⟨i.le,j.le,k.le⟩
    have ext := closure_minimal sub e
    rw [closure_Ioo g.2.2.1.ne] at ext
    intro u hu
    exact (val_cont ha (ext hu).1 (ext hu).2.1 (ext hu).2.2).continuousWithinAt
  have aux {u v : ℝ} (h : l≤u) (k : v≤r) (lt : u<v) (eq : val A b u=val A b v) : False := by
    obtain ⟨z,⟨i,j⟩,e⟩ := exists_deriv_eq_zero lt (c.mono (Icc_subset_Icc h k)) eq
    have hz : z ∈ Ioo l r := ⟨h.trans_lt i,j.trans_le k⟩
    exact regular ha (spread ha g a p hz) (nz g hz).2.2.2 e
  refine ⟨c,?_⟩
  intro u hu v hv eq
  exact le_antisymm (le_of_not_gt fun h => aux hv.1 hu.2 h eq.symm)
    (le_of_not_gt fun h => aux hu.1 hv.2 h eq)

def Hit (h u v : ℝ) := (u<h ∧ h<v) ∨ (v<h ∧ h<u)
def mid (l r : ℝ) := (l+r)/2
lemma middle (h : l<r) : mid l r ∈ Ioo l r := by unfold mid; constructor <;> linarith

abbrev Box := ℝ × ℝ × Bool
/-! A diagonal box represents a single cut point. An off-diagonal box
represents an open arc. The Boolean selects a row, true for the upper row. -/
def marked (A h : ℝ) (l r : ℝ) (b : Bool) :=
  (l=r ∧ l ∈ grid A ∧ Good A l (row A b l) ∧ (b=true ↔ -1≤2*row A b l) ∧ val A b l=h) ∨
  (Gap (grid A) l r ∧ valid A b (mid l r) ∧ Hit h (val A b l) (val A b r))
def table (A h : ℝ) : Set Box := {i | marked A h i.1 i.2.1 i.2.2}
def place (A t v l r : ℝ) (b : Bool) :=
  ((l=r ∧ l=t ∧ t ∈ grid A) ∨ (Gap (grid A) l r ∧ t ∈ Ioo l r)) ∧
    (b=true ↔ -1≤2*v)
variable {v h : ℝ}
lemma row_of (ha : 0<A) (e : H A t v) (hb : b=true ↔ -1≤2*v) :
    row A b t=v ∧ 0≤delta A t := by
  have d : delta A t=(2*v+1)^2 := by
    unfold delta
    unfold H at e
    rw [← e]
    field_simp
    ring
  rw [d]
  refine ⟨?_,sq_nonneg _⟩
  unfold row
  rw [d, Real.sqrt_sq_eq_abs]
  cases b
  · have h : ¬ (-1≤2*v) := fun z => Bool.false_ne_true (hb.mpr z)
    rw [abs_of_neg (by linarith : 2*v+1<0)]
    norm_num [sign]
  · rw [abs_of_nonneg (by linarith [hb.mp rfl] : 0≤2*v+1)]
    norm_num [sign]

lemma place_exists (ha : 0<A) (g : Good A t v) :
    ∃ i : Box, place A t v i.1 i.2.1 i.2.2 := by
  let b := decide (-1≤2*v)
  have hb : b=true ↔ -1≤2*v := by simp [b]
  by_cases c : t ∈ grid A
  · exact ⟨(t,t,b),Or.inl ⟨rfl,rfl,c⟩,hb⟩
  obtain ⟨u,w,q⟩ := gap_exists (grid_fin ha) (show 0 ∈ grid A from Or.inl rfl)
    (show T A ∈ grid A from Or.inr (Or.inl rfl)) (bound ha g).1 (bound ha g).2 c
  exact ⟨(u,w,b),Or.inr q,hb⟩

lemma place_unique {i j : Box} (p : place A t v i.1 i.2.1 i.2.2)
    (q : place A t v j.1 j.2.1 j.2.2) : i=j := by
  have e : i.2.2=j.2.2 := Bool.eq_iff_iff.mpr (p.2.trans q.2.symm)
  suffices i.1=j.1 ∧ i.2.1=j.2.1 from Prod.ext this.1 (Prod.ext this.2 e)
  rcases p.1 with ⟨a,u,k⟩|⟨g,d⟩ <;> rcases q.1 with ⟨c,w,z⟩|⟨f,y⟩
  · exact ⟨u.trans w.symm,a.symm.trans (u.trans (w.symm.trans c))⟩
  · exact (f.2.2.2 t y k).elim
  · exact (g.2.2.2 t d z).elim
  · exact gap_unique g f d y
lemma parts (ha : 0<A) (p : place A t v l r b) (q : (t,v) ∈ pairs A h) :
    marked A h l r b ∧ row A b t=v ∧ val A b t=h := by
  change Good A t v ∧ W A t v=h at q
  obtain ⟨e,d⟩ := row_of ha q.1.1 p.2
  have f : val A b t=h := by unfold val; rw [e,q.2]
  refine ⟨?_,e,f⟩
  rcases p.1 with ⟨rfl,rfl,k⟩|⟨g,i⟩
  · exact Or.inl ⟨rfl,k,e.symm ▸ q.1, by rw [e]; exact p.2,f⟩
  have ok : valid A b t := by
    refine ⟨d.lt_of_ne ?_,by rw [e]; exact q.1.2⟩
    intro z
    apply (nz g i).1
    unfold delta at z
    field_simp at z
    linarith
  refine Or.inr ⟨g,spread ha g i ok (middle g.2.2.1),?_⟩
  obtain ⟨c,j⟩ := arc ha g i ok
  have u := g.2.2.1.le
  have m := Ioo_subset_Icc_self i
  rw [← f]
  rcases c.strictMonoOn_of_injOn_Icc' u j with z|z
  · exact Or.inl ⟨z (left_mem_Icc.mpr u) m i.1,z m (right_mem_Icc.mpr u) i.2⟩
  · exact Or.inr ⟨z m (right_mem_Icc.mpr u) i.2,z (left_mem_Icc.mpr u) m i.1⟩

lemma realize (ha : 0<A) (m : marked A h l r b) :
    ∃ p ∈ pairs A h, place A p.1 p.2 l r b := by
  rcases m with ⟨rfl,k,u,w,z⟩|⟨g,ok,j⟩
  · exact ⟨(l,row A b l),⟨u,z⟩,Or.inl ⟨rfl,rfl,k⟩,w⟩
  have i := middle g.2.2.1
  have c := (arc ha g i ok).1
  have a : h ∈ val A b '' Ioo l r := j.elim (fun z => intermediate_value_Ioo g.2.2.1.le c z)
    (fun z => intermediate_value_Ioo' g.2.2.1.le c z)
  obtain ⟨u,hu,eq⟩ := a
  have o := spread ha g i ok hu
  refine ⟨(u,row A b u),⟨o.good ha,eq⟩,Or.inr ⟨g,hu⟩,?_⟩
  change b=true ↔ -1≤2*row A b u
  have hp := Real.sqrt_pos.mpr o.1
  cases b <;> norm_num [row,sign] <;> linarith

lemma table_fin (ha : 0<A) (h : ℝ) : (table A h).Finite := by
  refine ((grid_fin ha).prod ((grid_fin ha).prod (finite_univ (α:=Bool)))).subset ?_
  rintro ⟨l,r,b⟩ m
  change marked A h l r b at m
  rcases m with ⟨rfl,k,_⟩|⟨g,_⟩
  · exact ⟨k,k,mem_univ _⟩
  · exact ⟨g.1,g.2.1,mem_univ _⟩

lemma tally (ha : 0<A) (h : ℝ) :
    (pairs A h).Finite ∧ (pairs A h).ncard=(table A h).ncard := by
  classical
  have ex (p : ℝ × ℝ) (hp : p ∈ pairs A h) := place_exists ha hp.1
  choose! f hf using ex
  have eq : f '' pairs A h=table A h := by
    ext i
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (parts ha (hf p hp) hp).1
    · intro hi
      obtain ⟨p,hp,pl⟩ := realize ha hi
      exact ⟨p,hp,place_unique (i:=f p) (j:=i) (hf p hp) pl⟩
  have inj : InjOn f (pairs A h) := by
    intro p hp q hq e
    have a := hf p hp
    rw [e] at a
    have c := hf q hq
    obtain ⟨_,ap,wp⟩ := parts ha a hp
    obtain ⟨_,aq,wq⟩ := parts ha c hq
    suffices p.1=q.1 by exact Prod.ext this (ap.symm.trans (by rw [this,aq]))
    rcases a.1 with ⟨z,x,_⟩|⟨g,u⟩ <;> rcases c.1 with ⟨w,y,_⟩|⟨k,v⟩
    · exact x.symm.trans y
    · exact (k.2.2.1.ne z).elim
    · exact (g.2.2.1.ne w).elim
    · have m := (parts ha a hp).1
      rcases m with m|m
      · exact (g.2.2.1.ne m.1).elim
      exact (arc ha g (middle g.2.2.1) m.2.1).2 (Ioo_subset_Icc_self u)
        (Ioo_subset_Icc_self v) (wp.trans wq.symm)
  exact ⟨(eq.symm ▸ table_fin ha h : (f '' pairs A h).Finite).of_finite_image inj,
    by rw [← eq,ncard_image_of_injOn inj]⟩
end Axial
noncomputable section
namespace Axial
open Set
variable {a A s x y t v : ℝ}

/-! Three real images and an exact pairing of the off-axis images. -/
def axis (A s x : ℝ) := (x-s)*(x^4-A)-x^3
def realSet (A s : ℝ) : Set ℝ := {x | axis A s x=0}

lemma fourth {x y : ℝ} (h : 0≤x) (k : x<y) : x^4<y^4 := pow_lt_pow_left₀ k h (by decide)

lemma same (ha : 0<A) (hx : axis A s x=0) (hy : axis A s y=0)
    (d : 0<(x^4-A)*(y^4-A)) (p : 0≤x*y) : x=y := by
  have k : 0<(x^4-A)*(y^4-A)+(x*y)^3+A*(x^2+x*y+y^2) := by positivity
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ k.ne'
  unfold axis at hx hy
  linear_combination (y^4-A)*hx - (x^4-A)*hy

lemma outer {u : ℝ} (ha : 0<a) (h : a+2≤u) : u^3<u^4-a^4 := by
  have z := fourth ha.le (show a<u-1 by linarith)
  have p : 0<u-1 := by linarith
  nlinarith [pow_pos p 3,sq_nonneg (u-1)]

lemma three (ha : 0<a) (hs : 0<s) :
    (realSet (a^4) s).Finite ∧ (realSet (a^4) s).ncard=3 := by
  let f := axis (a^4) s
  have cf : Continuous f := by unfold f axis; fun_prop
  let u := a+s+2
  have hu : a+2≤u := by unfold u; linarith
  have hb := outer ha hu
  have hu3 : 0<u^3 := pow_pos (by linarith) _
  have hd : 0<u^4-a^4 := by linarith
  have fl : f (-u)<0 := by
    unfold f axis
    rw [show (-u)^4=u^4 by ring]
    nlinarith only [hb,mul_pos (show 0<u+s-1 by linarith) hd]
  have fr : 0<f u := by
    unfold f axis
    nlinarith only [hb,mul_pos (show 0<u-s-1 by unfold u; linarith) hd]
  have fa : f a<0 := by simp [f,axis,pow_pos ha]
  have fn : 0<f (-a) := by unfold f axis; nlinarith [pow_pos ha 3]
  have fz : 0<f 0 := by simpa [f,axis] using mul_pos hs (pow_pos ha 4)
  obtain ⟨i,⟨il,ir⟩,fi⟩ := intermediate_value_Ioo (show -u≤ -a by linarith)
    cf.continuousOn (show (0:ℝ) ∈ Ioo (f (-u)) (f (-a)) from ⟨fl,fn⟩)
  obtain ⟨j,⟨jl,jr⟩,fj⟩ := intermediate_value_Ioo' ha.le cf.continuousOn
    (show (0:ℝ) ∈ Ioo (f a) (f 0) from ⟨fa,fz⟩)
  obtain ⟨k,⟨kl,kr⟩,fk⟩ := intermediate_value_Ioo (show a≤u by linarith) cf.continuousOn
    (show (0:ℝ) ∈ Ioo (f a) (f u) from ⟨fa,fr⟩)
  have hi : ∀ z : ℝ, z< -a → 0<z^4-a^4 := by
    intro z hz
    nlinarith [fourth ha.le (show a< -z by linarith)]
  have hp := pow_pos ha 4
  have he : realSet (a^4) s = {i,j,k} := by
    ext z
    change f z=0 ↔ z=i ∨ z=j ∨ z=k
    refine ⟨fun h => ?_,by rintro (rfl|rfl|rfl) <;> assumption⟩
    rcases lt_trichotomy z (-a) with h1|heq|h1
    · exact Or.inl (same hp h fi (mul_pos (hi z h1) (hi i ir))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)))
    · rw [heq] at h; exact (fn.ne' h).elim
    rcases lt_trichotomy z a with h2|h2|h2
    · have hz : z^4<a^4 := by
        rcases le_total 0 z with h3|h3
        · exact fourth h3 h2
        · nlinarith [fourth (neg_nonneg.mpr h3) (show -z<a by linarith)]
      have po : 0<z := by
        by_contra! hn
        unfold f axis at h
        have g := mul_pos_of_neg_of_neg (show z-s<0 by linarith) (sub_neg.mpr hz)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg z)]
      exact Or.inr (Or.inl (same hp h fj (mul_pos_of_neg_of_neg (sub_neg.mpr hz)
        (sub_neg.mpr (fourth jl.le jr))) (mul_nonneg po.le jl.le)))
    · rw [h2] at h; exact (fa.ne h).elim
    · exact Or.inr (Or.inr (same hp h fk (mul_pos (sub_pos.mpr (fourth ha.le h2))
        (sub_pos.mpr (fourth ha.le kl))) (mul_nonneg (ha.trans h2).le (ha.trans kl).le)))
  rw [he]
  have z : i≠j := by linarith
  have w : i≠k := by linarith
  have q : j≠k := by linarith
  exact ⟨by simp,by simp [Set.ncard_insert_of_not_mem,z,w,q]⟩

def radius (x y : ℝ) := x^2+y^2
def angle (x y : ℝ) := 2*(x^2-y^2)
def norm4 (A t v : ℝ) := (t^2+A)^2-A*v^2
/-- Cartesian real and imaginary parts of the conjugated lens equation. -/
def lens (A s x y : ℝ) :=
  let t := radius x y
  let v := angle x y
  let d := norm4 A t v
  0<d ∧ (x-s)*d=x*(t^3-A*(x^2-3*y^2)) ∧ y*d=y*(t^3+A*(3*x^2-y^2))
/-- Four equal masses, each with weight one quarter. The product of
squared distances is positive exactly away from the four poles. -/
def physical (a s x y : ℝ) :=
  let p := (x-a)^2+y^2
  let q := (x+a)^2+y^2
  let r := x^2+(y-a)^2
  let u := x^2+(y+a)^2
  0<p*q*r*u ∧
    x-s=((x-a)/p+(x+a)/q+x/r+x/u)/4 ∧
    y=(y/p+y/q+(y-a)/r+(y+a)/u)/4

private lemma clearFour {p q r u : ℝ} (h : 0<p*q*r*u) (z i j k m : ℝ) :
    z=(i/p+j/q+k/r+m/u)/4 ↔
    z*(p*q*r*u)=(i*q*r*u+j*p*r*u+k*p*q*u+m*p*q*r)/4 := by
  have ne := h.ne'
  simp only [ne_eq,mul_eq_zero,not_or] at ne
  have e : (i/p+j/q+k/r+m/u)/4*(p*q*r*u)=(i*q*r*u+j*p*r*u+k*p*q*u+m*p*q*r)/4 := by
    linear_combination q*r*u/4 * div_mul_cancel₀ i ne.1.1.1 +
      p*r*u/4 * div_mul_cancel₀ j ne.1.1.2 +
      p*q*u/4 * div_mul_cancel₀ k ne.1.2 + p*q*r/4 * div_mul_cancel₀ m ne.2
  rw [← e,mul_left_inj' h.ne']

theorem physical_iff (a s x y : ℝ) : physical a s x y ↔ lens (a^4) s x y := by
  let p := (x-a)^2+y^2
  let q := (x+a)^2+y^2
  let r := x^2+(y-a)^2
  let u := x^2+(y+a)^2
  have d : norm4 (a^4) (radius x y) (angle x y)=p*q*r*u := by
    unfold norm4 radius angle p q r u
    ring
  have hx : x*((radius x y)^3-a^4*(x^2-3*y^2))=
      ((x-a)*q*r*u+(x+a)*p*r*u+x*p*q*u+x*p*q*r)/4 := by
    unfold radius p q r u
    ring
  have hy : y*((radius x y)^3+a^4*(3*x^2-y^2))=
      (y*q*r*u+y*p*r*u+(y-a)*p*q*u+(y+a)*p*q*r)/4 := by
    unfold radius p q r u
    ring
  unfold physical lens
  dsimp only
  rw [d,hx,hy]
  exact and_congr_right fun h => and_congr (clearFour h _ _ _ _ _) (clearFour h _ _ _ _ _)

def images (a s : ℝ) : Set (ℝ × ℝ) := {p | physical a s p.1 p.2}
def off (A s : ℝ) : Set (ℝ × ℝ) := {p | lens A s p.1 p.2 ∧ p.2≠0}

lemma axial (ha : 0<A) : lens A s x 0 ↔ axis A s x=0 := by
  unfold lens
  simp only [radius,angle,pow_two, mul_zero, add_zero, sub_zero, zero_mul, and_true]
  have e : norm4 A (x*x) (2*(x*x))=(x^4-A)^2 := by unfold norm4; ring
  rw [e]
  unfold axis
  constructor
  · rintro ⟨d,h⟩
    have ne : x^4-A≠0 := by intro z; rw [z] at d; norm_num at d
    apply mul_right_cancel₀ ne
    linear_combination h
  · intro h
    have ne : x^4-A≠0 := by
      intro z
      rw [z,mul_zero,zero_sub,neg_eq_zero] at h
      have j := pow_eq_zero h
      rw [j] at z
      norm_num at z
      linarith
    exact ⟨sq_pos_of_ne_zero ne,by linear_combination (x^4-A)*h⟩

lemma off_iff (ha : 0<A) (hs : 0<s) (hy : y≠0) :
    lens A s x y ↔ Good A (radius x y) (angle x y) ∧
      s*D A (radius x y) (angle x y)=2*A*x*angle x y := by
  have id1 : norm4 A (radius x y) (angle x y) - D A (radius x y) (angle x y) =
      P A (radius x y)-A*((angle x y)^2+angle x y) := by unfold norm4 D P L; ring
  have id2 : (radius x y)^3+A*(3*x^2-y^2)=D A (radius x y) (angle x y) := by
    unfold radius angle D; ring
  have id3 : x*((radius x y)^3-A*(x^2-3*y^2)) =
      x*D A (radius x y) (angle x y)-2*A*x*angle x y := by unfold radius angle D; ring
  unfold lens
  dsimp only
  rw [id2,id3,mul_right_inj' hy]
  constructor
  · rintro ⟨d,r,e⟩
    rw [e] at r d
    have z : s*D A (radius x y) (angle x y)=2*A*x*angle x y := by linear_combination -r
    have hx : x≠0 := by
      intro h
      have p := mul_pos hs d
      rw [z,h] at p
      simp at p
    refine ⟨⟨?_,?_,?_⟩,z⟩
    · unfold H; linarith only [id1,e]
    · unfold radius angle; nlinarith [sq_pos_of_ne_zero hx]
    · unfold radius angle; nlinarith [sq_pos_of_ne_zero hy]
  · rintro ⟨g,z⟩
    have eq := g.1
    unfold H at eq
    have e := sub_eq_zero.mp (id1.trans (sub_eq_zero.mpr eq.symm))
    rw [e]
    exact ⟨dpos ha g,by linear_combination -z,rfl⟩

lemma pair_eq (ha : 0<A) (g : Good A t v) :
    W A t v=level s ↔ N A t v=s^2*D A t v := by
  have hn := (closed ha g.1 g.2.1.le g.2.2.le).2.2
  unfold W level
  rw [div_eq_div_iff hn.ne' (by positivity)]
  constructor <;> intro h <;> linear_combination h

def code (p : ℝ × ℝ) := ((radius p.1 p.2,angle p.1 p.2), decide (0<p.2))
lemma encode (ha : 0<A) (hs : 0<s) {p : ℝ × ℝ} (hp : p ∈ off A s) :
    code p ∈ pairs A (level s) ×ˢ (univ : Set Bool) := by
  obtain ⟨g,z⟩ := (off_iff ha hs hp.2).mp hp.1
  refine ⟨⟨g,(pair_eq ha g).mpr ?_⟩,mem_univ _⟩
  apply mul_right_cancel₀ (dpos ha g).ne'
  rw [prod_id g.1,show s^2*D A (radius p.1 p.2) (angle p.1 p.2)*D A (radius p.1 p.2) (angle p.1 p.2)=
    (s*D A (radius p.1 p.2) (angle p.1 p.2))^2 by ring,z]
  unfold angle radius
  ring

lemma unique_code (ha : 0<A) (hs : 0<s) : InjOn code (off A s) := by
  rintro ⟨x,y⟩ hp ⟨u,w⟩ hq e
  obtain ⟨g,z⟩ := (off_iff ha hs hp.2).mp hp.1
  obtain ⟨_,f⟩ := (off_iff ha hs hq.2).mp hq.1
  simp only [code,Prod.mk.injEq,decide_eq_decide] at e
  dsimp only at z f g
  rw [← e.1.1,← e.1.2] at f
  have hv : angle x y ≠ 0 := by
    intro h
    have a := mul_pos hs (dpos ha g)
    rw [z,h,mul_zero] at a
    exact lt_irrefl _ a
  have xu := mul_left_cancel₀ (show 2*A≠0 by positivity)
    (mul_right_cancel₀ hv (z.symm.trans f))
  subst u
  have e1 := e.1.1
  unfold radius at e1
  have yh : y≠0 := hp.2
  have wh : w≠0 := hq.2
  have yw : y=w := by
    have zz : (y-w)*(y+w)=0 := by linear_combination e1
    rcases mul_eq_zero.mp zz with i|i
    · linarith
    · rcases lt_or_gt_of_ne yh with h|h
      · linarith [e.2.mpr (by linarith)]
      · linarith [e.2.mp h]
  rw [yw]

lemma decode (ha : 0<A) (hs : 0<s) :
    code '' off A s=pairs A (level s) ×ˢ (univ : Set Bool) := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => encode ha hs h) ?_
  rintro ⟨⟨t,v⟩,b⟩ ⟨⟨g,e⟩,_⟩
  change Good A t v at g
  have f := (pair_eq ha g).mp e
  have z := prod_id g.1
  rw [f] at z
  have d := dpos ha g
  have hv : v≠0 := by
    intro h
    have pos := mul_pos (mul_pos (sq_pos_of_pos hs) d) d
    rw [z,h] at pos
    simp at pos
  let x := s*D A t v/(2*A*v)
  let y := sign b * Real.sqrt ((2*t-v)/4)
  have l : 0<(2*t-v)/4 := by linarith [g.2.2]
  have r := Real.sqrt_pos.mpr l
  have yy : y^2=(2*t-v)/4 := by
    unfold y
    rw [mul_pow,Real.sq_sqrt l.le]
    cases b <;> norm_num [sign]
  have xx : x^2=(v+2*t)/4 := by
    unfold x
    rw [div_pow,div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination 4*z
  have i : radius x y=t := by unfold radius; linarith
  have j : angle x y=v := by unfold angle; linarith
  have n : y≠0 := by intro h; rw [h] at yy; nlinarith
  refine ⟨(x,y),⟨(off_iff ha hs n).mpr ?_,n⟩,?_⟩
  · rw [i,j]
    exact ⟨g,by unfold x; field_simp; ring⟩
  · simp only [code,i,j,Prod.mk.injEq,true_and,and_self]
    cases b <;> simp [y,sign,r,r.le,g.2.2]; positivity

/-! The number of distinct finite images of the four-mass lens. -/
theorem count (ha : 0<a) (hs : 0<s) :
    (images a s).Finite ∧ (images a s).ncard=3+2*(table (a^4) (level s)).ncard := by
  have h := pow_pos ha 4
  have m := three ha hs
  have n := tally h (level s)
  let j : ℝ → ℝ × ℝ := fun x => (x,0)
  have k : Function.Injective j := fun _ _ e => congrArg Prod.fst e
  have e : images a s = j '' realSet (a^4) s ∪ off (a^4) s := by
    ext ⟨x,y⟩
    change physical a s x y ↔ _ ∨ lens (a^4) s x y ∧ y≠0
    rw [physical_iff]
    by_cases hy : y=0
    · subst y; simp [j,realSet,axial h]
    · simp [j,Ne.symm hy,hy]
  have ds : Disjoint (j '' realSet (a^4) s) (off (a^4) s) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,_,rfl⟩ hp
    exact hp.2 rfl
  have u := unique_code h hs
  have o : (off (a^4) s).Finite := by
    apply Set.Finite.of_finite_image _ u
    rw [decode h hs]
    exact n.1.prod finite_univ
  rw [e,Set.ncard_union_eq ds (m.1.image _) o,ncard_image_of_injective _ k,m.2,
    ← ncard_image_of_injOn u,decode h hs]
  refine ⟨(m.1.image _).union o,?_⟩
  have cp (s : Set (ℝ × ℝ)) : (s ×ˢ (univ : Set Bool)).ncard = s.ncard * (univ : Set Bool).ncard := by
    simp [Set.ncard, Set.encard, ENat.card_congr (Equiv.Set.prod ..), ENat.toNat_mul]
  rw [cp,n.2,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_bool,mul_comm]
#print axioms count
end Axial
noncomputable section
namespace Axial
open Filter Set Topology
variable {A h t u v : ℝ}
/-! A divided difference excludes two distinct pairs at sufficiently large distances. -/
def X (A h t : ℝ) := (1-h)*A*L A t-h*t*(t^2+A)
def Y (A h t : ℝ) := (1-h)*A*(t-1)-h*A
def F (A h t : ℝ) := A*X A h t*(X A h t-Y A h t)-P A t*Y A h t^2
def SX (A h t u : ℝ) := (1-h)*A*(t+u-1)-h*(t^2+t*u+u^2+A)
def SP (A t u : ℝ) := (t+u)*L A t+(u^2+A)*(t+u-1)
def SF (A h t u : ℝ) :=
  A*SX A h t u*(X A h t-Y A h t)+A*X A h u*(SX A h t u-(1-h)*A)
  -SP A t u*Y A h t^2-P A u*(1-h)*A*(Y A h t+Y A h u)
lemma secant (A h t u : ℝ) : F A h t-F A h u=(t-u)*SF A h t u := by
  have a : X A h t-X A h u=(t-u)*SX A h t u := by unfold X L SX; ring
  have b : Y A h t-Y A h u=(t-u)*(1-h)*A := by unfold Y; ring
  have c : P A t-P A u=(t-u)*SP A t u := by unfold P SP L; ring
  unfold F SF
  linear_combination A*(X A h t-Y A h t+X A h u)*a -
    (A*X A h u+P A u*(Y A h t+Y A h u))*b - Y A h t^2*c

lemma limitRoot (ha : 0<A) (ht : 0≤t) (e : F A 1 t=0) : t=Real.sqrt A := by
  have f : F A 1 t=A*(t^2+A)^2*(t^2-A) := by unfold F X Y P L; ring
  rw [f] at e
  have z := (mul_eq_zero.mp e).resolve_left (by positivity)
  exact (Real.sqrt_sq ht).symm.trans (congrArg Real.sqrt (sub_eq_zero.mp z))

lemma far (ha : 0<A) : ∀ᶠ h in 𝓝 (1:ℝ), (pairs A h).Subsingleton := by
  let I := Icc 0 (T A)
  have c : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have ev : ∀ᶠ h in 𝓝 (1:ℝ), ∀ z ∈ I ×ˢ I, F A h z.1=0 → F A h z.2=0 →
      SF A h z.1 z.2≠0 ∧ Y A h z.1≠0 := by
    apply c.eventually_forall_of_forall_eventually
    rintro ⟨t,u⟩ ⟨ht,hu⟩
    let p := ((1:ℝ),t,u)
    have cf : Continuous (fun z : ℝ × ℝ × ℝ => F A z.1 z.2.1) := by unfold F X Y P L; fun_prop
    have cg : Continuous (fun z : ℝ × ℝ × ℝ => F A z.1 z.2.2) := by unfold F X Y P L; fun_prop
    have cy : Continuous (fun z : ℝ × ℝ × ℝ => Y A z.1 z.2.1) := by unfold Y; fun_prop
    have cs : Continuous (fun z : ℝ × ℝ × ℝ => SF A z.1 z.2.1 z.2.2) := by
      unfold SF SX SP X Y P L; fun_prop
    by_cases f : F A 1 t=0
    · by_cases g : F A 1 u=0
      · have e := limitRoot ha ht.1 f
        have k := limitRoot ha hu.1 g
        dsimp only at e k
        have q : SF A 1 t u ≠ 0 := by
          rw [← e] at k
          rw [k]
          have a : A=t^2 := by rw [e,Real.sq_sqrt ha.le]
          have tp : 0<t := e.symm ▸ Real.sqrt_pos.mpr ha
          have r : SF A 1 t t=8*t^7 := by rw [a]; unfold SF SX SP X Y P L; ring
          rw [r]; positivity
        have y : Y A 1 t≠0 := by simp [Y,ha.ne']
        filter_upwards [(cs.continuousAt (x:=p)).eventually_ne q,
          (cy.continuousAt (x:=p)).eventually_ne y] with z i j
        exact fun _ _ => ⟨i,j⟩
      · filter_upwards [(cg.continuousAt (x:=p)).eventually_ne g] with z i
        exact fun _ e => (i e).elim
    · filter_upwards [(cf.continuousAt (x:=p)).eventually_ne f] with z i
      exact fun e => (i e).elim
  filter_upwards [ev] with h eq
  have aux {p : ℝ × ℝ} (hp : p ∈ pairs A h) :
      p.1 ∈ I ∧ X A h p.1+Y A h p.1*p.2=0 ∧ F A h p.1=0 := by
    obtain ⟨g,e⟩ := hp
    have b := bound ha g
    have f := (div_eq_iff (closed ha g.1 g.2.1.le g.2.2.le).2.2.ne').mp e
    have j : X A h p.1+Y A h p.1*p.2=0 := by
      unfold N D at f
      unfold X Y
      linear_combination f
    refine ⟨⟨b.1.le,b.2.le⟩,j,?_⟩
    unfold F
    have k := g.1
    unfold H at k
    linear_combination A*(X A h p.1-Y A h p.1-Y A h p.1*p.2)*j + Y A h p.1^2*k
  rintro ⟨t,v⟩ a ⟨u,w⟩ b
  obtain ⟨it,f,ft⟩ := aux a
  obtain ⟨iu,g,fu⟩ := aux b
  obtain ⟨k,y⟩ := eq (t,u) ⟨it,iu⟩ ft fu
  dsimp only at ft fu f g k y
  have e := secant A h t u
  rw [ft,fu,sub_self] at e
  have a := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_right k)
  subst u
  have z : v=w := mul_left_cancel₀ y (by linarith only [f,g])
  rw [z]
end Axial
noncomputable section
namespace Axial
open Filter Set Topology
variable {A h t u v : ℝ}

/-! At least two pairs coexist throughout some nonempty open interval. -/
lemma around (o : valid A true t) :
    ∃ l r, t ∈ Ioo l r ∧ ∀ x ∈ Icc l r, valid A true x := by
  have cd : Continuous (delta A) := by unfold delta P L; fun_prop
  have cv := row_cont A true
  have co : IsOpen {x | valid A true x} := (isOpen_lt continuous_const cd).inter
    ((isOpen_lt (by fun_prop) cv).inter (isOpen_lt cv (by fun_prop)))
  obtain ⟨l,r,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (co.mem_nhds o)
  obtain ⟨x,i,j⟩ := exists_between m.1
  obtain ⟨y,f,g⟩ := exists_between m.2
  exact ⟨x,y,⟨j,f⟩,fun z hz => k ⟨i.trans_le hz.1,hz.2.trans_lt g⟩⟩

lemma small (ha : 0<A) (le : A≤1/4) :
    ∃ l r, l<r ∧ ∀ h ∈ Ioo l r, 0<h ∧ h<1 ∧ ¬ (pairs A h).Subsingleton := by
  let t := (1+Real.sqrt (1-4*A))/2
  have ht : 0<t := by unfold t; positivity
  have e : L A t=0 := by
    unfold L t
    nlinarith [Real.sq_sqrt (show 0≤1-4*A by linarith)]
  have d : delta A t=1 := by simp [delta,P,e]
  have v : row A true t=0 := by norm_num [row,sign,d]
  have z : val A true t=0 := by simp [val,W,v,N,e]
  have o : valid A true t := by unfold valid; rw [d,v]; constructor <;> [norm_num; constructor <;> linarith]
  obtain ⟨l,r,m,k⟩ := around o
  have c : ContinuousOn (val A true) (Icc l r) := by
    intro x hx
    have p := k x hx
    exact (val_cont ha p.1.le p.2.1.le p.2.2.le).continuousWithinAt
  have aux (x : ℝ) (hx : x ∈ Icc l r) (n : x≠t) (j : x≠1-t) : 0<val A true x := by
    have g := (k x hx).good ha
    refine (interior ha g ?_).1
    intro f
    have w := g.1
    unfold H P at w
    rw [f] at w
    have y : L A x=0 := by
      apply mul_left_cancel₀ (show x^2+A≠0 by positivity)
      linarith
    apply mul_ne_zero (sub_ne_zero.mpr n) (sub_ne_zero.mpr j)
    unfold L at y e
    linear_combination y-e
  obtain ⟨a,la,at'⟩ := exists_between m.1
  obtain ⟨b,ab,bt⟩ := exists_between at'
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ Ioo l t, x≠1-t := by
    by_cases j : a=1-t
    · exact ⟨b,⟨la.trans ab,bt⟩,by linarith⟩
    exact ⟨a,⟨la,at'⟩,j⟩
  have f := aux x ⟨hx.1.le,(hx.2.trans m.2).le⟩ hx.2.ne nx
  have j := aux r ⟨(m.1.trans m.2).le,le_rfl⟩ m.2.ne' (by
    have h : 1/2≤t := by unfold t; linarith [Real.sqrt_nonneg (1-4*A)]
    linarith [m.2])
  refine ⟨0,min 1 (min (val A true x) (val A true r)),by positivity,?_⟩
  rintro h ⟨i,p⟩
  obtain ⟨u,w⟩ := lt_min_iff.mp p
  obtain ⟨q,kq,vq⟩ := intermediate_value_Ioo' hx.2.le
    (c.mono (Icc_subset_Icc hx.1.le m.2.le))
    (show h ∈ Ioo (val A true t) (val A true x) from ⟨z.symm ▸ i,(lt_min_iff.mp w).1⟩)
  obtain ⟨s,ks,vs⟩ := intermediate_value_Ioo m.2.le
    (c.mono (Icc_subset_Icc m.1.le le_rfl))
    (show h ∈ Ioo (val A true t) (val A true r) from ⟨z.symm ▸ i,(lt_min_iff.mp w).2⟩)
  refine ⟨i,u,fun sub => ?_⟩
  have eq := sub (show (q,row A true q) ∈ pairs A h from
    ⟨(k _ ⟨(hx.1.trans kq.1).le,(kq.2.trans m.2).le⟩).good ha,vq⟩)
    (show (s,row A true s) ∈ pairs A h from
    ⟨(k _ ⟨(m.1.trans ks.1).le,ks.2.le⟩).good ha,vs⟩)
  exact (kq.2.trans ks.1).ne (Prod.mk.inj eq).1

lemma positiveD (ha : 1/4<A) (t : ℝ) : 0<delta A t ∧ 0<row A true t := by
  have p : 0<L A t := by unfold L; nlinarith [sq_nonneg (t-1/2)]
  have a : 0<A := by linarith
  have d : 1<delta A t := by unfold delta P; exact lt_add_of_pos_right _ (by positivity)
  have e : 1<Real.sqrt (delta A t) := by
    nlinarith [Real.sq_sqrt (show 0≤delta A t by linarith),Real.sqrt_nonneg (delta A t)]
  exact ⟨by linarith,by norm_num [row,sign]; linarith⟩

lemma negative (ha : 1/4<A) (i : 0<h) (j : h<1) :
    ∃ p ∈ pairs A h, p.2<0 := by
  let d := Real.sqrt A
  let r := (1+Real.sqrt (1+4*A))/2
  have a : 0<A := by linarith
  have ds : d^2=A := Real.sq_sqrt a.le
  have dp : 1/2<d := by nlinarith [show 0≤d from Real.sqrt_nonneg _]
  have rs : r^2-r-A=0 := by unfold r; nlinarith [Real.sq_sqrt (show 0≤1+4*A by positivity)]
  have rp : 0<r := by unfold r; positivity
  have dr : d<r := by nlinarith
  let f := row A false
  have k (t : ℝ) (u : d≤t) : f t<0 ∧ 0<2*t-f t-1 := by
    unfold f row
    norm_num [sign]
    constructor <;> linarith [Real.sqrt_nonneg (delta A t)]
  have e (t : ℝ) : A*(2*t+f t)*(2*t-f t-1)=(t^2-A)*(A+t-t^2) := by
    have m := row_H a false (positiveD ha t).1.le
    unfold H P L at m
    unfold f
    linear_combination -m
  have b (t : ℝ) (u : t ∈ Icc d r) : -2*t≤f t ∧ f t<2*t := by
    have w := k t u.1
    have y : 0≤(t^2-A)*(A+t-t^2) := by
      apply mul_nonneg
      · nlinarith [u.1]
      · nlinarith [mul_nonneg (sub_nonneg.mpr u.2) (show 0≤r+t-1 by linarith [u.1])]
    rw [← e] at y
    have z := nonneg_of_mul_nonneg_left y w.2
    constructor
    · linarith [nonneg_of_mul_nonneg_right z a]
    · linarith [u.1,w.1]
  have c : ContinuousOn (val A false) (Icc d r) := by
    intro t u
    exact (val_cont a (positiveD ha t).1.le (b t u).1 (b t u).2.le).continuousWithinAt
  have z (t : ℝ) (u : d≤t) (q : (t^2-A)*(A+t-t^2)=0) : row A false t= -2*t := by
    have n := (mul_eq_zero.mp ((e t).trans q)).resolve_right (k t u).2.ne'
    change f t= -2*t
    linarith [(mul_eq_zero.mp n).resolve_left a.ne']
  have left : val A false d=1 := by
    unfold val W
    rw [z d le_rfl (by rw [ds]; ring)]
    have n : N A d (-2*d)=A*d := by unfold N L; linear_combination -A*ds
    have y : D A d (-2*d)=0 := by unfold D; rw [ds]; ring
    rw [n,y,add_zero,div_self (mul_pos a (by linarith)).ne']
  have right : val A false r=0 := by
    unfold val W
    rw [z r dr.le (by rw [show A+r-r^2=0 by linarith]; ring)]
    have n : N A r (-2*r)=0 := by unfold N L; linear_combination -A*rs
    rw [n,zero_div]
  obtain ⟨t,u,w⟩ := intermediate_value_Ioo' dr.le c
    (show h ∈ Ioo (val A false r) (val A false d) by rw [right,left]; exact ⟨i,j⟩)
  have q : 0<(t^2-A)*(A+t-t^2) := by
    apply mul_pos
    · nlinarith [u.1]
    · nlinarith [mul_pos (sub_pos.mpr u.2) (show 0<r+t-1 by linarith [u.1])]
  rw [← e] at q
  have m := k t u.1.le
  have hn := pos_of_mul_pos_right (pos_of_mul_pos_left q m.2.le) a.le
  exact ⟨(t,f t),⟨⟨row_H a false (positiveD ha t).1.le,by change -2*t<f t; linarith,
    (b t (Ioo_subset_Icc_self u)).2⟩,w⟩,m.1⟩

lemma many (ha : 0<A) :
    ∃ l r, l<r ∧ ∀ h ∈ Ioo l r, 0<h ∧ h<1 ∧ ¬ (pairs A h).Subsingleton := by
  rcases le_or_gt A (1/4) with h|h
  · exact small ha h
  let d := Real.sqrt A
  have ds : d^2=A := Real.sq_sqrt ha.le
  have dp : 1/2<d := by nlinarith [show 0≤d from Real.sqrt_nonneg _]
  have e : H A d (2*d-1) := by
    unfold H P L
    rw [← ds]
    ring
  have z := (row_of (b:=true) ha e (by simp; linarith)).1
  have o : valid A true d := ⟨(positiveD h d).1,by rw [z]; constructor <;> linarith⟩
  obtain ⟨l,r,m,k⟩ := around o
  obtain ⟨x,hx,nx⟩ := ((Set.Ioo_infinite (m.1.trans m.2)).diff (grid_fin ha)).nonempty
  have ok := k x (Ioo_subset_Icc_self hx)
  have b := bound ha (ok.good ha)
  obtain ⟨i,j,g,u⟩ := gap_exists (grid_fin ha) (show 0 ∈ grid A from Or.inl rfl)
    (show T A ∈ grid A from Or.inr (Or.inl rfl)) b.1 b.2 nx
  obtain ⟨c,inj⟩ := arc ha g u ok
  have ne := fun e => g.2.2.1.ne (inj (left_mem_Icc.mpr g.2.2.1.le)
    (right_mem_Icc.mpr g.2.2.1.le) e)
  refine ⟨min (val A true i) (val A true j),max (val A true i) (val A true j),
    min_lt_max.mpr ne,?_⟩
  intro y hy
  have yv : y ∈ val A true '' Ioo i j := by
    rcases le_total (val A true i) (val A true j) with a|a
    · rw [min_eq_left a,max_eq_right a] at hy
      exact intermediate_value_Ioo g.2.2.1.le c hy
    · rw [min_eq_right a,max_eq_left a] at hy
      exact intermediate_value_Ioo' g.2.2.1.le c hy
  obtain ⟨t,ht,et⟩ := yv
  have good := (spread ha g u ok ht).good ha
  have pp := (positiveD h t).2
  have yf : 0<y ∧ y<1 := by rw [← et]; exact interior ha good pp.ne'
  obtain ⟨p,hp,lt⟩ := negative h yf.1 yf.2
  refine ⟨yf.1,yf.2,fun sub => ?_⟩
  have ep : p=(t,row A true t) := sub hp ⟨good,et⟩
  rw [ep] at lt
  exact (not_le_of_gt lt) pp.le
end Axial
noncomputable section
namespace Axial
open Set Filter Topology
variable {A h x y l r a : ℝ}
/-! Testing all cuts on the compactified source axis, including redundant cuts. -/
def nodes (A : ℝ) := insert 0 (insert 1 ((val A true '' grid A) ∪ (val A false '' grid A)))
def num (A h : ℝ) := 3+2*(table A h).ncard

lemma node_fin (ha : 0<A) : (nodes A).Finite :=
  (((grid_fin ha).image _).union ((grid_fin ha).image _)).insert _ |>.insert _
lemma node {b : Bool} (g : x ∈ grid A) : val A b x ∈ nodes A := by
  cases b
  · exact Or.inr (Or.inr (Or.inr ⟨x,g,rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨x,g,rfl⟩))

lemma uniform (g : Gap (nodes A) l r) (u : x ∈ Ioo l r) (v : y ∈ Ioo l r) :
    num A x=num A y := by
  have aux {p q : ℝ} (i : p ∈ Ioo l r) (j : q ∈ Ioo l r) : table A p ⊆ table A q := by
    intro z m
    rcases m with ⟨_,k,_,_,e⟩|⟨f,w,c⟩
    · exact (g.2.2.2 p i (e ▸ node k)).elim
    have shift {a b : ℝ} (ha : a ∈ nodes A) (hb : b ∈ nodes A)
        (d : a<p ∧ p<b) : a<q ∧ q<b := by
      have al := le_of_not_gt fun h => g.2.2.2 a ⟨h,d.1.trans i.2⟩ ha
      have rb := le_of_not_gt fun h => g.2.2.2 b ⟨i.1.trans d.2,h⟩ hb
      exact ⟨al.trans_lt j.1,j.2.trans_le rb⟩
    exact Or.inr ⟨f,w,c.imp (shift (node f.1) (node f.2.1))
      (shift (node f.2.1) (node f.1))⟩
  unfold num
  rw [Subset.antisymm (aux u v) (aux v u)]

lemma nextGap {E : Set ℝ} (fe : E.Finite) (hl : l ∈ E) (hr : r ∈ E)
    (lt : l<r) : ∃ x, Gap E l x ∧ x≤r := by
  obtain ⟨x,⟨e,h⟩,k⟩ := Set.exists_min_image _ id (fe.inter_of_left (Ioi l)) ⟨r,hr,lt⟩
  exact ⟨x,⟨hl,e,h,fun t u a => (not_le_of_gt u.2) (k t ⟨a,u.1⟩)⟩,k r ⟨hr,lt⟩⟩
lemma prevGap {E : Set ℝ} (fe : E.Finite) (hl : l ∈ E) (hr : r ∈ E)
    (lt : l<r) : ∃ x, Gap E x r ∧ l≤x := by
  obtain ⟨x,⟨e,h⟩,k⟩ := Set.exists_max_image _ id (fe.inter_of_left (Iio r)) ⟨l,hl,lt⟩
  exact ⟨x,⟨e,hr,h,fun t u a => (not_le_of_gt u.1) (k t ⟨a,u.2⟩)⟩,k l ⟨hl,lt⟩⟩

def test (touch : Bool) (p e q : ℕ) := p≠q ∨ (touch=true ∧ p≠e)
def candidates (A : ℝ) (touch : Bool) : Set ℝ := {h | 0<h ∧ h<1 ∧
  ∃ l r, Gap (nodes A) l h ∧ Gap (nodes A) h r ∧
    test touch (num A (mid l h)) (num A h) (num A (mid h r))}
/-! Intrinsic change of the physical image count. With touch=false the two
sides must differ. With touch=true the value at the event also matters. -/
def changeAt (a : ℝ) (touch : Bool) (s : ℝ) :=
  0<s ∧ ∃ l r, 0<l ∧ l<s ∧ s<r ∧ ∀ x ∈ Ioo l s, ∀ y ∈ Ioo s r,
    test touch (images a x).ncard (images a s).ncard (images a y).ncard

lemma lower {E : Set ℝ} (g : Gap E l r) (u : x ∈ Ioo l r) (k : y ∈ E)
    (p : y<x) : y≤l := le_of_not_gt fun h => g.2.2.2 y ⟨h,p.trans u.2⟩ k
lemma upper {E : Set ℝ} (g : Gap E l r) (u : x ∈ Ioo l r) (k : y ∈ E)
    (p : x<y) : r≤y := le_of_not_gt fun h => g.2.2.2 y ⟨u.1.trans p,h⟩ k
lemma n0 (A : ℝ) : 0 ∈ nodes A := Or.inl rfl
lemma n1 (A : ℝ) : 1 ∈ nodes A := Or.inr (Or.inl rfl)

lemma different (ha : 0<A) :
    ∀ k : ℕ, ∃ x ∈ Ioo (0:ℝ) 1, x ∉ nodes A ∧ num A x≠k := by
  intro k
  have nf := node_fin ha
  by_cases le : k≤5
  · obtain ⟨l,r,lt,q⟩ := many ha
    obtain ⟨x,i,j⟩ := ((Ioo_infinite lt).diff nf).nonempty
    obtain ⟨u,v,p⟩ := q x i
    refine ⟨x,⟨u,v⟩,j,fun e => p ?_⟩
    have f := tally ha x
    have g : (pairs A x).ncard≤1 := by unfold num at e; omega
    exact fun {a} i {b} j => (Set.ncard_le_one f.1).mp g a i b j
  · obtain ⟨l,r,m,p⟩ := mem_nhds_iff_exists_Ioo_subset.mp (far ha)
    have z : max l 0<1 := max_lt m.1 zero_lt_one
    obtain ⟨x,i,j⟩ := ((Ioo_infinite z).diff nf).nonempty
    obtain ⟨u,v⟩ := max_lt_iff.mp i.1
    have s : (pairs A x).Subsingleton := p (show x ∈ Ioo l r from ⟨u,i.2.trans m.2⟩)
    refine ⟨x,⟨v,i.2⟩,j,?_⟩
    have g := (Set.ncard_le_one (tally ha x).1).mpr (fun _ a _ b => s a b)
    have e := (tally ha x).2
    unfold num
    omega

lemma exists_cross (ha : 0<A) (touch : Bool) : (candidates A touch).Nonempty := by
  have nf := node_fin ha
  obtain ⟨s,g,_⟩ := nextGap nf (n0 A) (n1 A) zero_lt_one
  let k := num A (mid 0 s)
  let E := {u | 0≤u ∧ u<1 ∧ ∃ v, Gap (nodes A) u v ∧ num A (mid u v)≠k}
  have fe : E.Finite := nf.subset (by rintro u ⟨_,_,v,h,_⟩; exact h.1)
  obtain ⟨x,hx,nx,d⟩ := different ha k
  obtain ⟨l,r,f,ix⟩ := gap_exists nf (n0 A) (n1 A) hx.1 hx.2 nx
  have ne : E.Nonempty := ⟨l,lower f ix (n0 A) hx.1,ix.1.trans hx.2,r,f,
    (uniform f (middle f.2.2.1) ix).trans_ne d⟩
  obtain ⟨u,⟨pos,lt,v,uv,z⟩,minu⟩ := Set.exists_min_image E id fe ne
  have up : 0<u := by
    refine pos.lt_of_ne ?_
    rintro rfl
    have q := middle (lt_min g.2.2.1 uv.2.2.1)
    have h := (lt_min_iff.mp q.2)
    have eq := (gap_unique g uv ⟨q.1,h.1⟩ ⟨q.1,h.2⟩).2
    apply z
    rw [← eq]
  obtain ⟨w,wu,wp⟩ := prevGap nf (n0 A) uv.1 up
  have wk : num A (mid w u)=k := by
    by_contra m
    exact (not_le_of_gt wu.2.2.1) (minu w ⟨wp,wu.2.2.1.trans lt,u,wu,m⟩)
  exact ⟨u,up,lt,w,v,wu,uv,Or.inl (wk.trans_ne z.symm)⟩

lemma lev_order {s t : ℝ} (p : 0<s) (q : 0<t) (e : level s<level t) : s<t := by
  by_contra! h
  rcases h.eq_or_lt with rfl|k
  · exact lt_irrefl _ e
  exact (not_le_of_gt e) (lev_strict q k).le

lemma criterion (ha : 0<a) {s : ℝ} (hs : 0<s) (touch : Bool) :
    changeAt a touch s ↔ level s ∈ candidates (a^4) touch := by
  have p := pow_pos ha 4
  obtain ⟨i,j⟩ := lev hs
  have f := node_fin p
  have c (x : ℝ) (hx : 0<x) : (images a x).ncard=num (a^4) (level x) := (count ha hx).2
  constructor
  · rintro ⟨_,l,r,lp,ls,sr,k⟩
    have aux {u v : ℝ} (hu : u<level s) (hv : level s<v) :
        ∃ x y, u<x ∧ x<level s ∧ level s<y ∧ y<v ∧
        test touch (num (a^4) x) (num (a^4) (level s)) (num (a^4) y) := by
      obtain ⟨x,hx,xs⟩ := exists_between (max_lt hu (lev_strict lp ls))
      obtain ⟨y,sy,hy⟩ := exists_between (lt_min hv (lev_strict hs sr))
      obtain ⟨ux,lx⟩ := max_lt_iff.mp hx
      obtain ⟨yv,yr⟩ := lt_min_iff.mp hy
      have rp := hs.trans sr
      obtain ⟨dx,ex⟩ := lev_dist ((lev lp).1.trans lx) (xs.trans j)
      obtain ⟨dy,ey⟩ := lev_dist (i.trans sy) (yr.trans (lev rp).2)
      have z := k (dist x) ⟨lev_order lp dx (by rwa [ex]),lev_order dx hs (by rwa [ex])⟩
        (dist y) ⟨lev_order hs dy (by rwa [ey]),lev_order dy rp (by rwa [ey])⟩
      rw [c _ dx,c _ hs,c _ dy,ex,ey] at z
      exact ⟨x,y,ux,xs,sy,yv,z⟩
    by_cases b : level s ∈ nodes (a^4)
    · obtain ⟨u,g,_⟩ := prevGap f (n0 _) b i
      obtain ⟨v,d,_⟩ := nextGap f b (n1 _) j
      obtain ⟨x,y,w,q,h,t,e⟩ := aux g.2.2.1 d.2.2.1
      rw [uniform g ⟨w,q⟩ (middle g.2.2.1),uniform d ⟨h,t⟩ (middle d.2.2.1)] at e
      exact ⟨i,j,u,v,g,d,e⟩
    · obtain ⟨u,v,g,z⟩ := gap_exists f (n0 _) (n1 _) i j b
      obtain ⟨x,y,w,q,h,t,e⟩ := aux z.1 z.2
      rw [uniform g ⟨w,q.trans z.2⟩ z,uniform g ⟨z.1.trans h,t⟩ z] at e
      simp [test] at e
  · rintro ⟨_,_,u,v,g,d,k⟩
    let m := mid (max 0 u) (level s)
    let n := mid (level s) (min 1 v)
    have a1 : m ∈ Ioo (max 0 u) (level s) := middle (max_lt i g.2.2.1)
    have b1 : n ∈ Ioo (level s) (min 1 v) := middle (lt_min j d.2.2.1)
    obtain ⟨dm,em⟩ := lev_dist (max_lt_iff.mp a1.1).1 (a1.2.trans j)
    obtain ⟨dn,en⟩ := lev_dist (i.trans b1.1) (lt_min_iff.mp b1.2).1
    refine ⟨hs,dist m,dist n,dm,lev_order dm hs (by rw [em]; exact a1.2),
      lev_order hs dn (by rw [en]; exact b1.1),?_⟩
    intro x hx y hy
    have xp := dm.trans hx.1
    have yp := hs.trans hy.1
    have mx := lev_strict dm hx.1
    have yn := lev_strict yp hy.2
    rw [em] at mx
    rw [en] at yn
    rw [c _ xp,c _ hs,c _ yp,uniform g ⟨(max_lt_iff.mp a1.1).2.trans mx,lev_strict xp hx.2⟩
      (middle g.2.2.1),uniform d ⟨lev_strict hs hy.1,yn.trans (lt_min_iff.mp b1.2).2⟩
      (middle d.2.2.1)]
    exact k

def answer (a : ℝ) (touch : Bool) := dist (sInf (candidates (a^4) touch))

/-! The least positive event exists and is given by the ordered-root formula. -/
theorem first (ha : 0<a) (touch : Bool) :
    IsLeast {s | changeAt a touch s} (answer a touch) := by
  have p := pow_pos ha 4
  have f : (candidates (a^4) touch).Finite := (node_fin p).subset
    (by rintro _ ⟨_,_,_,_,g,_⟩; exact g.2.1)
  obtain ⟨u,i,j⟩ := Set.exists_min_image _ id f (exists_cross p touch)
  have m : IsLeast (candidates (a^4) touch) u := ⟨i,fun _ h => j _ h⟩
  unfold answer
  rw [m.csInf_eq]
  obtain ⟨du,eu⟩ := lev_dist m.1.1 m.1.2.1
  refine ⟨(criterion ha du touch).mpr (by rw [eu]; exact m.1),?_⟩
  intro s h
  have hs : 0<s := h.1
  have z := m.2 ((criterion ha hs touch).mp h)
  exact le_of_not_gt fun e => (not_le_of_gt (lev_strict hs e)) (eu.le.trans z)
#print axioms first
end Axial
