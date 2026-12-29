import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card

/-!
# Four equal Yukawa sources

We use the affine hyperplane of sum one with the metric scaled by two.
The final theorem is `Yukawa.yukawa_tetrahedron`. The screening parameter
is `p`, and scalar kernels take squared distances.
-/
noncomputable section
open Real Filter Finset
open scoped Topology

namespace Yukawa

def K (p x : ℝ) := exp (-p * √x) / √x
def W (p x : ℝ) := exp (-p * √x) * (1 + p * √x) / (√x)^3
def L (p x : ℝ) := 3/x + p^2/(1+p*√x)
def Q (p x : ℝ) := W p x * L p x
def J (p x : ℝ) := 6 + p^3 * √x * (√x/(1+p*√x))^2

variable {p x y : ℝ}
lemma wp (hp : 0 < p) (hx : 0 < x) : 0 < W p x := by unfold W; positivity
lemma lp (hp : 0 < p) (hx : 0 < x) : 0 < L p x := by unfold L; positivity
lemma jp (hp : 0 < p) (hx : 0 < x) : 0 < J p x := by unfold J; positivity

lemma dK (p : ℝ) (hx : 0 < x) : HasDerivAt (K p) (-W p x/2) x := by
  have h := (sqrt_pos.2 hx).ne'
  have d := hasDerivAt_sqrt hx.ne'
  convert ((d.const_mul (-p)).exp.div d h) using 1
  unfold W
  generalize √x = r at *
  field_simp
  ring

lemma dW (hp : 0 < p) (hx : 0 < x) : HasDerivAt (W p) (-Q p x/2) x := by
  have h := sqrt_pos.2 hx
  have a : 0 < 1+p*√x := by positivity
  have d := hasDerivAt_sqrt hx.ne'
  convert (((d.const_mul (-p)).exp.mul ((d.const_mul p).const_add 1)).div
    (d.pow 3) (by positivity)) using 1
  unfold Q W L
  rw [← sq_sqrt hx.le]
  simp only [Real.sqrt_sq h.le]
  generalize √x = r at *
  field_simp
  ring

lemma dL (hp : 0 < p) (hx : 0 < x) : HasDerivAt (L p) (-J p x/(2*x^2)) x := by
  have h := sqrt_pos.2 hx
  have a : 0 < 1+p*√x := by positivity
  have d := hasDerivAt_sqrt hx.ne'
  convert (((hasDerivAt_const x (3:ℝ)).div (hasDerivAt_id' x) hx.ne').add
    ((hasDerivAt_const x (p^2)).div ((d.const_mul p).const_add 1) a.ne')) using 1
  unfold J
  rw [← sq_sqrt hx.le]
  simp only [Real.sqrt_sq h.le]
  generalize √x = r at *
  field_simp
  ring

lemma Ldec (hp : 0 < p) (hx : 0 < x) (h : x < y) : L p y < L p x := by
  unfold L
  exact add_lt_add_of_lt_of_le (div_lt_div_of_pos_left (by norm_num) hx h)
    (div_le_div_of_nonneg_left (sq_nonneg p) (by positivity) (by gcongr))

lemma Jinc (hp : 0 < p) (hx : 0 < x) (h : x < y) : J p x ≤ J p y := by
  have hy := hx.trans h
  have a := sqrt_le_sqrt h.le
  have b : √x/(1+p*√x) ≤ √y/(1+p*√y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold J
  gcongr

lemma secant {f g : ℝ → ℝ} (d : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hx : 0 < x) (h : x < y) :
    ∃ c, x < c ∧ c < y ∧ f y - f x = g c * (y - x) := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t ht => (d t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => d t (hx.trans ht.1))
  exact ⟨c,hc.1,hc.2,((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩

lemma Qdec (hp : 0 < p) (hx : 0 < x) (h : x < y) : Q p y < Q p x := by
  obtain ⟨c,hc,_,e⟩ := secant (f:=W p) (g:=fun t => -Q p t/2) (fun _ => dW hp) hx h
  have hq : 0 < Q p c := mul_pos (wp hp (hx.trans hc)) (lp hp (hx.trans hc))
  have hw : W p y < W p x := by
    apply sub_neg.mp
    rw [e]
    exact mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr h)
  exact (mul_lt_mul_of_pos_right hw (lp hp (hx.trans h))).trans (mul_lt_mul_of_pos_left (Ldec hp hx h) (wp hp hx))

lemma squeezeQ (hp : 0 < p) (hx : 0 < x) (h : x < y) {s : ℝ}
    (he : W p x - W p y = s * (y-x)/8) : 4*Q p y < s ∧ s < 4*Q p x := by
  obtain ⟨c,hc,hd,e⟩ := secant (f:=W p) (g:=fun t => -Q p t/2) (fun _ => dW hp) hx h
  have eq : s = 4*Q p c := by
    apply mul_right_cancel₀ (sub_pos.mpr h).ne'
    linarith
  rw [eq]
  constructor
  · exact mul_lt_mul_of_pos_left (Qdec hp (hx.trans hc) hd) (by norm_num)
  · exact mul_lt_mul_of_pos_left (Qdec hp hx hc) (by norm_num)
end Yukawa
namespace Yukawa

/-! ## Balance on a ray towards a subset of vertices -/
def A (m t : ℝ) := 3-2*m*t+m*t^2
def B (m t : ℝ) := 3+2*t+m*t^2
def U (m t : ℝ) := m*(1-t)
def V (m t : ℝ) := 1+m*t
def F (p m t : ℝ) :=
  log (W p (A m t)) - log (W p (B m t)) + log (1-t) - log (V m t)
def G (p m t : ℝ) :=
  U m t * L p (A m t) + V m t * L p (B m t) - 1/(1-t) - m/V m t
def Z (p m t : ℝ) := (1-t)*W p (A m t) - V m t*W p (B m t)
def Root (p m t : ℝ) := 0 < t ∧ t < 1 ∧ Z p m t = 0

variable {p m t : ℝ}

lemma ap (hm : 0 < m) (hm' : m ≤ 3) (ht : t < 1) : 0 < A m t := by
  unfold A
  linarith [mul_pos hm (sq_pos_of_pos (sub_pos.mpr ht))]
lemma bp (hm : 0 < m) (ht : 0 ≤ t) : 0 < B m t := by unfold B; positivity
lemma vp (hm : 0 < m) (ht : 0 ≤ t) : 0 < V m t := by unfold V; positivity
lemma ab (hm : 0 < m) (ht : 0 < t) : A m t < B m t := by
  unfold A B
  linarith [mul_pos hm ht]

lemma dA (m t : ℝ) : HasDerivAt (A m) (-2*U m t) t := by
  have d := hasDerivAt_id' t
  apply (((d.const_mul (2*m)).const_sub 3).add ((d.pow 2).const_mul m)).congr_deriv
  unfold U
  ring

lemma dB (m t : ℝ) : HasDerivAt (B m) (2*V m t) t := by
  have d := hasDerivAt_id' t
  apply (((d.const_mul 2).const_add 3).add ((d.pow 2).const_mul m)).congr_deriv
  unfold V
  ring

lemma dV (m t : ℝ) : HasDerivAt (V m) m t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul m).const_add 1)

lemma dlw (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s => log (W p s)) (-L p x/2) x := by
  have h := (wp hp hx).ne'
  apply ((dW hp hx).log h).congr_deriv
  unfold Q
  field_simp
  ring

lemma dF (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 3) (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (F p m) (G p m t) t := by
  have a := (dlw hp (ap hm hm' ht')).comp t (dA m t)
  have b := (dlw hp (bp hm ht)).comp t (dB m t)
  have c := ((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht').ne'
  have d := (dV m t).log (vp hm ht).ne'
  apply (((a.sub b).add c).sub d).congr_deriv
  unfold G
  ring

lemma Fsign (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 3) (ht : 0 ≤ t) (ht' : t < 1) :
    (F p m t = 0 ↔ Z p m t = 0) ∧ (0 < F p m t ↔ 0 < Z p m t) := by
  have a := wp hp (ap hm hm' ht')
  have b := wp hp (bp hm ht)
  have c := sub_pos.mpr ht'
  have d := vp hm ht
  have e : F p m t = log ((1-t)*W p (A m t)) - log (V m t*W p (B m t)) := by
    unfold F
    rw [log_mul c.ne' a.ne', log_mul d.ne' b.ne']
    ring
  rw [e]
  unfold Z
  simp only [sub_eq_zero, sub_pos, Real.log_injOn_pos.eq_iff (mul_pos c a) (mul_pos d b),
    Real.log_lt_log_iff (mul_pos d b) (mul_pos c a), and_self]

lemma sec {f g : ℝ → ℝ} (d : ∀ x, 0 ≤ x → x < 1 → HasDerivAt f (g x) x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    ∃ c, a < c ∧ c < b ∧ f b - f a = g c * (b - a) := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun x hx => (d x (ha.trans hx.1) (hx.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (fun x hx => d x (ha.trans hx.1.le) (hx.2.trans hb))
  exact ⟨c,hc.1,hc.2,((eq_div_iff (sub_pos.mpr hab).ne').mp e).symm⟩

lemma Fzero (p m : ℝ) : F p m 0 = 0 := by simp [F,A,B,V]


def H (p m t : ℝ) :=
  m*(L p (B m t)-L p (A m t)) +
  (U m t/A m t)^2*J p (A m t) - (V m t/B m t)^2*J p (B m t)
  - 1/(1-t)^2 + m^2/(V m t)^2

lemma dG (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 3) (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (G p m) (H p m t) t := by
  have a := (dL hp (ap hm hm' ht')).comp t (dA m t)
  have b := (dL hp (bp hm ht)).comp t (dB m t)
  have c := (hasDerivAt_id' t).const_sub 1
  have e := (hasDerivAt_const t (1:ℝ)).div c (sub_pos.mpr ht').ne'
  have f := (hasDerivAt_const t m).div (dV m t) (vp hm ht).ne'
  apply ((((c.const_mul m).mul a).add ((dV m t).mul b) |>.sub e).sub f).congr_deriv
  unfold H
  simp only [Function.comp_apply,U,div_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma negH (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    H p m t < 0 := by
  have a : 2 ≤ A m t := by
    unfold A
    linarith [mul_nonneg hm.le (sq_nonneg (1-t))]
  have a' : 0 < A m t := by linarith
  have b := bp hm ht.le
  have c := sub_pos.mpr ht'
  have d := vp hm ht.le
  have u : 0 < U m t := mul_pos hm c
  have k : U m t / A m t < V m t / B m t := by
    rw [div_lt_div_iff₀ a' b]
    have h1 : 2*m*t ≤ V m t - U m t := by unfold V U; linarith
    have h2 : U m t * (B m t-A m t) < 4*m*t := by
      have e : (1-t)*(1+m) < 2 := by nlinarith [mul_pos hm ht]
      unfold A B U
      linarith [mul_lt_mul_of_pos_left e (mul_pos hm ht)]
    linarith [mul_le_mul h1 a (by norm_num) (by linarith [mul_pos hm ht])]
  have k2 : (U m t/A m t)^2 * J p (A m t) < (V m t/B m t)^2 * J p (B m t) := by
    have j := jp hp a'
    have q := Jinc hp a' (ab hm ht)
    exact (mul_lt_mul_of_pos_right (show (U m t/A m t)^2 < (V m t/B m t)^2 by gcongr) j).trans_le
      (mul_le_mul_of_nonneg_left q (sq_nonneg _))
  have k3 : m^2/(V m t)^2 < 1/(1-t)^2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    have h : m*(1-t) < V m t := by unfold V; linarith [mul_pos hm ht]
    gcongr
  have k1 := mul_neg_of_pos_of_neg hm (sub_neg.mpr (Ldec hp a' (ab hm ht)))
  unfold H
  linarith only [k1,k2,k3]

lemma edgeSlope (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) {x y : ℝ}
    (hx : 0 < x) (h : x < y) (hy : y < 1) : G p m y < G p m x := by
  obtain ⟨c,hc,hd,e⟩ := sec (f:=G p m) (g:=H p m)
    (fun _ => dG hp hm (by linarith)) hx.le h hy
  apply sub_neg.mp
  rw [e]
  exact mul_neg_of_neg_of_pos (negH hp hm hm' (hx.trans hc) (hd.trans hy)) (sub_pos.mpr h)

lemma vertexSlope (hp : 0 < p) (ht : 0 < t) (ht' : t < 1) : 0 < G p 3 t := by
  have c := sub_pos.mpr ht'
  have a := ap (by norm_num : (0:ℝ)<3) le_rfl ht'
  have b := bp (by norm_num : (0:ℝ)<3) ht.le
  have d := vp (by norm_num : (0:ℝ)<3) ht.le
  have h1 : U 3 t*(3/A 3 t) = 3/(1-t) := by
    field_simp
    unfold U A
    ring
  have h2 : 1 ≤ V 3 t*(3/B 3 t) := by
    rw [← mul_div_assoc, le_div_iff₀ b]
    unfold V B
    nlinarith
  have h3 : 1 < 1/(1-t) := (lt_div_iff₀ c).2 (by linarith)
  have h4 : 3/V 3 t < 3 := (div_lt_iff₀ d).2 (by unfold V; linarith)
  have h5 : 0 < U 3 t*(p^2/(1+p*√(A 3 t))) := by unfold U; positivity
  have h6 : 0 < V 3 t*(p^2/(1+p*√(B 3 t))) := by positivity
  unfold G L
  rw [mul_add,mul_add,h1,show (3:ℝ)/(1-t) = 3*(1/(1-t)) by ring]
  linarith only [h2,h3,h4,h5,h6]


lemma vertex (hp : 0 < p) (h : Root p 3 t) : False := by
  obtain ⟨ht,ht',e⟩ := h
  have h3 : (0:ℝ)<3 := by norm_num
  obtain ⟨c,hc,hd,eq⟩ := sec (f:=F p 3) (g:=G p 3)
    (fun _ => dF hp h3 le_rfl) le_rfl ht ht'
  rw [(Fsign hp h3 le_rfl ht.le ht').1.mpr e,Fzero,sub_zero,sub_zero] at eq
  exact (mul_pos (vertexSlope hp hc (hd.trans ht')) ht).ne eq

lemma atRoot (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) (h : Root p m t) :
    G p m t < 0 := by
  obtain ⟨ht,ht',e⟩ := h
  have m3 : m ≤ 3 := by linarith
  obtain ⟨c,hc,hd,eq⟩ := sec (f:=F p m) (g:=G p m)
    (fun _ => dF hp hm m3) le_rfl ht ht'
  rw [(Fsign hp hm m3 ht.le ht').1.mpr e,Fzero,sub_zero,sub_zero] at eq
  exact (edgeSlope hp hm hm' hc hd ht').trans_eq
    ((mul_eq_zero.mp eq.symm).resolve_right ht.ne')

lemma lastRoot (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) {s : ℝ}
    (h : Root p m t) (k : Root p m s) : s ≤ t := by
  by_contra! lt
  have m3 : m ≤ 3 := by linarith
  obtain ⟨c,hc,hd,eq⟩ := sec (f:=F p m) (g:=G p m)
    (fun _ => dF hp hm m3) h.1.le lt k.2.1
  have n := (edgeSlope hp hm hm' h.1 hc (hd.trans k.2.1)).trans (atRoot hp hm hm' h)
  rw [(Fsign hp hm m3 k.1.le k.2.1).1.mpr k.2.2,
    (Fsign hp hm m3 h.1.le h.2.1).1.mpr h.2.2,sub_self] at eq
  exact (mul_neg_of_neg_of_pos n (sub_pos.mpr lt)).ne' eq

lemma existsRoot (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) : ∃! t, Root p m t := by
  have m3 : m ≤ 3 := by linarith
  have pos : 0 < G p m 0 := by
    have eq : G p m 0 = (1+m)*(p^2/(1+p*√3)) := by
      simp only [G,U,V,L,A,B]
      ring
    rw [eq]
    positivity
  have near := ((dG hp hm m3 (le_refl 0) zero_lt_one).continuousAt.eventually
    (lt_mem_nhds pos)).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (show {s : ℝ | 0 < G p m s} ∈ 𝓝[>] (0:ℝ) from near)
  obtain ⟨a,ha,hb'⟩ := exists_between (show (0:ℝ) < min b 1 from lt_min hb zero_lt_one)
  have ha' := (lt_min_iff.mp hb').2
  obtain ⟨c,hc,hd,e⟩ := sec (f:=F p m) (g:=G p m)
    (fun _ => dF hp hm m3) le_rfl ha ha'
  rw [Fzero,sub_zero,sub_zero] at e
  have z : 0 < Z p m a := by
    apply (Fsign hp hm m3 ha.le ha').2.mp
    rw [e]
    exact mul_pos (sub ⟨hc,hd.trans (lt_min_iff.mp hb').1⟩) ha
  have n : Z p m 1 < 0 := by
    unfold Z
    rw [sub_self,zero_mul,zero_sub]
    exact neg_neg_of_pos (mul_pos (vp hm zero_le_one) (wp hp (bp hm zero_le_one)))
  have cont : ContinuousOn (Z p m) (Set.Icc a 1) := by
    intro x hx
    have ha0 : 0 < A m x := by
      unfold A
      linarith [mul_nonneg hm.le (sq_nonneg (1-x))]
    have hb0 := bp hm (ha.le.trans hx.1)
    have ca := ((dW hp ha0).comp x (dA m x)).continuousAt
    have cb := ((dW hp hb0).comp x (dB m x)).continuousAt
    exact ((((hasDerivAt_id' x).const_sub 1).continuousAt.mul ca).sub
      ((dV m x).continuousAt.mul cb)).continuousWithinAt
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' ha'.le cont
    (show (0:ℝ) ∈ Set.Icc (Z p m 1) (Z p m a) from ⟨n.le,z.le⟩)
  have h : Root p m r := ⟨ha.trans_le hr.1,hr.2.lt_of_ne (fun eq => n.ne (eq ▸ er)),er⟩
  exact ⟨r,h,fun _ k => le_antisymm (lastRoot hp hm hm' h k) (lastRoot hp hm hm' k h)⟩
end Yukawa
namespace Yukawa

/-! ## The potential, derivatives along lines and the two-level reduction -/
abbrev I := Fin 4
abbrev X := I → ℝ
abbrev P := Equiv.Perm I

def tot (x : X) := ∑ i, x i
def dot (x y : X) := ∑ i, x i * y i
def D (x : X) (i : I) := 4*(1+dot x x-2*x i)
def pot (p : ℝ) (x : X) := ∑ i, K p (D x i)
def line (x y : X) (s : ℝ) : X := fun i => x i+s*y i
def ok (x : X) := ∀ i, 0 < D x i
def Critical (p : ℝ) (x : X) :=
  tot x = 1 ∧ ok x ∧ ∀ y, tot y = 0 →
    HasDerivAt (fun s => pot p (line x y s)) 0 0
def mass (p : ℝ) (x : X) := ∑ i, W p (D x i)
def force (p : ℝ) (x : X) (i : I) := W p (D x i) - mass p x * x i
def first (p : ℝ) (x y : X) (s : ℝ) :=
  ∑ i, -4 * W p (D (line x y s) i) * (dot x y - y i + s * dot y y)
def second (p : ℝ) (x y : X) :=
  ∑ i, (16*Q p (D x i)*(dot x y-y i)^2 - 4*W p (D x i)*dot y y)
def hess (p : ℝ) (x y : X) :=
  deriv (deriv (fun s => pot p (line x y s))) 0

variable {p : ℝ} {x : X}
@[simp] lemma line0 (x y : X) : line x y 0 = x := by ext; simp [line]

lemma dDist (x y : X) (i : I) (s : ℝ) :
    HasDerivAt (fun t => D (line x y t) i) (8*(dot x y-y i+s*dot y y)) s := by
  have eq : (fun t => D (line x y t) i) =
      (fun t => D x i + t*(8*(dot x y-y i)) + t^2*(4*dot y y)) := by
    funext t
    have e : dot (line x y t) (line x y t) = dot x x + 2*t*dot x y + t^2*dot y y := by
      unfold dot line
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    unfold D
    rw [e]
    unfold line
    ring
  rw [eq]
  have d := hasDerivAt_id' s
  apply (((d.mul_const (8*(dot x y-y i))).const_add (D x i)).add
    ((d.pow 2).mul_const (4*dot y y))).congr_deriv
  ring

lemma firstDer (p : ℝ) (x y : X) {s : ℝ} (hs : ok (line x y s)) :
    HasDerivAt (fun t => pot p (line x y t)) (first p x y s) s := by
  unfold pot first
  apply HasDerivAt.sum
  intro i _
  apply ((dK p (hs i)).comp s (dDist x y i s)).congr_deriv
  ring

lemma secondDer (hp : 0 < p) (ho : ok x) (y : X) :
    hess p x y = second p x y := by
  have h : ∀ᶠ s in 𝓝 (0:ℝ), ok (line x y s) := by
    unfold ok
    apply eventually_all.mpr
    intro i
    exact (dDist x y i 0).continuousAt.eventually (lt_mem_nhds (by simpa using ho i))
  have he : deriv (fun s => pot p (line x y s)) =ᶠ[𝓝 0] first p x y :=
    h.mono fun _ hs => (firstDer p x y hs).deriv
  unfold hess
  rw [he.deriv_eq]
  apply HasDerivAt.deriv
  unfold first second
  apply HasDerivAt.sum
  intro i _
  have d := (dW hp (show 0 < D (line x y 0) i by simpa using ho i)).comp 0 (dDist x y i 0)
  apply ((d.const_mul (-4)).mul (((hasDerivAt_id' (0:ℝ)).mul_const (dot y y)).const_add
    (dot x y-y i))).congr_deriv
  simp only [Function.comp_apply,line0]
  ring

lemma firstForce (p : ℝ) (x y : X) : first p x y 0 = 4*dot (force p x) y := by
  simp only [first,force,dot,zero_mul,add_zero,line0,mul_sub,sub_mul,sum_sub_distrib,
    mul_assoc, ← sum_mul, ← mul_sum]
  unfold mass
  ring

lemma criterion (p : ℝ) (x : X) : Critical p x ↔
    tot x = 1 ∧ ok x ∧ ∀ i, W p (D x i) = mass p x * x i := by
  refine and_congr_right fun ht => and_congr_right fun ho => ?_
  have d (y : X) := firstDer p x y (s:=0) (by simpa using ho)
  constructor
  · intro h
    have eq (i j : I) : force p x i = force p x j := by
      let y : X := fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)
      have u := (d y).unique (h y (by simp [tot,y,sum_sub_distrib]))
      rw [firstForce] at u
      simp [dot,y,mul_sub,sum_sub_distrib] at u
      linarith only [u]
    intro i
    have hf : (∑ j, force p x j) = 0 := by
      unfold force
      rw [sum_sub_distrib, ← mul_sum, show ∑ j, x j = 1 from ht, mul_one]
      exact sub_self _
    simp only [fun j => eq j i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hf
    apply sub_eq_zero.mp
    change force p x i = 0
    norm_num at hf
    exact hf
  · intro h y _
    apply (d y).congr_deriv
    rw [firstForce]
    simp [force,dot,h]

lemma sep (hp : 0 < p) (hc : Critical p x) {i j : I} (h : x j < x i) :
    4 * Q p (D x j) < mass p x ∧ mass p x < 4 * Q p (D x i) := by
  obtain ⟨_,ho,hw⟩ := (criterion p x).mp hc
  apply squeezeQ hp (ho i) (by unfold D; linarith)
  rw [hw,hw]
  unfold D
  ring

lemma two (hp : 0 < p) (hc : Critical p x) {i j k : I}
    (h : x j < x i) (g : x k < x j) : False :=
  not_lt_of_ge (sep hp hc g).2.le (sep hp hc h).1


lemma totPerm (x : X) (e : P) : tot (x ∘ e) = tot x := Equiv.sum_comp e x

lemma distPerm (x : X) (e : P) (i : I) : D (x ∘ e) i = D x (e i) := by
  have h : dot (x ∘ e) (x ∘ e) = dot x x := Equiv.sum_comp e (fun j => x j * x j)
  simp [D,h]

lemma permCrit (e : P) (h : Critical p x) : Critical p (x ∘ e) := by
  obtain ⟨ht,ho,hw⟩ := (criterion p x).mp h
  apply (criterion _ _).mpr
  have hm : mass p (x ∘ e) = mass p x := by
    simp only [mass,distPerm]
    exact Equiv.sum_comp e (fun i => W p (D x i))
  rw [totPerm,hm]
  exact ⟨ht,fun i => by rw [distPerm]; exact ho _,fun i => by rw [distPerm]; exact hw _⟩

lemma permHess (p : ℝ) (x y : X) (e : P) :
    hess p (x ∘ e) (y ∘ e) = hess p x y := by
  have eq : (fun s => pot p (line (x ∘ e) (y ∘ e) s)) = (fun s => pot p (line x y s)) := by
    funext s
    change pot p (line x y s ∘ e) = _
    simp only [pot,distPerm]
    exact Equiv.sum_comp e (fun i => K p (D (line x y s) i))
  unfold hess
  rw [eq]

lemma coord_pos (hp : 0 < p) (h : Critical p x) (i : I) : 0 < x i := by
  obtain ⟨_,ho,hw⟩ := (criterion p x).mp h
  have a := wp hp (ho i)
  rw [hw] at a
  have b : 0 < mass p x := sum_pos (fun j _ => wp hp (ho j)) univ_nonempty
  exact pos_of_mul_pos_right a b.le
end Yukawa
namespace Yukawa

/-! ## The correspondence with subsets and the permutation orbits -/
abbrev Mask := Finset I
def top (x : X) : Mask := univ.filter fun i => 1/4 < x i
def hi (m t : ℝ) := V m t / 4
def lo (t : ℝ) := (1-t)/4
def ray (S : Mask) (m t : ℝ) : X := fun i => if i ∈ S then hi m t else lo t
def ctr : X := fun _ => 1/4
def Bal (S : Mask) (m : ℝ) := (S.card:ℝ)*(1+m)=4

variable {p m t : ℝ} {x : X} {S : Mask}
lemma sumBlocks (S : Mask) (a b : ℝ) (f : X)
    (h : ∀ i, f i = if i ∈ S then a else b) :
    tot f = S.card*a + (4-(S.card:ℝ))*b := by
  have e (i : I) : f i = (if i ∈ S then a-b else 0)+b := by
    rw [h]
    split <;> ring
  have d : univ.filter (fun i => i ∈ S) = S := by ext; simp
  simp only [tot,e,sum_add_distrib,← sum_filter,d,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,Nat.cast_ofNat]
  ring

lemma tagRay (S : Mask) (hm : 0 < m) (ht : 0 < t) : top (ray S m t) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [top,ray,h,hi,lo,V] <;> linarith [mul_pos hm ht]

lemma rayTot (hs : Bal S m) (t : ℝ) : tot (ray S m t) = 1 := by
  rw [sumBlocks S (hi m t) (lo t) (ray S m t) (fun _ => rfl)]
  unfold hi V lo
  unfold Bal at hs
  linear_combination t/4 * hs

lemma dRay (hs : Bal S m) (t : ℝ) (i : I) :
    D (ray S m t) i = if i ∈ S then A m t else B m t := by
  have h : dot (ray S m t) (ray S m t) = (1+m*t^2)/4 := by
    change tot (fun j => ray S m t j * ray S m t j) = _
    rw [sumBlocks S ((hi m t)^2) ((lo t)^2) _ (by
      intro j
      unfold ray
      split <;> ring)]
    unfold hi V lo
    unfold Bal at hs
    linear_combination (2*t+(m-1)*t^2)/16 * hs
  unfold D
  rw [h]
  unfold ray A B hi lo V
  split <;> ring

lemma center (p : ℝ) : Critical p ctr := by
  have h (i : I) : D ctr i = 3 := by norm_num [D,dot,ctr,Fin.sum_univ_succ]
  apply (criterion _ _).mpr
  refine ⟨by norm_num [tot,ctr,Fin.sum_univ_succ],fun i => by rw [h]; norm_num,?_⟩
  intro i
  simp only [mass,h,ctr,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

lemma fromRoot (hs : Bal S m) (hm : 0 < m) (hm' : m ≤ 1) (h : Root p m t) :
    Critical p (ray S m t) := by
  obtain ⟨ht,ht',hz⟩ := h
  apply (criterion _ _).mpr
  refine ⟨rayTot hs t,fun i => ?_,fun i => ?_⟩
  · rw [dRay hs]
    split
    · exact ap hm (by linarith) ht'
    · exact bp hm ht.le
  · have e : mass p (ray S m t) = S.card * W p (A m t) + (4-(S.card:ℝ))*W p (B m t) := by
      apply sumBlocks S
      intro j
      rw [dRay hs]
      split <;> rfl
    rw [e,dRay hs]
    unfold Bal at hs
    unfold Z V at hz
    unfold ray hi lo V
    split
    · linear_combination ((4-(S.card:ℝ))/4)*hz - (t*W p (A m t)/4)*hs
    · linear_combination -((S.card:ℝ)/4)*hz - (t*W p (B m t)/4)*hs


lemma toRoot (hs : Bal S m) (ht : 0 < t) (ht' : t < 1) {i j : I}
    (hi' : i ∈ S) (hj : j ∉ S) (h : Critical p (ray S m t)) :
    Root p m t := by
  have hw := ((criterion _ _).mp h).2.2
  have a := hw i
  have b := hw j
  rw [dRay hs,if_pos hi',show ray S m t i = hi m t from if_pos hi'] at a
  rw [dRay hs,if_neg hj,show ray S m t j = lo t from if_neg hj] at b
  refine ⟨ht,ht',?_⟩
  unfold Z
  rw [a,b]
  unfold hi lo
  ring

lemma makeRay (hs : Bal S m) (ht : 0 < t) (ht' : t < 1)
    {i j : I} (hi' : i ∈ S) (hj : j ∉ S)
    (h : Critical p x) (f : ∀ k, x k = if k ∈ S then x i else lo t) :
    x = ray S m t ∧ Root p m t := by
  have hh : x i = hi m t := by
    have a := h.1
    rw [sumBlocks S _ _ _ f] at a
    have b := rayTot hs t
    rw [sumBlocks S (hi m t) (lo t) (ray S m t) (fun _ => rfl)] at b
    have hn : (S.card:ℝ) ≠ 0 := by intro e; unfold Bal at hs; rw [e,zero_mul] at hs; norm_num at hs
    apply mul_left_cancel₀ hn
    linarith
  have eq : x = ray S m t := by funext k; rw [f k,hh]; rfl
  exact ⟨eq,toRoot hs ht ht' hi' hj (eq ▸ h)⟩


def Cases (p : ℝ) (x : X) :=
  x = ctr ∨
  (∃ t, Root p 1 t ∧ (top x).card = 2 ∧ x = ray (top x) 1 t) ∨
  (∃ t, Root p (1/3) t ∧ (top x).card = 3 ∧ x = ray (top x) (1/3) t)

lemma bal1 (h : S.card = 1) : Bal S 3 := by norm_num [Bal,h]
lemma bal2 (h : S.card = 2) : Bal S 1 := by norm_num [Bal,h]
lemma bal3 (h : S.card = 3) : Bal S (1/3) := by norm_num [Bal,h]

lemma classify (hp : 0 < p) : Critical p x ↔ Cases p x := by
  constructor
  · intro h
    obtain ⟨i,_,hmax⟩ := exists_max_image (univ : Mask) x univ_nonempty
    obtain ⟨j,_,hmin⟩ := exists_min_image (univ : Mask) x univ_nonempty
    have ub (k : I) := hmax k (mem_univ k)
    have lb (k : I) := hmin k (mem_univ k)
    have hx := h.1
    rcases (lb i).eq_or_lt with eq | lt
    · left
      have e (k : I) : x k = x i := le_antisymm (ub k) (eq ▸ lb k)
      have s : tot x = 4*x i := by
        simp only [tot,e,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
      funext k
      rw [e]
      unfold ctr
      linarith
    have a : 1/4 < x i := by
      have u : tot x < ∑ _k : I, x i :=
        sum_lt_sum (fun k _ => ub k) ⟨j,mem_univ _,lt⟩
      norm_num [hx] at u
      linarith
    have b : x j < 1/4 := by
      have u : (∑ _k : I, x j) < tot x :=
        sum_lt_sum (fun k _ => lb k) ⟨i,mem_univ _,lt⟩
      norm_num [hx] at u
      linarith
    have ii : i ∈ top x := mem_filter.mpr ⟨mem_univ _,a⟩
    have jj : j ∉ top x := fun w => not_lt_of_ge b.le (mem_filter.mp w).2
    let s := 1-4*x j
    have hs : 0 < s := by unfold s; linarith
    have hs' : s < 1 := by unfold s; linarith [coord_pos hp h j]
    have f (k : I) : x k = if k ∈ top x then x i else lo s := by
      split
      · next hk =>
          have e := (mem_filter.mp hk).2
          exact (ub k).eq_or_lt.resolve_right fun q => two hp h q (b.trans e)
      · next hk =>
          have e : x k ≤ 1/4 := le_of_not_gt (fun w => hk (mem_filter.mpr ⟨mem_univ _,w⟩))
          have r := (lb k).eq_or_lt.resolve_right fun q => two hp h (e.trans_lt a) q
          unfold lo s
          linarith
    have low := card_pos.mpr (show (top x).Nonempty from ⟨_,ii⟩)
    have high : (top x).card < 4 := by
      have u := card_lt_card (show top x ⊂ univ from
        ⟨subset_univ _,fun sub => jj (sub (mem_univ _))⟩)
      simpa using u
    have c : (top x).card = 1 ∨ (top x).card = 2 ∨ (top x).card = 3 := by omega
    rcases c with c|c|c
    · exact (vertex hp (makeRay (bal1 c) hs hs' ii jj h f).2).elim
    · obtain ⟨e,r⟩ := makeRay (bal2 c) hs hs' ii jj h f
      exact Or.inr (Or.inl ⟨s,r,c,e⟩)
    · obtain ⟨e,r⟩ := makeRay (bal3 c) hs hs' ii jj h f
      exact Or.inr (Or.inr ⟨s,r,c,e⟩)
  · rintro (e|⟨s,r,c,e⟩|⟨s,r,c,e⟩)
    · rw [e]; exact center _
    · exact e.symm ▸ fromRoot (bal2 c) (by norm_num) le_rfl r
    · exact e.symm ▸ fromRoot (bal3 c) (by norm_num) (by norm_num) r


def labels : Finset Mask :=
  (univ : Mask).powerset.filter fun S => S = ∅ ∨ S.card = 2 ∨ S.card = 3

lemma memLabels : S ∈ labels ↔ S = ∅ ∨ S.card = 2 ∨ S.card = 3 := by
  simp [labels]

lemma topCtr : top ctr = ∅ := by ext; simp [top,ctr]

lemma tagCases (hp : 0 < p) (h : Critical p x) : top x ∈ labels := by
  rw [memLabels]
  rcases (classify hp).mp h with e|⟨_,_,c,_⟩|⟨_,_,c,_⟩
  · exact Or.inl (e ▸ topCtr)
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)

lemma uniqueTag (hp : 0 < p) {y : X} (hx : Critical p x) (hy : Critical p y)
    (e : top x = top y) : x = y := by
  have he := congrArg Finset.card e
  rcases (classify hp).mp hx with a|⟨s,r,c,a⟩|⟨s,r,c,a⟩ <;>
    rcases (classify hp).mp hy with b|⟨t,q,d,b⟩|⟨t,q,d,b⟩
  · exact a.trans b.symm
  · rw [a,topCtr,card_empty,d] at he; contradiction
  · rw [a,topCtr,card_empty,d] at he; contradiction
  · rw [b,topCtr,card_empty,c] at he; contradiction
  · have st := (existsRoot hp (by norm_num : (0:ℝ)<1) le_rfl).unique r q
    exact a.trans (by rw [e,st]; exact b.symm)
  · omega
  · rw [b,topCtr,card_empty,c] at he; contradiction
  · omega
  · have st := (existsRoot hp (by norm_num : (0:ℝ)<1/3) (by norm_num)).unique r q
    exact a.trans (by rw [e,st]; exact b.symm)

lemma covers (hp : 0 < p) (h : S ∈ labels) : ∃ x, Critical p x ∧ top x = S := by
  rcases memLabels.mp h with e|e|e
  · exact ⟨ctr,center _,topCtr.trans e.symm⟩
  · obtain ⟨t,r,_⟩ := existsRoot hp (by norm_num : (0:ℝ)<1) le_rfl
    exact ⟨_,fromRoot (bal2 e) (by norm_num) le_rfl r,tagRay _ (by norm_num) r.1⟩
  · obtain ⟨t,r,_⟩ := existsRoot hp (by norm_num : (0:ℝ)<1/3) (by norm_num)
    exact ⟨_,fromRoot (bal3 e) (by norm_num) (by norm_num) r,tagRay _ (by norm_num) r.1⟩

theorem count (hp : 0 < p) : {x | Critical p x}.ncard = 11 := by
  have c : labels.card = 11 := by decide
  rw [← c,← Set.ncard_coe_Finset]
  exact Set.ncard_congr (fun x _ => top x) (fun _ h => tagCases hp h)
    (fun _ _ a b => uniqueTag hp a b) (fun _ h => by
      obtain ⟨x,hx,e⟩ := covers hp h
      exact ⟨x,hx,e⟩)

lemma rearrange {T : Mask} (h : S.card = T.card) :
    ∃ e : P, ∀ i, e i ∈ S ↔ i ∈ T := by
  let a : {i // i ∈ T} ≃ {i // i ∈ S} := Finset.equivOfCardEq h.symm
  let b : {i // i ∉ T} ≃ {i // i ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,h])
  refine ⟨Equiv.subtypeCongr a b,fun i => ?_⟩
  by_cases hi' : i ∈ T
  · simp [Equiv.subtypeCongr,hi']
  · simpa [Equiv.subtypeCongr,hi'] using (b ⟨i,hi'⟩).property

theorem orbit (hp : 0 < p) {y : X} (hx : Critical p x) (hy : Critical p y) :
    (∃ e : P, x ∘ e = y) ↔ (top x).card = (top y).card := by
  constructor
  · rintro ⟨e,rfl⟩
    exact (card_bij (s:=top (x ∘ e)) (t:=top x) (fun i _ => e i)
      (by simp [top]) (fun _ _ _ _ h => e.injective h)
      (fun i hi' => ⟨e.symm i,by simpa [top] using hi',e.apply_symm_apply _⟩)).symm
  · intro c
    obtain ⟨e,h⟩ := rearrange c
    refine ⟨e,uniqueTag hp (permCrit e hx) hy ?_⟩
    ext i
    simpa [top] using h i
end Yukawa
namespace Yukawa

/-! ## Diagonalization on the entire tangent space -/
def lin (a b c : X) (r s u : ℝ) : X := fun i => r*a i + s*b i + u*c i
def Frame (a b c : X) :=
  (∀ y, tot y = 0 ↔ ∃ r s u, y = lin a b c r s u) ∧
  ∀ r s u, lin a b c r s u = 0 → r = 0 ∧ s = 0 ∧ u = 0

def Index (p : ℝ) (x : X) (n : ℕ) :=
  ∃ (a b c : X) (l j k : ℝ), Frame a b c ∧
    (∀ r s u, hess p x (lin a b c r s u) = l*r^2 + j*s^2 + k*u^2) ∧
    0 < l ∧ ((n = 0 ∧ 0 < j ∧ 0 < k) ∨
      (n = 1 ∧ 0 < j ∧ k < 0) ∨ (n = 2 ∧ j < 0 ∧ k < 0))

variable {p m t : ℝ} {x : X}
lemma permIdx (e : P) {n : ℕ} (h : Index p x n) : Index p (x ∘ e) n := by
  obtain ⟨a,b,c,l,j,k,⟨f,g⟩,q,sg⟩ := h
  refine ⟨a ∘ e,b ∘ e,c ∘ e,l,j,k,⟨?_,?_⟩,?_,sg⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨r,s,u,v⟩ := (f (y ∘ e.symm)).mp ((totPerm y e.symm).trans hy)
      refine ⟨r,s,u,?_⟩
      ext i
      simpa [lin] using congrFun v (e i)
    · rintro ⟨r,s,u,rfl⟩
      exact (totPerm (lin a b c r s u) e).trans ((f _).mpr ⟨_,_,_,rfl⟩)
  · intro r s u hv
    apply g
    ext i
    simpa [lin] using congrFun hv (e.symm i)
  · intro r s u
    exact (permHess _ _ (lin a b c r s u) e).trans (q r s u)

@[simp] lemma vecTwo (a b c d : ℝ) : (![a,b,c,d] : X) 2 = c := rfl
@[simp] lemma vecThree (a b c d : ℝ) : (![a,b,c,d] : X) 3 = d := rfl

def a1 : X := ![1,-1,0,0]
def a2 : X := ![0,0,1,-1]
def a3 : X := ![1,1,-1,-1]
def b2 : X := ![1,1,-2,0]
def b3 : X := ![1,1,1,-3]

lemma edgeFrame : Frame a1 a2 a3 := by
  constructor
  · intro y
    constructor
    · intro h
      refine ⟨(y 0-y 1)/2,(y 2-y 3)/2,(y 0+y 1)/2,?_⟩
      simp [tot, Fin.sum_univ_succ] at h
      funext i
      fin_cases i <;> norm_num [lin,a1,a2,a3] <;> linarith!
    · rintro ⟨r,s,u,rfl⟩
      simp [tot,Fin.sum_univ_succ,lin,a1,a2,a3]
      ring
  · intro r s u h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    norm_num [lin,a1,a2,a3] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩

lemma faceFrame : Frame a1 b2 b3 := by
  constructor
  · intro y
    constructor
    · intro h
      refine ⟨(y 0-y 1)/2,(y 0+y 1-2*y 2)/6,-y 3/3,?_⟩
      simp [tot, Fin.sum_univ_succ] at h
      funext i
      fin_cases i <;> norm_num [lin,a1,b2,b3] <;> linarith!
    · rintro ⟨r,s,u,rfl⟩
      simp [tot,Fin.sum_univ_succ,lin,a1,b2,b3]
      ring
  · intro r s u h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    norm_num [lin,a1,b2,b3] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩

def axial (p m t : ℝ) :=
  Q p (A m t)*(1-t)^2 + Q p (B m t)*(V m t)^2/m - W p (A m t)/m - W p (B m t)

lemma axialNeg (hp : 0 < p) (hm : 0 < m) (hm' : m ≤ 1) (h : Root p m t) :
    axial p m t < 0 := by
  have a := wp hp (ap hm (by linarith) h.2.1)
  have c := sub_pos.mpr h.2.1
  have v := vp hm h.1.le
  have hz := sub_eq_zero.mp h.2.2
  have eq : axial p m t = (1-t)*W p (A m t)*G p m t/m := by
    unfold axial G U Q
    change (1-t)*W p (A m t) = V m t*W p (B m t) at hz
    rw [show W p (B m t) = (1-t)*W p (A m t)/V m t from
      (eq_div_iff v.ne').mpr ((mul_comm _ _).trans hz.symm)]
    field_simp
    ring
  rw [eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos c a) (atRoot hp hm hm' h)) hm


def E : Mask := {0,1}
def T : Mask := {0,1,2}
@[simp] lemma e0 : (0 : I) ∈ E := by decide
@[simp] lemma e1 : (1 : I) ∈ E := by decide
@[simp] lemma e2 : (2 : I) ∉ E := by decide
@[simp] lemma e3 : (3 : I) ∉ E := by decide
@[simp] lemma t0 : (0 : I) ∈ T := by decide
@[simp] lemma t1 : (1 : I) ∈ T := by decide
@[simp] lemma t2 : (2 : I) ∈ T := by decide
@[simp] lemma t3 : (3 : I) ∉ T := by decide
lemma cE : E.card = 2 := by decide
lemma cT : T.card = 3 := by decide

set_option maxHeartbeats 800000 in
lemma edgeIdx (hp : 0 < p) (h : Root p 1 t) : Index p (ray E 1 t) 2 := by
  have hc := fromRoot (bal2 cE) (by norm_num) le_rfl h
  have d := dRay (bal2 cE) t
  have ht := h.1
  have lt : ray E 1 t 2 < ray E 1 t 0 := by
    norm_num [ray,hi,lo,V]
    linarith
  obtain ⟨n,w⟩ := sep hp hc lt
  rw [d,if_neg (by decide : (2:I) ∉ E)] at n
  rw [d,if_pos (by decide : (0:I) ∈ E)] at w
  let M := mass p (ray E 1 t)
  refine ⟨a1,a2,a3,8*(4*Q p (A 1 t)-M),8*(4*Q p (B 1 t)-M),
    32*axial p 1 t,edgeFrame,?_,mul_pos (by norm_num) (sub_pos.mpr w),
    Or.inr (Or.inr ⟨rfl,mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr n),
      mul_neg_of_pos_of_neg (by norm_num) (axialNeg hp (by norm_num) le_rfl h)⟩)⟩
  intro r s u
  rw [secondDer hp hc.2.1]
  simp only [second,M,mass,Fin.sum_univ_four,d,dot]
  norm_num [ray,hi,lo,V,lin,a1,a2,a3,axial]
  ring

set_option maxHeartbeats 800000 in
lemma faceIdx (hp : 0 < p) (h : Root p (1/3) t) : Index p (ray T (1/3) t) 1 := by
  have hc := fromRoot (bal3 cT) (by norm_num) (by norm_num) h
  have d := dRay (bal3 cT) t
  have ht := h.1
  have lt : ray T (1/3) t 3 < ray T (1/3) t 0 := by
    norm_num [ray,hi,lo,V]
    linarith
  have w := (sep hp hc lt).2
  rw [d,if_pos (by decide : (0:I) ∈ T)] at w
  let M := mass p (ray T (1/3) t)
  refine ⟨a1,b2,b3,8*(4*Q p (A (1/3) t)-M),24*(4*Q p (A (1/3) t)-M),
    48*axial p (1/3) t,faceFrame,?_,mul_pos (by norm_num) (sub_pos.mpr w),
    Or.inr (Or.inl ⟨rfl,mul_pos (by norm_num) (sub_pos.mpr w),
      mul_neg_of_pos_of_neg (by norm_num) (axialNeg hp (by norm_num) (by norm_num) h)⟩)⟩
  intro r s u
  rw [secondDer hp hc.2.1]
  simp only [second,M,mass,Fin.sum_univ_four,d,dot]
  norm_num [ray,hi,lo,V,lin,a1,b2,b3,axial]
  ring

lemma ctrIdx (hp : 0 < p) : Index p ctr 0 := by
  have a : 0 < Q p 3-W p 3 := by
    unfold Q L
    have e : (3:ℝ)/3 = 1 := by norm_num
    rw [e,mul_add,mul_one,add_sub_cancel_left]
    exact mul_pos (wp hp (by norm_num)) (by positivity)
  let k := Q p 3 - W p 3
  refine ⟨a1,a2,a3,32*k,32*k,64*k,edgeFrame,?_,mul_pos (by norm_num) a,
    Or.inl ⟨rfl,mul_pos (by norm_num) a,mul_pos (by norm_num) a⟩⟩
  intro r s u
  rw [secondDer hp (center p).2.1]
  have d (i : I) : D ctr i = 3 := by norm_num [D,dot,ctr,Fin.sum_univ_four]
  simp only [second,d,Fin.sum_univ_four,dot]
  norm_num [k,ctr,lin,a1,a2,a3]
  ring


lemma rayIdx {S R : Mask} {n : ℕ} (hc : S.card = R.card)
    (h : Index p (ray S m t) n) : Index p (ray R m t) n := by
  obtain ⟨e,he⟩ := rearrange hc
  have eq : ray S m t ∘ e = ray R m t := by funext i; simp [ray,he]
  rw [← eq]
  exact permIdx e h

def number (x : X) := if top x = ∅ then 0 else 4 - (top x).card

lemma indexAll (hp : 0 < p) (h : Critical p x) : Index p x (number x) := by
  rcases (classify hp).mp h with e|⟨s,r,c,e⟩|⟨s,r,c,e⟩
  · rw [e,number,topCtr,if_pos rfl]
    exact ctrIdx hp
  · have ne : top x ≠ ∅ := by intro z; rw [z,card_empty] at c; contradiction
    rw [number,if_neg ne,c]
    apply (congrArg (fun y => Index p y 2) e).mpr
    exact rayIdx (cE.trans c.symm) (edgeIdx hp r)
  · have ne : top x ≠ ∅ := by intro z; rw [z,card_empty] at c; contradiction
    rw [number,if_neg ne,c]
    apply (congrArg (fun y => Index p y 1) e).mpr
    exact rayIdx (cT.trans c.symm) (faceIdx hp r)

def orbitKey (x : X) := (top x).card

lemma orbitKeys (hp : 0 < p) :
    (orbitKey '' {x | Critical p x}).ncard = 3 := by
  have e : orbitKey '' {x | Critical p x} = (↑(labels.image Finset.card) : Set ℕ) := by
    ext n
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_image.mpr ⟨_,tagCases hp hx,rfl⟩
    · intro h
      obtain ⟨S,hs,rfl⟩ := mem_image.mp (show n ∈ labels.image Finset.card from h)
      obtain ⟨x,hx,eq⟩ := covers hp hs
      exact ⟨x,hx,congrArg Finset.card eq⟩
  rw [e,Set.ncard_coe_Finset]
  decide

def stratum (p : ℝ) (n : ℕ) := {x | Critical p x ∧ orbitKey x = n}

lemma stratumCard (hp : 0 < p) (n : ℕ) :
    (stratum p n).ncard = (labels.filter (fun S => S.card = n)).card := by
  rw [← Set.ncard_coe_Finset]
  refine Set.ncard_congr (fun x _ => top x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨tagCases hp hx.1,hx.2⟩
  · intro x y hx hy
    exact uniqueTag hp hx.1 hy.1
  · intro S h
    obtain ⟨hs,hn⟩ := mem_filter.mp (show S ∈ labels.filter (fun T => T.card = n) from h)
    obtain ⟨x,hx,eq⟩ := covers hp hs
    exact ⟨x,⟨hx,(congrArg Finset.card eq).trans hn⟩,eq⟩

theorem yukawa_tetrahedron (hp : 0 < p) :
    {x | Critical p x}.ncard = 11 ∧
    (orbitKey '' {x | Critical p x}).ncard = 3 ∧
    (stratum p 0).ncard = 1 ∧ (stratum p 2).ncard = 6 ∧ (stratum p 3).ncard = 4 ∧
    (∀ x, Critical p x ↔ Cases p x) ∧
    (∀ S ∈ labels, ∃! x, Critical p x ∧ top x = S) ∧
    (∀ x y, Critical p x → Critical p y →
      ((∃ e : P, x ∘ e = y) ↔ (top x).card = (top y).card)) ∧
    (∃! t, Root p 1 t) ∧ (∃! t, Root p (1/3) t) ∧
    (∀ x, Critical p x → Index p x (number x)) := by
  refine ⟨count hp,orbitKeys hp,(stratumCard hp 0).trans (by decide),
    (stratumCard hp 2).trans (by decide),(stratumCard hp 3).trans (by decide),
    fun _ => classify hp,?_,fun _ _ => orbit hp,
    existsRoot hp zero_lt_one le_rfl,existsRoot hp (by norm_num) (by norm_num),
    fun _ => indexAll hp⟩
  intro S h
  obtain ⟨x,hx,e⟩ := covers hp h
  exact ⟨x,⟨hx,e⟩,fun y hy => uniqueTag hp hy.1 hx (hy.2.trans e.symm)⟩

#print axioms yukawa_tetrahedron
end Yukawa
