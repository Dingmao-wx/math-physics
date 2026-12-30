import Mathlib.Topology.Sequences
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set Filter Topology
namespace Springs

/-! ## Dispersion and the infinite displacement recurrence -/
def E (t : ℝ) := t*(1-t)
def C (t : ℝ) := 1-t^2
def q (t : ℝ) := (1-t)/t
def L (t : ℝ) := 1 / E t
def I := Ico (1/2 : ℝ) 1
def J := Ioo (1/2 : ℝ) 1
def edge : (1/2 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩

variable {a b t u l : ℝ}

lemma ep (h : t ∈ I) : 0 < E t :=
  mul_pos (by linarith [h.1]) (sub_pos.mpr h.2)

lemma qp (h : t ∈ I) : 0 < q t :=
  div_pos (sub_pos.mpr h.2) (by linarith [h.1])

lemma qle (h : t ∈ I) : q t ≤ 1 :=
  (div_le_one (by linarith [h.1] : 0 < t)).2 (by linarith [h.1])

lemma eanti (h : t ∈ I) (_k : u ≤ 1) (g : t < u) : E u < E t := by
  unfold E
  nlinarith [mul_pos (sub_pos.mpr g) (show 0 < u+t-1 by linarith [h.1])]

lemma lmono (h : t ∈ I) (k : u ∈ I) (g : t < u) : L t < L u :=
  one_div_lt_one_div_of_lt (ep k) (eanti h k.2.le g)

@[simp] lemma ledge : L (1/2) = 4 := by norm_num [L,E]

lemma cover (h : 4 ≤ l) : ∃ t ∈ I, L t = l := by
  have p : 0 < l := by linarith
  have f : Continuous E := by unfold E; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (1/2:ℝ) ≤ 1 by norm_num)
    f.continuousOn (show 1/l ∈ Icc (E 1) (E (1/2)) from
      ⟨by norm_num [E]; positivity, by rw [div_le_iff₀ p]; unfold E; linarith⟩)
  refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩, by simp [L, he]⟩
  rintro rfl
  exact (one_div_pos.mpr p).ne' (by rw [← he]; norm_num [E])

-- Staggered displacement on two rays, starting one site from the centre.
def Bdd (x : ℕ → ℝ) := ∃ B : ℝ, ∀ n, |x n| ≤ B
def Sq (x : ℕ → ℝ) := Summable fun n => x n ^ 2
def Free (l : ℝ) (x : ℕ → ℝ) :=
  ∀ n, x (n+2) + x n = (l-2)*x (n+1)
def Joint (a b l z : ℝ) (x y : ℕ → ℝ) :=
  Free l x ∧ Free l y ∧
  l*x 0 = x 0 + x 1 + a*(x 0+z) ∧
  l*y 0 = y 0 + y 1 + b*(y 0+z) ∧
  l*z = a*(x 0+z) + b*(y 0+z) ∧
  (z ≠ 0 ∨ (∃ n, x n ≠ 0) ∨ (∃ n, y n ≠ 0))
def Mode (R : (ℕ → ℝ) → Prop) (a b l : ℝ) :=
  ∃ z x y, R x ∧ R y ∧ Joint a b l z x y

lemma Sq.bdd {x : ℕ → ℝ} (h : Sq x) : Bdd x := by
  unfold Sq at h
  refine ⟨(∑' n, x n ^ 2) + 1, fun n => ?_⟩
  have e := h.le_tsum n (fun i _ => sq_nonneg (x i))
  nlinarith [sq_nonneg (|x n|-1), sq_abs (x n)]

lemma wave (h : t ∈ I) : (L t - 2)*q t = 1 + q t ^ 2 := by
  have ht : 0 < t := by linarith [h.1]
  have ht' := sub_pos.mpr h.2
  unfold L E q
  field_simp
  ring

lemma tailEq {x : ℕ → ℝ} (h : t ∈ I) (hx : Bdd x) (f : Free (L t) x) :
    ∀ n, x n = q t ^ n * x 0 := by
  obtain ⟨B,hB⟩ := hx
  let w := fun n => x (n+1) - q t*x n
  have hw (n : ℕ) : q t*w (n+1) = w n := by
    dsimp [w]
    linear_combination q t * f n + x (n+1) * wave h
  have hw' (n : ℕ) : q t ^ n*w n = w 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hw, ih]
  have step (h0 : w 0 = 0) (n : ℕ) : x n = q t ^ n * x 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have v := (mul_eq_zero.mp ((hw' n).trans h0)).resolve_left (pow_ne_zero _ (qp h).ne')
      rw [pow_succ, mul_right_comm, ← ih, mul_comm]
      exact sub_eq_zero.mp v
  apply step
  rcases (qle h).eq_or_lt with e|e
  · have lin (n : ℕ) : x n = x 0 + n*w 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have v := hw' n
        rw [e, one_pow, one_mul] at v
        change x (n+1) - q t*x n = w 0 at v
        rw [e] at v
        push_cast
        linarith
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt ((B + |x 0|) / |w 0|)
    have v := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
    have l := abs_sub (x n) (x 0)
    rw [lin n, add_sub_cancel_left, abs_mul, Nat.abs_cast] at l
    rw [← lin n] at l
    linarith [hB n]
  · have tend := (tendsto_pow_atTop_nhds_zero_of_lt_one (qp h).le e).mul_const (2*B)
    rw [zero_mul] at tend
    apply Classical.byContradiction
    intro hn
    obtain ⟨n,hn'⟩ := (tend.eventually (gt_mem_nhds (abs_pos.mpr hn))).exists
    have bound : |w n| ≤ 2*B := by
      have s := abs_sub (x (n+1)) (q t*x n)
      rw [abs_mul, abs_of_pos (qp h)] at s
      dsimp [w]
      nlinarith [hB n, hB (n+1), abs_nonneg (x n)]
    have v := mul_le_mul_of_nonneg_left bound (pow_nonneg (qp h).le n)
    rw [← abs_of_nonneg (pow_nonneg (qp h).le n), ← abs_mul, hw' n,
      abs_of_nonneg (pow_nonneg (qp h).le n)] at v
    exact (not_lt.mpr v) hn'
end Springs

namespace Springs

variable {a b l t z : ℝ} {x y : ℕ → ℝ}
/-! ## Reduction to the determinant -/
def F (a b t : ℝ) := (1-a*C t)*(1-b*C t)-a*b*(E t)^2

lemma site (h : t ∈ I) (X A : ℝ) :
    (L t * X = X + q t * X + A) ↔ X = (1-t)*A := by
  have ht : 0 < t := by linarith [h.1]
  have ht' := sub_pos.mpr h.2
  have k : (1-t)*(L t - 1 - q t) = 1 := by
    unfold L E q
    field_simp
    ring
  constructor
  · intro r
    linear_combination (1-t) * r - X * k
  · intro r
    rw [r]
    linear_combination A * k

lemma centre (h : t ∈ I) (Z A : ℝ) : L t * Z = A ↔ Z = E t*A := by
  rw [L, div_mul_eq_mul_div, one_mul, div_eq_iff (ep h).ne', mul_comm A]

lemma geom (h : t ∈ I) (X : ℝ) : Free (L t) (fun n => q t ^ n * X) := by
  intro n
  simp only [pow_add, pow_one]
  linear_combination - q t ^ n * X * wave h

lemma geomB (h : t ∈ I) (X : ℝ) : Bdd (fun n => q t ^ n * X) := by
  refine ⟨|X|, fun n => ?_⟩
  rw [abs_mul, abs_of_nonneg (pow_nonneg (qp h).le n)]
  exact mul_le_of_le_one_left (abs_nonneg X) (pow_le_one₀ (qp h).le (qle h))

lemma geomS (h : t ∈ J) (X : ℝ) : Sq (fun n => q t ^ n * X) := by
  have p := qp (show t ∈ I from ⟨h.1.le,h.2⟩)
  have k : q t < 1 := (div_lt_one (by linarith [h.1] : 0 < t)).2 (by linarith [h.1])
  have s := (summable_geometric_of_lt_one (sq_nonneg (q t))
    (by nlinarith : q t ^ 2 < 1)).mul_right (X^2)
  exact s.congr (by intro n; simp only [mul_pow, ← pow_mul, Nat.mul_comm 2 n])

lemma reduce (ha' : 0 < a) (h : t ∈ I) (hx : Bdd x) (hy : Bdd y) (r : Joint a b (L t) z x y) :
    F a b t = 0 ∧ x 0 ≠ 0 := by
  obtain ⟨fx,fy,rx,ry,rz,nz⟩ := r
  have ux := tailEq h hx fx
  have uy := tailEq h hy fy
  rw [ux 1, pow_one, site h] at rx
  rw [uy 1, pow_one, site h] at ry
  rw [centre h] at rz
  let A := a*(x 0+z)
  let B := b*(y 0+z)
  change x 0 = (1-t)*A at rx
  change y 0 = (1-t)*B at ry
  change z = E t*(A+B) at rz
  have ne : A ≠ 0 := by
    intro ha
    have x0 : x 0 = 0 := by simp [rx.trans (by rw [ha, mul_zero] : (1-t)*A = 0)]
    have z0 : z = 0 := by
      have v := (mul_eq_zero.mp ha).resolve_left ha'.ne'
      linarith
    have b0 : B = 0 := by
      rw [z0,ha, zero_add] at rz
      exact (mul_eq_zero.mp rz.symm).resolve_left (ep h).ne'
    rcases nz with nz|⟨n,nz⟩|⟨n,nz⟩
    · exact nz z0
    · exact nz (by rw [ux, x0, mul_zero])
    · exact nz (by rw [uy, ry, b0]; ring)
  have first : (1-a*C t)*A = a*E t*B := by
    have e : A = a*(x 0+z) := rfl
    rw [rx,rz] at e
    unfold C E at *
    linear_combination e
  have second : (1-b*C t)*B = b*E t*A := by
    have e : B = b*(y 0+z) := rfl
    rw [ry,rz] at e
    unfold C E at *
    linear_combination e
  refine ⟨?_, by rw [rx]; exact mul_ne_zero (sub_pos.mpr h.2).ne' ne⟩
  apply (mul_eq_zero.mp (show F a b t * A = 0 from ?_)).resolve_right ne
  unfold F
  linear_combination (1-b*C t)*first + a*E t*second

lemma construct {R : (ℕ → ℝ) → Prop} (ha : 0 < a) (h : t ∈ I)
    (hr : ∀ X : ℝ, R (fun n => q t ^ n * X)) (r : F a b t = 0) :
    Mode R a b (L t) := by
  let A := a*E t
  let B := 1-a*C t
  let X := (1-t)*A
  let Y := (1-t)*B
  let Z := E t*(A+B)
  have ax : a*(X+Z) = A := by unfold X Z A B C E; ring
  have by' : b*(Y+Z) = B := by
    unfold Y Z A B
    unfold F C E at r
    unfold C E
    linear_combination -r
  refine ⟨Z,_,_,hr X,hr Y,geom h X,geom h Y,?_,?_,?_,Or.inr (Or.inl ⟨0,?_⟩)⟩
  · simp only [pow_zero, one_mul, pow_one, ax, site h]
    rfl
  · simp only [pow_zero, one_mul, pow_one, by', site h]
    rfl
  · simp only [pow_zero, one_mul, ax, by', centre h]
    rfl
  · simpa only [pow_zero, one_mul] using
      (mul_pos (sub_pos.mpr h.2) (mul_pos ha (ep h))).ne'

theorem outside (ha : 0 < a) (h : t ∈ J) :
    Mode Sq a b (L t) ↔ F a b t = 0 := by
  have ht : t ∈ I := ⟨h.1.le,h.2⟩
  constructor
  · rintro ⟨z,x,y,hx,hy,r⟩
    exact (reduce ha ht hx.bdd hy.bdd r).1
  · exact construct ha ht (geomS h)

theorem resonance (ha : 0 < a) : Mode Bdd a b 4 ↔ F a b (1/2) = 0 := by
  rw [← ledge]
  constructor
  · rintro ⟨z,x,y,hx,hy,r⟩
    exact (reduce ha edge hx hy r).1
  · exact construct ha edge (geomB edge)

theorem noEdge (ha : 0 < a) : ¬ Mode Sq a b 4 := by
  rw [← ledge]
  rintro ⟨z,x,y,hx,hy,r⟩
  have ne := (reduce ha edge hx.bdd hy.bdd r).2
  have ux := tailEq edge hx.bdd r.1
  norm_num [q] at ux
  have k : Summable (fun _ : ℕ => x 0 ^ 2) := by
    exact (show Summable _ from hx).congr (fun n => by rw [ux n])
  exact ne (sq_eq_zero_iff.mp ((summable_const_iff _).mp k))
end Springs

namespace Springs

-- r is the squared stiffness difference.
/-! ## Ordered scalar branches -/
def rad (s r t : ℝ) := t^2*s^2+(1+2*t)*r
def D (s r t : ℝ) := (1+t)*s + Real.sqrt (rad s r t)
def P (s r t : ℝ) := (1-t)*D s r t/2
def M (s r t : ℝ) := C t*s-P s r t
def H (s : ℝ) := (s-2)*(s-4)
variable {a b s r w t u : ℝ}

lemma rp (hs : 0 < s) (hr : 0 ≤ r) (h : t ∈ I) : 0 < rad s r t := by
  have : 0 < t := by linarith [h.1]
  unfold rad
  positivity

lemma dp (hs : 0 < s) (h : t ∈ I) : 0 < D s r t := by
  have : 0 < t := by linarith [h.1]
  unfold D
  positivity

lemma gap (hs : 0 < s) (hr : 0 ≤ r) (h : t ∈ I) : M s r t < P s r t := by
  unfold M P D C
  nlinarith [mul_pos (sub_pos.mpr h.2) (Real.sqrt_pos.mpr (rp hs hr h))]

lemma mid (hs : 0 < s) (hr : 0 ≤ r) (h : t ∈ I) :
    2*M s r t*D s r t = (1-t)*(1+2*t)*(s^2-r) := by
  have sq := Real.sq_sqrt (rp hs hr h).le
  unfold M P D C
  unfold rad at *
  linear_combination -(1-t)*sq

lemma fac (ha : 0 < a) (hb : 0 < b) (h : t ∈ I) :
    F a b t = (1-P (a+b) ((a-b)^2) t)*(1-M (a+b) ((a-b)^2) t) := by
  have e := mid (add_pos ha hb) (sq_nonneg (a-b)) h
  unfold F M P C E at *
  linear_combination -(1-t)/4 * e

lemma threshold : F a b (1/2) = (H (a+b)-(a-b)^2)/8 := by
  unfold H F C E
  ring

theorem critical (ha : 0 < a) : Mode Bdd a b 4 ↔ (a-b)^2 = H (a+b) := by
  rw [resonance ha,threshold]
  constructor <;> intro h <;> linarith

lemma pstrict (hs : 0 < s) (hr : 0 ≤ r) (g : r < w) (h : t ∈ I) :
    P s r t < P s w t := by
  have v : rad s r t < rad s w t := by
    unfold rad
    exact add_lt_add_left (mul_lt_mul_of_pos_left g (by linarith [h.1] : 0 < 1+2*t)) _
  unfold P D
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_left (Real.sqrt_lt_sqrt (rp hs hr h).le v) _) (sub_pos.mpr h.2)) (by norm_num)

lemma panti (hs : 0 < s) (hr : 0 ≤ r) (k : r ≤ s^2) :
    StrictAntiOn (P s r) I := by
  intro t ht u hu g
  have ct : C u < C t := by unfold C; nlinarith [ht.1]
  have cu : 0 < C u := by unfold C; nlinarith [hu.1,hu.2]
  have a1 := mul_le_mul_of_nonneg_right (show C u ^ 2 ≤ C t ^ 2 by nlinarith) hr
  have a2 := mul_le_mul_of_nonneg_right
    (show E u ^ 2 ≤ E t ^ 2 by nlinarith [ep hu,eanti ht hu.2.le g]) (sub_nonneg.mpr k)
  have cmp : (1-u)^2 * rad s r u ≤ (1-t)^2 * rad s r t := by
    unfold C at a1
    unfold E at a2
    unfold rad
    linarith only [a1,a2]
  have bd : (1-u)*Real.sqrt (rad s r u) ≤ (1-t)*Real.sqrt (rad s r t) := by
    apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr ht.2.le) (Real.sqrt_nonneg _))
    rw [mul_pow,mul_pow,Real.sq_sqrt (rp hs hr hu).le,Real.sq_sqrt (rp hs hr ht).le]
    exact cmp
  have e := mul_lt_mul_of_pos_right ct hs
  unfold C at e
  unfold P D
  linarith only [e,bd]

lemma manti (hs : 0 < s) (hr : 0 ≤ r) (k : r < s^2) :
    StrictAntiOn (M s r) I := by
  intro t ht u hu g
  have d : D s r t < D s r u := by
    unfold D
    apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hs)
    apply Real.sqrt_le_sqrt
    unfold rad
    exact add_le_add (mul_le_mul_of_nonneg_right (by nlinarith [ht.1]) (sq_nonneg s))
      (mul_le_mul_of_nonneg_right (by linarith) hr)
  have v := mid hs hr ht
  have z := mid hs hr hu
  have hm : 0 < M s r t := by
    have aux : 0 < (1-t)*(1+2*t)*(s^2-r) :=
      mul_pos (mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1])) (sub_pos.mpr k)
    rw [← v] at aux
    have e := pos_of_mul_pos_left aux (dp (r:=r) hs ht).le
    linarith
  have e := mul_lt_mul_of_pos_right (show (1-u)*(1+2*u) < (1-t)*(1+2*t) by
    nlinarith [mul_pos (sub_pos.mpr g) (show 0 < 2*u+2*t-1 by linarith [ht.1])]) (sub_pos.mpr k)
  rw [← v, ← z] at e
  apply lt_of_mul_lt_mul_right _ (dp (r:=r) hs hu).le
  linarith only [e,mul_lt_mul_of_pos_left d hm]

lemma pc (s r : ℝ) : Continuous (P s r) := by
  unfold P D rad
  fun_prop

lemma mc (s r : ℝ) : Continuous (M s r) := by
  unfold M C
  exact (by fun_prop : Continuous fun t : ℝ => (1-t^2)*s).sub (pc s r)

@[simp] lemma p1 (s r : ℝ) : P s r 1 = 0 := by simp [P]
@[simp] lemma m1 (s r : ℝ) : M s r 1 = 0 := by simp [M,C]
end Springs

namespace Springs

variable {a b s r t u l : ℝ}

lemma inside (h : t ∈ J) : t ∈ I := ⟨h.1.le,h.2⟩

lemma above (h : t ∈ J) : 4 < L t := by
  rw [← ledge]
  exact lmono edge (inside h) h.1

lemma invert (h : 4 < l) : ∃ t ∈ J, L t = l := by
  obtain ⟨t,k,rfl⟩ := cover h.le
  refine ⟨t,⟨lt_of_le_of_ne k.1 ?_,k.2⟩,rfl⟩
  rintro rfl
  rw [ledge] at h
  exact lt_irrefl _ h

def Root (f : ℝ → ℝ) (t : ℝ) := t ∈ J ∧ f t = 1

lemma count {f : ℝ → ℝ} (c : Continuous f) (e : f 1 = 0) (d : StrictAntiOn f I) :
    (1 < f (1/2) → ∃! t, Root f t) ∧ (f (1/2) ≤ 1 → ∀ t, ¬ Root f t) := by
  constructor
  · intro g
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (1/2 : ℝ) ≤ 1 by norm_num)
      c.continuousOn (show (1:ℝ) ∈ Icc (f 1) (f (1/2)) from ⟨by linarith,g.le⟩)
    have j : t ∈ J := ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith),
      lt_of_le_of_ne ht.2 (by rintro rfl; linarith)⟩
    refine ⟨t,⟨j,he⟩,?_⟩
    rintro u ⟨hu,eu⟩
    exact d.injOn (inside hu) (inside j) (eu.trans he.symm)
  · rintro g t ⟨ht,he⟩
    linarith [d edge (inside ht) ht.1]

lemma roots (ha : 0 < a) (hb : 0 < b) (h : t ∈ J) :
    Mode Sq a b (L t) ↔ Root (P (a+b) ((a-b)^2)) t ∨ Root (M (a+b) ((a-b)^2)) t := by
  rw [outside ha h,fac ha hb (inside h),mul_eq_zero]
  simp only [Root,h,true_and,sub_eq_zero,eq_comm (a := (1:ℝ))]

lemma feasible (ha : 0 < a) (hb : 0 < b) : (a-b)^2 < (a+b)^2 := by
  nlinarith [mul_pos ha hb]

lemma ordered (hs : 0 < s) (hr : 0 ≤ r) (k : r ≤ s^2)
    (v : Root (M s r) u) (w : Root (P s r) t) : u < t := by
  have x := gap hs hr (inside v.1)
  apply (panti hs hr k).lt_iff_lt (inside w.1) (inside v.1) |>.mp
  linarith [v.2,w.2]

-- The two branch tests, completeness and ordering in a single statement.
def Test (f : ℝ → ℝ) :=
  (1 < f (1/2) → ∃! t, Root f t) ∧ (f (1/2) ≤ 1 → ∀ t, ¬ Root f t)

theorem partition (ha : 0 < a) (hb : 0 < b) :
    let p := P (a+b) ((a-b)^2)
    let m := M (a+b) ((a-b)^2)
    Test p ∧ Test m ∧ m (1/2) < p (1/2) ∧
    (∀ u t, Root m u → Root p t → L u < L t) ∧
    (∀ l, 4 < l → (Mode Sq a b l ↔ ∃ t, L t = l ∧ (Root p t ∨ Root m t))) ∧
    (Mode Bdd a b 4 ↔ (a-b)^2 = H (a+b)) ∧ ¬ Mode Sq a b 4 := by
  have hs := add_pos ha hb
  have hr := sq_nonneg (a-b)
  have k := feasible ha hb
  refine ⟨count (pc _ _) (p1 _ _) (panti hs hr k.le),
    count (mc _ _) (m1 _ _) (manti hs hr k),gap hs hr edge,?_,?_,critical ha,noEdge ha⟩
  · exact fun _ _ v w => lmono (inside v.1) (inside w.1) (ordered hs hr k.le v w)
  · intro l g
    constructor
    · obtain ⟨t,ht,rfl⟩ := invert g
      exact fun r => ⟨t,rfl,(roots ha hb ht).mp r⟩
    · rintro ⟨t,rfl,r⟩
      exact (roots ha hb (r.elim And.left And.left)).mpr r

def Peak (s r t : ℝ) := t ∈ I ∧ P s r t ≤ 1 ∧ (t = 1/2 ∨ P s r t = 1)

lemma peakExists (hs : 0 < s) (hr : 0 ≤ r) (k : r ≤ s^2) : ∃ t, Peak s r t := by
  rcases le_or_gt (P s r (1/2)) 1 with g|g
  · exact ⟨_,edge,g,Or.inl rfl⟩
  · obtain ⟨t,⟨h,e⟩,_⟩ := (count (pc _ _) (p1 _ _) (panti hs hr k)).1 g
    exact ⟨t,inside h,e.le,Or.inr e⟩

lemma peakBelow (hs : 0 < s) (hr : 0 ≤ r) (k : r ≤ s^2) (p : Peak s r t)
    (hu : u ∈ I) (v : P s r u ≤ 1) : t ≤ u := by
  by_contra! g
  have x := panti hs hr k hu p.1 g
  rcases p.2.2 with e|e <;> linarith [hu.1]

def Highest (a b l : ℝ) :=
  (l = 4 ∨ (4 < l ∧ Mode Sq a b l)) ∧ ∀ v, 4 < v → Mode Sq a b v → v ≤ l

theorem highest (ha : 0 < a) (hb : 0 < b) (p : Peak (a+b) ((a-b)^2) t) :
    Highest a b (L t) := by
  have hs := add_pos ha hb
  have hr := sq_nonneg (a-b)
  have k := feasible ha hb
  constructor
  · rcases p.1.1.eq_or_lt with e|e
    · exact Or.inl (e ▸ ledge : L t = 4)
    have j : t ∈ J := ⟨e,p.1.2⟩
    exact Or.inr ⟨above j,(roots ha hb j).mpr (Or.inl ⟨j,p.2.2.resolve_left e.ne'⟩)⟩
  · intro v g hv
    obtain ⟨u,hu,rfl⟩ := invert g
    by_contra! hn
    have v : t < u := by
      rcases lt_trichotomy t u with e|e|e
      · exact e
      · subst t; exact (lt_irrefl _ hn).elim
      · linarith [lmono (inside hu) p.1 e]
    have y := panti hs hr k.le p.1 (inside hu) v
    have z := gap hs hr (inside hu)
    rcases (roots ha hb hu).mp hv with x|x <;> linarith [x.2,p.2.1]
end Springs

namespace Springs

variable {a b s r w t u v : ℝ}

/-! ## Budgets and the entire range of the top parameter -/
lemma balanced (hs : 0 < s) (h : t ∈ I) : P s 0 t = (1-t)*(1+2*t)*s/2 := by
  have ht : 0 < t := by linarith [h.1]
  have k : rad s 0 t = (t*s)^2 := by unfold rad; ring
  unfold P D
  rw [k, Real.sqrt_sq (mul_pos ht hs).le]
  ring

lemma limitP (hs : 0 < s) (h : t ∈ I) : P s (s^2) t = C t*s := by
  have ht : 0 < 1+t := by linarith [h.1]
  have k : rad s (s^2) t = ((1+t)*s)^2 := by unfold rad; ring
  unfold P D C
  rw [k,Real.sqrt_sq (mul_pos ht hs).le]
  ring

def low (s : ℝ) := if s ≤ 2 then 1/2 else (1+Real.sqrt (9-16/s))/4
def high (s : ℝ) := max (1/2) (Real.sqrt (1-1/s))

lemma lowPeak (hs : 0 < s) : Peak s 0 (low s) := by
  unfold low
  split_ifs with g
  · refine ⟨edge,?_,Or.inl rfl⟩
    rw [balanced hs edge]
    linarith
  · have k : 16/s < 8 := (div_lt_iff₀ hs).mpr (by linarith)
    have m := Real.sq_sqrt (show 0 ≤ 9-16/s by linarith)
    have p := Real.sqrt_nonneg (9-16/s)
    have h : (1+Real.sqrt (9-16/s))/4 ∈ I :=
      ⟨by nlinarith, by nlinarith [show 0 < 16/s by positivity]⟩
    have e : P s 0 ((1+Real.sqrt (9-16/s))/4) = 1 := by
      rw [balanced hs h]
      linear_combination -s/16 * m + 1/16 * div_mul_cancel₀ (16:ℝ) hs.ne'
    exact ⟨h,e.le,Or.inr e⟩

lemma highPeak (hs : 0 < s) : Peak s (s^2) (high s) := by
  have m : 1/s*s = 1 := one_div_mul_cancel hs.ne'
  unfold high
  rcases le_total (Real.sqrt (1-1/s)) (1/2) with g|g
  · rw [max_eq_left g]
    refine ⟨edge,?_,Or.inl rfl⟩
    rw [limitP hs edge]
    have u : 1-1/s ≤ (1/2:ℝ)^2 := (Real.sqrt_le_iff.mp g).2
    unfold C
    nlinarith
  · rw [max_eq_right g]
    have p : 0 < Real.sqrt (1-1/s) := by linarith
    have z := Real.sq_sqrt (Real.sqrt_pos.mp p).le
    have h : Real.sqrt (1-1/s) ∈ I :=
      ⟨g,by nlinarith [one_div_pos.mpr hs]⟩
    have e : P s (s^2) (Real.sqrt (1-1/s)) = 1 := by
      rw [limitP hs h]
      unfold C
      rw [z]
      linarith
    exact ⟨h,e.le,Or.inr e⟩

lemma comparePeak (hs : 0 < s) (hr : 0 ≤ r) (g : r < w) (k : w ≤ s^2)
    (p : Peak s r t) (q' : Peak s w u) :
    t ≤ u ∧ (1/2 < u → t < u) := by
  have e := (pstrict hs hr g q'.1).trans_le q'.2.1
  have m := peakBelow hs hr (g.le.trans k) p q'.1 e.le
  refine ⟨m,fun v => lt_of_le_of_ne m ?_⟩
  rintro rfl
  rcases p.2.2 with a|a <;> linarith

lemma peakUnique (hs : 0 < s) (hr : 0 ≤ r) (k : r ≤ s^2)
    (p : Peak s r t) (p' : Peak s r u) : t = u :=
  le_antisymm (peakBelow hs hr k p p'.1 p'.2.1) (peakBelow hs hr k p' p.1 p.2.1)

lemma split (hs : 0 < s) (hr : 0 ≤ r) (k : r < s^2) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=s ∧ (a-b)^2=r := by
  have x : Real.sqrt r < s := by nlinarith [Real.sq_sqrt hr]
  refine ⟨(s+Real.sqrt r)/2,(s-Real.sqrt r)/2,by linarith [Real.sqrt_nonneg r],
    by linarith,by ring,?_⟩
  rw [show (s+Real.sqrt r)/2-(s-Real.sqrt r)/2 = Real.sqrt r by ring,Real.sq_sqrt hr]

lemma highTest (hs : 0 < s) : 1/2 < high s ↔ 4/3 < s := by
  rw [high,lt_max_iff,lt_self_iff_false,false_or,Real.lt_sqrt (by norm_num)]
  have m : 1/s*s = 1 := one_div_mul_cancel hs.ne'
  constructor
  · intro e; nlinarith
  · intro e; by_contra! g; nlinarith

def Reached (s t : ℝ) := ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=s ∧ Peak s ((a-b)^2) t

theorem attainable (hs : 0 < s) :
    Reached s t ↔ low s ≤ t ∧ t ≤ high s ∧ (4/3 < s → t < high s) := by
  have lo := lowPeak hs
  have hi := highPeak hs
  constructor
  · rintro ⟨a,b,ha,hb,rfl,p⟩
    have k := feasible ha hb
    have m := comparePeak hs (sq_nonneg (a-b)) k le_rfl p hi
    refine ⟨?_,m.1,fun g => m.2 ((highTest hs).mpr g)⟩
    rcases (sq_nonneg (a-b)).eq_or_lt with e|e
    · rw [← e] at p
      exact (peakUnique hs le_rfl (sq_nonneg _) lo p).le
    · exact (comparePeak hs le_rfl e k.le lo p).1
  · rintro ⟨g,k,m⟩
    rcases g.eq_or_lt with e|e
    · obtain ⟨a,b,ha,hb,f,d⟩ := split hs le_rfl (sq_pos_of_pos hs)
      exact ⟨a,b,ha,hb,f,by rw [d,← e]; exact lo⟩
    have h : t ∈ I := ⟨lo.1.1.trans g,k.trans_lt hi.1.2⟩
    have j := m ((highTest hs).mp ((lo.1.1.trans_lt e).trans_le k))
    have left := (panti hs le_rfl (sq_nonneg s) lo.1 h e).trans_le lo.2.1
    have right := panti hs (sq_nonneg s) le_rfl h hi.1 j
    have z := hi.2.2.resolve_left ((h.1.trans_lt j).ne')
    have c : Continuous (fun r => P s r t) := by unfold P D rad; fun_prop
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc (sq_nonneg s) c.continuousOn
      (show (1:ℝ) ∈ Icc (P s 0 t) (P s (s^2) t) from ⟨left.le,by linarith⟩)
    change P s r t = 1 at he
    obtain ⟨a,b,ha,hb,f,d⟩ := split hs hr.1
      (lt_of_le_of_ne hr.2 (by intro eq; rw [eq] at he; linarith))
    exact ⟨a,b,ha,hb,f,by rw [d]; exact ⟨h,he.le,Or.inr he⟩⟩

end Springs



noncomputable section
namespace Springs
variable {a b l : ℝ} {x : ℕ → ℝ}

/-! ## The negative half-line -/
lemma rayBound (hl : l < 0) (f : Free l x) (h : Bdd x) : ∀ n, |x (n+1)| ≤ |x n| := by
  have cv (n : ℕ) : 2*|x (n+1)| ≤ |x (n+2)| + |x n| := by
    have k := abs_add_le (x (n+2)) (x n)
    rw [f n, abs_mul, abs_of_neg (show l-2 < 0 by linarith)] at k
    nlinarith [abs_nonneg (x (n+1))]
  intro n
  by_contra! e
  let d := |x (n+1)| - |x n|
  have hd : 0 < d := sub_pos.mpr e
  have grow (m : ℕ) : |x n| + m*d ≤ |x (n+m)| ∧ |x (n+m)|+d ≤ |x (n+m+1)| := by
    induction m with
    | zero => simp [d]
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.cast_succ]
      constructor <;> linarith [ih.1,ih.2,cv (n+m)]
  obtain ⟨B,hB⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (B/d)
  linarith [(div_lt_iff₀ hd).mp hm,(grow m).1,hB (n+m),abs_nonneg (x n)]

lemma innerLess {z : ℝ} (ha : 0 < a) (hl : l < 0) (f : Free l x) (h : Bdd x)
    (k : l*x 0 = x 0 + x 1 + a*(x 0+z)) : |x 0| ≤ |z| := by
  have v := rayBound hl f h 0
  have e : (1+a-l)*x 0 = -(x 1 + a*z) := by linarith
  have g := congrArg abs e
  rw [abs_mul,abs_of_pos (by linarith : 0 < 1+a-l),abs_neg] at g
  have q := abs_add_le (x 1) (a*z)
  rw [abs_mul,abs_of_pos ha] at q
  by_contra! hn
  nlinarith [abs_nonneg (x 0)]

lemma rayZero (hl : l < 0) (f : Free l x) (h : Bdd x) (e : |x 0| ≤ 0) :
    ∀ n, x n = 0 := by
  intro n
  induction n with
  | zero => exact abs_nonpos_iff.mp e
  | succ n ih => exact abs_nonpos_iff.mp ((rayBound hl f h n).trans (by simp [ih]))

theorem negative (ha : 0 < a) (hb : 0 < b) (hl : l < 0) : ¬ Mode Sq a b l := by
  rintro ⟨z,x,y,hx,hy,fx,fy,kx,ky,kz,nz⟩
  have a1 := innerLess ha hl fx hx.bdd kx
  have b1 := innerLess hb hl fy hy.bdd ky
  have e : (a+b-l)*z = -(a*x 0 + b*y 0) := by linarith
  have g := congrArg abs e
  rw [abs_mul,abs_of_pos (by linarith : 0 < a+b-l),abs_neg] at g
  have k := abs_add_le (a*x 0) (b*y 0)
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb] at k
  have z0 : z = 0 := by
    by_contra hn
    linarith [mul_neg_of_neg_of_pos hl (abs_pos.mpr hn),mul_le_mul_of_nonneg_left a1 ha.le,
      mul_le_mul_of_nonneg_left b1 hb.le]
  rw [z0,abs_zero] at a1 b1
  rcases nz with ne|⟨n,ne⟩|⟨n,ne⟩
  · exact ne z0
  · exact ne (rayZero hl fx hx.bdd a1 n)
  · exact ne (rayZero hl fy hy.bdd b1 n)
end Springs

namespace Springs

variable {a b s t u w l r : ℝ}

/-! ## The angular frequency and the equality cases -/
def freq (t : ℝ) := Real.sqrt (L t)
def Budget (s w : ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b = s ∧ ∃ l, Highest a b l ∧ Real.sqrt l = w

lemma lpos (h : t ∈ I) : 0 < L t := one_div_pos.mpr (ep h)

lemma fmono : StrictMonoOn freq I := fun _ h _ k g =>
  Real.sqrt_lt_sqrt (lpos h).le (lmono h k g)

lemma fl (h : t ∈ I) : 2 ≤ freq t := by
  have e : freq (1/2) = 2 := by
    rw [freq,ledge]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  exact e ▸ fmono.monotoneOn edge h h.1

lemma highestUnique {v : ℝ} (h : Highest a b l) (k : Highest a b v) : l = v := by
  have le {x y : ℝ} (p : Highest a b x) (q : Highest a b y) : x ≤ y := by
    rcases p.1 with e|⟨g,m⟩
    · rcases q.1 with d|⟨d,_⟩ <;> linarith
    · exact q.2 _ g m
  exact le_antisymm (le h k) (le k h)

lemma ofBudget (h : Budget s w) : ∃ t, Reached s t ∧ freq t = w := by
  obtain ⟨a,b,ha,hb,rfl,l,hl,rfl⟩ := h
  obtain ⟨t,p⟩ := peakExists (add_pos ha hb) (sq_nonneg (a-b)) (feasible ha hb).le
  exact ⟨t,⟨a,b,ha,hb,rfl,p⟩,congrArg Real.sqrt (highestUnique (highest ha hb p) hl)⟩

lemma toBudget (h : Reached s t) : Budget s (freq t) := by
  obtain ⟨a,b,ha,hb,rfl,p⟩ := h
  exact ⟨a,b,ha,hb,rfl,_,highest ha hb p,rfl⟩

theorem spectrumRange (hs : 0 < s) : Budget s w ↔
    freq (low s) ≤ w ∧ w ≤ freq (high s) ∧ (4/3 < s → w < freq (high s)) := by
  have lo := (lowPeak hs).1
  have hi := (highPeak hs).1
  constructor
  · intro h
    obtain ⟨t,r,rfl⟩ := ofBudget h
    have z := (attainable hs).mp r
    have j : t ∈ I := ⟨lo.1.trans z.1,z.2.1.trans_lt hi.2⟩
    exact ⟨fmono.monotoneOn lo j z.1,fmono.monotoneOn j hi z.2.1,
      fun g => fmono j hi (z.2.2 g)⟩
  · rintro ⟨a,b,k⟩
    have d := (fl lo).trans a
    obtain ⟨t,j,g⟩ := cover (show 4 ≤ w^2 by nlinarith)
    have e : freq t = w := by rw [freq,g,Real.sqrt_sq (by linarith)]
    rw [← e] at a b k ⊢
    exact toBudget ((attainable hs).mpr ⟨(fmono.le_iff_le lo j).mp a,
      (fmono.le_iff_le j hi).mp b,fun h => (fmono.lt_iff_lt j hi).mp (k h)⟩)

lemma plateau (ha : 0 < a) (hb : 0 < b) (p : Peak (a+b) ((a-b)^2) t) :
    t = 1/2 ↔ a+b ≤ 2 ∧ (a-b)^2 ≤ H (a+b) := by
  have hs := add_pos ha hb
  have hr := sq_nonneg (a-b)
  have k := feasible ha hb
  have bal : (1-1/2)*(1+2*(1/2))*(a+b)/2 ≤ P (a+b) ((a-b)^2) (1/2) := by
    rw [← balanced hs edge]
    rcases hr.eq_or_lt with e|e
    · rw [e]
    · exact (pstrict hs le_rfl e edge).le
  have v := fac ha hb edge
  rw [threshold] at v
  constructor
  · rintro rfl
    have g := p.2.1
    have m := gap hs hr edge
    have z := mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (m.le.trans g))
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨g,d⟩
    have m : M (a+b) ((a-b)^2) (1/2) < 1 := by
      unfold M C
      linarith
    have e : P (a+b) ((a-b)^2) (1/2) ≤ 1 := by
      by_contra! gt
      have z := mul_neg_of_neg_of_pos (sub_neg.mpr gt) (sub_pos.mpr m)
      linarith
    exact le_antisymm (peakBelow hs hr k.le p edge e) p.1.1

lemma lowTest (hs : 0 < s) : low s = 1/2 ↔ s ≤ 2 := by
  constructor
  · intro e
    have h := (lowPeak hs).2.1
    rw [e,balanced hs edge] at h
    linarith
  · intro g; exact if_pos g

theorem minimumEquality (ha : 0 < a) (hb : 0 < b) (hl : Highest a b l) :
    Real.sqrt l = freq (low (a+b)) ↔
    (a+b ≤ 2 ∧ (a-b)^2 ≤ H (a+b)) ∨ (2 < a+b ∧ a = b) := by
  have hs := add_pos ha hb
  have k := feasible ha hb
  obtain ⟨t,p⟩ := peakExists hs (sq_nonneg (a-b)) k.le
  rw [highestUnique hl (highest ha hb p)]
  change freq t = _ ↔ _
  rw [fmono.injOn.eq_iff p.1 (lowPeak hs).1]
  rcases le_or_gt (a+b) 2 with h|h
  · rw [(lowTest hs).mpr h,plateau ha hb p]
    simp only [not_lt.mpr h,false_and,or_false]
  · simp only [not_le.mpr h,false_and,false_or,h,true_and]
    constructor
    · intro e
      by_contra hn
      have g := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      have z := comparePeak hs le_rfl g k.le (lowPeak hs) p
      have m := lt_of_le_of_ne p.1.1 (by rw [e]; intro m; exact (not_le.mpr h) ((lowTest hs).mp m.symm))
      exact (z.2 m).ne e.symm
    · intro e
      rw [e,sub_self,zero_pow (by decide : 2 ≠ 0)] at p
      subst a
      exact peakUnique hs le_rfl (sq_nonneg _) p (lowPeak hs)
end Springs

namespace Springs

-- The finite-support Weyl test on the actual displacement lattice.
abbrev Vec := ℝ × (ℕ → ℝ) × (ℕ → ℝ)
abbrev Ray := ℕ → ℝ
def mass (x : Ray) (n : ℕ) := ∑ i ∈ Finset.range n, x i ^ 2
def cut (x : Ray) (n : ℕ) := ∀ i, n ≤ i → x i = 0
def err (l : ℝ) (x : Ray) (i : ℕ) := x i + x (i+2) - (l-2)*x (i+1)
def siteErr (a l z : ℝ) (x : Ray) := l*x 0 - (x 0 + x 1 + a*(x 0+z))
def midErr (a b l : ℝ) (v : Vec) :=
  l*v.1 - (a*(v.2.1 0+v.1) + b*(v.2.2 0+v.1))
def UnitCut (v : Vec) (n : ℕ) :=
  cut v.2.1 n ∧ cut v.2.2 n ∧ v.1^2 + mass v.2.1 n + mass v.2.2 n = 1
def defect (a b l : ℝ) (v : Vec) (n : ℕ) :=
  midErr a b l v ^ 2 + siteErr a l v.1 v.2.1 ^ 2 + siteErr b l v.1 v.2.2 ^ 2 +
    mass (err l v.2.1) n + mass (err l v.2.2) n

def Approx (a b l : ℝ) :=
  ∃ (v : ℕ → Vec) (N : ℕ → ℕ), (∀ i, UnitCut (v i) (N i)) ∧
    Tendsto (fun i => defect a b l (v i) (N i)) atTop (𝓝 0)
def Spec (a b l : ℝ) := Mode Sq a b l ∨ Approx a b l

variable {a b l d z : ℝ} {x : Ray} {v : Vec} {n : ℕ}

lemma mn (x : Ray) (n : ℕ) : 0 ≤ mass x n :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma ml (c : cut x n) (i : ℕ) : x i ^ 2 ≤ mass x n := by
  rcases lt_or_ge i n with g|g
  · exact Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr g)
  · rw [c i g,zero_pow (by decide : 2 ≠ 0)]
    exact mn _ _

lemma ce (c : cut x n) (l : ℝ) : cut (err l x) n := by
  intro i h
  unfold err
  rw [c i h,c (i+2) (by omega),c (i+1) (by omega)]
  ring

-- A discrete integration by parts. The sign accommodates both exterior gaps.
def Gap (l d : ℝ) := 0 < d ∧ (l = 4+d ∨ l = -d)

lemma localBound (h : Gap l d) (x : Ray) (i : ℕ) :
    d^2 * x (i+1)^2 ≤ d*(x i^2-x (i+1)^2) + d*(x (i+2)^2-x (i+1)^2)
      + err l x i ^ 2 := by
  have p := h.1.le
  unfold err
  rcases h.2 with rfl|rfl
  · linarith only [mul_nonneg p (sq_nonneg (x i-x (i+1))),
      mul_nonneg p (sq_nonneg (x (i+2)-x (i+1))),
      sq_nonneg (x i + x (i+2) - 2*x (i+1))]
  · linarith only [mul_nonneg p (sq_nonneg (x i+x (i+1))),
      mul_nonneg p (sq_nonneg (x (i+2)+x (i+1))),
      sq_nonneg (x i + x (i+2) + 2*x (i+1))]

lemma partialBound (h : Gap l d) (x : Ray) (n : ℕ) :
    d^2*(mass x n+x n^2-x 0^2) ≤
      d*(x 0^2-x n^2)+d*(x (n+1)^2-x 1^2)+mass (err l x) n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    unfold mass at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [ih,localBound h x n]

lemma rayEnergy (h : Gap l d) (c : cut x n) :
    d^2*mass x n ≤ (d^2+d)*x 0^2 + mass (err l x) n := by
  have m := partialBound h x n
  rw [c n le_rfl,c (n+1) (by omega)] at m
  linarith only [m,mul_nonneg h.1.le (sq_nonneg (x 1))]

def box : Vec := (1, fun _ => 1, fun _ => 1)

lemma boxed (u : UnitCut v n) : v ∈ Icc (-box) box := by
  obtain ⟨cx,cy,e⟩ := u
  have k (t : ℝ) (h : t^2 ≤ 1) : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith
  have z := k v.1 (by linarith [mn v.2.1 n,mn v.2.2 n])
  have f (i : ℕ) := k (v.2.1 i) (by linarith [ml cx i,mn v.2.2 n,sq_nonneg v.1])
  have g (i : ℕ) := k (v.2.2 i) (by linarith [ml cy i,mn v.2.1 n,sq_nonneg v.1])
  exact ⟨⟨z.1,fun i => (f i).1,fun i => (g i).1⟩,⟨z.2,fun i => (f i).2,fun i => (g i).2⟩⟩

def core (d : ℝ) (v : Vec) := d^2*v.1^2+(d^2+d)*v.2.1 0^2+(d^2+d)*v.2.2 0^2

lemma energy (h : Gap l d) (u : UnitCut v n) :
    d^2 ≤ core d v + defect a b l v n := by
  unfold core defect
  linarith only [rayEnergy h u.1,rayEnergy h u.2.1,congrArg (fun r : ℝ => d^2*r) u.2.2,
    sq_nonneg (midErr a b l v),sq_nonneg (siteErr a l v.1 v.2.1),
    sq_nonneg (siteErr b l v.1 v.2.2)]

lemma exactOfApprox (h : Gap l d) (r : Approx a b l) : Mode Bdd a b l := by
  obtain ⟨w,N,u,k⟩ := r
  obtain ⟨v,hv,φ,m,t⟩ := isCompact_Icc.tendsto_subseq (fun i => boxed (u i))
  have bdd (y : Ray) (g : (fun _ => (-1:ℝ)) ≤ y) (f : y ≤ (fun _ => (1:ℝ))) : Bdd y :=
    ⟨1,fun i => abs_le.mpr ⟨g i,f i⟩⟩
  have ex (f : Vec → ℝ) (c : Continuous f)
      (le : ∀ i, f (w i)^2 ≤ defect a b l (w i) (N i)) : f v = 0 := by
    have p := le_of_tendsto_of_tendsto ((c.tendsto v |>.comp t).pow 2)
      (k.comp m.tendsto_atTop) (Eventually.of_forall (fun i => le (φ i)))
    exact sq_eq_zero_iff.mp (le_antisymm p (sq_nonneg _))
  have bounds (i : ℕ) :=
    And.intro (mn (err l (w i).2.1) (N i)) (mn (err l (w i).2.2) (N i))
  refine ⟨v.1,v.2.1,v.2.2,bdd _ hv.1.2.1 hv.2.2.1,bdd _ hv.1.2.2 hv.2.2.2,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [add_comm]
    apply sub_eq_zero.mp
    apply ex (fun y => err l y.2.1 j) (by unfold err; fun_prop)
    intro i
    unfold defect
    linarith only [ml (ce (u i).1 l) j,(bounds i).2,sq_nonneg (midErr a b l (w i)),
      sq_nonneg (siteErr a l (w i).1 (w i).2.1),sq_nonneg (siteErr b l (w i).1 (w i).2.2)]
  · intro j
    rw [add_comm]
    apply sub_eq_zero.mp
    apply ex (fun y => err l y.2.2 j) (by unfold err; fun_prop)
    intro i
    unfold defect
    linarith only [ml (ce (u i).2.1 l) j,(bounds i).1,sq_nonneg (midErr a b l (w i)),
      sq_nonneg (siteErr a l (w i).1 (w i).2.1),sq_nonneg (siteErr b l (w i).1 (w i).2.2)]
  · apply sub_eq_zero.mp
    apply ex (fun y => siteErr a l y.1 y.2.1) (by unfold siteErr; fun_prop)
    intro i
    unfold defect
    linarith only [(bounds i).1,(bounds i).2,sq_nonneg (midErr a b l (w i)),
      sq_nonneg (siteErr b l (w i).1 (w i).2.2)]
  · apply sub_eq_zero.mp
    apply ex (fun y => siteErr b l y.1 y.2.2) (by unfold siteErr; fun_prop)
    intro i
    unfold defect
    linarith only [(bounds i).1,(bounds i).2,sq_nonneg (midErr a b l (w i)),
      sq_nonneg (siteErr a l (w i).1 (w i).2.1)]
  · apply sub_eq_zero.mp
    apply ex (midErr a b l) (by unfold midErr; fun_prop)
    intro i
    unfold defect
    linarith only [(bounds i).1,(bounds i).2,sq_nonneg (siteErr b l (w i).1 (w i).2.2),
      sq_nonneg (siteErr a l (w i).1 (w i).2.1)]
  · have cc : Continuous (core d) := by unfold core; fun_prop
    have e := ge_of_tendsto (((cc.tendsto v).comp t).add (k.comp m.tendsto_atTop))
      (Eventually.of_forall (fun i => energy (a:=a) (b:=b) h (u (φ i))))
    by_contra! hn
    unfold core at e
    rw [hn.1,hn.2.1 0,hn.2.2 0] at e
    linarith [sq_pos_of_pos h.1]

theorem exterior (ha : 0 < a) (g : 4 < l) : Spec a b l ↔ Mode Sq a b l := by
  obtain ⟨t,k,rfl⟩ := invert g
  refine ⟨?_,Or.inl⟩
  rintro (p|p)
  · exact p
  obtain ⟨z,x,y,hx,hy,j⟩ := exactOfApprox
    (show Gap (L t) (L t-4) from ⟨by linarith,Or.inl (by ring)⟩) p
  exact (outside ha k).mpr (reduce ha (inside k) hx hy j).1

theorem below (ha : 0 < a) (hb : 0 < b) (g : l < 0) : ¬ Spec a b l := by
  rintro (p|p)
  · exact negative ha hb g p
  obtain ⟨z,x,y,hx,hy,fx,fy,kx,ky,kz,nz⟩ := exactOfApprox
    (show Gap l (-l) from ⟨by linarith,Or.inr (by ring)⟩) p
  have a1 := innerLess ha g fx hx kx
  have b1 := innerLess hb g fy hy ky
  have e : (a+b-l)*z = -(a*x 0 + b*y 0) := by linarith
  have k := abs_add_le (a*x 0) (b*y 0)
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,← abs_neg (a*x 0+b*y 0),← e,abs_mul,
    abs_of_pos (by linarith : 0 < a+b-l)] at k
  have z0 : z = 0 := by
    by_contra hn
    linarith [mul_neg_of_neg_of_pos g (abs_pos.mpr hn),mul_le_mul_of_nonneg_left a1 ha.le,
      mul_le_mul_of_nonneg_left b1 hb.le]
  rw [z0,abs_zero] at a1 b1
  rcases nz with ne|⟨i,ne⟩|⟨i,ne⟩
  · exact ne z0
  · exact ne (rayZero g fx hx a1 i)
  · exact ne (rayZero g fy hy b1 i)
end Springs

namespace Springs

/-! ## A Weyl sequence at the upper band edge -/
def bump (m : ℕ) (c : ℝ) : Ray := fun i => if i < m+2 then c else 0
def trial (m : ℕ) (c : ℝ) : Vec := (0, bump m c, fun _ => 0)
def scale (m : ℕ) : ℝ := (Real.sqrt ((m:ℝ)+2))⁻¹

lemma unitTrial (m : ℕ) : UnitCut (trial m (scale m)) (m+2) := by
  refine ⟨fun i h => if_neg (not_lt.mpr h),fun _ _ => rfl,?_⟩
  have e : mass (bump m (scale m)) (m+2) = ((m:ℝ)+2)*scale m^2 := by
    unfold mass
    rw [Finset.sum_congr (s₂:=Finset.range (m+2)) (g:=fun _ => scale m^2) rfl
      (fun i hi => by rw [bump,if_pos (Finset.mem_range.mp hi)])]
    simp
  have z : mass (fun _ => 0) (m+2) = 0 := by simp [mass]
  change (0:ℝ)^2 + mass (bump m (scale m)) (m+2) + mass (fun _ => 0) (m+2) = 1
  rw [e,z,scale,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  norm_num

lemma cost (a b c : ℝ) (m : ℕ) :
    defect a b 4 (trial m c) (m+2) = (a^2+(2-a)^2+2)*c^2 := by
  have s : mass (err 4 (bump m c)) m = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have v := Finset.mem_range.mp hi
    simp only [err,bump,if_pos (show i < m+2 by omega),if_pos (show i+1 < m+2 by omega),
      if_pos (show i+2 < m+2 by omega)]
    ring
  have e : mass (err 4 (bump m c)) (m+2) = 2*c^2 := by
    unfold mass at *
    rw [Finset.sum_range_succ,Finset.sum_range_succ,s]
    simp only [err,bump,if_pos (show m < m+2 by omega),if_pos (show m+1 < m+2 by omega),
      if_neg (show ¬ m+2 < m+2 by omega),if_neg (show ¬ m+1+2 < m+2 by omega)]
    ring
  have z : mass (err 4 (fun _ => 0)) (m+2) = 0 := by simp [mass,err]
  simp only [defect,midErr,siteErr,trial,e,z]
  simp only [bump,if_pos (show 0 < m+2 by omega),if_pos (show 1 < m+2 by omega)]
  ring

theorem inBandEdge (a b : ℝ) : Spec a b 4 := by
  refine Or.inr ⟨fun i => trial i (scale i),fun i => i+2,unitTrial,?_⟩
  have g : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) (fun i => by dsimp; linarith)
      tendsto_natCast_atTop_atTop
  have h := (tendsto_inv_atTop_zero.comp g).const_mul (a^2+(2-a)^2+2)
  rw [mul_zero] at h
  have sq (i : ℕ) := Real.sq_sqrt (show 0 ≤ (i:ℝ)+2 by positivity)
  simp only [cost,scale,inv_pow,sq]
  exact h

theorem isHighest {a b l : ℝ} (ha : 0 < a) :
    Highest a b l ↔ IsGreatest {u | Spec a b u} l := by
  constructor
  · rintro ⟨e,k⟩
    constructor
    · rcases e with rfl|⟨_,h⟩
      · exact inBandEdge _ _
      · exact Or.inl h
    · intro u h
      rcases le_or_gt u 4 with g|g
      · rcases e with rfl|⟨z,_⟩ <;> linarith
      · exact k u g ((exterior ha g).mp h)
  · rintro ⟨h,k⟩
    refine ⟨?_,fun u _ hu => k (show Spec a b u from Or.inl hu)⟩
    rcases (show 4 ≤ l from k (inBandEdge a b)).eq_or_lt with e|e
    · exact Or.inl e.symm
    · exact Or.inr ⟨e,(exterior ha e).mp h⟩
end Springs

namespace Springs

variable {a b s t w : ℝ}

/-! ## Main theorems -/
theorem spectralPartition (ha : 0 < a) (hb : 0 < b) :
    let p := P (a+b) ((a-b)^2)
    let m := M (a+b) ((a-b)^2)
    Test p ∧ Test m ∧ m (1/2) < p (1/2) ∧
    (∀ u t, Root m u → Root p t → L u < L t) ∧
    (∀ l, 4 < l → (Spec a b l ↔ ∃ t, L t = l ∧ (Root p t ∨ Root m t))) ∧
    (∀ l, l < 0 → ¬ Spec a b l) ∧
    (Mode Bdd a b 4 ↔ (a-b)^2 = H (a+b)) ∧ ¬ Mode Sq a b 4 := by
  obtain ⟨p,m,g,o,k,c,e⟩ := partition ha hb
  exact ⟨p,m,g,o,fun l h => (exterior ha h).trans (k l h),fun _ => below ha hb,c,e⟩

def Top (a b w : ℝ) := ∃ l, IsGreatest {u | Spec a b u} l ∧ Real.sqrt l = w
def Values (s : ℝ) := { w | ∃ a b, 0 < a ∧ 0 < b ∧ a+b=s ∧ Top a b w }

theorem topExists (ha : 0 < a) (hb : 0 < b) : ∃! w, Top a b w := by
  obtain ⟨t,p⟩ := peakExists (add_pos ha hb) (sq_nonneg (a-b)) (feasible ha hb).le
  have g := (isHighest ha).mp (highest ha hb p)
  refine ⟨freq t,⟨_,g,rfl⟩,?_⟩
  rintro _ ⟨l,k,rfl⟩
  exact congrArg Real.sqrt (k.unique g)

theorem spectralBudget (hs : 0 < s) : w ∈ Values s ↔
    freq (low s) ≤ w ∧ w ≤ freq (high s) ∧ (4/3 < s → w < freq (high s)) := by
  rw [← spectrumRange hs]
  constructor
  · rintro ⟨a,b,ha,hb,e,l,h,rfl⟩
    exact ⟨a,b,ha,hb,e,l,(isHighest ha).mpr h,rfl⟩
  · rintro ⟨a,b,ha,hb,e,l,h,rfl⟩
    exact ⟨a,b,ha,hb,e,l,(isHighest ha).mp h,rfl⟩

theorem sharpEnds (hs : 0 < s) :
    IsLeast (Values s) (freq (low s)) ∧ IsLUB (Values s) (freq (high s)) ∧
    (freq (high s) ∈ Values s ↔ s ≤ 4/3) := by
  have v : freq (low s) ∈ Values s := by
    obtain ⟨a,b,ha,hb,e,d⟩ := split hs le_rfl (sq_pos_of_pos hs)
    exact (spectralBudget hs).mpr ((spectrumRange hs).mp (toBudget (show Reached s (low s) from
      ⟨a,b,ha,hb,e,by rw [d]; exact lowPeak hs⟩)))
  have z := (spectralBudget hs).mp v
  refine ⟨⟨v,fun _ h => ((spectralBudget hs).mp h).1⟩,
    ⟨fun _ h => ((spectralBudget hs).mp h).2.1,?_⟩,?_⟩
  · intro x hx
    by_contra! g
    have y := hx v
    have m : (x + freq (high s))/2 ∈ Values s :=
      (spectralBudget hs).mpr ⟨by linarith,by linarith,fun _ => by linarith⟩
    have n := hx m
    linarith
  · rw [spectralBudget hs]
    constructor
    · intro e
      exact le_of_not_gt (fun g => (lt_irrefl _) (e.2.2 g))
    · intro e
      exact ⟨z.2.1,le_rfl,fun k => False.elim ((not_lt.mpr e) k)⟩

theorem sharpEquality (ha : 0 < a) (hb : 0 < b) (h : Top a b w) :
    w = freq (low (a+b)) ↔
    (a+b ≤ 2 ∧ (a-b)^2 ≤ H (a+b)) ∨ (2 < a+b ∧ a = b) := by
  obtain ⟨l,k,rfl⟩ := h
  exact minimumEquality ha hb ((isHighest ha).mpr k)

end Springs

#print axioms Springs.spectralPartition
#print axioms Springs.topExists
#print axioms Springs.spectralBudget
#print axioms Springs.sharpEnds
#print axioms Springs.sharpEquality
#print axioms Springs.comparePeak
#print axioms Springs.highTest
#print axioms Springs.plateau

