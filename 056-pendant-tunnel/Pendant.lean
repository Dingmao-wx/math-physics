import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Pendant

/-- Continuant sequence with initial values 0 and 1. -/
def s (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => z * s z (n+1) - s z n

def level (k : ℕ) : ℝ := if k ≤ 1 then 1 else if k = 2 then 4/5 else 0

lemma level_bounds (k : ℕ) : 0 ≤ level k ∧ level k ≤ 1 := by
  unfold level
  split_ifs <;> norm_num

/-- Step at physical vertex i. Array index 0 is the left ghost. -/
def Steps (z w : ℝ) (j d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i ≤ d, f (i+2) = (if i = j then z-w else z) * f (i+1) - f i

/-- Transfer through the defective site with a common length a on both sides
and k extra vertices to the right. The skew field is the sum of off-diagonal entries. -/
structure Block (z w : ℝ) (a k : ℕ) where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  det : A*D-B*C = 1
  skew : B+C = -w * s z k
  run : ∀ f, Steps z w a (2*a+k) f →
    f (2*a+k+2) = A*f 1 + B*f 0 ∧ f (2*a+k+1) = C*f 1 + D*f 0

lemma central (z w : ℝ) (k : ℕ) :
    ∃ M : Block z w 0 k, M.B = -s z (k+1) ∧ M.D = -s z k ∧
      M.A = s z (k+2) - w*s z (k+1) ∧ M.C = s z (k+1) - w*s z k := by
  induction k with
  | zero =>
    refine ⟨⟨z-w,-1,1,0,?_,?_,?_⟩,?_⟩
    · ring
    · simp [s]
    · intro f h
      have h0 := h 0 (by omega)
      simp only [if_true] at h0
      change f 2 = _ ∧ f 1 = _
      constructor <;> linarith
    · simp [s]
  | succ k ih =>
    obtain ⟨M,hB,hD,hA,hC⟩ := ih
    refine ⟨⟨z*M.A-M.C,z*M.B-M.D,M.A,M.B,?_,?_,?_⟩,?_⟩
    · linear_combination M.det
    · rw [hA,hB,hD,s]
      ring
    · intro f h
      obtain ⟨ha,hc⟩ := M.run f (fun i hi => h i (by omega))
      have he := h (k+1) (by omega)
      simp only [Nat.mul_zero, zero_add, if_neg (Nat.succ_ne_zero k)] at ha hc he ⊢
      exact ⟨by rw [he,ha,hc]; ring, ha⟩
    · dsimp
      rw [hA,hB,hD,hC]
      simp only [s]
      constructor
      · ring
      exact ⟨trivial, by ring, trivial⟩

lemma strip (z w : ℝ) (a k : ℕ) : Nonempty (Block z w a k) := by
  induction a with
  | zero => exact ⟨(central z w k).choose⟩
  | succ a ih =>
    obtain ⟨M⟩ := ih
    refine ⟨⟨z*(M.A*z+M.B)-(M.C*z+M.D), M.C-z*M.A, M.A*z+M.B, -M.A,?_,?_,?_⟩⟩
    · linear_combination M.det
    · linear_combination M.skew
    · intro f h
      obtain ⟨ha,hc⟩ := M.run (fun i => f (i+1)) (by
        intro i hi
        have e := h (i+1) (by omega)
        simpa only [Nat.succ.injEq] using e)
      have hl := h 0 (by omega)
      have hr := h (2*(a+1)+k) le_rfl
      rw [if_neg (by omega : 0 ≠ a+1)] at hl
      rw [if_neg (by omega : 2*(a+1)+k ≠ a+1)] at hr
      rw [show 2*(a+1)+k = 2*a+k+1+1 by omega] at hr ⊢
      dsimp at ha hc
      rw [hr,ha,hc,hl]
      constructor <;> ring

theorem ratio {z Q : ℝ} {a k : ℕ} (M : Block z (1/z) a k)
    (f : ℕ → ℝ) (h : Steps z (1/z) a (2*a+k) f)
    (hl : f 0 = Q*f 1) (hr : f (2*a+k+2) = Q*f (2*a+k+1)) :
    f (2*a+k+1) = (M.C+M.D*Q)*f 1 ∧
    (4+(s z k / z)^2)*(f 1*f (2*a+k+1))^2 = (f 1^2+f (2*a+k+1)^2)^2 := by
  obtain ⟨hu,hv⟩ := M.run f h
  rw [hl,hr] at hu
  rw [hl] at hv
  set x := f 1
  set y := f (2*a+k+1)
  have inv : x = (Q*M.D-M.B)*y := by
    linear_combination M.B * hv - M.D * hu - x * M.det
  have e : M.B+M.C = -(s z k/z) := by rw [M.skew, div_eq_mul_inv,div_eq_mul_inv]; ring
  have diff : x^2-y^2 = s z k/z*(x*y) := by
    linear_combination x * inv - y * hv - x*y * e
  constructor
  · linear_combination hv
  · linear_combination -(x^2-y^2+s z k/z*(x*y)) * diff

end Pendant


end


noncomputable section
namespace Pendant
open Finset Matrix

abbrev V (d : ℕ) := Fin (d+2)
variable {d j : ℕ}

def pt (d i : ℕ) : V d := ⟨min i (d+1), by omega⟩
lemma pv {i : ℕ} (h : i ≤ d+1) : (pt d i).val = i := min_eq_left h

/-- Path 0 through d with leaf d+1 attached to j. -/
def adj (d j : ℕ) : Matrix (V d) (V d) ℝ := Matrix.of fun u v =>
  if (u.val+1=v.val ∧ v.val ≤ d) ∨ (v.val+1=u.val ∧ u.val ≤ d) ∨
     (u.val=j ∧ v.val=d+1) ∨ (v.val=j ∧ u.val=d+1) then 1 else 0

lemma sym (u v : V d) : adj d j u v = adj d j v u := by
  simp only [adj,of_apply]
  split_ifs <;> first | rfl | omega

def pot (d : ℕ) (Q : ℝ) (u : V d) :=
  (if u = pt d 0 then Q else 0) + (if u = pt d d then Q else 0)

def ham (d j : ℕ) (Q : ℝ) := adj d j + diagonal (pot d Q)

lemma herm (d j : ℕ) (Q : ℝ) : (ham d j Q).IsHermitian := by
  apply IsHermitian.add
  · ext i l
    simp [sym (j:=j) l i]
  · ext i l
    simp [diagonal_apply,eq_comm]
    split_ifs <;> simp_all

lemma hrow (f : V d → ℝ) (Q : ℝ) (u : V d) :
    (ham d j Q *ᵥ f) u = (adj d j *ᵥ f) u + pot d Q u * f u := by
  rw [ham,add_mulVec,Pi.add_apply, mulVec_diagonal]
  
lemma row (hj : 0 < j) (hd : j < d) (f : V d → ℝ) (i : ℕ) (hi : i ≤ d) :
    (adj d j *ᵥ f) (pt d i) =
    (if i=0 then 0 else f (pt d (i-1))) +
    (if i=d then 0 else f (pt d (i+1))) +
    (if i=j then f (pt d (d+1)) else 0) := by
  have E : ∀ v : V d, adj d j (pt d i) v * f v =
      (if i=0 then 0 else if pt d (i-1) = v then f v else 0) +
      (if i=d then 0 else if pt d (i+1) = v then f v else 0) +
      (if i=j then (if pt d (d+1) = v then f v else 0) else 0) := by
    intro v
    simp only [adj,of_apply,pt,Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [mulVec,dotProduct,E,sum_add_distrib]
  split_ifs <;> simp

lemma leaf (_hj : 0 < j) (hd : j < d) (f : V d → ℝ) :
    (adj d j *ᵥ f) (pt d (d+1)) = f (pt d j) := by
  have E : ∀ v : V d, adj d j (pt d (d+1)) v * f v =
      if pt d j = v then f v else 0 := by
    intro v
    simp only [adj,of_apply,pt,Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp [mulVec,dotProduct,E]

lemma degree (hj : 0 < j) (hd : j < d) (u : V d) :
    ∑ v, adj d j u v ≤ 3 := by
  have e : u = pt d u.val := Fin.ext (by rw [pv (by omega)])
  have H : (adj d j *ᵥ (fun _ => 1)) u ≤ 3 := by
    rw [e]
    by_cases h : u.val ≤ d
    · rw [row hj hd _ _ h]
      split_ifs <;> norm_num
    · rw [show u.val = d+1 by omega, leaf hj hd]
      norm_num
  simpa [mulVec,dotProduct] using H




variable {Q : ℝ}

def val (d j : ℕ) (Q : ℝ) := (herm d j Q).eigenvalues
def vec (d j : ℕ) (Q : ℝ) (i : V d) : V d → ℝ :=
  ⇑((herm d j Q).eigenvectorBasis i)

lemma eig (i u : V d) :
    val d j Q i * vec d j Q i u =
    (adj d j *ᵥ vec d j Q i) u + pot d Q u * vec d j Q i u := by
  rw [← hrow]
  exact (congrFun ((herm d j Q).mulVec_eigenvectorBasis i) u).symm

lemma rows (u v : V d) : ∑ i, vec d j Q i u * vec d j Q i v =
    if u=v then 1 else 0 := by
  have h := congrArg (fun M : Matrix (V d) (V d) ℝ => M u v)
    (unitary.coe_mul_star_self (herm d j Q).eigenvectorUnitary)
  simpa [vec,Matrix.mul_apply,Matrix.one_apply] using h

lemma cols (i : V d) : ∑ u, (vec d j Q i u)^2 = 1 := by
  have h := congrArg (fun M : Matrix (V d) (V d) ℝ => M i i)
    (unitary.coe_star_mul_self (herm d j Q).eigenvectorUnitary)
  simpa [vec,Matrix.mul_apply,pow_two] using h

lemma energy (hj : 0 < j) (hd : j < d) (f : V d → ℝ)
    (hn : ∑ u, (f u)^2 = 1) :
    ∑ u, f u * (adj d j *ᵥ f) u ≤ 3 := by
  let A := adj d j
  have h : ∑ u, ∑ v, A u v * f u ^ 2 ≤ 3 := by
    calc
      _ ≤ ∑ u, 3 * f u ^ 2 := by
        refine sum_le_sum fun u _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (degree hj hd u) (sq_nonneg _)
      _ = 3 := by rw [← mul_sum,hn,mul_one]
  have h' : ∑ u, ∑ v, A u v * f v ^ 2 ≤ 3 := by
    rw [sum_comm]
    convert h using 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [show A v u = A u v from sym v u]
  have hb : 2 * (∑ u, f u * (A *ᵥ f) u) ≤
      ∑ u, ∑ v, (A u v * f u ^ 2 + A u v * f v ^ 2) := by
    simp only [mulVec,dotProduct,mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have hp : 0 ≤ A u v := by simp only [A,adj,of_apply]; split <;> norm_num
    nlinarith only [mul_nonneg hp (sq_nonneg (f u - f v))]
  simp only [sum_add_distrib] at hb
  change ∑ u, f u * (A *ᵥ f) u ≤ 3
  linarith

lemma upper (hj : 0 < j) (hd : j < d) (i : V d) :
    val d j Q i ≤ Q*((vec d j Q i (pt d 0))^2+(vec d j Q i (pt d d))^2)+3 := by
  let f := vec d j Q i
  have e : ∀ u, val d j Q i * (f u)^2 =
      f u * (adj d j *ᵥ f) u + pot d Q u * (f u)^2 := by
    intro u
    dsimp [f]
    linear_combination vec d j Q i u * eig (Q:=Q) (j:=j) i u
  have h := sum_congr (s₁:=univ) rfl (fun u _ => e u)
  rw [← mul_sum,show ∑ u, f u ^ 2 = 1 from cols i,mul_one,sum_add_distrib] at h
  simp only [pot,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at h
  change val d j Q i ≤ Q*(f (pt d 0)^2+f (pt d d)^2)+3
  linarith [energy hj hd f (cols i)]

end Pendant

end


noncomputable section
namespace Pendant
open Finset Matrix
variable {d j : ℕ} {Q : ℝ}

lemma ends (hj : 0 < j) (hd : j < d) : pt d 0 ≠ pt d d := by
  simp [pt,Fin.ext_iff]; omega

def mass (X Y : V d → ℝ) (i : V d) := X i ^ 2 + Y i ^ 2
def left (d j : ℕ) (Q : ℝ) (i : V d) := vec d j Q i (pt d 0)
def right (d j : ℕ) (Q : ℝ) (i : V d) := vec d j Q i (pt d d)

lemma normrow (u : V d) : ∑ i, vec d j Q i u ^ 2 = 1 := by
  simpa [sq] using rows (j:=j) (Q:=Q) u u

lemma boundM (hj : 0 < j) (hd : j < d) (i : V d) :
    mass (left d j Q) (right d j Q) i ≤ 1 := by
  have h := sum_le_sum_of_subset_of_nonneg
    (subset_univ ({pt d 0,pt d d} : Finset (V d)))
    (fun u _ _ => sq_nonneg (vec d j Q i u))
  rw [cols,sum_pair (ends hj hd)] at h
  exact h

lemma moment (hj : 0 < j) (hd : j < d) :
    ∑ i, (val d j Q i-Q)^2 * mass (left d j Q) (right d j Q) i = 2 := by
  have E : ∀ i, (val d j Q i-Q)^2 * mass (left d j Q) (right d j Q) i =
      vec d j Q i (pt d 1)^2 + vec d j Q i (pt d (d-1))^2 := by
    intro i
    have hl := eig (Q:=Q) (j:=j) i (pt d 0)
    have hr := eig (Q:=Q) (j:=j) i (pt d d)
    rw [row hj hd _ 0 (by omega)] at hl
    rw [row hj hd _ d le_rfl] at hr
    simp only [pot,ends hj hd,Ne.symm (ends hj hd), if_true, if_false,
      if_neg (by omega : 0 ≠ d),if_neg (by omega : 0 ≠ j),
      if_neg (by omega : d ≠ 0),if_neg (by omega : d ≠ j),add_zero,zero_add] at hl hr
    unfold mass left right
    rw [mul_add,← mul_pow,← mul_pow,sub_mul,hl,sub_mul,hr]
    ring
  simp_rw [E]
  rw [sum_add_distrib,normrow,normrow]
  norm_num

lemma stepsChain (hj : 0 < j) (hd : j < d) (i : V d) (hz : val d j Q i ≠ 0) :
    ∃ f : ℕ → ℝ, Steps (val d j Q i) (1/val d j Q i) j d f ∧
    f 0 = Q*f 1 ∧ f (d+2) = Q*f (d+1) ∧ f 1 = left d j Q i ∧ f (d+1) = right d j Q i := by
  let g := vec d j Q i
  let f := fun t : ℕ => if t=0 then Q*g (pt d 0) else
    if t=d+2 then Q*g (pt d d) else g (pt d (t-1))
  have hf (r : ℕ) (hr : r ≤ d) : f (r+1) = g (pt d r) := by
    simp [f,show r ≠ d+1 by omega]
  have h0 : f 0 = Q*g (pt d 0) := by simp [f]
  have he : f (d+2) = Q*g (pt d d) := by simp [f]
  refine ⟨f,?_,by rw [h0,hf 0 (by omega)],by rw [he,hf d le_rfl],hf 0 (by omega),hf d le_rfl⟩
  have hL := eig (Q:=Q) (j:=j) i (pt d (d+1))
  rw [leaf hj hd, show pot d Q (pt d (d+1)) = 0 by
    simp [pot,pt,Fin.ext_iff]] at hL
  have hl : g (pt d (d+1)) = 1/val d j Q i * g (pt d j) := by
    apply mul_left_cancel₀ hz
    rw [← mul_assoc, mul_one_div_cancel hz]
    dsimp [g]
    linarith
  intro r hr
  have h := eig (Q:=Q) (j:=j) i (pt d r)
  rw [row hj hd _ r hr] at h
  have hp : pot d Q (pt d r) = (if r=0 then Q else 0)+(if r=d then Q else 0) := by
    simp only [pot,Fin.ext_iff,pv (by omega : r ≤ d+1),pv (by omega : 0 ≤ d+1),pv (by omega : d ≤ d+1)]
  rw [hp] at h
  change val d j Q i * g _ = _ at h
  have hprev : f r = (if r=0 then 0 else g (pt d (r-1))) + (if r=0 then Q else 0)*g (pt d r) := by
    cases r with
    | zero => simp [h0]
    | succ r => simp [hf r (by omega)]
  have hn : f (r+2) = (if r=d then 0 else g (pt d (r+1))) + (if r=d then Q else 0)*g (pt d r) := by
    by_cases e : r=d
    · subst r; simp [he]
    · simp [e,hf (r+1) (by omega)]
  rw [hf r hr,hprev,hn]
  dsimp [g] at hl h ⊢
  rw [hl] at h
  by_cases e : r=j
  · subst r; rw [if_pos rfl] at h ⊢; linarith
  · rw [if_neg e] at h ⊢; linarith

end Pendant

end

noncomputable section
namespace Pendant
open Finset
variable {d j : ℕ} {Q : ℝ}
variable {X Y v : V d → ℝ}

def rest (i l : V d) := (univ : Finset (V d)) \ {i,l}
lemma cut {R : Type} [AddCommMonoid R] (f : V d → R) {i l : V d} (h : i ≠ l) :
    (∑ r, f r) = (∑ r ∈ rest i l, f r) + (f i + f l) := by
  unfold rest
  rw [← sum_pair h, sum_sdiff (subset_univ _)]

lemma choosePair (hQ : 100 ≤ Q)
    (ht : ∑ i, mass X Y i = 2)
    (hm : ∑ i, (v i-Q)^2 * mass X Y i = 2)
    (hu : ∀ i, mass X Y i ≤ 1)
    (he : ∀ i, v i ≤ Q*mass X Y i + 3) :
    ∃ i l, i ≠ l ∧ 4*Q/5 ≤ v i ∧ 4*Q/5 ≤ v l ∧
    (∀ r, 4*Q/5 ≤ v r → r=i ∨ r=l) ∧
    (∑ r ∈ rest i l, mass X Y r) ≤ 50/Q^2 := by
  have qp : 0 < Q := by linarith
  let H := univ.filter (fun i => 4*Q/5 ≤ v i)
  let L := (univ : Finset (V d)) \ H
  have mn (i : V d) : 0 ≤ mass X Y i := by unfold mass; positivity
  have ll : ∑ i ∈ L, mass X Y i ≤ 50/Q^2 := by
    apply (le_div_iff₀ (by positivity : 0 < Q^2)).2
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ L, 25*((v i-Q)^2 * mass X Y i) := by
        refine sum_le_sum fun i hi => ?_
        have hh : v i < 4*Q/5 := by simpa [L,H] using hi
        have hh' : Q^2 ≤ 25*(v i-Q)^2 := by
          nlinarith [mul_nonneg (show 0 ≤ 4*Q-5*v i by linarith) (show 0 ≤ 6*Q-5*v i by linarith)]
        rw [← mul_assoc,mul_comm (mass X Y i)]
        exact mul_le_mul_of_nonneg_right hh' (mn i)
      _ ≤ ∑ i, 25*((v i-Q)^2 * mass X Y i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by have := mn i; positivity)
      _ = 50 := by rw [← mul_sum,hm]; norm_num
  have tot : (∑ i ∈ L, mass X Y i) + (∑ i ∈ H, mass X Y i) = 2 := by
    rw [← ht]; exact sum_sdiff (subset_univ H)
  have low : 50/Q^2 < 1 := by rw [div_lt_iff₀ (by positivity : 0 < Q^2)]; nlinarith
  have ub : ∑ i ∈ H, mass X Y i ≤ (H.card : ℝ) := by
    simpa using sum_le_sum (s:=H) (fun i _ => hu i)
  have lb : (H.card : ℝ) * (3/4) ≤ ∑ i ∈ H, mass X Y i := by
    have h : ∀ i ∈ H, 3/4 ≤ mass X Y i := by
      intro i hi
      have hh : 4*Q/5 ≤ v i := (mem_filter.mp hi).2
      apply le_of_mul_le_mul_left _ qp
      linarith [he i]
    simpa using sum_le_sum h
  have nn := sum_nonneg (s:=L) fun i _ => mn i
  have hc : H.card = 2 := by
    have h1 : (1:ℝ) < H.card := by linarith
    have h2 : (H.card:ℝ) < 3 := by linarith
    have a : 1 < H.card := by exact_mod_cast h1
    have b : H.card < 3 := by exact_mod_cast h2
    omega
  obtain ⟨i,l,hil,hh⟩ := card_eq_two.mp hc
  have eq (r : V d) : 4*Q/5 ≤ v r ↔ r=i ∨ r=l := by
    have h : r ∈ H ↔ r=i ∨ r=l := by rw [hh]; simp
    simpa [H] using h
  refine ⟨i,l,hil,(eq i).mpr (.inl rfl),(eq l).mpr (.inr rfl),fun r => (eq r).mp,?_⟩
  unfold L at ll
  rw [hh] at ll
  exact ll

lemma distinct {i l : V d} (hil : i ≠ l)
    (hx : ∑ r, X r ^ 2 = 1) (hy : ∑ r, Y r ^ 2 = 1) (hp : ∑ r, X r * Y r = 0)
    (h : ∑ r ∈ rest i l, mass X Y r < 1)
    (b : ℝ) (hi : Y i = b*X i) (hl : Y l = b*X l) : False := by
  have e : ∑ r, (Y r-b*X r)^2 = 1+b^2 := by
    simp_rw [show ∀ r, (Y r-b*X r)^2 = Y r^2 + b^2 * X r^2 - 2*b*(X r*Y r) by intro; ring]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hx,hy,hp]; ring
  rw [cut _ hil,hi,hl] at e
  have bound : (∑ r ∈ rest i l, (Y r-b*X r)^2) ≤ (1+b^2)*∑ r ∈ rest i l, mass X Y r := by
    rw [mul_sum]
    refine sum_le_sum fun r _ => ?_
    unfold mass
    nlinarith only [sq_nonneg (X r+b*Y r)]
  have hh := mul_lt_mul_of_pos_left h (by positivity : 0 < 1+b^2)
  linarith

end Pendant
end


noncomputable section
namespace Pendant

lemma growth {z : ℝ} (hz : 2 ≤ z) (i : ℕ) :
    0 ≤ s z i ∧ s z i ≤ s z (i+1) := by
  induction i with
  | zero => simp [s]
  | succ i ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [show s z (i+1+1) = z*s z (i+1)-s z i from s.eq_3 ..]
    nlinarith [ih.1,ih.2]

lemma bigS {z : ℝ} (hz : 2 ≤ z) (k : ℕ) (hk : 3 ≤ k) :
    z-1 ≤ s z k / z := by
  have h := monotone_nat_of_le_succ (f:=s z) (fun i => (growth hz i).2) hk
  rw [le_div_iff₀ (by linarith : 0 < z)]
  apply le_trans _ h
  simp [s]; nlinarith

lemma mix {k : ℕ} {Q z m p : ℝ} (hq : 100 ≤ Q) (hz : 4*Q/5 ≤ z)
    (hm : 1-50/Q^2 ≤ m) (hu : m ≤ 1) (hn : 0 ≤ m)
    (e : (4+(s z k / z)^2)*p^2 = m^2) :
    |4*p^2-level k| ≤ 120/Q^2 := by
  have qp : 0 < Q := by linarith
  have zp : 0 < z := by linarith
  have a : 4*p^2 ≤ m^2 := by nlinarith only [e,mul_nonneg (sq_nonneg (s z k/z)) (sq_nonneg p)]
  have b : m^2 ≤ 1 := by nlinarith
  have c : 1-m^2 ≤ 100/Q^2 := by
    have ee : 100/Q^2 = 2*(50/Q^2) := by ring
    rw [ee]; nlinarith only [hm,sq_nonneg (1-m)]
  have t : 0 ≤ 1/Q^2 := by positivity
  have t' : 0 ≤ 120/Q^2 := by positivity
  have ht : 100/Q^2 + 4/Q^2 ≤ 120/Q^2 := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have ht2 : 0 ≤ 4/Q^2 := by positivity
  by_cases hk : 3 ≤ k
  · have hg := bigS (by linarith : 2 ≤ z) k hk
    have h : Q^2 ≤ 4*(s z k/z)^2 := by nlinarith
    rw [show level k = 0 by simp [level,show ¬ k ≤ 1 by omega,show k ≠ 2 by omega],
      sub_zero,abs_of_nonneg (by positivity),le_div_iff₀ (by positivity : 0 < Q^2)]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),e,b,sq_nonneg p]
  have hk' : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases hk' with rfl|rfl|rfl
  · norm_num [s,level] at e ⊢
    rw [abs_le]; constructor <;> linarith
  · have he : (1/z)^2 ≤ 4/Q^2 := by
      rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    norm_num [s,level] at e ⊢
    have hh := mul_le_mul_of_nonneg_left (show p^2 ≤ 1 by linarith) (sq_nonneg (1/z))
    norm_num at hh he
    rw [abs_le]; constructor <;> linarith
  · norm_num [s,level,div_self zp.ne'] at e ⊢
    rw [abs_le]; constructor <;> linarith

end Pendant

end


noncomputable section
namespace Pendant
open Finset
variable {d : ℕ} {X Y v : V d → ℝ}

def phase (z t : ℝ) : ℂ := Complex.exp ((t*z:ℝ) * Complex.I)

@[simp] lemma phase_norm (z t : ℝ) : ‖phase z t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp_ofReal_mul_I]

lemma phase_diff (z w t : ℝ) : ‖phase z t - phase w t‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by simp; norm_num)

lemma opposite {z w : ℝ} (hne : z ≠ w) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖phase z t - phase w t‖ = 2 := by
  have step {u v : ℝ} (h : v < u) :
      ∃ t : ℝ, 0 ≤ t ∧ ‖phase u t - phase v t‖ = 2 := by
    let t := Real.pi / (u-v)
    have hp : 0 < u-v := sub_pos.mpr h
    have e : t*u = Real.pi + t*v := by
      have e' : t*(u-v) = Real.pi := div_mul_cancel₀ _ hp.ne'
      linarith
    refine ⟨t,by unfold t; positivity,?_⟩
    have eq : phase u t - phase v t = (-2:ℂ)*phase v t := by
      unfold phase
      rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
      ring
    rw [eq,norm_mul,phase_norm]; simp
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨t,ht,he⟩ := step h
    exact ⟨t,ht,by rw [norm_sub_rev,he]⟩
  · exact step h

def amp (X Y v : V d → ℝ) (t : ℝ) : ℂ :=
  ∑ r, ((X r * Y r : ℝ) : ℂ) * phase (v r) t

lemma prod_le (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]

lemma wave {i l : V d} (hil : i ≠ l) (ht : ∑ r, mass X Y r = 2)
    (hp : ∑ r, X r * Y r = 0) (hu : mass X Y i ≤ 1) (t : ℝ) :
    |‖amp X Y v t‖^2 - 4*(X i*Y i)^2 * (‖phase (v i) t-phase (v l) t‖^2/4)| ≤
      2 * ∑ r ∈ rest i l, mass X Y r := by
  let z := fun r => phase (v r) t
  let g := fun r => ((X r*Y r : ℝ):ℂ) * (z r-z l)
  have sub : amp X Y v t = (∑ r ∈ rest i l, g r) + g i := by
    have h : ∑ r, g r = amp X Y v t := by
      simp only [g,mul_sub,sum_sub_distrib,← sum_mul,← Complex.ofReal_sum,hp,Complex.ofReal_zero,
        zero_mul,sub_zero]
      rfl
    rw [← h,cut _ hil,show g l = 0 by simp [g],add_zero]
  have small : ∀ r, ‖g r‖ ≤ mass X Y r := by
    intro r
    unfold g z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (phase_diff _ _ _) (abs_nonneg _)).trans
      (by rw [mul_comm]; exact prod_le _ _)
  have ha : ‖amp X Y v t‖ ≤ 1 := by
    unfold amp
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ r, mass X Y r / 2 := by
        refine sum_le_sum fun r _ => ?_
        rw [norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
        unfold mass; linarith [prod_le (X r) (Y r)]
      _ = 1 := by rw [← sum_div,ht]; norm_num
  have hdiff : |‖amp X Y v t‖-‖g i‖| ≤ ∑ r ∈ rest i l, mass X Y r := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [sub,add_sub_cancel_right]
    exact (norm_sum_le _ _).trans (sum_le_sum fun r _ => small r)
  have hb := (small i).trans hu
  have eq : 4*(X i*Y i)^2 * (‖phase (v i) t-phase (v l) t‖^2/4) = ‖g i‖^2 := by
    unfold g z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow |X i*Y i|,sq_abs]; ring
  rw [eq,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) hdiff (abs_nonneg _) (by norm_num)

end Pendant

end


noncomputable section
namespace Pendant
open Finset Filter Topology

/-- Squared modulus of the spectral expansion of the endpoint propagator. -/
def prob (d j : ℕ) (Q t : ℝ) := ‖amp (left d j Q) (right d j Q) (val d j Q) t‖^2

def fidelity (d j : ℕ) (Q : ℝ) := sSup (prob d j Q '' Set.Ici (0:ℝ))

/-- The path is numbered from a nearest endpoint of the attachment. -/
theorem uniform {a : ℕ} (ha : 0 < a) (k : ℕ) {Q : ℝ} (hq : 100 ≤ Q) :
    let d := 2*a+k
    let v := val d a Q
    ∃ i l : V d, i ≠ l ∧ v i ≠ v l ∧ 4*Q/5 ≤ v i ∧ 4*Q/5 ≤ v l ∧
      (∀ r, 4*Q/5 ≤ v r → r=i ∨ r=l) ∧
      ∀ t : ℝ, |prob d a Q t - level k * (‖phase (v i) t - phase (v l) t‖^2/4)| ≤ 220/Q^2 := by
  let d := 2*a+k
  let v := val d a Q
  let X := left d a Q
  let Y := right d a Q
  have hd : a < d := by unfold d; omega
  have hx : ∑ r, X r ^ 2 = 1 := normrow _
  have hy : ∑ r, Y r ^ 2 = 1 := normrow _
  have hp : ∑ r, X r * Y r = 0 := by
    simpa only [if_neg (ends ha hd)] using rows (j:=a) (Q:=Q) (pt d 0) (pt d d)
  have ht : ∑ r, mass X Y r = 2 := by
    unfold mass; rw [sum_add_distrib,hx,hy]; norm_num
  have hu : ∀ i, mass X Y i ≤ 1 := boundM ha hd
  obtain ⟨i,l,hil,hi,hl,hs,hr⟩ := choosePair (v:=v) hq ht (moment ha hd) hu (upper ha hd)
  have hz : 0 < v i := by linarith
  obtain ⟨M⟩ := strip (v i) (1/v i) a k
  have R (r : V d) (e : v r = v i) :
      Y r = (M.C+M.D*Q)*X r ∧
      (4+(s (v i) k / v i)^2)*(X r*Y r)^2 = (mass X Y r)^2 := by
    obtain ⟨f,hh,h0,he,hx',hy'⟩ := stepsChain (Q:=Q) ha hd r (show v r ≠ 0 by rw [e]; exact hz.ne')
    change Steps (v r) (1/v r) a d f at hh
    rw [e] at hh
    have h := ratio M f hh h0 he
    change f (2*a+k+1) = Y r at hy'
    change f 1 = X r at hx'
    rw [hy',hx'] at h
    exact h
  have qp : 0 < Q := by linarith
  have neq : v i ≠ v l := by
    intro e
    have e' : 50/Q^2 < 1 := by rw [div_lt_iff₀ (by positivity : 0 < Q^2)]; nlinarith
    exact distinct hil hx hy hp (hr.trans_lt e') _ (R i rfl).1 (R l e.symm).1
  refine ⟨i,l,hil,neq,hi,hl,hs,?_⟩
  intro t
  have hcut := cut (mass X Y) hil
  have hm : 1-50/Q^2 ≤ mass X Y i := by linarith [hu l]
  have hn : 0 ≤ mass X Y i := by unfold mass; positivity
  have H := mix hq hi hm (hu i) hn (R i rfl).2
  have W := wave (v:=v) hil ht hp (hu i) t
  let u := ‖phase (v i) t-phase (v l) t‖^2/4
  have ub : u ≤ 1 := by
    unfold u
    nlinarith [phase_diff (v i) (v l) t,norm_nonneg (phase (v i) t-phase (v l) t)]
  have un : 0 ≤ u := by unfold u; positivity
  have b : |(4*(X i*Y i)^2-level k)*u| ≤ 120/Q^2 := by
    rw [abs_mul,abs_of_nonneg un]
    exact (mul_le_of_le_one_right (abs_nonneg _) ub).trans H
  change |‖amp X Y v t‖^2 - level k * u| ≤ _
  change |‖amp X Y v t‖^2 - 4*(X i*Y i)^2 * u| ≤ _ at W
  have E : 220/Q^2 = 2*(50/Q^2)+120/Q^2 := by ring
  rw [E,abs_le]
  constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,(abs_le.mp W).1,(abs_le.mp W).2]

theorem peak {a : ℕ} (ha : 0 < a) (k : ℕ) {Q : ℝ} (hq : 100 ≤ Q) :
    |fidelity (2*a+k) a Q - level k| ≤ 220/Q^2 := by
  obtain ⟨i,l,_,hne,_,_,_,h⟩ := uniform ha k hq
  let S := prob (2*a+k) a Q '' Set.Ici (0:ℝ)
  have up : ∀ y ∈ S, y ≤ level k + 220/Q^2 := by
    rintro _ ⟨t,_,rfl⟩
    have h' (x y : ℝ) : level k * (‖phase x t-phase y t‖^2/4) ≤ level k := by
      apply mul_le_of_le_one_right (level_bounds k).1
      nlinarith [phase_diff x y t,norm_nonneg (phase x t-phase y t)]
    have hh := (abs_le.mp (h t)).2
    linarith [h' (val (2*a+k) a Q i) (val (2*a+k) a Q l)]
  obtain ⟨t,ht,e⟩ := opposite hne
  have mem : prob (2*a+k) a Q t ∈ S := ⟨t,ht,rfl⟩
  have lb := (abs_le.mp (h t)).1
  rw [e] at lb
  unfold fidelity
  rw [abs_le]
  constructor
  · linarith [le_csSup (show BddAbove S from ⟨_,up⟩) mem]
  · linarith [csSup_le (show S.Nonempty from ⟨_,mem⟩) up]




theorem moving (a k : ℝ → ℕ) (ha : ∀ Q, 0 < a Q) :
    Tendsto (fun Q => fidelity (2*a Q+k Q) (a Q) Q - level (k Q)) atTop (𝓝 0) := by
  have h : Tendsto (fun Q : ℝ => 220/Q^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop (100:ℝ)] with Q hQ
  rw [Real.norm_eq_abs]
  exact peak (ha Q) (k Q) hQ

theorem limit {a : ℕ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fidelity (2*a+k) a) atTop (𝓝 (level k)) := by
  have h := moving (fun _ => a) (fun _ => k) (fun _ => ha)
  simpa using h.add (tendsto_const_nhds (x:=level k))

theorem full_iff (a k : ℝ → ℕ) (ha : ∀ Q, 0 < a Q) :
    Tendsto (fun Q => fidelity (2*a Q+k Q) (a Q) Q) atTop (𝓝 1) ↔
      ∀ᶠ Q in atTop, k Q ≤ 1 := by
  have h := moving a k ha
  constructor
  · intro ht
    have hh : Tendsto (fun Q => level (k Q)) atTop (𝓝 1) := by
      simpa using ht.sub h
    filter_upwards [hh.eventually (eventually_gt_nhds (by norm_num : (4:ℝ)/5 < 1))] with Q he
    change 4/5 < level (k Q) at he
    by_contra hn
    unfold level at he
    rw [if_neg hn] at he
    split at he <;> norm_num at he
  · intro he
    have hh : Tendsto (fun Q => level (k Q)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with Q hQ
      simp [level,hQ]
    simpa using h.add hh

#print axioms uniform
#print axioms peak
#print axioms limit
#print axioms moving
#print axioms full_iff
end Pendant

end

noncomputable section
namespace Pendant
open Filter Topology

lemma discrete (i j : ℕ) (h : |level i - level j| < 1/5) : level i = level j := by
  rw [abs_lt] at h
  unfold level at *
  split_ifs at * <;> norm_num at *

/-- For arbitrary moving arms the limit exists at L exactly when the level stabilizes at L. -/
theorem classification (a k : ℝ → ℕ) (ha : ∀ Q, 0 < a Q) (L : ℝ) :
    Tendsto (fun Q => fidelity (2*a Q+k Q) (a Q) Q) atTop (𝓝 L) ↔
      ∀ᶠ Q in atTop, level (k Q) = L := by
  have h := moving a k ha
  constructor
  · intro ht
    have hh : Tendsto (fun Q => level (k Q)) atTop (𝓝 L) := by
      simpa using ht.sub h
    have near := (Metric.tendsto_nhds.mp hh) (1/10) (by norm_num)
    obtain ⟨x,hx⟩ := near.exists
    have stable : ∀ᶠ Q in atTop, level (k Q) = level (k x) := by
      filter_upwards [near] with Q hQ
      apply discrete
      rw [← Real.dist_eq]
      have b := dist_triangle_right (level (k Q)) (level (k x)) L
      change dist (level (k x)) L < 1/10 at hx
      change dist (level (k Q)) L < 1/10 at hQ
      linarith
    have hL : L = level (k x) := tendsto_nhds_unique hh (tendsto_const_nhds.congr' (stable.mono fun _ e => e.symm))
    rwa [hL]
  · intro he
    have hh : Tendsto (fun Q => level (k Q)) atTop (𝓝 L) :=
      tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
    simpa using h.add hh

#print axioms classification
end Pendant
end



