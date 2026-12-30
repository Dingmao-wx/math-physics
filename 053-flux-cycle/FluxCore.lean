import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

open Matrix Complex
namespace Flux
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Real-parameter exponential of the complex generator -iA. -/
noncomputable def flow (A : Matrix ι ι ℂ) (t : ℝ) := NormedSpace.exp ℝ (t • ((-I) • A))

@[simp] theorem flow_zero (A : Matrix ι ι ℂ) : flow A 0 = 1 := by
  simp [flow, NormedSpace.exp_zero]

theorem flow_comm (A : Matrix ι ι ℂ) (t : ℝ) :
    A * flow A t = flow A t * A :=
  ((Commute.refl A).smul_right (-I) |>.smul_right t |>.exp_right ℝ).eq

theorem flow_unit (A : Matrix ι ι ℂ) (ha : Aᴴ = A) (t : ℝ) :
    flow A t * (flow A t)ᴴ = 1 := by
  let T := t • ((-I) • A)
  have h : Tᴴ = -T := by simp [T, Matrix.conjTranspose_smul, ha, star_def]
  unfold flow
  rw [← Matrix.exp_conjTranspose, show (t • ((-I) • A))ᴴ = -T from h,
    ← Matrix.exp_add_of_commute ℝ T (-T) (Commute.refl T).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

theorem flow_bound (A : Matrix ι ι ℂ) (ha : Aᴴ = A) (t : ℝ) (i j : ι) :
    ‖flow A t i j‖ ≤ 1 := by
  have e := congrArg (fun B : Matrix ι ι ℂ => B i i) (flow_unit A ha t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.mul_conj,
    Matrix.one_apply_eq, ← Complex.ofReal_sum] at e
  have he : ∑ k, Complex.normSq (flow A t i k) = 1 := by exact_mod_cast e
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [one_pow, ← Complex.normSq_eq_norm_sq, ← he]
  exact Finset.single_le_sum (f := fun k => Complex.normSq (flow A t i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem flow_deriv (A : Matrix ι ι ℂ) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s => flow A s i j) (-I * (A * flow A t) i j) t := by
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have hh := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' ((-I) • A) t)
  rw [Matrix.smul_mul] at hh
  exact hh

noncomputable def wave (A : Matrix ι ι ℂ) (j : ι) (E t : ℝ) (i : ι) :=
  Complex.exp (↑(E*t) * I) * flow A t i j

@[simp] theorem wave_norm (A : Matrix ι ι ℂ) (j : ι) (E t : ℝ) (i : ι) :
    ‖wave A j E t i‖ = ‖flow A t i j‖ := by
  simp only [wave, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem wave_deriv (A : Matrix ι ι ℂ) (j : ι) (E t : ℝ) (i : ι) :
    HasDerivAt (fun s => wave A j E s i)
      (-I * ((A *ᵥ wave A j E t) i - E * wave A j E t i)) t := by
  have hp := ((((hasDerivAt_id' t).const_mul E).ofReal_comp).mul_const I).cexp
  have he := hp.mul (flow_deriv A t i j)
  have hx : (A *ᵥ wave A j E t) i = Complex.exp (↑(E*t)*I) * (A * flow A t) i j := by
    simp only [mulVec, dotProduct, wave, mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [hx]
  convert he using 1
  simp only [wave, ofReal_mul, ofReal_one]
  ring

end Flux

open Matrix Complex
noncomputable section
namespace Flux

abbrev Site (m : ℕ) := Fin (m+2)
abbrev R (m : ℕ) : Site m := Fin.last (m+1)
variable {m : ℕ}

@[simp] theorem rne : R m ≠ 0 := by simp [R]
@[simp] theorem lne : (0 : Site m) ≠ R m := Ne.symm rne

/-- Path adjacency with unit hopping and endpoint potentials Q+d and Q-d. -/
def path (m : ℕ) (Q d : ℝ) : Matrix (Site m) (Site m) ℂ :=
  Matrix.of fun i j =>
    (if i = 0 ∧ j = 0 then (↑Q + ↑d : ℂ) else 0) +
    (if i = R m ∧ j = R m then (↑Q - ↑d : ℂ) else 0) +
    (if i.val + 1 = j.val then 1 else 0) +
    (if j.val + 1 = i.val then 1 else 0)

theorem symH (m : ℕ) (Q d : ℝ) (i j : Site m) : path m Q d i j = path m Q d j i := by
  simp only [path, Matrix.of_apply, and_comm]
  ring

theorem herm (m : ℕ) (Q d : ℝ) : (path m Q d)ᴴ = path m Q d := by
  ext i j : 1
  rw [conjTranspose_apply, symH m Q d j i]
  simp [path, star_def]
  split_ifs <;> simp

abbrev nearL (m : ℕ) : Site m := ⟨1, by omega⟩
abbrev nearR (m : ℕ) : Site m := ⟨m, by omega⟩
def prev (i : Site m) : Site m := ⟨i.val - 1, by omega⟩
def nextS (i : Site m) (hi : i ≠ R m) : Site m :=
  ⟨i.val + 1, by have : i.val ≠ m+1 := fun h => hi (Fin.ext h); omega⟩

theorem rowL (Q d : ℝ) (v : Site m → ℂ) :
    (path m Q d *ᵥ v) 0 = (↑Q + ↑d) * v 0 + v (nearL m) := by
  have h (j : Site m) : (1 = j.val) ↔ (j = nearL m) := by
    rw [Fin.ext_iff]; exact eq_comm
  simp [mulVec, dotProduct, path, h, add_mul, ite_mul, Finset.sum_add_distrib]

theorem rowR (Q d : ℝ) (v : Site m → ℂ) :
    (path m Q d *ᵥ v) (R m) = (↑Q - ↑d) * v (R m) + v (nearR m) := by
  have h (j : Site m) : (j.val + 1 = (R m).val) ↔ j = nearR m := by
    rw [Fin.ext_iff]; simp [R, nearR]
  have h' (j : Site m) : (R m).val + 1 ≠ j.val := by simp [R]; omega
  simp only [mulVec, dotProduct, path, of_apply, h, if_neg (h' _), rne, false_and, ↓reduceIte,
    true_and, add_mul, ite_mul, Finset.sum_add_distrib]
  simp

theorem rowM (Q d : ℝ) (v : Site m → ℂ) (i : Site m) (hl : i ≠ 0) (hr : i ≠ R m) :
    (path m Q d *ᵥ v) i = v (nextS i hr) + v (prev i) := by
  have h (j : Site m) : (j.val + 1 = i.val) ↔ j = prev i := by
    have : i.val ≠ 0 := fun e => hl (Fin.ext e)
    rw [Fin.ext_iff]; simp only [prev]; omega
  have h' (j : Site m) : (i.val + 1 = j.val) ↔ j = nextS i hr := by
    rw [Fin.ext_iff]; exact eq_comm
  simp [mulVec, dotProduct, path, h, h', hl, hr, add_mul, ite_mul, Finset.sum_add_distrib]

/-- Geometric test column based at vertex zero. -/
def left (q : ℝ) (i : Site m) : ℂ := ↑q ^ i.val
def right (q : ℝ) (i : Site m) : ℂ := ↑q ^ i.rev.val
def tail (m : ℕ) (q : ℝ) := q^(m+1)
def b (m : ℕ) (q d : ℝ) := q^m - (q+d)*tail m q

theorem geometric {q Q : ℝ} (hq : Q*q = 1) (k : ℕ) (hk : k ≠ 0) :
    (q : ℂ)^(k+1) + (q : ℂ)^(k-1) = (↑Q + ↑q) * (q : ℂ)^k := by
  obtain _ | k := k
  · contradiction
  have hc : (Q : ℂ) * ↑q = 1 := by exact_mod_cast hq
  simp only [Nat.add_sub_cancel, pow_succ]
  linear_combination -((q : ℂ)^k) * hc

theorem eigL {q Q : ℝ} (hq : Q*q = 1) (d : ℝ) (i : Site m) :
    (path m Q d *ᵥ left q) i = ↑(Q+q) * left q i +
      (if i = 0 then ↑d else 0) + (if i = R m then ↑(b m q d) else 0) := by
  by_cases hl : i = 0
  · subst i
    rw [rowL]
    simp [left, nearL]
    ring
  by_cases hr : i = R m
  · subst i
    rw [rowR]
    simp [left, nearR, b, tail, R, pow_succ]
    ring
  rw [rowM Q d _ i hl hr, if_neg hl, if_neg hr, add_zero, add_zero, ofReal_add]
  exact geometric hq i.val (fun e => hl (Fin.ext e))

theorem eigR {q Q : ℝ} (hq : Q*q = 1) (d : ℝ) (i : Site m) :
    (path m Q d *ᵥ right q) i = ↑(Q+q) * right q i +
      (if i = 0 then ↑(b m q (-d)) else 0) + (if i = R m then -↑d else 0) := by
  by_cases hl : i = 0
  · subst i
    rw [rowL]
    simp [right, nearL, b, tail, R, Fin.val_rev, pow_succ]
    ring
  by_cases hr : i = R m
  · subst i
    rw [rowR]
    simp [right, nearR, R, Fin.val_rev]
    ring
  rw [rowM Q d _ i hl hr, if_neg hl, if_neg hr, add_zero, add_zero, ofReal_add, add_comm]
  have hv : i.val ≠ 0 := fun e => hl (Fin.ext e)
  have hu : i.val ≠ m+1 := fun e => hr (Fin.ext e)
  have h1 : (prev i).rev.val = i.rev.val + 1 := by simp only [prev, Fin.val_rev]; omega
  have h2 : (nextS i hr).rev.val = i.rev.val - 1 := by simp only [nextS, Fin.val_rev]; omega
  simp only [right, h1, h2]
  exact geometric hq _ (by rw [Fin.val_rev]; omega)

theorem geom {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/2) (k : ℕ) :
    ∑ i : Fin k, q^i.val ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← Finset.sum_mul]
    nlinarith


open scoped ComplexConjugate
def A (m : ℕ) (Q : ℝ) (w : ℂ) : Matrix (Site m) (Site m) ℂ :=
  Matrix.of fun i j => path m 0 0 i j +
    (if i = 0 ∧ j = 0 then (Q : ℂ) else 0) +
    (if i = 0 ∧ j = R m then conj w else 0) +
    (if i = R m ∧ j = 0 then w else 0)

theorem act (Q : ℝ) (w : ℂ) (v : Site m → ℂ) (i : Site m) :
    (A m Q w *ᵥ v) i = (path m 0 0 *ᵥ v) i +
      (if i = 0 then (Q : ℂ)*v 0 + conj w * v (R m) else 0) +
      (if i = R m then w*v 0 else 0) := by
  by_cases h : i = 0 <;> by_cases g : i = R m <;>
    simp [mulVec, dotProduct, A, h, g, add_mul, ite_mul, Finset.sum_add_distrib, *] <;> ring

theorem trA (m : ℕ) (Q : ℝ) (w : ℂ) : (A m Q w)ᵀ = A m Q (conj w) := by
  ext i j : 1
  simp only [transpose_apply, A, of_apply, symH m 0 0 j i, starRingEnd_self_apply, and_comm]
  ring

theorem adjA (m : ℕ) (Q : ℝ) (w : ℂ) : (A m Q w)ᴴ = A m Q w := by
  ext i j : 1
  have e := congrArg (fun B : Matrix (Site m) (Site m) ℂ => B i j) (herm m 0 0)
  simp only [conjTranspose_apply, star_def] at e
  simp only [conjTranspose_apply, star_def, A, of_apply, map_add, apply_ite (conj : ℂ → ℂ),
    map_zero, conj_ofReal, starRingEnd_self_apply, e, and_comm]
  ring

theorem at0 (Q : ℝ) (w : ℂ) (v : Site m → ℂ) :
    (A m Q w *ᵥ v) 0 = Q * v 0 + (v (nearL m) + conj w * v (R m)) := by
  rw [act, rowL]; simp; ring

theorem away (Q : ℝ) {w : ℂ} (hw : ‖w‖ = 1) (v : Site m → ℂ)
    (B : ℝ) (hb : ∀ i, ‖v i‖ ≤ B) (i : Site m) (hi : i ≠ 0) :
    ‖(A m Q w *ᵥ v) i‖ ≤ B+B := by
  rw [act, if_neg hi, add_zero]
  by_cases h : i = R m
  · subst i
    rw [rowR, if_pos rfl]
    simp only [ofReal_zero, sub_zero, zero_mul, zero_add]
    apply (norm_add_le _ _).trans
    rw [norm_mul, hw, one_mul]
    exact add_le_add (hb _) (hb _)
  rw [if_neg h, add_zero, rowM _ _ _ _ hi h]
  exact (norm_add_le _ _).trans (add_le_add (hb _) (hb _))

theorem pairA (Q : ℝ) (w : ℂ) (u v : Site m → ℂ) :
    u ⬝ᵥ (A m Q w *ᵥ v) = (A m Q (conj w) *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← trA, mulVec_transpose]

end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

def a (m : ℕ) (x : ℝ) := x^(m+2)
def E (x : ℝ) := x⁻¹+x
def F (m : ℕ) (Q c x : ℝ) :=
  Q*x*(1-a m x^2) - (1-x^2)*(1+a m x^2-2*a m x*c)

def test (w : ℂ) (x : ℝ) (i : Site m) : ℂ :=
  ((1-w*a m x)*left x i + (w-a m x)*x*right x i) / ↑(1-a m x^2 : ℝ)

theorem a_eq (m : ℕ) (x : ℝ) : a m x = tail m x*x := by exact pow_succ x (m+1)

theorem t0 {x : ℝ} (hd : 0 < 1-a m x^2) (w : ℂ) :
    test w x (0 : Site m) = 1 := by
  have h : ((1-a m x^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [test, div_eq_iff h, a_eq]
  simp [left, right, Fin.val_rev, tail]
  ring

theorem boundary {Q x D : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (hx : 0 < x)
    (hd : 0 < 1-a m x^2) (hf : F m Q w.re x = D*x*(1-a m x^2))
    (i : Site m) :
    (A m Q w *ᵥ test w x) i = E x * test w x i + if i = 0 then (D : ℂ) else 0 := by
  have hi := inv_mul_cancel₀ hx.ne'
  have h : ((1-a m x^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  by_cases h0 : i = 0
  · subst i
    rw [at0, t0 hd, if_pos rfl]
    have hcj : conj w * w = 1 := by
      rw [mul_comm, Complex.mul_conj, normSq_eq_norm_sq, hw]; norm_num
    have hr := Complex.add_conj w
    have hf' := congrArg Complex.ofReal hf
    simp only [F, ofReal_sub, ofReal_add, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat] at hf'
    simp [test, left, right, Fin.val_rev, nearL, R, E]
    simp [a, pow_succ] at hf' h hr ⊢
    field_simp
    linear_combination hf' + ((x:ℂ)^m*x^2)*(1-(x:ℂ)^2)*hr +
      ((x:ℂ)^2-((x:ℂ)^m*x^2)^2)*hcj
  by_cases hR : i = R m
  · subst i
    rw [act, rowR, if_neg rne, if_pos rfl, if_neg rne, t0 hd]
    simp [test, left, right, Fin.val_rev, nearR, R, E, a, pow_succ] at h ⊢
    field_simp
    ring
  rw [act, rowM _ _ _ _ h0 hR, if_neg h0, if_neg hR, if_neg h0]
  have hl := eigL hi 0 i
  have hr := eigR hi 0 i
  rw [rowM _ _ _ _ h0 hR] at hl hr
  simp only [h0, hR, ↓reduceIte, add_zero] at hl hr ⊢
  simp only [test, E]
  rw [← add_div, ← mul_div_assoc, div_left_inj' h]
  linear_combination (1-w*a m x)*hl + (w-a m x)*x*hr
end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

structure Small (x u : ℝ) : Prop where
  pos : 0 < x
  le : x ≤ u
  tiny : u ≤ 1/32

variable {x u Q : ℝ}

theorem Small.up (h : Small x u) : 0 < u := h.pos.trans_le h.le
theorem Small.lo (h : Small x u) : x ≤ 1/4 := by linarith [h.le,h.tiny]
theorem Small.ax (h : Small x u) (m : ℕ) : 0 ≤ a m x ∧ a m x ≤ x := by
  have h0 := h.pos
  exact ⟨pow_nonneg h0.le _, pow_le_of_le_one h0.le (by linarith [h.lo]) (by omega)⟩
theorem Small.den (h : Small x u) (m : ℕ) : 0 < 1-a m x^2 := by
  obtain ⟨h1,h2⟩ := h.ax m
  nlinarith [h.lo]
theorem Small.big (h : Small x u) : 2 < E x := by
  have hp := h.pos
  unfold E
  rw [← sub_lt_iff_lt_add, inv_eq_one_div, lt_div_iff₀ hp]
  nlinarith [h.lo]

theorem root (m : ℕ) (hu : 0 < u) (ht : u ≤ 1/32) (hQ : Q*u = 2)
    (c : ℝ) (hc : -1 ≤ c) :
    ∃ x, Small x u ∧ F m Q c x = 0 := by
  have h : Small u u := ⟨hu, le_rfl, ht⟩
  have h0 : F m Q c 0 = -1 := by simp [F,a]
  have h1 : 0 ≤ F m Q c u := by
    obtain ⟨ha,hb⟩ := h.ax m
    have hh : (1-u^2)*(1+a m u^2-2*a m u*c) ≤ (1-u^2)*(1+a m u)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
    rw [F,hQ]
    nlinarith [sq_nonneg (u*(1+a m u))]
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hu.le
    (show ContinuousOn (F m Q c) (Set.Icc 0 u) by unfold F a; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (F m Q c 0) (F m Q c u) from ⟨by linarith,h1⟩)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (by intro e; rw [← e] at hf; linarith), hx.2, ht⟩,hf⟩


variable {w : ℂ}
theorem test_bound (hw : ‖w‖ = 1) (h : Small x u) (i : Site m) :
    ‖test w x i‖ ≤ 2*(x^i.val+x*x^i.rev.val) := by
  have hp := h.pos
  obtain ⟨ha,hb⟩ := h.ax m
  have h1 : ‖1-w*(a m x : ℂ)‖ ≤ 1+a m x := by
    simpa [norm_mul,hw,abs_of_nonneg ha] using norm_sub_le (1:ℂ) (w*(a m x : ℂ))
  have h2 : ‖w-(a m x : ℂ)‖ ≤ 1+a m x := by
    simpa [hw,abs_of_nonneg ha] using norm_sub_le w (a m x : ℂ)
  rw [test,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.den m),
      div_le_iff₀ (h.den m)]
  apply (norm_add_le _ _).trans
  simp only [left,right,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  calc
    _ ≤ (1+a m x)*x^i.val+(1+a m x)*x*x^i.rev.val := by gcongr
    _ = (1+a m x)*(x^i.val+x*x^i.rev.val) := by ring
    _ ≤ _ := by
      rw [mul_right_comm 2]
      exact mul_le_mul_of_nonneg_right (by nlinarith [h.lo]) (by positivity)

theorem test_off (hw : ‖w‖ = 1) (h : Small x u) (i : Site m) (hi : i ≠ 0) :
    ‖test w x i‖ ≤ 4*u := by
  have hp := h.pos
  have h1 : x ≤ 1 := by linarith [h.lo]
  have g : i.val ≠ 0 := fun e => hi (Fin.ext e)
  apply (test_bound hw h i).trans
  nlinarith [pow_le_of_le_one hp.le h1 g,pow_le_one₀ hp.le h1 (n:=i.rev.val),h.le]

theorem dot_err (hw : ‖w‖ = 1) (h : Small x u) (v : Site m → ℂ)
    {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, i ≠ 0 → ‖v i‖ ≤ B) :
    ‖test w x ⬝ᵥ v - v 0‖ ≤ 8*u*B := by
  have hp := h.pos
  rw [dotProduct, Fin.sum_univ_succ, t0 (h.den m), one_mul, add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j : Fin (m+1), 2*(x^j.val*x+x*x^j.rev.val)*B := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have eq : j.succ.rev.val = j.rev.val := by simp [Fin.val_rev]
      have e := test_bound hw h j.succ
      rw [eq, Fin.val_succ, pow_succ] at e
      exact mul_le_mul e (hv _ (by simp)) (norm_nonneg _) ((norm_nonneg _).trans e)
    _ ≤ _ := by
      have he : ∑ j : Fin (m+1), x^j.rev.val = ∑ j : Fin (m+1), x^j.val :=
        Equiv.sum_comp Fin.revPerm (fun j => x^j.val)
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, he]
      apply mul_le_mul_of_nonneg_right _ hb
      nlinarith [geom hp.le (by linarith [h.lo]) (m+1),h.le]

def Eigen (m : ℕ) (Q : ℝ) (w : ℂ) (L : ℝ) (v : Site m → ℂ) :=
  ∀ i, (A m Q w *ᵥ v) i = L * v i

structure Mode (m : ℕ) (Q : ℝ) (w : ℂ) (u L : ℝ) : Prop where
  high : 2 < L
  vec : ∃ x, Small x u ∧ Eigen m Q w L (test w x)

theorem makeMode (m : ℕ) (hu : 0 < u) (ht : u ≤ 1/32) (hQ : Q*u = 2)
    (hw : ‖w‖ = 1) : ∃ L, Mode m Q w u L := by
  obtain ⟨x,hx,hf⟩ := root m hu ht hQ w.re (by
    have g := Complex.abs_re_le_norm w
    rw [hw] at g
    exact (abs_le.mp g).1)
  refine ⟨E x,hx.big,x,hx,fun i => ?_⟩
  simpa using boundary (Q:=Q) (D:=0) hw hx.pos (hx.den m) (by simp [hf]) i

theorem max0 {L : ℝ} {v : Site m → ℂ} (hw : ‖w‖ = 1)
    (hl : 2 < L) (he : Eigen m Q w L v) (j : Site m) : ‖v j‖ ≤ ‖v 0‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have h (k) := hi k (Finset.mem_univ k)
  by_contra! bad
  have hn : i ≠ 0 := by intro e; have := h j; rw [e] at this; linarith
  have b := away Q hw v _ h i hn
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < L)] at b
  nlinarith [h j,norm_nonneg (v 0)]

theorem pairEq {v : Site m → ℂ} {L y D : ℝ}
    (he : Eigen m Q w L v)
    (hy : ∀ i, (A m Q (conj w) *ᵥ test (conj w) y) i =
       E y * test (conj w) y i + if i = 0 then (D : ℂ) else 0) :
    ((L-E y : ℝ) : ℂ)*(test (conj w) y ⬝ᵥ v) = D*v 0 := by
  unfold Eigen at he
  have e := pairA Q w (test (conj w) y) v
  simp only [dotProduct, he,hy,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,mul_assoc] at e
  simp_rw [mul_left_comm (test (conj w) y _) (L : ℂ)] at e
  rw [← Finset.mul_sum, ← Finset.mul_sum] at e
  rw [ofReal_sub,sub_mul]
  exact sub_eq_iff_eq_add'.mpr e

theorem Mode.only {L M : ℝ} (h : Mode m Q w u L) (hw : ‖w‖ = 1)
    {v : Site m → ℂ} (hm : 2 < M) (he : Eigen m Q w M v) (hv : v ≠ 0) : M = L := by
  obtain ⟨x,hx,hf⟩ := h.vec
  have ht : ∀ i, (A m Q (conj w) *ᵥ test (conj w) x) i = L * test (conj w) x i := by
    intro i
    have e := congrArg (conj : ℂ → ℂ) (hf i)
    simpa [mulVec,dotProduct,A,path,test,left,right,apply_ite (conj : ℂ → ℂ)] using e
  unfold Eigen at he
  have eq := pairA Q w (test (conj w) x) v
  simp only [dotProduct,he,ht,mul_assoc] at eq
  simp_rw [mul_left_comm (test (conj w) x _) (M : ℂ)] at eq
  rw [← Finset.mul_sum, ← Finset.mul_sum] at eq
  have hn : 0 < ‖v 0‖ := by
    by_contra! hh
    exact hv (funext fun i => norm_le_zero_iff.mp ((max0 hw hm he i).trans hh))
  have nz : test (conj w) x ⬝ᵥ v ≠ 0 := by
    intro e
    have he' := dot_err (by simpa using hw : ‖conj w‖ = 1) hx v hn.le
      (fun i _ => max0 hw hm he i)
    rw [e,zero_sub,norm_neg] at he'
    nlinarith [hx.tiny]
  exact Complex.ofReal_injective (mul_right_cancel₀ nz eq)
end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

variable {Q u r q : ℝ}
def k (m : ℕ) (Q r : ℝ) := 2*Q*a m r/(1+a m r^2)
def g (m : ℕ) (Q q : ℝ) := 2*Q*a m q

theorem k_eq (hf : F m Q 0 r = 0) (c : ℝ) :
    F m Q c r = k m Q r*c*r*(1-a m r^2) := by
  unfold F at *
  unfold k
  have d : 0 < 1+a m r^2 := by positivity
  field_simp
  linear_combination (1+a m r^2-2*a m r*c)*hf

def decay (Q : ℝ) := 2/(Q+Real.sqrt (Q^2+4))

theorem decay_spec (hq : 0 < Q) : 0 < decay Q ∧ Q*decay Q = 1-decay Q^2 := by
  unfold decay
  constructor
  · positivity
  have hs := Real.sq_sqrt (by positivity : 0 ≤ Q^2+4)
  field_simp
  nlinarith

theorem weighted_power (hr : Small r u) (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*(r^n)^2 ≤ r^2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hp := hr.pos
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ r n,mul_pow, Nat.cast_succ]
    calc
      _ ≤ (2*(n:ℝ)) * ((r^n)^2*r^2) := by gcongr; linarith
      _ = ((n:ℝ)*(r^n)^2)*(2*r^2) := by ring
      _ ≤ r^2 * 1 := mul_le_mul ih (by nlinarith [hr.lo]) (by positivity) (by positivity)
      _ = _ := mul_one _

theorem compare_power (hr : Small r u) (hf : F m Q 0 r = 0) (hQ : 0 < Q)
    (hp : 0 < q) (hq : Q*q = 1-q^2) :
    a m q ≤ a m r ∧ a m r-a m q ≤ 2*u^2*a m r := by
  have h := hr.pos
  have hh : Q*r-(1-r^2) = (Q*r+1-r^2)*a m r^2 := by
    unfold F at hf; linear_combination hf
  have h1 : 0 ≤ Q*r+1-r^2 := by nlinarith [hr.lo]
  have h2 := mul_nonneg h1 (sq_nonneg (a m r))
  have hqr : q ≤ r := by
    by_contra! ht
    nlinarith
  constructor
  · exact pow_le_pow_left₀ hp.le hqr _
  have h3 : 1-q/r ≤ 2*a m r^2 := by
    rw [show 1-q/r = (r-q)/r by field_simp, div_le_iff₀ h]
    apply le_of_mul_le_mul_left _ hQ
    have h4 : 1-r^2 ≤ Q*r := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (a m r))]
  have hb := one_add_mul_le_pow (show -2 ≤ -(1-q/r) by
    linarith [div_pos hp h]) (m+2)
  rw [show 1 + -(1-q/r) = q/r by ring,div_pow] at hb
  have hw := weighted_power hr (m+2) (by omega)
  have hh' : 1-2*u^2 ≤ a m q / a m r := by
    have hu := hr.le
    unfold a at *
    nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) (m+2))]
  rw [le_div_iff₀ (show 0 < a m r from pow_pos h _)] at hh'
  linarith
end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

variable {Q r q u L M : ℝ} {w : ℂ}

theorem k_error (hr : Small r u) (hf : F m Q 0 r = 0) (hQ : 0 < Q)
    (hp : 0 < q) (hq : Q*q = 1-q^2) :
    |k m Q r - g m Q q| ≤ 4*u^2*g m Q q := by
  obtain ⟨h1,h2⟩ := compare_power hr hf hQ hp hq
  have ha : 0 < a m q := pow_pos hp _
  have hu := hr.tiny
  have hn := hr.up
  have h3 : a m r ≤ 2*a m q := by
    have h4 : 2*u^2 ≤ 1/2 := by nlinarith
    nlinarith
  have h4 : a m r^2 ≤ u^2 := by nlinarith [(hr.ax m).2,hr.le]
  have h5 : a m r / (1+a m r^2) ≤ a m r := by
    rw [div_le_iff₀ (by positivity : 0 < 1+a m r^2)]
    nlinarith [mul_nonneg (show 0 ≤ a m r by linarith) (sq_nonneg (a m r))]
  have h6 : a m q - a m r/(1+a m r^2) ≤ u^2*a m q := by
    rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < 1+a m r^2)]
    nlinarith [mul_nonneg (show 0 ≤ u^2*a m q by positivity) (sq_nonneg (a m r))]
  have h7 : |a m r/(1+a m r^2)-a m q| ≤ 4*u^2*a m q := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg u)]
  unfold k g
  rw [mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Q)]
  exact (mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 2*Q)).trans (by exact le_of_eq (by ring))

theorem mode_error (hr : Small r u) (hf : F m Q 0 r = 0) (hQ : 0 < Q)
    (hp : 0 < q) (hq : Q*q = 1-q^2) (hw : ‖w‖ = 1) (h : Mode m Q w u L) :
    |L-E r-g m Q q*w.re| ≤ 75*u^2*(g m Q q*|w.re|) := by
  obtain ⟨x,hx,he⟩ := h.vec
  have hw' : ‖conj w‖ = 1 := by simpa using hw
  have eq := pairEq he (boundary hw' hr.pos (hr.den m)
    (D:=k m Q r*w.re) (Q:=Q) (k_eq hf w.re))
  rw [t0 (hx.den m),mul_one] at eq
  have er := dot_err (m:=m) hw' hr (test w x) (B:=4*u) (by have := hr.up; positivity)
    (test_off hw hx)
  rw [t0 (hx.den m), norm_sub_rev] at er
  have h1 : |L-E r-k m Q r*w.re| ≤ |L-E r| *(8*u*(4*u)) := by
    rw [← Real.norm_eq_abs,← Complex.norm_real, ofReal_sub,← eq,
        ← mul_one (↑(L-E r) : ℂ), mul_assoc, one_mul, ← mul_sub, norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left er (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (k_error hr hf hQ hp hq) (abs_nonneg w.re)
  rw [← abs_mul,sub_mul] at h2
  have hn : 0 ≤ g m Q q*|w.re| := by unfold g a; positivity
  have hu : 0 ≤ u := hr.up.le
  have ht : 32*u^2 ≤ 1/2 := by nlinarith [hr.tiny]
  have h3 : |L-E r-g m Q q*w.re| ≤
      32*u^2*|L-E r| + 4*u^2*(g m Q q*|w.re|) := by
    linarith [abs_sub_le (L-E r) (k m Q r*w.re) (g m Q q*w.re)]
  have h4 : |L-E r| ≤ |L-E r-g m Q q*w.re| + g m Q q*|w.re| := by
    have e := abs_sub_le (L-E r) (g m Q q*w.re) 0
    simpa [abs_mul,abs_of_nonneg (show 0 ≤ g m Q q by unfold g a; positivity)] using e
  have h5 : |L-E r| ≤ 2*(g m Q q*|w.re|) := by
    have h6 : 32*u^2 ≤ 1/4 := by nlinarith [hr.tiny]
    linarith [mul_le_mul_of_nonneg_right h6 (abs_nonneg (L-E r)),
      mul_le_mul_of_nonneg_right h6 hn]
  linarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg u),mul_nonneg (sq_nonneg u) hn]


def scale (m : ℕ) (Q : ℝ) (w : ℂ) := 2*g m Q (decay Q)*|w.re|

theorem gap_bound (hQ : 0 < Q) (hu : 0 < u) (ht : u ≤ 1/32) (hq : Q*u = 2)
    (hw : ‖w‖ = 1) (hl : Mode m Q w u L) (hm : Mode m Q (-w) u M) :
    |(|L-M| - scale m Q w)| ≤ 75*u^2*scale m Q w := by
  obtain ⟨r,hr,hf⟩ := root m hu ht hq 0 (by norm_num)
  obtain ⟨hp,he⟩ := decay_spec hQ
  have ha := mode_error hr hf hQ hp he hw hl
  have hb := mode_error hr hf hQ hp he (by simpa using hw : ‖-w‖ = 1) hm
  rw [neg_re,abs_neg,mul_neg,sub_neg_eq_add] at hb
  have hg : 0 < g m Q (decay Q) := by unfold g a; positivity
  have hs : scale m Q w = |2*g m Q (decay Q)*w.re| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*g m Q (decay Q))]; rfl
  refine le_trans (b := |(L-M)-2*g m Q (decay Q)*w.re|) ?_ ?_
  · rw [hs]; exact abs_abs_sub_abs_le _ _
  unfold scale
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith
end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

variable {Q u L : ℝ} {w : ℂ}

theorem inside (hQ : Q*u = 2) (hu : 0 < u) (hw : ‖w‖ = 1)
    (t : ℝ) (i : Site m) (hi : i ≠ 0) :
    ‖flow (A m Q w) t i 0‖ ≤ 2*u := by
  let U := flow (A m Q w) t
  have hn : ∀ i j, ‖U i j‖ ≤ 1 := flow_bound _ (adjA _ _ _) t
  have h : ‖(A m Q w * U) i 0‖ ≤ 1+1 :=
    away Q hw (fun j => U j 0) 1 (fun j => hn j 0) i hi
  rw [show A m Q w * U = U * A m Q w from flow_comm _ _] at h
  have he : (U * A m Q w) i 0 =
      (Q:ℂ)*U i 0 + (U i (nearL m) + w * U i (R m)) := by
    have e := at0 Q (conj w) (fun j => U i j)
    rw [← trA, starRingEnd_self_apply] at e
    rw [← e]
    simp only [mul_apply, mulVec,dotProduct,transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hb : ‖U i (nearL m) + w * U i (R m)‖ ≤ 1+1 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,hw,one_mul]
    exact add_le_add (hn _ _) (hn _ _)
  have hc : ‖(Q:ℂ)*U i 0‖ ≤ 4 := by
    rw [eq_sub_of_add_eq he.symm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hp : 0 < Q := pos_of_mul_pos_left (by linarith : 0 < Q*u) hu.le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hc
  change ‖U i 0‖ ≤ _
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem twisted {x : ℝ} (he : Eigen m Q (conj w) L (test (conj w) x)) (t : ℝ) :
    HasDerivAt (fun s => test (conj w) x ⬝ᵥ wave (A m Q w) 0 L s) 0 t := by
  let v := wave (A m Q w) 0 L t
  let z : Site m → ℂ := test (conj w) x
  have hs : HasDerivAt (fun s => z ⬝ᵥ wave (A m Q w) 0 L s)
      (∑ i, z i * (-I * ((A m Q w *ᵥ v) i - L * v i))) t :=
    HasDerivAt.sum (fun i _ => (wave_deriv (A m Q w) 0 L t i).const_mul (z i))
  have eq : (∑ i, z i * (-I * ((A m Q w *ᵥ v) i - L * v i))) =
      -I * (z ⬝ᵥ (A m Q w *ᵥ v) - L * (z ⬝ᵥ v)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have he' : ∀ i, (A m Q (conj w) *ᵥ z) i = L * z i := he
  rw [eq,pairA] at hs
  simp only [dotProduct,he',mul_assoc,← Finset.mul_sum,sub_self,mul_zero] at hs
  exact hs


def phase (L t : ℝ) := Complex.exp (-(↑(L*t)*I))

theorem approx (hQ : Q*u = 2) (hu : 0 < u) (hw : ‖w‖ = 1)
    (h : Mode m Q w u L) (t : ℝ) :
    ‖flow (A m Q w) t 0 0 - phase L t‖ ≤ 16*u^2 := by
  obtain ⟨x,hx,hf⟩ := h.vec
  have ht : Eigen m Q (conj w) L (test (conj w) x) := by
    intro i
    have e := congrArg (conj : ℂ → ℂ) (hf i)
    simpa [mulVec,dotProduct,A,path,test,left,right,apply_ite (conj : ℂ → ℂ)] using e
  let f := fun s => test (conj w) x ⬝ᵥ wave (A m Q w) 0 L s
  have hd : ∀ s, HasDerivAt f 0 s := twisted ht
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hz : f 0 = 1 := by
    simp [f,wave,dotProduct,Matrix.one_apply,t0 (hx.den m)]
  have he := dot_err (by simpa using hw : ‖conj w‖ = 1) hx (wave (A m Q w) 0 L t)
    (B:=2*u) (by positivity) (fun i hi => by rw [wave_norm]; exact inside hQ hu hw _ i hi)
  change ‖f t - _‖ ≤ _ at he
  rw [h1,hz,norm_sub_rev] at he
  have eq : Complex.exp (↑(L*t)*I) * (flow (A m Q w) t 0 0 - phase L t) =
      wave (A m Q w) 0 L t 0 - 1 := by
    rw [mul_sub,phase,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]; rfl
  rw [← eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul] at he
  linarith
end Flux
end

