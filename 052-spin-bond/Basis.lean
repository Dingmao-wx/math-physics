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

/-! Weighted path, matrix exponential and elementary two-level estimates. -/
open Matrix Complex
namespace Bond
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

end Bond

open Matrix Complex
noncomputable section
namespace Bond

abbrev Site (m : ℕ) := Fin (m+2)
abbrev R (m : ℕ) : Site m := Fin.last (m+1)
variable {m : ℕ}

@[simp] theorem rne : R m ≠ 0 := by simp [R]
@[simp] theorem lne : (0 : Site m) ≠ R m := Ne.symm rne

def H (m : ℕ) (b Q d : ℝ) : Matrix (Site m) (Site m) ℂ :=
  Matrix.of fun i j =>
    (if i = 0 ∧ j = 0 then (↑Q + ↑d : ℂ) else 0) +
    (if i = R m ∧ j = R m then (↑Q : ℂ) else 0) +
    (if i.val + 1 = j.val then (if i = 0 then ↑b else 1) else 0) +
    (if j.val + 1 = i.val then (if j = 0 then ↑b else 1) else 0)

theorem symH (m : ℕ) (b Q d : ℝ) (i j : Site m) : H m b Q d i j = H m b Q d j i := by
  simp only [H, Matrix.of_apply, and_comm]
  ring

theorem herm (m : ℕ) (b Q d : ℝ) : (H m b Q d)ᴴ = H m b Q d := by
  ext i j : 1
  rw [conjTranspose_apply, symH m b Q d j i]
  simp [H, star_def]
  split_ifs <;> simp

abbrev nearL (m : ℕ) : Site m := ⟨1, by omega⟩
abbrev nearR (m : ℕ) : Site m := ⟨m, by omega⟩
def prev (i : Site m) : Site m := ⟨i.val - 1, by omega⟩
def nextS (i : Site m) (hi : i ≠ R m) : Site m :=
  ⟨i.val + 1, by have : i.val ≠ m+1 := fun h => hi (Fin.ext h); omega⟩

theorem rowL (b Q d : ℝ) (v : Site m → ℂ) :
    (H m b Q d *ᵥ v) 0 = (↑Q + ↑d) * v 0 + ↑b * v (nearL m) := by
  have h (j : Site m) : (1 = j.val) ↔ (j = nearL m) := by
    rw [Fin.ext_iff]; exact eq_comm
  simp [mulVec, dotProduct, H, h, add_mul, ite_mul, Finset.sum_add_distrib]

theorem rowR (hm : 3 ≤ m) (b Q d : ℝ) (v : Site m → ℂ) :
    (H m b Q d *ᵥ v) (R m) = (↑Q) * v (R m) + v (nearR m) := by
  have h (j : Site m) : (j.val + 1 = (R m).val) ↔ j = nearR m := by
    rw [Fin.ext_iff]; simp [R, nearR]
  have h' (j : Site m) : (R m).val + 1 ≠ j.val := by simp [R]; omega
  simp only [mulVec, dotProduct, H, of_apply, h, if_neg (h' _), rne, false_and, ↓reduceIte,
    true_and, add_mul, ite_mul, Finset.sum_add_distrib]
  have hn : nearR m ≠ 0 := fun h => by have e := congrArg Fin.val h; simp [nearR] at e; omega
  simp [hn]

theorem rowM (b Q d : ℝ) (v : Site m → ℂ) (i : Site m) (hl : i ≠ 0) (hr : i ≠ R m) :
    (H m b Q d *ᵥ v) i = v (nextS i hr) + (if prev i = 0 then ↑b else 1) * v (prev i) := by
  have h (j : Site m) : (j.val + 1 = i.val) ↔ j = prev i := by
    have : i.val ≠ 0 := fun e => hl (Fin.ext e)
    rw [Fin.ext_iff]; simp only [prev]; omega
  have h' (j : Site m) : (i.val + 1 = j.val) ↔ j = nextS i hr := by
    rw [Fin.ext_iff]; exact eq_comm
  simp [mulVec, dotProduct, H, h, h', hl, hr, add_mul, ite_mul, Finset.sum_add_distrib]

theorem testH {bnd Q d E : ℝ} {a b : ℂ} {z : Site m → ℂ}
    (hz : ∀ i, (H m bnd Q d *ᵥ z) i = ↑E * z i +
      (if i = 0 then a else 0) + (if i = R m then b else 0))
    (v : Site m → ℂ) :
    z ⬝ᵥ (H m bnd Q d *ᵥ v) = ↑E * (z ⬝ᵥ v) + a * v 0 + b * v (R m) := by
  have hs : (H m bnd Q d)ᵀ = H m bnd Q d := by
    ext i j : 1
    exact symH m bnd Q d j i
  rw [dotProduct_mulVec, show z ᵥ* H m bnd Q d = H m bnd Q d *ᵥ z by
    simpa only [hs] using vecMul_transpose (H m bnd Q d) z]
  simp only [dotProduct, hz, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]

theorem testDeriv {bnd Q d E : ℝ} {a b : ℂ} {z : Site m → ℂ}
    (hz : ∀ i, (H m bnd Q d *ᵥ z) i = ↑E * z i +
      (if i = 0 then a else 0) + (if i = R m then b else 0))
    (k t : ℝ) :
    HasDerivAt (fun s => z ⬝ᵥ wave (H m bnd Q d) (R m) (E+k) s)
      (-I * (a * wave (H m bnd Q d) (R m) (E+k) t 0 + b * wave (H m bnd Q d) (R m) (E+k) t (R m) - k * (z ⬝ᵥ wave (H m bnd Q d) (R m) (E+k) t))) t := by
  let v := wave (H m bnd Q d) (R m) (E+k) t
  have he : HasDerivAt (fun s => z ⬝ᵥ wave (H m bnd Q d) (R m) (E+k) s)
      (∑ i, z i * (-I * ((H m bnd Q d *ᵥ v) i - ↑(E+k) * v i))) t :=
    HasDerivAt.sum (fun i _ => (wave_deriv (H m bnd Q d) (R m) (E+k) t i).const_mul (z i))
  have hsum : (∑ i, z i * (-I * ((H m bnd Q d *ᵥ v) i - ↑(E+k) * v i))) =
      -I * (z ⬝ᵥ (H m bnd Q d *ᵥ v) - ↑(E+k) * (z ⬝ᵥ v)) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, testH hz, ofReal_add] at he
  convert he using 1
  change -I * (a * v 0 + b * v (R m) - k * (z ⬝ᵥ v)) = _
  ring

theorem symFlow (m : ℕ) (b Q d t : ℝ) :
    (flow (H m b Q d) t)ᵀ = flow (H m b Q d) t := by
  have hs : (H m b Q d)ᵀ = H m b Q d := by
    ext i j : 1
    exact symH m b Q d j i
  rw [flow, ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul, hs]

theorem row_pair {b Q d : ℝ} (t : ℝ) (i j : Site m) (h : i ≠ j) :
    ‖flow (H m b Q d) t i i‖^2 + ‖flow (H m b Q d) t i j‖^2 ≤ 1 := by
  let U := flow (H m b Q d) t
  have e := congrArg (fun B : Matrix (Site m) (Site m) ℂ => B i i)
    (flow_unit _ (herm m b Q d) t)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_def, Complex.mul_conj,
    Matrix.one_apply_eq, ← Complex.ofReal_sum] at e
  have he : ∑ k, Complex.normSq (U i k) = 1 := by unfold U; exact_mod_cast e
  have hs : ∑ k ∈ ({i,j} : Finset (Site m)), Complex.normSq (U i k) ≤
      ∑ k, Complex.normSq (U i k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => normSq_nonneg _)
  rw [he, Finset.sum_pair h, normSq_eq_norm_sq, normSq_eq_norm_sq] at hs
  exact hs

theorem geom {q : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/2) (k : ℕ) :
    ∑ i : Fin k, q^i.val ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, ← Finset.sum_mul]
    nlinarith

end Bond

end

noncomputable section
open Complex Matrix
namespace Bond

def freq (c : ℝ) := Real.sqrt (1+c^2)
theorem freq_sq (c : ℝ) : freq c ^ 2 = 1 + c^2 := Real.sq_sqrt (by positivity)
theorem freq_one (c : ℝ) : 1 ≤ freq c := by
  have h := Real.sqrt_nonneg (1+c^2)
  change 0 ≤ freq c at h
  nlinarith [freq_sq c, sq_nonneg c]
theorem freq_pos (c : ℝ) : 0 < freq c := lt_of_lt_of_le zero_lt_one (freq_one c)

def angle (c g t s : ℝ) := freq c * (g*(t-s))
def sn (c g t s : ℝ) := Real.sin (angle c g t s) / freq c
def cs (c g t s : ℝ) := Real.cos (angle c g t s)
def u (c g t s : ℝ) : ℂ := -I * sn c g t s
def v (c g t s : ℝ) : ℂ := cs c g t s + I * (c * sn c g t s : ℝ)

theorem trig_id (c g t s : ℝ) :
    (1+c^2) * sn c g t s ^ 2 + cs c g t s ^ 2 = 1 := by
  rw [← freq_sq, sn, cs, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (freq_pos c).ne')]
  exact Real.sin_sq_add_cos_sq _

theorem u_bound (c g t s : ℝ) : ‖u c g t s‖ ≤ 1 := by
  simp only [u, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs, sn,
    abs_div, abs_of_pos (freq_pos c)]
  exact (div_le_one (freq_pos c)).mpr ((Real.abs_sin_le_one _).trans (freq_one c))

theorem v_bound (c g t s : ℝ) : ‖v c g t s‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← normSq_eq_norm_sq, Complex.normSq_apply]
  simp [v]
  nlinarith [trig_id c g t s, sq_nonneg (sn c g t s)]

theorem dsn (c g t s : ℝ) :
    HasDerivAt (sn c g t) (-g * cs c g t s) s := by
  have h := (((hasDerivAt_id' s).const_sub t).const_mul g).const_mul (freq c)
  have h0 := (freq_pos c).ne'
  unfold sn cs angle
  convert h.sin.div_const (freq c) using 1
  field_simp
  ring

theorem dcs (c g t s : ℝ) :
    HasDerivAt (cs c g t) (g*(1+c^2)*sn c g t s) s := by
  have h := (((hasDerivAt_id' s).const_sub t).const_mul g).const_mul (freq c)
  have h0 := (freq_pos c).ne'
  rw [← freq_sq]
  unfold sn cs angle
  convert h.cos using 1
  field_simp
  ring

theorem du (c g t s : ℝ) :
    HasDerivAt (u c g t) (I * g * (c * u c g t s + v c g t s)) s := by
  convert (dsn c g t s).ofReal_comp.const_mul (-I) using 1
  simp only [u, v, ofReal_neg, ofReal_mul]
  ring

theorem dv (c g t s : ℝ) :
    HasDerivAt (v c g t) (I * g * (u c g t s - c * v c g t s)) s := by
  convert (dcs c g t s).ofReal_comp.add
    (((dsn c g t s).const_mul c).ofReal_comp.const_mul I) using 1
  simp only [u, v, ofReal_add, ofReal_one, ofReal_neg, ofReal_mul, ofReal_pow]
  linear_combination -((g : ℂ) * (1 + (c : ℂ)^2) * ↑(sn c g t s)) * Complex.I_sq

@[simp] theorem u_end (c g t : ℝ) : u c g t t = 0 := by simp [u, sn, angle]
@[simp] theorem v_end (c g t : ℝ) : v c g t t = 1 := by simp [v, cs, sn, angle]

def profile (c τ : ℝ) := (Real.sin (freq c * τ) / freq c)^2
theorem sq_error {x y : ℂ} {D : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hd : ‖x-y‖ ≤ D) : |‖x‖^2 - ‖y‖^2| ≤ 2*D := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := (abs_norm_sub_norm_le x y).trans hd
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add hx hy) (abs_nonneg (‖x‖-‖y‖))]

end Bond
end

noncomputable section
open Matrix Complex Set
namespace Bond
variable {m : ℕ}

def mid (c : ℝ) := (Real.pi/2) / freq c
def height (c : ℝ) := 1 / (1+c^2)
def lobe (c : ℝ) := Icc 0 (2*mid c)
theorem mid_pos (c : ℝ) : 0 < mid c := div_pos (half_pos Real.pi_pos) (freq_pos _)
theorem mid_eq (c : ℝ) : freq c * mid c = Real.pi/2 := mul_div_cancel₀ _ (freq_pos c).ne'
theorem mid_mem (c : ℝ) : mid c ∈ lobe c := ⟨(mid_pos c).le, by linarith [mid_pos c]⟩
theorem lobe_bound {c τ : ℝ} (hτ : τ ∈ lobe c) : |τ| ≤ Real.pi := by
  rw [abs_of_nonneg hτ.1]
  have h := mul_le_mul_of_nonneg_right (freq_one c) (mid_pos c).le
  linarith [mid_eq c, hτ.2]

theorem profile_top (c : ℝ) : profile c (mid c) = height c := by
  rw [profile, mid_eq, Real.sin_pi_div_two, div_pow, one_pow, freq_sq, height]

theorem profile_loss (c τ : ℝ) :
    height c - profile c τ = (Real.sin (freq c * (τ-mid c)) / freq c)^2 := by
  rw [mul_sub, mid_eq, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, mul_one, zero_sub, height, profile, div_pow, div_pow, neg_sq,
    ← freq_sq, ← sub_div]
  rw [show 1 - Real.sin (freq c * τ)^2 = Real.cos (freq c * τ)^2 by
    linarith [Real.sin_sq_add_cos_sq (freq c * τ)]]

theorem chord (x : ℝ) (hx : |x| ≤ Real.pi/2) :
    |x| ≤ Real.pi/2 * |Real.sin x| := by
  have e := Real.mul_le_sin (abs_nonneg _) hx
  have h : Real.sin |x| ≤ |Real.sin x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]; exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _
  have hh := mul_le_mul_of_nonneg_left (e.trans h) (half_pos Real.pi_pos).le
  rw [← mul_assoc, show Real.pi/2 * (2 / Real.pi) = 1 by
    field_simp [Real.pi_pos.ne'], one_mul] at hh
  exact hh

theorem separation {c τ : ℝ} (hτ : τ ∈ lobe c) :
    |τ - mid c| ≤ Real.pi/2 * |Real.sin (freq c * (τ-mid c)) / freq c| := by
  have hw := freq_pos c
  have h0 := mul_le_mul_of_nonneg_left hτ.1 hw.le
  have h1 := mul_le_mul_of_nonneg_left hτ.2 hw.le
  have h2 : |freq c * (τ-mid c)| ≤ Real.pi/2 := by
    rw [abs_le]
    constructor <;> linarith [mid_eq c]
  have e := chord _ h2
  rw [abs_mul, abs_of_pos hw] at e
  rw [abs_div, abs_of_pos hw, ← mul_div_assoc, le_div_iff₀ hw, mul_comm]
  exact e


end Bond
end


noncomputable section
open Matrix Complex Set
namespace Bond
variable {m : ℕ} {b Q q : ℝ}
def den (m : ℕ) (q : ℝ) := 1-(q^(m+1))^2
def y (m : ℕ) (q : ℝ) := q^m*(1-q^2)/den m q
def x (m : ℕ) (q : ℝ) := q-q^(m+1)*y m q
def field (m : ℕ) (q : ℝ) := q⁻¹ + q^(m+1)*y m q
def g (m : ℕ) (b q : ℝ) := b*y m q
def offset (m : ℕ) (b q : ℝ) := (1-b^2)*x m q
def det (m : ℕ) (b q c : ℝ) := offset m b q + 2*c*g m b q
def err (b q : ℝ) := 16*(1+b)^2*q^2

structure Valid (m : ℕ) (b Q q : ℝ) : Prop where
  size : 3 ≤ m
  pos : 0 < b
  small : 0 < q
  half : q ≤ 1/2
  eqn : Q = field m q

theorem dlow (m : ℕ) (hq : 0 < q) (hs : q ≤ 1/2) :
    1-q^2 ≤ den m q ∧ 1/2 ≤ den m q := by
  have ht : q^(m+1) ≤ q := pow_le_of_le_one hq.le (by linarith) (by omega)
  unfold den
  constructor <;> nlinarith [pow_pos hq (m+1)]

theorem ybounds (m : ℕ) (hq : 0 < q) (hs : q ≤ 1/2) :
    0 < y m q ∧ y m q ≤ q^m := by
  have h := dlow m hq hs
  have hd : 0 < den m q := by linarith
  unfold y
  constructor
  · exact div_pos (mul_pos (pow_pos hq _) (by nlinarith)) hd
  · exact (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left h.1 (pow_pos hq m).le)

theorem calibrate (hm : 3 ≤ m) (hb : 0 < b) (hQ : 4 ≤ Q) :
    ∃ q, Valid m b Q q ∧ q ≤ 2/Q := by
  have hp : 0 < Q := by linarith
  have hl : 0 < 1/Q := by positivity
  have hr : 2/Q ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hle : 1/Q ≤ 2/Q := by gcongr; norm_num
  have hc : ContinuousOn (field m) (Icc (1/Q) (2/Q)) := by
    intro z hz
    have hz' := hl.trans_le hz.1
    have hd : den m z ≠ 0 := by linarith [(dlow m hz' (hz.2.trans hr)).2]
    apply ContinuousAt.continuousWithinAt
    unfold field y
    exact (continuousAt_id.inv₀ hz'.ne').add ((continuousAt_id.pow _).mul
      (((continuousAt_id.pow _).mul (continuousAt_const.sub (continuousAt_id.pow _))).div
      (continuousAt_const.sub ((continuousAt_id.pow _).pow _)) hd))
  have h1 : Q ≤ field m (1/Q) := by
    unfold field
    rw [one_div, inv_inv]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (ybounds m (by positivity) (by simpa [one_div] using hle.trans hr)).1.le)
  have h2 : field m (2/Q) ≤ Q := by
    have hh := ybounds m (hl.trans_le hle) hr
    have hh' := hh.2.trans (pow_le_one₀ (hl.trans_le hle).le (by linarith))
    have h3 := mul_le_one₀ (pow_le_one₀ (hl.trans_le hle).le (by linarith : 2/Q ≤ 1) (n := m+1)) hh.1.le hh'
    unfold field
    rw [inv_div]
    linarith
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hle hc (show Q ∈ Icc _ _ from ⟨h2,h1⟩)
  exact ⟨z,⟨hm,hb,hl.trans_le hz.1,hz.2.trans hr,he.symm⟩,hz.2⟩

variable (h : Valid m b Q q)
include h
theorem gp : 0 < g m b q := mul_pos h.pos (ybounds m h.small h.half).1
theorem big : 1 ≤ Q*q := by
  rw [h.eqn, field, add_mul, inv_mul_cancel₀ h.small.ne']
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (pow_pos h.small _).le (ybounds m h.small h.half).1.le) h.small.le)

def f (m : ℕ) (q : ℝ) (i : ℕ) := (q^i-q^(m+1)*q^(m+1-i))/den m q

theorem f0 : f m q 0 = 1 := by
  have hd : den m q ≠ 0 := by linarith [(dlow m h.small h.half).2]
  simp [f, ← sq, show 1-(q^(m+1))^2 = den m q from rfl, hd]

theorem f1 : f m q 1 = x m q := by
  have hd : den m q ≠ 0 := by linarith [(dlow m h.small h.half).2]
  simp only [f, Nat.add_sub_cancel, pow_one, x, y]
  field_simp
  unfold den
  rw [pow_succ]
  ring

omit h in
theorem fm (m : ℕ) (q : ℝ) : f m q m = y m q := by
  simp only [f, y, show m+1-m = 1 by omega, pow_succ]
  ring

omit h in
@[simp] theorem fn (m : ℕ) (q : ℝ) : f m q (m+1) = 0 := by simp [f]

theorem fs (i : ℕ) (_hi : i ≤ m+1) : |f m q i| ≤ 2*q^i := by
  have hp := h.small
  have hd : 1/2 ≤ den m q := (dlow m hp h.half).2
  have hlo : q^(m+1)*q^(m+1-i) ≤ q^i := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hp.le (by linarith [h.half]) (by omega)
  rw [f,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlo) (by linarith)),div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (pow_pos hp (m+1)).le (pow_pos hp (m+1-i)).le,
    mul_le_mul_of_nonneg_left hd (pow_pos hp i).le]

theorem recurrence (i : ℕ) (hi : i ≠ 0) (hu : i ≤ m) :
    f m q (i+1) + f m q (i-1) = (Q+x m q)*f m q i := by
  have e (k : ℕ) (hk : k ≠ 0) : q^(k+1)+q^(k-1)=(q⁻¹+q)*q^k := by
    cases k with
    | zero => contradiction
    | succ k =>
      rw [Nat.add_sub_cancel,pow_succ,pow_succ]
      field_simp [h.small.ne']
      ring
  rw [show Q+x m q=q⁻¹+q by rw [h.eqn,field,x]; ring]
  unfold f
  rw [← add_div, ← mul_div_assoc, show m+1-(i+1)=m+1-i-1 by omega,
    show m+1-(i-1)=m+1-i+1 by omega]
  congr 1
  linear_combination e i hi - q^(m+1)*e (m+1-i) (by omega)

def L (b q : ℝ) (i : Site m) : ℂ := if i = 0 then 1 else ↑b * ↑(f m q i.val)
def Y (q : ℝ) (i : Site m) : ℂ := ↑(f m q i.rev.val)

theorem eigL (c : ℝ) (i : Site m) :
    (H m b Q (det m b q c) *ᵥ L b q) i = ↑(Q+x m q) * L b q i +
      (if i = 0 then ↑(2*c*g m b q) else 0) + (if i = R m then ↑(g m b q) else 0) := by
  by_cases hl : i = 0
  · subst i
    rw [rowL]
    simp [L,nearL, f1 h, det, offset]
    ring
  by_cases hr : i = R m
  · subst i
    have hn : nearR m ≠ 0 := by simp [nearR, Fin.ext_iff]; have := h.size; omega
    rw [rowR h.size]
    simp [L, hn, show (R m).val = m+1 from rfl,show (nearR m).val = m from rfl,fm,g]
  rw [rowM _ _ _ _ i hl hr,if_neg hl, if_neg hr,add_zero,add_zero]
  have ht : nextS i hr ≠ 0 := by
    intro eq
    have bad : i.val+1 = 0 := congrArg Fin.val eq
    omega
  have hp : (if prev i = 0 then (↑b : ℂ) else 1)*L b q (prev i) = ↑b * ↑(f m q (i.val-1)) := by
    by_cases hz : prev i = 0
    · have he : i.val-1 = 0 := congrArg Fin.val hz
      simp [hz, he,L,f0 h]
    rw [if_neg hz, one_mul,L, if_neg hz]; rfl
  rw [hp,L, if_neg ht,L,if_neg hl,← mul_add,← ofReal_add]
  change (↑b : ℂ) * ↑(f m q (i.val+1)+f m q (i.val-1)) = _
  rw [recurrence h _ (fun e => hl (Fin.ext e)) (by
    have : i.val ≠ m+1 := fun e => hr (Fin.ext e)
    omega),ofReal_mul]
  ring

theorem eigY (c : ℝ) (i : Site m) :
    (H m b Q (det m b q c) *ᵥ Y q) i = ↑(Q+x m q) * Y q i +
      (if i = 0 then ↑(g m b q) else 0) + (if i = R m then (0:ℂ) else 0) := by
  by_cases hl : i = 0
  · subst i
    rw [rowL]
    simp [Y,nearL,Fin.val_rev,fm,g]
  by_cases hr : i = R m
  · subst i
    rw [rowR h.size]
    simp [Y,nearR,R, Fin.val_rev,show m+1-m=1 by omega,f0 h,f1 h]
  have hv : i.val ≠ 0 := fun e => hl (Fin.ext e)
  have hu : i.val ≠ m+1 := fun e => hr (Fin.ext e)
  have h1 : (prev i).rev.val = i.rev.val + 1 := by simp only [prev, Fin.val_rev]; omega
  have h2 : (nextS i hr).rev.val = i.rev.val - 1 := by simp only [nextS, Fin.val_rev]; omega
  have hp : (if prev i = 0 then (↑b : ℂ) else 1)*Y q (prev i) = Y q (prev i) := by
    by_cases hz : prev i = 0
    · simp [hz,Y,Fin.val_rev]
    simp [hz]
  rw [rowM _ _ _ _ i hl hr,hp,if_neg hl, if_neg hr,add_zero,add_zero,add_comm]
  simp only [Y,h1,h2,← ofReal_add,← ofReal_mul]
  rw [recurrence h _ (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega)]

end Bond
end
