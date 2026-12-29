import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt

open Matrix NormedSpace
open scoped Matrix ComplexConjugate
noncomputable section
namespace PortCone

variable {V : Type} [Fintype V] [DecidableEq V]

def walk (L : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  exp ℂ ((-Complex.I * (t : ℂ)) • L)

def phase (t θ : ℝ) : ℂ := Complex.exp (-Complex.I * t * θ)

theorem norm_phase (t θ : ℝ) : ‖phase t θ‖ = 1 := by
  unfold phase
  convert Complex.norm_exp_ofReal_mul_I (-t * θ) using 3
  push_cast
  ring

theorem walk_mulVec {L : Matrix V V ℂ} (t θ : ℝ) (v : V → ℂ)
    (hev : L *ᵥ v = (θ : ℂ) • v) :
    walk L t *ᵥ v = phase t θ • v := by
  letI : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let A := (-Complex.I * (t : ℂ)) • L
  let z := -Complex.I * (t : ℂ) * θ
  have hp (n : ℕ) : (A ^ n) *ᵥ v = (z ^ n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, show A *ᵥ v = z • v from by
        simp only [A, z, smul_mulVec_assoc, hev, smul_smul],
        mulVec_smul, ih, smul_smul, pow_succ']
  let f : Matrix V V ℂ →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun B => B *ᵥ v
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec_assoc _ _ _ }
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) A).map f f.continuous_of_finiteDimensional
  have g := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  unfold walk phase
  rw [Complex.exp_eq_exp_ℂ]
  apply h.unique
  simp only [Function.comp_def, map_smul, show ∀ n : ℕ, f (A ^ n) = (z ^ n) • v from hp,
    smul_smul]
  exact g

theorem row_energy {L : Matrix V V ℂ} (hL : Lᴴ = L) (t : ℝ) (x : V) :
    ∑ j, ‖walk L t x j‖ ^ 2 = 1 := by
  have hu : walk L t * (walk L t)ᴴ = 1 := by
    unfold walk
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hL]
    have hs : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
      simp [Complex.star_def]
    rw [hs, neg_smul, ← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _).neg_right,
      add_neg_cancel, exp_zero]
  have he := congrArg (fun M : Matrix V V ℂ => M x x) hu
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    one_apply_eq, ← Complex.ofReal_sum, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

/-- Quantitative estimate from a single signed eigenvector. -/
theorem phase_error {L : Matrix V V ℂ} (hL : Lᴴ = L) (t θ : ℝ)
    (x u : V) (v : V → ℂ) (s : ℂ) (K : ℝ)
    (hev : L *ᵥ v = (θ : ℂ) • v) (hx : v x = s * v u)
    (hu : v u ≠ 0) (hk : ∑ i, ‖v i‖ ^ 2 ≤ K * ‖v u‖ ^ 2) :
    ‖phase t θ * s - walk L t x u‖ ≤ Real.sqrt ((1 - ‖walk L t x u‖ ^ 2) * K) := by
  let S := Finset.univ.erase u
  let w := walk L t x
  have hs : ∑ i ∈ S, ‖w i‖ ^ 2 = 1 - ‖w u‖ ^ 2 := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact row_energy hL t x
  have hn : 0 ≤ 1 - ‖w u‖ ^ 2 := by
    rw [← hs]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ∑ i ∈ S, ‖v i‖ ^ 2 ≤ K * ‖v u‖ ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => sq_nonneg _)) hk
  have he : (phase t θ * s - w u) * v u = ∑ i ∈ S, w i * v i := by
    rw [sub_mul, mul_assoc, ← hx, sub_eq_iff_eq_add, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact (congrFun (walk_mulVec t θ v hev) x).symm
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (show 0 < ‖v u‖ ^ 2 by positivity)
  change ‖phase t θ * s - w u‖ ^ 2 * _ ≤ (1 - ‖w u‖ ^ 2) * K * _
  rw [← mul_pow, ← norm_mul, he, mul_assoc]
  have hb := norm_sum_le S (fun i => w i * v i)
  simp only [norm_mul] at hb
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hb 2) ?_
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖w i‖) (fun i => ‖v i‖)) ?_
  rw [hs]
  exact mul_le_mul_of_nonneg_left hv hn

end PortCone
end

noncomputable section
namespace PortCone

/-- Cell equations with common apex value one. -/
def Profile (d μ x y : ℝ) : Prop :=
  x + d*y = (d+1)*μ ∧ 2 + d*y = (d+2)*μ*x ∧ 2+x+y = 4*μ*y ∧
    |x| ≤ 8 ∧ |y| ≤ 4

theorem profile_root {d u : ℝ} (hd : 3 ≤ d) (hu : 0 ≤ u) (hv : u ≤ 1)
    (hr : (d+1)*(d+2)*(4*u^2-3*u) + (4*d-2) = 0) :
    ∃ x y, Profile d (-u) x y := by
  let x := 2*(d+1)*(2*u-1)/(d-2)
  let y := (-(d+1)*u-x)/d
  have hd0 : 0 < d := by linarith
  have he : 0 < d-2 := by linarith
  have hx : (d-2)*x = 2*(d+1)*(2*u-1) := by dsimp [x]; field_simp
  have hy : d*y = -(d+1)*u-x := by dsimp [y]; field_simp
  have h2 : 2 + d*y = (d+2)*(-u)*x := by
    rw [hy]
    apply mul_left_cancel₀ he.ne'
    linear_combination ((d+2)*u-1)*hx + hr
  have h3 : 2+x+y = 4*(-u)*y := by
    apply mul_left_cancel₀ hd0.ne'
    linear_combination (1+u)*hx + (2+4*u)*hy - h2
  have hx' : |x| ≤ 8 := by
    apply le_of_mul_le_mul_left _ he
    rw [← abs_of_pos he, ← abs_mul, hx, abs_of_pos he]
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨x,y,by rw [hy]; ring, h2, h3, hx', ?_⟩
  apply le_of_mul_le_mul_left _ hd0
  rw [← abs_of_pos hd0, ← abs_mul, hy, abs_of_pos hd0]
  rw [abs_le] at hx' ⊢
  constructor <;> nlinarith

theorem profiles (d : ℝ) (hd : 3 ≤ d) :
    ∃ r s x y z w : ℝ, r+s = 3/4 ∧ Profile d (-r) x y ∧ Profile d (-s) z w := by
  let a := (d+1)*(d+2)
  let c := (4*d-2)/a
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : a*c = 4*d-2 := by dsimp [c]; field_simp
  have h0 : 0 < c := div_pos (by linarith) ha
  have h1 : c ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ ha
    rw [hc]
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ d-2 by linarith) (show 0 ≤ d-3 by linarith)]
  let b := Real.sqrt (9-16*c)
  have hb : b^2 = 9-16*c := Real.sq_sqrt (by linarith)
  have hp : 0 ≤ b := Real.sqrt_nonneg _
  have hq : b ≤ 3 := by nlinarith
  let r := (3+b)/8
  let s := (3-b)/8
  have eqn (u : ℝ) (h : 4*u^2-3*u+c = 0) :
      (d+1)*(d+2)*(4*u^2-3*u)+(4*d-2) = 0 := by
    change a * _ + _ = 0
    linear_combination a*h - hc
  obtain ⟨x,y,hxy⟩ := profile_root (u := r) hd (by dsimp [r]; linarith)
    (by dsimp [r]; linarith) (eqn r (by dsimp [r]; linear_combination hb/16))
  obtain ⟨z,w,hzw⟩ := profile_root (u := s) hd (by dsimp [s]; linarith)
    (by dsimp [s]; linarith) (eqn s (by dsimp [s]; linear_combination hb/16))
  exact ⟨r,s,x,y,z,w,by dsimp [r,s]; ring,hxy,hzw⟩

lemma product_error {p q : ℂ} (hp : ‖p‖ = 1) :
    ‖p*q-1‖ ≤ ‖p-1‖ + ‖q-1‖ := by
  rw [show p*q-1 = (p-1) + p*(q-1) by ring]
  simpa only [norm_mul, hp, one_mul] using norm_add_le (p-1) (p*(q-1))

lemma power_error {p : ℂ} (hp : ‖p‖ = 1) (n : ℕ) :
    ‖p^n-1‖ ≤ (n : ℝ)*‖p-1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    exact (product_error (q := p^n) hp).trans (by linarith)

lemma relation {t r s : ℝ} (h : r+s = 3/4) :
    (phase t (1 - -r) * phase t (1 - -s)) ^ 4 = -(-phase t 1)^11 := by
  rw [show (-phase t 1)^11 = -(phase t 1 ^ 11) by ring, neg_neg]
  unfold phase
  rw [← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  have he : (r : ℂ) + s = 3/4 := by simpa using congrArg Complex.ofReal h
  push_cast
  linear_combination (-4 * Complex.I * (t : ℂ)) * he

lemma separate {w p q z : ℂ} {E : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hz : ‖z‖ = 1) (he : (p*q)^4 = -z^11)
    (h0 : ‖1-w‖ ≤ E) (h1 : ‖p-w‖ ≤ E) (h2 : ‖q-w‖ ≤ E) (h3 : ‖z-w‖ ≤ E) :
    2 ≤ 38 * E := by
  have near (x : ℂ) (h : ‖x-w‖ ≤ E) : ‖x-1‖ ≤ 2*E := by
    have ht := norm_sub_le_norm_sub_add_norm_sub x w 1
    rw [norm_sub_rev w] at ht
    linarith
  have h4 := power_error (p := p*q) (by rw [norm_mul,hp,hq,mul_one]) 4
  have h11 := power_error hz 11
  norm_num only [Nat.cast_ofNat] at h4 h11
  have ht := norm_add_le ((p*q)^4-1) (z^11-1)
  rw [show (p*q)^4-1+(z^11-1) = -2 by rw [he]; ring, norm_neg] at ht
  norm_num at ht
  linarith only [ht, h4, h11, product_error (q := q) hp, near p h1, near q h2, near z h3]

theorem obstruction {t r s : ℝ} {w : ℂ} (h : r+s = 3/4)
    (h0 : ‖1-w‖ ≤ Real.sqrt ((1-‖w‖^2)*200))
    (h1 : ‖phase t (1 - -r)-w‖ ≤ Real.sqrt ((1-‖w‖^2)*200))
    (h2 : ‖phase t (1 - -s)-w‖ ≤ Real.sqrt ((1-‖w‖^2)*200))
    (h3 : ‖-phase t 1-w‖ ≤ Real.sqrt ((1-‖w‖^2)*200)) :
    1/72200 ≤ 1-‖w‖^2 := by
  have hb := separate (norm_phase t _) (norm_phase t _)
    (by rw [norm_neg, norm_phase]) (relation h) h0 h1 h2 h3
  have hn : 0 ≤ (1-‖w‖^2)*200 := by
    by_contra! hh
    rw [Real.sqrt_eq_zero_of_nonpos hh.le] at hb
    norm_num at hb
  have hs := Real.sq_sqrt hn
  nlinarith [sq_nonneg (Real.sqrt ((1-‖w‖^2)*200) - 1/19),
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 38*Real.sqrt ((1-‖w‖^2)*200)+2 by positivity)]

end PortCone
end

open Matrix
noncomputable section
namespace PortCone

abbrev Port (X : Type) (d : ℕ) := X × Fin d
abbrev Site (X : Type) (d : ℕ) := Bool ⊕ (X ⊕ Port X d)
variable {X : Type} {d : ℕ}

def cells (a b x y : ℝ) : Site X d → ℝ
  | .inl false => a
  | .inl true => b
  | .inr (.inl _) => x
  | .inr (.inr _) => y

variable [DecidableEq X] (m : Port X d → Port X d)

/-- Each original edge pairs its two end ports. -/
def adj : Site X d → Site X d → ℝ
  | .inl _, .inl _ => 0
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 1
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl i), .inr (.inr p) => if p.1 = i then 1 else 0
  | .inr (.inr p), .inr (.inl i) => if p.1 = i then 1 else 0
  | .inr (.inr p), .inr (.inr q) => if m p = q then 1 else 0

lemma adj_symm (hm : Function.Involutive m) (i j : Site X d) :
    adj m i j = adj m j i := by
  rcases i with i|i|p <;> rcases j with j|j|q <;> try rfl
  have he : m p = q ↔ m q = p := by
    constructor
    · rintro rfl; exact hm _
    · rintro rfl; exact hm _
  simp only [adj, he]

variable [Fintype X]

def deg (i : Site X d) := ∑ j, adj m i j
def wt (i : Site X d) : ℂ := Real.sqrt (deg m i)
def lap : Matrix (Site X d) (Site X d) ℂ :=
  1 - Matrix.of fun i j => (wt m i)⁻¹ * (adj m i j : ℂ) * (wt m j)⁻¹

lemma hermitian (hm : Function.Involutive m) : (lap m)ᴴ = lap m := by
  unfold lap
  rw [conjTranspose_sub, conjTranspose_one]
  congr 1
  ext i j : 1
  simp only [conjTranspose_apply, of_apply, map_mul, map_inv₀, wt,
    Complex.star_def, Complex.conj_ofReal, adj_symm m hm j i]
  ring

lemma sums (a b x y : ℝ) (i : Site X d) :
    ∑ j, adj m i j * cells a b x y j =
      cells (Fintype.card X * (x+d*y)) (Fintype.card X * (x+d*y))
        (a+b+d*y) (a+b+x+y) i := by
  rcases i with (_|_)|i|p
  · simp [Fintype.sum_sum_type, adj, cells]; ring
  · simp [Fintype.sum_sum_type, adj, cells]; ring
  · have hsum : (∑ j : X, ∑ _ : Fin d, if j = i then y else 0) = (d : ℝ)*y := by
      rw [Finset.sum_comm]
      simp
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, adj, cells, ite_mul, mul_ite]
    rw [hsum]
    all_goals ring
  · simp [Fintype.sum_sum_type, adj, cells, ite_mul, mul_ite]; ring

lemma degree_eq (i : Site X d) :
    deg m i = cells (Fintype.card X * (1+d)) (Fintype.card X * (1+d))
      (d+2) 4 i := by
  have ho (j : Site X d) : cells 1 1 1 1 j = 1 := by rcases j with (_|_)|_|_ <;> rfl
  have hs := sums m 1 1 1 1 i
  simp only [ho, mul_one] at hs
  unfold deg
  rw [hs, show (1:ℝ)+1+d = d+2 by ring, show (1:ℝ)+1+1+1 = 4 by norm_num]

variable [Nonempty X]

lemma deg_pos (i : Site X d) : 0 < deg m i := by
  have hn := Fintype.card_pos (α := X)
  rw [degree_eq]
  rcases i with (_|_)|_|_ <;> simp only [cells] <;> positivity

lemma wt_ne (i : Site X d) : wt m i ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (deg_pos m i)).ne'

lemma wt_sq (i : Site X d) : wt m i ^ 2 = (deg m i : ℂ) := by
  rw [wt, ← Complex.ofReal_pow, Real.sq_sqrt (deg_pos m i).le]

def vec (f : Site X d → ℝ) (i : Site X d) := wt m i * (f i : ℂ)

theorem lift_mode (f : Site X d → ℝ) (μ : ℝ)
    (hf : ∀ i, ∑ j, adj m i j * f j = deg m i * μ * f i) :
    lap m *ᵥ vec m f = ((1-μ : ℝ) : ℂ) • vec m f := by
  unfold lap
  rw [sub_mulVec, one_mulVec]
  funext i
  have he (j : Site X d) :
      (wt m i)⁻¹ * (adj m i j : ℂ) * (wt m j)⁻¹ * vec m f j =
      (wt m i)⁻¹ * ((adj m i j : ℂ) * f j) := by
    have hi := wt_ne m i
    have hj := wt_ne m j
    unfold vec
    field_simp; ring
  have h := congrArg Complex.ofReal (hf i)
  push_cast at h
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, he, ← Finset.mul_sum, h, ← wt_sq m i, Complex.ofReal_sub,
    Complex.ofReal_one]
  have hi := wt_ne m i
  unfold vec
  field_simp
  ring

lemma vec_sq (f : Site X d → ℝ) (i : Site X d) :
    ‖vec m f i‖^2 = deg m i * f i ^ 2 := by
  simp only [vec, wt, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (deg_pos m i).le]

lemma energy (b x y : ℝ) (hb : b^2 = 1) (hx : |x| ≤ 8) (hy : |y| ≤ 4) :
    ∑ i, ‖vec m (cells 1 b x y) i‖^2 ≤
      200 * ‖vec m (cells 1 b x y) (.inl false)‖^2 := by
  have hx' : x^2 ≤ 64 := by nlinarith [sq_abs x, abs_nonneg x]
  have hy' : y^2 ≤ 16 := by nlinarith [sq_abs y, abs_nonneg y]
  have hh : (d+2 : ℝ)*x^2 + d*4*y^2 + 2*(1+d) ≤ 200*(1+d) := by
    have h₁ := mul_le_mul_of_nonneg_left hx' (show (0 : ℝ) ≤ d+2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hy' (show (0 : ℝ) ≤ d*4 by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) d]
  simp [vec_sq, degree_eq, Fintype.sum_sum_type, cells, hb]
  have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  linear_combination ht

end PortCone
end

noncomputable section
namespace PortCone

variable {X : Type} {d : ℕ} [DecidableEq X] [Fintype X] [Nonempty X]
variable (m : Port X d → Port X d)

def amplitude (t : ℝ) : ℂ := walk (lap m) t (.inl true) (.inl false)

lemma readout (hm : Function.Involutive m) (t μ b x y : ℝ) (hb : b^2 = 1)
    (hx : |x| ≤ 8) (hy : |y| ≤ 4)
    (hf : ∀ i, ∑ j, adj m i j * cells 1 b x y j = deg m i * μ * cells 1 b x y i) :
    ‖phase t (1-μ) * b - amplitude m t‖ ≤ Real.sqrt ((1-‖amplitude m t‖^2)*200) := by
  refine phase_error (hermitian m hm) t (1-μ) (.inl true) (.inl false)
    (vec m (cells 1 b x y)) b 200 (lift_mode m _ μ hf) ?_ ?_ (energy m b x y hb hx hy)
  · simp only [vec, wt, degree_eq, cells, Complex.ofReal_one]
    ring
  · simpa [vec, cells] using wt_ne m (.inl false)

lemma symmetric_readout (hm : Function.Involutive m) (t : ℝ) {μ x y : ℝ}
    (h : Profile d μ x y) :
    ‖phase t (1-μ) - amplitude m t‖ ≤ Real.sqrt ((1-‖amplitude m t‖^2)*200) := by
  obtain ⟨h₁,h₂,h₃,hx,hy⟩ := h
  have hf (i : Site X d) :
      ∑ j, adj m i j * cells 1 1 x y j = deg m i * μ * cells 1 1 x y i := by
    rw [sums, degree_eq]
    rcases i with (_|_)|_|_ <;> simp only [cells]
    · rw [h₁]; ring
    · rw [h₁]; ring
    · linear_combination h₂
    · linear_combination h₃
  simpa only [Complex.ofReal_one, mul_one] using readout m hm t μ 1 x y (by norm_num) hx hy hf

/-- Uniform all-time probability deficit, even for arbitrary involutions on ports. -/
theorem probability_gap (hm : Function.Involutive m) (hd : 3 ≤ d) (t : ℝ) :
    1/72200 ≤ 1-‖amplitude m t‖^2 := by
  obtain ⟨r,s,x,y,z,w,hrs,hxy,hzw⟩ := profiles d (by exact_mod_cast hd)
  refine obstruction (t := t) hrs ?_ (symmetric_readout m hm t hxy)
    (symmetric_readout m hm t hzw) ?_
  · have hone : Profile d 1 1 1 := by
      unfold Profile
      refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num <;> ring
    simpa [phase] using symmetric_readout m hm t hone
  · have hf (i : Site X d) :
        ∑ j, adj m i j * cells 1 (-1) 0 0 j = deg m i * 0 * cells 1 (-1) 0 0 i := by
      rw [sums]
      rcases i with (_|_)|_|_ <;> simp [cells]
    simpa using readout m hm t 0 (-1) 0 0 (by norm_num) (by norm_num) (by norm_num) hf

def PGST : Prop := ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ 1-ε < ‖amplitude m t‖

def best : ℝ := sSup {a : ℝ | ∃ t : ℝ, 0 ≤ t ∧ a = ‖amplitude m t‖}

theorem amplitude_gap (hm : Function.Involutive m) (hd : 3 ≤ d) (t : ℝ) :
    ‖amplitude m t‖ ≤ 1-1/144400 := by
  nlinarith [probability_gap m hm hd t, sq_nonneg (1-‖amplitude m t‖)]

theorem no_pgst (hm : Function.Involutive m) (hd : 3 ≤ d) : ¬ PGST m := by
  intro h
  obtain ⟨t,_,ht⟩ := h (1/144400) (by norm_num)
  exact (not_lt_of_ge (amplitude_gap m hm hd t)) ht

theorem optimal_order (hm : Function.Involutive m) (hd : 3 ≤ d) :
    (1/144400 ≤ 1-best m ∧ 1-best m ≤ 1) ∧
    (1/72200 ≤ 1-(best m)^2 ∧ 1-(best m)^2 ≤ 1) := by
  let S := {a : ℝ | ∃ t : ℝ, 0 ≤ t ∧ a = ‖amplitude m t‖}
  have h0 : ‖amplitude m 0‖ ∈ S := ⟨0,le_rfl,rfl⟩
  have hn : S.Nonempty := ⟨_,h0⟩
  have ha : ∀ a ∈ S, a ≤ 1-1/144400 := by
    rintro _ ⟨t,_,rfl⟩
    exact amplitude_gap m hm hd t
  have hl : 0 ≤ best m :=
    le_trans (norm_nonneg _) (le_csSup (s := S) ⟨_,ha⟩ h0)
  have hu : best m ≤ 1-1/144400 := csSup_le hn ha
  have hp : best m ≤ Real.sqrt (1-1/72200) := by
    apply csSup_le hn
    rintro _ ⟨t,_,rfl⟩
    apply Real.le_sqrt_of_sq_le
    linarith [probability_gap m hm hd t]
  have hs := pow_le_pow_left₀ hl hp 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-1/72200)] at hs
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by nlinarith⟩⟩

#print axioms probability_gap
#print axioms no_pgst
#print axioms optimal_order

/-! A symmetric relation with a numbering of each neighbourhood by Fin d
is an ordinary d-regular graph when it is irreflexive. The proof does
not require irreflexivity. -/
section Regular
variable (R : X → X → Prop) (sym : ∀ x y, R x y → R y x)
variable (e : ∀ x, Fin d ≃ {y // R x y})

def reversePort (p : Port X d) : Port X d :=
  let y := e p.1 p.2
  (y.val, (e y.val).symm ⟨p.1, sym p.1 y.val y.property⟩)

def ends (p : Port X d) : X × X := (p.1, (e p.1 p.2).val)

omit [DecidableEq X] [Fintype X] [Nonempty X] in
lemma ends_injective : Function.Injective (ends R e) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have hxy : x = y := congrArg Prod.fst h
  subst y
  have hij : i = j := (e x).injective (Subtype.ext (congrArg Prod.snd h))
  rw [hij]

omit [DecidableEq X] [Fintype X] [Nonempty X] in
lemma ends_reverse (p : Port X d) :
    ends R e (reversePort R sym e p) = (ends R e p).swap := by
  simp [ends, reversePort, Prod.swap]

omit [DecidableEq X] [Fintype X] [Nonempty X] in
lemma reverse_twice : Function.Involutive (reversePort R sym e) := by
  intro p
  apply ends_injective R e
  rw [ends_reverse, ends_reverse, Prod.swap_swap]

theorem regular_cone (hd : 3 ≤ d) :
    let M := reversePort R sym e
    ¬ PGST M ∧ (∀ t : ℝ, 1/72200 ≤ 1-‖amplitude M t‖^2) ∧
      (1/144400 ≤ 1-best M ∧ 1-best M ≤ 1) ∧
      (1/72200 ≤ 1-(best M)^2 ∧ 1-(best M)^2 ≤ 1) :=
  ⟨no_pgst _ (reverse_twice R sym e) hd, probability_gap _ (reverse_twice R sym e) hd,
    optimal_order _ (reverse_twice R sym e) hd⟩

#print axioms regular_cone
end Regular

end PortCone
end
