import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Normalized-Laplacian transfer on the barbell graph

Each clique has n + 1 vertices. All matrix computations take place on the
full vertex set. The main results are grid, grid_dense, bridge_PGST and
classification. The last statement uses the clique order m directly.
-/

noncomputable section

open scoped Real
namespace Barbell

def scale (n : ℕ) := n * (n + 1)
def evenTrace (n : ℕ) := scale n + 1
def oddTrace (n : ℕ) := evenTrace n + 2 * n
def disc (n : ℕ) := oddTrace n ^ 2 - 8 * scale n
def gap (n : ℕ) : ℝ := √(disc n : ℝ)

theorem disc_eq (n : ℕ) (hn : 2 ≤ n) :
    disc n + 8 * scale n = oddTrace n ^ 2 := by
  apply Nat.sub_add_cancel
  have hd : 6 ≤ scale n := by unfold scale; nlinarith
  have hb : 8 ≤ oddTrace n := by unfold oddTrace evenTrace; omega
  exact le_trans (Nat.mul_le_mul_left 8 (show scale n ≤ oddTrace n by
    unfold oddTrace evenTrace; omega)) (by rw [sq]; exact Nat.mul_le_mul_right _ hb)

theorem gap_irrational (n : ℕ) (hn : 2 ≤ n) : Irrational (gap n) := by
  apply irrational_sqrt_natCast_iff.mpr
  rintro ⟨k, hk⟩
  have h := disc_eq n hn
  rw [hk] at h
  have hb : 4 ≤ oddTrace n := by unfold oddTrace; omega
  have hb' : oddTrace n = scale n + 1 + 2 * n := rfl
  have hD : 2 * n < scale n := by unfold scale; nlinarith
  have lo : oddTrace n < k + 4 := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul hc hc]
  have hi : k + 2 < oddTrace n := by
    by_contra! hc
    nlinarith [Nat.mul_le_mul hc hc]
  have eq : oddTrace n = k + 3 := by omega
  rw [eq] at h
  have : 8 * scale n = 6 * k + 9 := by nlinarith
  omega

theorem gap_pos (n : ℕ) (hn : 2 ≤ n) : 0 < gap n :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) (gap_irrational n hn).ne_zero.symm

abbrev Torus := AddCircle (1 : ℝ)
def phase (x : Torus) : ℂ := (x.toCircle : ℂ)

lemma phase_cont : Continuous phase :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma phase_mul (k : ℕ) (r : ℝ) :
    phase (k • (r : Torus)) = Complex.exp (k * (2 * π * Complex.I) * r) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, phase, AddCircle.toCircle_apply_mk,
    Circle.coe_exp]
  push_cast
  congr 1
  ring

lemma phase_half : phase ((1/2 : ℝ) : Torus) = -1 := by
  rw [phase, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  convert Complex.exp_pi_mul_I using 2
  ring

/-- Every tail meets every open neighbourhood of each prescribed phase. -/
theorem approximate (r : ℝ) (hr : Irrational r) (F : Torus → ℂ)
    (hf : Continuous F) (x : Torus) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, N ≤ k ∧ ‖F (k • (r : Torus)) - F x‖ < ε := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hd : DenseRange (fun k : ℕ => k • (r : Torus)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr
      (by simpa using hr))
  let a := N • (r : Torus)
  let U := {y : Torus | ‖F (y + a) - F x‖ < ε}
  have ho : IsOpen U := by
    unfold U
    exact isOpen_lt (by fun_prop) continuous_const
  have hu : U.Nonempty := ⟨x - a, by simpa [U] using he⟩
  obtain ⟨k, hy⟩ := hd.exists_mem_open ho hu
  exact ⟨k + N, by omega, by rw [add_smul]; exact hy⟩

open Matrix NormedSpace

/-- Exponentiation on a single mode, proved by applying the power series to it. -/
lemma exp_action {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) (z : ℂ) (hv : M *ᵥ v = z • v) :
    NormedSpace.exp ℂ M *ᵥ v = Complex.exp z • v := by
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let T : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) :=
    { toFun := fun A => A *ᵥ v
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec_assoc _ _ _
      cont := continuous_id.matrix_mulVec continuous_const }
  have hp (j : ℕ) : M ^ j *ᵥ v = z ^ j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul, ih, smul_smul, pow_succ']
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) M).map T T.continuous
  have e := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  change T (NormedSpace.exp ℂ M) = _
  apply h.unique
  refine e.congr_fun fun j => ?_
  simp only [Function.comp_apply, map_smul]
  change ((Nat.factorial j : ℂ)⁻¹) • (M ^ j *ᵥ v) = _
  rw [hp, smul_smul]
  rfl

/-! ## Full matrix and its four relevant modes -/

/-- The side flag and the local label. The bridge has label none. -/
abbrev Vertex (n : ℕ) := Bool × Option (Fin n)

def rootD (n : ℕ) : ℂ := ↑(Real.sqrt (scale n : ℝ))

/-- D times the normalized Laplacian, D = n(n+1).
The interior diagonal is (n+1)^2 - (n+1) = D. -/
def H (n : ℕ) : Matrix (Vertex n) (Vertex n) ℂ := Matrix.of fun u v =>
  match u.2, v.2 with
  | none, none => if u.1 = v.1 then (scale n : ℂ) else -(n : ℂ)
  | some i, some j => if u.1 = v.1 then
      (if i = j then ((n : ℂ)+1)^2 else 0) - (n+1 : ℂ) else 0
  | _, _ => if u.1 = v.1 then -rootD n else 0

def laplacian (n : ℕ) := (scale n : ℂ)⁻¹ • H n

def mode (n : ℕ) (s l : ℂ) (u : Vertex n) : ℂ :=
  (if u.1 then s else 1) *
    (match u.2 with
     | none => (n + 1 : ℂ) - l
     | some _ => rootD n)

lemma rootD_sq (n : ℕ) : rootD n ^ 2 = (scale n : ℂ) := by
  unfold rootD
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  norm_cast

lemma mode_eigen (n : ℕ) (s l : ℂ) (hs : s^2 = 1)
    (hl : ((scale n : ℂ) - n*s - l) * ((n:ℂ)+1-l) = n * (scale n : ℂ)) :
    H n *ᵥ mode n s l = l • mode n s l := by
  funext u
  rcases u with ⟨b, _ | i⟩
  · cases b <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_option, H, mode, nsmul_eq_mul]
    · linear_combination hl - (n:ℂ) * rootD_sq n
    · linear_combination s * hl + (n:ℂ) * ((n:ℂ)+1-l) * hs -
        (n:ℂ) * s * rootD_sq n
  · cases b <;>
      simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_option, H, mode, sub_mul, Finset.sum_sub_distrib,
        ite_mul, nsmul_eq_mul] <;> ring

def low (n : ℕ) : ℂ := ((oddTrace n : ℂ) - gap n) / 2
def high (n : ℕ) : ℂ := ((oddTrace n : ℂ) + gap n) / 2

lemma gap_sq (n : ℕ) (hn : 2 ≤ n) :
    (gap n : ℂ)^2 + 8 * scale n = (oddTrace n : ℂ)^2 := by
  unfold gap
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast disc_eq n hn

lemma even_zero (n : ℕ) : H n *ᵥ mode n 1 0 = (0:ℂ) • mode n 1 0 := by
  apply mode_eigen n 1 0 (by norm_num)
  unfold scale
  push_cast
  ring

lemma even_top (n : ℕ) : H n *ᵥ mode n 1 (evenTrace n) =
    (evenTrace n : ℂ) • mode n 1 (evenTrace n) := by
  apply mode_eigen n 1 _ (by norm_num)
  unfold evenTrace scale
  push_cast
  ring

lemma odd_low (n : ℕ) (hn : 2 ≤ n) :
    H n *ᵥ mode n (-1) (low n) = low n • mode n (-1) (low n) := by
  apply mode_eigen n (-1) _ (by norm_num)
  have h := gap_sq n hn
  unfold low
  unfold oddTrace evenTrace scale at *
  push_cast at *
  linear_combination h / 4

lemma odd_high (n : ℕ) (hn : 2 ≤ n) :
    H n *ᵥ mode n (-1) (high n) = high n • mode n (-1) (high n) := by
  apply mode_eigen n (-1) _ (by norm_num)
  have h := gap_sq n hn
  unfold high
  unfold oddTrace evenTrace scale at *
  push_cast at *
  linear_combination h / 4

/-! ## Transition amplitude on a time grid -/

def left (n : ℕ) : Vertex n := (false, none)
def right (n : ℕ) : Vertex n := (true, none)

def walk (n : ℕ) (t : ℝ) : Matrix (Vertex n) (Vertex n) ℂ :=
  NormedSpace.exp ℂ ((-(t : ℂ) * Complex.I) • laplacian n)

def amplitude (n : ℕ) (t : ℝ) : ℂ := walk n t (right n) (left n)

def time (n k : ℕ) : ℝ := 4 * π * scale n * k
def turn (k : ℕ) : ℂ := k * (2 * π * Complex.I)

lemma evolve (n k : ℕ) (hn : 2 ≤ n) (s l z : ℂ)
    (hv : H n *ᵥ mode n s l = l • mode n s l)
    (hz : Complex.exp (-2 * turn k * l) = z) :
    walk n (time n k) *ᵥ mode n s l = z • mode n s l := by
  have hd : (scale n : ℂ) ≠ 0 := by
    exact_mod_cast (show scale n ≠ 0 by unfold scale; positivity)
  have hw : walk n (time n k) = NormedSpace.exp ℂ ((-2 * turn k) • H n) := by
    unfold walk laplacian time turn
    rw [smul_smul]
    push_cast
    apply congrArg (NormedSpace.exp ℂ)
    apply congrArg (fun z : ℂ => z • H n)
    field_simp
    ring
  rw [hw, ← hz]
  apply exp_action
  rw [smul_mulVec_assoc, hv, smul_smul]

lemma full_turn (k j : ℕ) :
    Complex.exp (-(turn k * j)) = 1 := by
  rw [Complex.exp_neg, show turn k * j = ((k*j : ℕ) : ℂ) * (2 * π * Complex.I)
    by unfold turn; push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I, inv_one]

lemma lower_phase (n k : ℕ) :
    Complex.exp (-2 * turn k * low n) = phase (k • (gap n : Torus)) := by
  rw [phase_mul, show -2 * turn k * low n =
    -(turn k * oddTrace n) + turn k * gap n by unfold low; ring,
    Complex.exp_add, full_turn, one_mul]
  rfl

lemma upper_phase (n k : ℕ) :
    Complex.exp (-2 * turn k * high n) = phase (-(k • (gap n : Torus))) := by
  rw [← smul_neg, ← AddCircle.coe_neg, phase_mul,
    show -2 * turn k * high n =
    -(turn k * oddTrace n) + turn k * ↑(-gap n) by unfold high; push_cast; ring,
    Complex.exp_add, full_turn, one_mul]
  rfl

/-- Subtract two modes of the same parity to cancel every interior coordinate. -/
lemma bridge_row (n : ℕ) (W : Matrix (Vertex n) (Vertex n) ℂ) (s a b z w : ℂ)
    (ha : W *ᵥ mode n s a = z • mode n s a)
    (hb : W *ᵥ mode n s b = w • mode n s b) :
    (b-a) * (W (right n) (left n) + s * W (right n) (right n)) =
    z * (s * ((n:ℂ)+1-a)) - w * (s * ((n:ℂ)+1-b)) := by
  let unitVec (j : Vertex n) : Vertex n → ℂ := Pi.single j 1
  have hs : mode n s a - mode n s b =
      (b-a) • (unitVec (left n) + s • unitVec (right n)) := by
    funext u
    rcases u with ⟨d, _ | i⟩ <;> cases d <;>
      simp [mode, unitVec, left, right, Pi.single_apply]
    all_goals ring
  have h := congrArg (fun v => (W *ᵥ v) (right n)) hs
  dsimp only [unitVec] at h
  rw [mulVec_sub, ha, hb, mulVec_smul, mulVec_add, mulVec_smul,
    mulVec_single_one, mulVec_single_one] at h
  exact h.symm

/-- Parametrization of the grid amplitudes, in turns. -/
def curve (n : ℕ) (x : Torus) : ℂ :=
  (1 + (-(phase x * ((n:ℂ)+1-low n) - phase (-x) * ((n:ℂ)+1-high n))) /
    (gap n : ℂ)) / 2

lemma curve_cont (n : ℕ) : Continuous (curve n) := by
  unfold curve
  have hp := phase_cont
  fun_prop

theorem grid (n k : ℕ) (hn : 2 ≤ n) :
    amplitude n (time n k) = curve n (k • (gap n : Torus)) := by
  let W := walk n (time n k)
  have he := bridge_row n W 1 0 (evenTrace n) 1 1
    (evolve n k hn _ _ _ (even_zero n) (by simp))
    (evolve n k hn _ _ _ (even_top n) (by
      convert full_turn k (2 * evenTrace n) using 2
      push_cast
      ring))
  have ho := bridge_row n W (-1) (low n) (high n) _ _
    (evolve n k hn _ _ _ (odd_low n hn) (lower_phase n k))
    (evolve n k hn _ _ _ (odd_high n hn) (upper_phase n k))
  have ht : (evenTrace n : ℂ) ≠ 0 := by
    exact_mod_cast (show evenTrace n ≠ 0 by unfold evenTrace; omega)
  have hg : (gap n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gap_pos n hn).ne'
  have e : W (right n) (left n) + W (right n) (right n) = 1 := by
    apply mul_left_cancel₀ ht
    linear_combination he
  rw [show high n - low n = (gap n : ℂ) by unfold high low; ring] at ho
  change W (right n) (left n) = _
  unfold curve
  apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
  rw [← sub_eq_iff_eq_add', eq_div_iff hg]
  linear_combination (gap n : ℂ) * e + ho

lemma curve_half (n : ℕ) (hn : 2 ≤ n) :
    curve n ((1/2 : ℝ) : Torus) = 1 := by
  have hg : (gap n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gap_pos n hn).ne'
  have hh : phase (-((1/2 : ℝ) : Torus)) = -1 := by
    rw [← AddCircle.coe_neg (1:ℝ), phase, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    rw [show (2 * (π:ℂ) / 1 * -(1/2) * Complex.I) = -(π * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [curve, hh, phase_half]
  unfold low high
  field_simp

theorem grid_dense (n : ℕ) (hn : 2 ≤ n) (x : Torus) (N : ℕ) (ε : ℝ)
    (he : 0 < ε) :
    ∃ k : ℕ, N ≤ k ∧ ‖amplitude n (time n k) - curve n x‖ < ε := by
  simp_rw [grid n _ hn]
  exact approximate (gap n) (gap_irrational n hn) _ (curve_cont n) x N ε he

/-- Phase-one transfer at arbitrarily late grid indices. -/
theorem bridge_PGST (n : ℕ) (hn : 2 ≤ n) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, N ≤ k ∧ 0 < time n k ∧ ‖amplitude n (time n k) - 1‖ < ε := by
  obtain ⟨k, hk, h⟩ := grid_dense n hn ((1/2 : ℝ) : Torus) (N+1) ε he
  rw [curve_half n hn] at h
  have hk' : 0 < k := by omega
  exact ⟨k, by omega, by unfold time scale; positivity, h⟩

/-- Every clique order at least three admits pretty good state transfer. -/
theorem classification (m : ℕ) (hm : 3 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ 1 - ε < ‖amplitude (m-1) t‖ := by
  obtain ⟨k, _, ht, hk⟩ := bridge_PGST (m-1) (by omega) 0 ε he
  refine ⟨_, ht, ?_⟩
  have h := norm_sub_norm_le (1:ℂ) (amplitude (m-1) (time (m-1) k))
  rw [norm_one, norm_sub_rev] at h
  linarith

#print axioms grid
#print axioms grid_dense
#print axioms bridge_PGST
#print axioms classification
end Barbell
