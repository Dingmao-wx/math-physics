import Mathlib.Algebra.Field.Power
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Sqrt


noncomputable section
namespace Apex
open Filter Topology Real

/-! ## Simultaneous phase limits and an irrational rotation -/

def wave (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
def Hits (t : ℕ → ℝ) (p : ℝ) (z : ℂ) :=
  Tendsto (fun i => wave (t i * p)) atTop (𝓝 z)
def Together (p q : ℝ) :=
  ∃ t : ℕ → ℝ, Hits t 1 (-1) ∧ Hits t p (-1) ∧ Hits t q (-1)

lemma wave_add (a b : ℝ) : wave (a+b) = wave a * wave b := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_mul (m : ℤ) (x : ℝ) : wave (m * x) = wave x ^ m := by
  simp [wave, mul_assoc, Complex.exp_int_mul]

lemma wave_odd {m : ℤ} (h : Odd m) : wave (m * π) = -1 := by
  rw [wave_mul, show wave π = -1 from Complex.exp_pi_mul_I, h.neg_one_zpow]

lemma wave_even {m : ℤ} (h : Even m) : wave (m * π) = 1 := by
  rw [wave_mul, show wave π = -1 from Complex.exp_pi_mul_I, h.neg_one_zpow]

lemma sum_hit {t p q} (hp : Hits t p (-1)) (hq : Hits t q (-1)) :
    Hits t (p+q) 1 := by
  unfold Hits at *
  simpa only [mul_add, wave_add, neg_mul_neg, one_mul] using
    (show Tendsto (fun i => wave (t i * (p+q))) atTop (𝓝 ((-1 : ℂ)*(-1))) by
      simp only [mul_add, wave_add]
      exact hp.mul hq)

lemma relation {t : ℕ → ℝ} {p : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : Hits t 1 (-1)) (hp : Hits t p z)
    {a b : ℤ} (e : (b : ℝ) * p = a) : (-1 : ℂ)^a = z^b := by
  unfold Hits at *
  have ha := h.zpow₀ a (.inl (by norm_num))
  have hb := hp.zpow₀ b (.inl hz)
  simp only [← wave_mul, mul_one, show ∀ i, (b:ℝ) * (t i * p) = (a:ℝ) * t i from fun i => by rw [← e]; ring] at ha hb
  exact tendsto_nhds_unique ha hb

lemma denom (u : ℚ) : (↑(u.den : ℤ) : ℝ) * (u : ℝ) = u.num := by
  rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast u.den_nz)]

lemma odd_den (u : ℚ) (h : Even u.num) : Odd (u.den : ℤ) := by
  by_contra ho
  have hd := Int.not_odd_iff_even.mp ho
  rw [Int.even_iff] at h hd
  have he : 2 ∣ u.num.natAbs := by omega
  have hf : 2 ∣ u.den := by omega
  have hg := Nat.dvd_gcd he hf
  rw [u.reduced] at hg
  omega

def UnitOdd (u : ℚ) := Odd u.num ∧ Odd (u.den : ℤ)

lemma need_odd {t} (h : Hits t 1 (-1)) {u : ℚ} (hu : Hits t u (-1)) :
    UnitOdd u := by
  have eq := relation (by norm_num) h hu (denom u)
  rcases Int.even_or_odd u.num with he|ho
  · rw [he.neg_one_zpow, (odd_den u he).neg_one_zpow] at eq
    norm_num at eq
  refine ⟨ho, ?_⟩
  by_contra hn
  rw [ho.neg_one_zpow, (Int.not_odd_iff_even.mp hn).neg_one_zpow] at eq
  norm_num at eq

lemma need_even {p q : ℝ} (h : Together p q) {a b : ℤ}
    (e : (b : ℝ) * (p+q) = a) : Even a := by
  obtain ⟨_,h,hp,hq⟩ := h
  have eq := relation one_ne_zero h (sum_hit hp hq) e
  by_contra hn
  rw [(Int.not_even_iff_odd.mp hn).neg_one_zpow, one_zpow] at eq
  norm_num at eq

lemma rational_case (u v : ℚ) : Together u v ↔ UnitOdd u ∧ UnitOdd v := by
  constructor
  · rintro ⟨_,h,hp,hq⟩
    exact ⟨need_odd h hp, need_odd h hq⟩
  rintro ⟨⟨ha,hb⟩,hc,hd⟩
  let T := (↑((u.den : ℤ) * v.den) : ℝ) * π
  have h : wave (T * 1) = -1 := by rw [mul_one]; exact wave_odd (hb.mul hd)
  have hu : wave (T * u) = -1 := by
    rw [show T * u = (↑(u.num * (v.den : ℤ)) : ℝ) * π by
      unfold T; rw [Int.cast_mul, Int.cast_mul, ← denom u]; ring]
    exact wave_odd (ha.mul hd)
  have hv : wave (T * v) = -1 := by
    rw [show T * v = (↑(v.num * (u.den : ℤ)) : ℝ) * π by
      unfold T; rw [Int.cast_mul, Int.cast_mul, ← denom v]; ring]
    exact wave_odd (hc.mul hb)
  exact ⟨fun _ => T, by simp only [Hits,h]; exact tendsto_const_nhds, by simp [Hits,hu], by simp [Hits,hv]⟩

lemma rotate {a : ℝ} (ha : Irrational a) :
    ∃ m : ℕ → ℤ, (∀ i, Odd (m i)) ∧
      Tendsto (fun i => wave (m i * π * a)) atTop (𝓝 (-1)) := by
  have hd := dense_addSubgroupClosure_pair_iff.mpr (show Irrational (a/1) by simpa using ha)
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (hd ((1-a)/2))
  have rep (i : ℕ) : ∃ k l : ℤ, x i = k * a + l := by
    have hi : x i ∈ AddSubgroup.closure ({a,1} : Set ℝ) := hx i
    rw [show ({a,1} : Set ℝ) = {a} ∪ {1} by ext; simp [or_comm], AddSubgroup.closure_union,
      ← AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.zmultiples_eq_closure] at hi
    obtain ⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,eq⟩ := AddSubgroup.mem_sup.mp hi
    exact ⟨k,l,by simpa [zsmul_eq_mul] using eq.symm⟩
  choose k l hk using rep
  refine ⟨fun i => 2*k i+1, fun i => ⟨k i,rfl⟩, ?_⟩
  have cont : Continuous (fun y : ℝ => wave ((2*y+a)*π)) := by unfold wave; fun_prop
  have hh := (cont.tendsto _).comp ht
  simp only [Function.comp_def, show 2*((1-a)/2)+a = 1 by ring, one_mul,
    show wave π = -1 from Complex.exp_pi_mul_I] at hh
  apply hh.congr'
  filter_upwards with i
  rw [hk, show (2*((k i : ℝ)*a+l i)+a)*π =
    (↑(2*k i+1 : ℤ) : ℝ)*π*a + (↑(2*l i : ℤ) : ℝ)*π by push_cast; ring,
    wave_add, wave_even (even_two_mul _), mul_one]

lemma irrational_case {p q : ℝ} (hp : Irrational p) (u : ℚ) (hs : p+q = u) :
    Together p q ↔ Even u.num := by
  refine ⟨fun h => need_even h (show (↑(u.den : ℤ) : ℝ)*(p+q) = u.num by rw [hs, denom]), ?_⟩
  intro he
  have hd := odd_den u he
  obtain ⟨m,hm,ht⟩ := rotate (hp.intCast_mul (show (u.den : ℤ) ≠ 0 by exact_mod_cast u.den_nz))
  let t := fun i => (↑(m i * (u.den : ℤ)) : ℝ) * π
  have h1 (i) : wave (t i * 1) = -1 := by rw [mul_one]; exact wave_odd ((hm i).mul hd)
  have h2 : Hits t p (-1) := by
    apply ht.congr'
    filter_upwards with i
    unfold t; rw [Int.cast_mul]; congr 1; ring
  refine ⟨t, by simp only [Hits,h1]; exact tendsto_const_nhds, h2, ?_⟩
  have h3 (i) : wave (t i * p) * wave (t i * q) = 1 := by
    rw [← wave_add, ← mul_add, hs, show t i * u = (↑(m i * u.num) : ℝ)*π by
      unfold t; rw [Int.cast_mul, Int.cast_mul, ← denom u]; ring]
    exact wave_even (he.mul_left _)
  unfold Hits at *
  have hi := h2.inv₀ (by norm_num)
  rw [inv_neg, inv_one] at hi
  apply hi.congr'
  filter_upwards with i
  exact inv_eq_of_mul_eq_one_right (h3 i)
end Apex

noncomputable section
namespace Apex
open Real

/-! ## Integral discriminant and reduced rational tests -/

def discr (B C E : ℤ) := C^2 + 4*B*E
def top (B C E : ℤ) : ℝ := (C + √(discr B C E : ℝ)) / (2 * B)
def bot (B C E : ℤ) : ℝ := (C - √(discr B C E : ℝ)) / (2 * B)
def test (B C E : ℤ) : Prop :=
  (¬ IsSquare (discr B C E) ∧ Even ((C : ℚ) / B).num) ∨
  ∃ k : ℤ, 0 ≤ k ∧ discr B C E = k*k ∧
    UnitOdd (((C : ℚ)+k)/(2*B)) ∧ UnitOdd (((C : ℚ)-k)/(2*B))

variable {B C E : ℤ}

lemma disc_pos (hb : 0 < B) (he : 0 < E) : 0 < discr B C E := by
  unfold discr; positivity

lemma root_sum (_hb : 0 < B) (C E : ℤ) :
    top B C E + bot B C E = (C : ℝ)/B := by
  unfold top bot
  ring

lemma root_ne (hb : 0 < B) (he : 0 < E) (C : ℤ) : top B C E ≠ bot B C E := by
  have hd := disc_pos (C := C) hb he
  have hh : 0 < √(discr B C E : ℝ) := by positivity
  unfold top bot
  exact ne_of_gt (div_lt_div_of_pos_right (by linarith) (by positivity))

lemma roots (hb : 0 < B) (he : 0 < E) (C : ℤ) :
    ∀ z, z = top B C E ∨ z = bot B C E → (B : ℝ)*z^2-C*z-E=0 := by
  have hh : (√(discr B C E : ℝ))^2 = (C : ℝ)^2 + 4*B*E := by
    rw [Real.sq_sqrt (by exact_mod_cast (disc_pos (C := C) hb he).le)]
    unfold discr; push_cast; rfl
  have hh' : (B : ℝ) ≠ 0 := by positivity
  intro z hz
  rcases hz with rfl|rfl <;> simp only [top, bot]
  all_goals
    field_simp
    linear_combination (2 * (B:ℝ)^2) * hh

lemma arithmetic (hb : 0 < B) (he : 0 < E) (C : ℤ) :
    Together (top B C E) (bot B C E) ↔ test B C E := by
  have sq (k : ℤ) (hk : 0 ≤ k) (e : discr B C E = k*k) :
      Together (top B C E) (bot B C E) ↔
      UnitOdd (((C : ℚ)+k)/(2*B)) ∧ UnitOdd (((C : ℚ)-k)/(2*B)) := by
    rw [← rational_case]
    unfold top bot
    rw [e, Int.cast_mul, Real.sqrt_mul_self (by exact_mod_cast hk)]
    push_cast
    rfl
  have ns (h : ¬IsSquare (discr B C E)) :
      Together (top B C E) (bot B C E) ↔ Even ((C : ℚ) / B).num := by
    have hi := (irrational_sqrt_intCast_iff_of_nonneg (disc_pos (C := C) hb he).le).mpr h
    have hp : Irrational (top B C E) := by
      simpa [top] using (hi.intCast_add C).div_intCast (show (2:ℤ)*B ≠ 0 by positivity)
    apply irrational_case hp
    rw [root_sum hb]
    push_cast
    rfl
  constructor
  · intro h
    by_cases e : IsSquare (discr B C E)
    · obtain ⟨k,hk⟩ := e
      have ha : discr B C E = |k| * |k| := by rw [hk, abs_mul_abs_self]
      exact .inr ⟨_,abs_nonneg k,ha,(sq _ (abs_nonneg k) ha).mp h⟩
    exact .inl ⟨e,(ns e).mp h⟩
  rintro (⟨e,h⟩|⟨k,hk,e,h⟩)
  · exact (ns e).mpr h
  exact (sq k hk e).mpr h
end Apex


open Matrix NormedSpace Filter Topology
open scoped Matrix
noncomputable section
namespace Apex

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Full finite-dimensional matrix exponential and concentration -/

def walk (M : Matrix V V ℂ) (t : ℝ) : Matrix V V ℂ :=
  exp ℂ (((t : ℂ) * Complex.I) • M)

def PGST (M : Matrix V V ℂ) (x u : V) :=
  ∃ t : ℕ → ℝ, Tendsto (fun i => ‖walk M (t i) x u‖) atTop (𝓝 1)

theorem evaluate {M : Matrix V V ℂ} (t θ : ℝ) (v : V → ℂ)
    (hev : M *ᵥ v = (θ : ℂ) • v) :
    walk M t *ᵥ v = Complex.exp (↑(t*θ) * Complex.I) • v := by
  letI : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let A := ((t : ℂ) * Complex.I) • M
  let z := (t : ℂ) * Complex.I * θ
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
  unfold walk
  rw [show (↑(t*θ) : ℂ)*Complex.I = z by unfold z; push_cast; ring, Complex.exp_eq_exp_ℂ]
  apply h.unique
  simp only [Function.comp_def, map_smul, show ∀ n : ℕ, f (A ^ n) = (z ^ n) • v from hp,
    smul_smul]
  exact g

theorem energy {M : Matrix V V ℂ} (hM : Mᴴ = M) (t : ℝ) (x : V) :
    ∑ j, ‖walk M t x j‖ ^ 2 = 1 := by
  have hu : walk M t * (walk M t)ᴴ = 1 := by
    unfold walk
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hM]
    have hs : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
      simp [Complex.star_def]
    rw [hs, neg_smul, ← Matrix.exp_add_of_commute ℂ _ _ (Commute.refl _).neg_right,
      add_neg_cancel, exp_zero]
  have he := congrArg (fun M : Matrix V V ℂ => M x x) hu
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    one_apply_eq, ← Complex.ofReal_sum, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

theorem probe {M : Matrix V V ℂ} (hM : Mᴴ = M) {x u : V} {t : ℕ → ℝ}
    (ht : Tendsto (fun i => ‖walk M (t i) x u‖) atTop (𝓝 1)) (v : V → ℂ) :
    Tendsto (fun i => (walk M (t i) *ᵥ v) x - walk M (t i) x u * v u)
      atTop (𝓝 0) := by
  let S := Finset.univ.erase u
  have he (i) : ∑ j ∈ S, ‖walk M (t i) x j‖ ^ 2 = 1 - ‖walk M (t i) x u‖ ^ 2 := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact energy hM _ _
  have hlim : Tendsto (fun i => 1 - ‖walk M (t i) x u‖ ^ 2) atTop (𝓝 0) := by
    simpa using (ht.pow 2).const_sub (1 : ℝ)
  have hj (j) (hj : j ∈ S) : Tendsto (fun i => walk M (t i) x j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hlim.sqrt
    rw [Real.sqrt_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hh
    apply Real.le_sqrt_of_sq_le
    rw [← he]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖walk M (t i) x k‖) hj
  have sum := tendsto_finset_sum S (fun j h => (hj j h).mul_const (v j))
  simp only [zero_mul, Finset.sum_const_zero] at sum
  apply sum.congr'
  filter_upwards with i
  rw [eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ (fun j => walk M (t i) x j * v j) (Finset.mem_univ u)
end Apex
noncomputable section
open Matrix Real Filter Topology
open scoped Matrix
namespace Apex
/-! ## The two apices and two complete graphs -/

abbrev V (r s : ℕ) := Bool ⊕ (Fin r ⊕ Fin s)
variable {r s : ℕ}
def u : V r s := .inl false
def v : V r s := .inl true

def edge (n x : ℝ) : ℝ := 1 / √(n*x)
def diag (r : ℕ) : ℝ := (r-1 : ℝ)/(r+1)
/-- Normalized adjacency. The subtraction on a clique removes its diagonal. -/
def R (r s : ℕ) : Matrix (V r s) (V r s) ℂ :=
  Matrix.of fun i j => match i,j with
  | .inl _, .inr (.inl _) | .inr (.inl _), .inl _ => ↑(edge (r+s) (r+1))
  | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => ↑(edge (r+s) (s+1))
  | .inr (.inl a), .inr (.inl b) => 1/((r:ℂ)+1) - if a=b then 1/((r:ℂ)+1) else 0
  | .inr (.inr a), .inr (.inr b) => 1/((s:ℂ)+1) - if a=b then 1/((s:ℂ)+1) else 0
  | _, _ => 0

lemma symmR (r s : ℕ) : (R r s)ᴴ = R r s := by
  ext i j : 1
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp [R, Matrix.conjTranspose_apply, Complex.star_def, eq_comm, apply_ite] <;> split <;> simp_all

def cell (x y a b : ℂ) : V r s → ℂ
  | .inl false => x
  | .inl true => y
  | .inr (.inl _) => a
  | .inr (.inr _) => b

lemma action (x y a b : ℂ) :
    R r s *ᵥ cell x y a b =
    let A : ℂ := ↑(edge (r+s) (r+1))
    let B : ℂ := ↑(edge (r+s) (s+1))
    let t := (r:ℂ)*A*a + (s:ℂ)*B*b
    cell t t (A*(x+y) + ↑(diag r)*a) (B*(x+y) + ↑(diag s)*b) := by
  funext i
  rcases i with (_|_)|(i|i) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
      R, cell, sub_mul, ite_mul, Finset.sum_sub_distrib, diag, nsmul_eq_mul] <;> ring

def anti : V r s → ℂ := cell 1 (-1) 0 0
lemma anti_mode (r s : ℕ) : R r s *ᵥ anti = (0:ℂ) • anti := by
  unfold anti
  rw [action]
  funext i
  rcases i with (_|_)|(_|_) <;> simp [cell]

def headVal (r s : ℕ) (z : ℝ) := (z-diag r)*(z-diag s)
def mode (r s : ℕ) (z : ℝ) : V r s → ℂ :=
  cell ↑(headVal r s z) ↑(headVal r s z)
    ↑(2*edge (r+s) (r+1)*(z-diag s))
    ↑(2*edge (r+s) (s+1)*(z-diag r))

def spectral (r s : ℕ) (z : ℝ) :=
  z*headVal r s z =
  2*r*edge (r+s) (r+1)^2*(z-diag s) + 2*s*edge (r+s) (s+1)^2*(z-diag r)

lemma mode_eq {z : ℝ} (hz : spectral r s z) :
    R r s *ᵥ mode r s z = (z : ℂ) • mode r s z := by
  have ha := congrArg Complex.ofReal (show z*headVal r s z = _ from hz)
  push_cast at ha
  unfold mode
  rw [action]
  funext i
  rcases i with (_|_)|(_|_) <;> simp only [Pi.smul_apply, cell, smul_eq_mul]
  · rw [ha]; push_cast; ring
  · rw [ha]; push_cast; ring
  · unfold headVal; push_cast; ring
  · unfold headVal; push_cast; ring

def den (r s : ℕ) : ℤ := (r+s : ℤ)*(r+1)*(s+1)
def tr (r s : ℕ) : ℤ := (r+s : ℤ)*((r+1)*(s+1)-2*(r+1)-2*(s+1))
def det (r s : ℕ) : ℤ := 2*((r:ℤ)*(s-1)+s*(r-1))

lemma posDen (hr : s < r) : 0 < den r s := by
  have : 0 < r := by omega
  unfold den; positivity
lemma posDet (hr : s < r) (hs : 0 < s) : 0 < det r s := by
  have : 0 < (r:ℤ)-1 := by omega
  have : 0 ≤ (s:ℤ)-1 := by omega
  unfold det; positivity

lemma edge_sq {n x : ℝ} (hn : 0 < n) (hx : 0 < x) : edge n x ^ 2 = 1/(n*x) := by
  rw [edge, div_pow, one_pow, Real.sq_sqrt (by positivity)]

lemma factor (hr : s < r) (z : ℝ) :
    spectral r s z ↔
      (z-1)*((den r s : ℝ)*z^2 - (tr r s : ℝ)*z - (det r s : ℝ)) = 0 := by
  have hn : 0 < (r:ℝ)+s := by
    have : 0 < r := by omega
    positivity
  unfold spectral headVal
  rw [edge_sq hn (by positivity), edge_sq hn (by positivity), ← sub_eq_zero]
  have eq : z*((z-diag r)*(z-diag s)) -
      (2*r*(1/(((r:ℝ)+s)*(r+1)))*(z-diag s)+2*s*(1/(((r:ℝ)+s)*(s+1)))*(z-diag r)) =
      (z-1)*((den r s : ℝ)*z^2 - (tr r s : ℝ)*z - (det r s : ℝ))/(den r s : ℝ) := by
    unfold diag den tr det
    push_cast
    field_simp
    ring
  rw [eq, div_eq_zero_iff]
  simp [show (den r s : ℝ) ≠ 0 by exact_mod_cast (posDen hr).ne']

lemma head_ne (hr : s < r) (hs : 0 < s) {z : ℝ} (hz : spectral r s z) :
    headVal r s z ≠ 0 := by
  have h : diag r ≠ diag s := by
    unfold diag
    rw [ne_eq, div_eq_div_iff (by positivity) (by positivity)]
    have : (s:ℝ) < r := by exact_mod_cast hr
    nlinarith
  have hp : 0 < r := by omega
  have hn : 0 < (r:ℝ)+s := by positivity
  unfold spectral at hz
  rw [edge_sq hn (by positivity), edge_sq hn (by positivity)] at hz
  intro bad
  rw [bad, mul_zero] at hz
  rcases mul_eq_zero.mp bad with hh|hh
  · rw [sub_eq_zero.mp hh, sub_self, mul_zero, add_zero] at hz
    exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr h)) hz.symm
  rw [sub_eq_zero.mp hh, sub_self, mul_zero, zero_add] at hz
  exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr h.symm)) hz.symm

lemma not_one (_hr : s < r) (hs : 0 < s) {z : ℝ}
    (hz : (den r s : ℝ)*z^2 - (tr r s : ℝ)*z - (det r s : ℝ) = 0) : z ≠ 1 := by
  rintro rfl
  unfold den tr det at hz
  push_cast at hz
  have h : 0 < (r:ℝ)^2 + (s:ℝ)^2 + 3*(r+s) := by positivity
  linarith
end Apex
noncomputable section
open Matrix Real Filter Topology
open scoped Matrix
namespace Apex
variable {r s : ℕ}

lemma anti_walk (t : ℝ) : walk (R r s) t *ᵥ anti = anti := by
  simpa using evaluate t 0 anti (by simpa using anti_mode r s : R r s *ᵥ anti = ((0:ℝ):ℂ) • anti)

lemma mode_walk (t : ℝ) {z : ℝ} (hz : spectral r s z) :
    walk (R r s) t *ᵥ mode r s z = wave (t*z) • mode r s z :=
  evaluate t z _ (mode_eq hz)

lemma necessary (hr : s < r) (hs : 0 < s) {t : ℕ → ℝ}
    (ht : Tendsto (fun i => ‖walk (R r s) (t i) v u‖) atTop (𝓝 1))
    {z : ℝ} (hz : spectral r s z) : Hits t z (-1) := by
  have ha := probe (symmR r s) ht anti
  simp only [anti_walk, show (anti : V r s → ℂ) v = -1 from rfl,
    show (anti : V r s → ℂ) u = 1 from rfl, mul_one] at ha
  have hm := probe (symmR r s) ht (mode r s z)
  let c : ℂ := ↑(headVal r s z)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast head_ne hr hs hz
  simp only [mode_walk _ hz, Pi.smul_apply, smul_eq_mul, show mode r s z v = c from rfl,
    show mode r s z u = c from rfl, ← sub_mul] at hm
  have H := (hm.div_const c).sub ha
  simp only [mul_div_cancel_right₀ _ hc, zero_div, sub_zero, sub_sub_sub_cancel_right] at H
  simpa [Hits] using (H.add_const (-1))

def D (p q : ℝ) : ℂ := (1-(p:ℂ))*(1-q)*(p-q)
def pairVec : V r s → ℂ := cell 1 1 0 0

/-- The second divided difference of the mode vector isolates the apex sum. -/
lemma interp (r s : ℕ) (p q : ℝ) :
    ((p:ℂ)-q) • mode r s 1 + ((q:ℂ)-1) • mode r s p + (1-(p:ℂ)) • mode r s q =
      D p q • pairVec := by
  funext i
  rcases i with (_|_)|(_|_) <;>
    simp [Pi.smul_apply, mode, headVal, cell, D, pairVec] <;> ring

lemma recover {p q : ℝ} (hp : p ≠ 1) (hq : q ≠ 1) (hpq : p ≠ q)
    {t : ℕ → ℝ} (H : ∀ z, z = 1 ∨ z = p ∨ z = q →
      Tendsto (fun i => (walk (R r s) (t i) *ᵥ mode r s z) v)
        atTop (𝓝 (-mode r s z v))) : PGST (R r s) v u := by
  have hD : D p q ≠ 0 := by
    unfold D
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp.symm))
      (sub_ne_zero.mpr (by exact_mod_cast hq.symm))) (sub_ne_zero.mpr (by exact_mod_cast hpq))
  have lim := (((H 1 (.inl rfl)).const_mul ((p:ℂ)-q)).add
    ((H p (.inr (.inl rfl))).const_mul ((q:ℂ)-1))).add
    ((H q (.inr (.inr rfl))).const_mul (1-(p:ℂ)))
  have h0 := congrFun (interp r s p q) v
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show (pairVec : V r s → ℂ) v = 1 from rfl,
    mul_one] at h0
  simp only [mul_neg, ← neg_add, h0] at lim
  have hpv : Tendsto (fun i => (walk (R r s) (t i) *ᵥ pairVec) v) atTop (𝓝 (-1)) := by
    have H' := lim.div_const (D p q)
    rw [neg_div, div_self hD] at H'
    apply H'.congr'
    filter_upwards with i
    have e := congrArg (fun w => (walk (R r s) (t i) *ᵥ w) v) (interp r s p q)
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [e, mul_div_cancel_left₀ _ hD]
  have hh : Tendsto (fun i => walk (R r s) (t i) v u) atTop (𝓝 (-1)) := by
    have h := (hpv.sub_const 1).div_const (2:ℂ)
    rw [show ((-1:ℂ)-1)/2 = -1 by norm_num] at h
    apply h.congr'
    filter_upwards with i
    have e := congrFun (anti_walk (r:=r) (s:=s) (t i)) v
    simp [mulVec, dotProduct, anti, cell, Fintype.sum_sum_type, Fintype.sum_bool, v] at e
    simp [mulVec, dotProduct, pairVec, cell, Fintype.sum_sum_type, Fintype.sum_bool, v, u]
    linear_combination -e / 2
  exact ⟨t, by simpa using hh.norm⟩

abbrev P (r s : ℕ) := top (den r s) (tr r s) (det r s)
abbrev Q (r s : ℕ) := bot (den r s) (tr r s) (det r s)

theorem equivalence (hr : s < r) (hs : 0 < s) :
    PGST (R r s) v u ↔ Together (P r s) (Q r s) := by
  have h := roots (posDen hr) (posDet hr hs) (tr r s)
  have hz (z) (e : z = 1 ∨ z = P r s ∨ z = Q r s) : spectral r s z := by
    rw [factor hr]
    rcases e with rfl|e
    · simp
    rw [h z e, mul_zero]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,necessary hr hs ht (hz _ (.inl rfl)),
      necessary hr hs ht (hz _ (.inr (.inl rfl))),necessary hr hs ht (hz _ (.inr (.inr rfl)))⟩
  rintro ⟨t,h1,hp,hq⟩
  apply recover (t:=t) (not_one hr hs (h _ (.inl rfl))) (not_one hr hs (h _ (.inr rfl)))
    (root_ne (posDen hr) (posDet hr hs) (tr r s))
  intro z e
  have hit : Hits t z (-1) := by rcases e with rfl|rfl|rfl <;> assumption
  unfold Hits at hit
  simpa only [mode_walk _ (hz z e), Pi.smul_apply, smul_eq_mul, neg_one_mul] using
    hit.mul_const (mode r s z v)

/-- The arithmetic criterion for normalized pretty good state transfer. -/
theorem criterion (hr : s < r) (hs : 0 < s) :
    PGST (R r s) v u ↔ test (den r s) (tr r s) (det r s) :=
  (equivalence hr hs).trans (arithmetic (posDen hr) (posDet hr hs) _)

theorem even_failure (hr : s < r) (hs : 0 < s) (er : Even r) (es : Even s) :
    ¬PGST (R r s) v u := by
  intro H
  let a : ℤ := ((r:ℤ)+1)*(s+1)-2*(r+1)-2*(s+1)
  let b : ℤ := ((r:ℤ)+1)*(s+1)
  have eq : (b:ℝ)*(P r s + Q r s) = a := by
    unfold P Q
    rw [root_sum (posDen hr)]
    unfold den tr a b
    push_cast
    have : 0 < r := by omega
    field_simp
    ring
  have he := need_even ((equivalence hr hs).mp H) eq
  obtain ⟨i,hi⟩ := er
  obtain ⟨j,hj⟩ := es
  have ho : Odd a := by
    refine ⟨2*(i:ℤ)*j-i-j-2, ?_⟩
    unfold a; rw [hi,hj]; push_cast; ring
  exact Int.not_even_iff_odd.mpr ho he

/-- Failure at arbitrarily large scales along every ray. -/
theorem fixed_ratio {a b : ℕ} (ha : b < a) (hb : 0 < b) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ¬PGST (R (m*a) (m*b)) v u := by
  let m := 2*(N+1)
  have hm : 0 < m := by unfold m; omega
  have em : Even m := even_two_mul _
  exact ⟨m,by unfold m; omega,even_failure (Nat.mul_lt_mul_of_pos_left ha hm)
    (Nat.mul_pos hm hb) (em.mul_right _) (em.mul_right _)⟩

#print axioms criterion
#print axioms even_failure
#print axioms fixed_ratio
end Apex
