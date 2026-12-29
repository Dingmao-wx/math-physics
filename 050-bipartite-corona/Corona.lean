import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.FieldSimp

/-! # Normalized-Laplacian transfer between two hubs

The evolution is the full complex matrix exponential. The four summands of
`Vert` are the two hubs, common neighbors and the two sets of private leaves.
`classification` gives the gcd test. `square_case` specifies every positive
transfer time, and `families` gives unbounded examples in all three classes.
-/

noncomputable section
open Matrix Complex NormedSpace
namespace TwoHubs
variable {V : Type} [Fintype V] [DecidableEq V]

theorem exp_on_vector (M : Matrix V V ℂ) (v : V → ℂ) (z : ℂ)
    (h : M *ᵥ v = z • v) :
    (NormedSpace.exp ℂ M) *ᵥ v = Complex.exp z • v := by
  letI : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let F : Matrix V V ℂ →+ (V → ℂ) :=
    { toFun := fun N => N *ᵥ v
      map_zero' := zero_mulVec v
      map_add' := fun A B => add_mulVec A B v }
  have hc : Continuous F := by
    change Continuous (fun N : Matrix V V ℂ => N *ᵥ v)
    unfold Matrix.mulVec dotProduct
    fun_prop
  have hp (n : ℕ) : (M ^ n) *ᵥ v = z ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']
  rw [Complex.exp_eq_exp_ℂ]
  have h₁ := (exp_series_hasSum_exp' (𝕂 := ℂ) M).map F hc
  have h₂ := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  apply h₁.unique
  convert h₂ using 1
  funext n
  change (((n.factorial:ℂ)⁻¹ : ℂ) • M ^ n) *ᵥ v = _
  rw [smul_mulVec_assoc, hp, smul_smul, smul_eq_mul]

def evo (R : Matrix V V ℂ) (t : ℝ) :=
  NormedSpace.exp ℂ ((-t * I : ℂ) • (1 - R))

theorem mode (R : Matrix V V ℂ) (c w : V → ℂ) (s : ℂ)
    (hc : R *ᵥ c = s • w) (hw : R *ᵥ w = s • c) (t : ℝ) :
    (evo R t) *ᵥ (c + w) = Complex.exp (-t * I * (1 - s)) • (c + w) := by
  apply exp_on_vector
  rw [smul_mulVec_assoc, sub_mulVec, one_mulVec, mulVec_add, hc, hw, ← smul_add, add_comm w c,
    MulAction.mul_smul (-↑t * I : ℂ) (1 - s), sub_smul, one_smul]

theorem pair (R : Matrix V V ℂ) (c w : V → ℂ) (s : ℝ)
    (hc : R *ᵥ c = (s : ℂ) • w) (hw : R *ᵥ w = (s : ℂ) • c)
    (b : V) (hb : w b = 0) (t : ℝ) :
    ((evo R t) *ᵥ c) b = Complex.exp (-t * I) * (Real.cos (s*t) : ℂ) * c b := by
  have h₁ := congrFun (mode R c w s hc hw t) b
  have h₂ := congrFun (mode R c (-w) (-s : ℂ) (by rw [hc, neg_smul, smul_neg, neg_neg])
    (by rw [mulVec_neg, hw, neg_smul]) t) b
  simp only [mulVec_add, mulVec_neg, Pi.add_apply, Pi.neg_apply, hb, neg_zero, add_zero,
    Pi.smul_apply, smul_eq_mul] at h₁ h₂
  rw [show -↑t * I * (1 - (s : ℂ)) = -↑t * I + (↑(s*t) : ℂ) * I by push_cast; ring,
    Complex.exp_add] at h₁
  rw [show -↑t * I * (1 - -(s : ℂ)) = -↑t * I + -(↑(s*t) : ℂ) * I by push_cast; ring,
    Complex.exp_add] at h₂
  rw [Complex.ofReal_cos, Complex.cos]
  linear_combination h₁ / 2 + h₂ / 2

end TwoHubs
end


noncomputable section
open Matrix Complex
namespace TwoHubs

abbrev Vert (m k : ℕ) := Bool ⊕ Fin m ⊕ Fin k ⊕ Fin k
variable {m k : ℕ}

def row (u v : ℂ) : Bool → (Fin m ⊕ Fin k ⊕ Fin k) → ℂ
  | _, .inl _ => u
  | false, .inr (.inl _) => v
  | true, .inr (.inr _) => v
  | _, _ => 0

def block (u v : ℂ) : Matrix (Vert m k) (Vert m k) ℂ
  | .inl a, .inr i => row u v a i
  | .inr i, .inl a => row u v a i
  | _, _ => 0

def vec (a b x y z : ℂ) : Vert m k → ℂ
  | .inl false => a
  | .inl true => b
  | .inr (.inl _) => x
  | .inr (.inr (.inl _)) => y
  | .inr (.inr (.inr _)) => z

theorem act (u v a b x y z : ℂ) :
    (block u v : Matrix (Vert m k) _ ℂ) *ᵥ vec a b x y z =
    vec (m*u*x+k*v*y) (m*u*x+k*v*z) (u*(a+b)) (v*a) (v*b) := by
  funext i
  rcases i with (a'|_|_|_)
  · cases a' <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
      block, row, vec, mul_add, mul_assoc, add_comm]
  all_goals simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool,
    block, row, vec, mul_add, mul_assoc, add_comm]

def wt (d : ℕ) : ℂ := ((Real.sqrt d : ℂ))⁻¹
/-- Each common neighbor has degree two and each private leaf has degree one. -/
def graph (m k : ℕ) : Matrix (Vert m k) (Vert m k) ℂ :=
  block (wt (2*(m+k))) (wt (m+k))
def freq (m k : ℕ) := Real.sqrt ((k : ℝ) / (m+k))
def mag (m k : ℕ) (t : ℝ) : ℝ :=
  ‖evo (graph m k) t (.inl true) (.inl false)‖

lemma wt_sq {d : ℕ} (h : 0 < d) : (d : ℂ) * wt d ^ 2 = 1 := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [wt, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), ofReal_natCast,
    mul_inv_cancel₀ hd]

/-- Modulus of the off-diagonal entry, including the zero-leaf case. -/
theorem amplitude (hm : 0 < m+k) (t : ℝ) :
    mag m k t = |(Real.cos t - Real.cos (freq m k * t))/2| := by
  let u := wt (2*(m+k))
  let v := wt (m+k)
  let c (b : ℂ) : Vert m k → ℂ := vec 1 b 0 0 0
  let w : Vert m k → ℂ := vec 0 0 (u*2) v v
  have hw : (m:ℂ)*u*(u*2) + k*v*v = 1 := by
    have a := wt_sq (d := 2*(m+k)) (by omega)
    have b := wt_sq (d := m+k) (by omega)
    push_cast at a b
    change 2 * ((m:ℂ)+k) * u^2 = 1 at a
    change ((m:ℂ)+k) * v^2 = 1 at b
    apply mul_left_cancel₀ (show (m:ℂ)+k ≠ 0 by
      norm_cast; omega)
    linear_combination (m:ℂ)*a + (k:ℂ)*b
  have ha : graph m k *ᵥ c 1 = ((1:ℝ):ℂ) • w := by
    simp [graph,c,w,act,u,v,one_add_one_eq_two]
  have hb : graph m k *ᵥ w = ((1:ℝ):ℂ) • c 1 := by
    change block u v *ᵥ w = _
    simp [w, c, act, hw]
  have h₁ := pair _ _ _ 1 ha hb (.inl true) rfl t
  let s := (freq m k : ℂ)
  let z : Vert m k → ℂ := vec 0 0 0 (v/s) (-(v/s))
  have hs : s^2 = (k:ℂ) / ((m:ℂ)+k) := by
    unfold s freq
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hv : (k:ℂ)*v*(v/s) = s := by
    have b := wt_sq (d := m+k) (by omega)
    push_cast at b
    have e : (k:ℂ)*v*v = s^2 := by
      rw [hs, eq_div_iff (by norm_cast; omega : (m:ℂ)+k ≠ 0)]
      change ((m:ℂ)+k) * v^2 = 1 at b
      linear_combination (k:ℂ)*b
    rw [← mul_div_assoc, e, sq, mul_self_div_self]
  have hd : graph m k *ᵥ c (-1) = s • z := by
    rw [graph, show c (-1) = vec 1 (-1) 0 0 0 from rfl, act]
    funext i
    rcases i with (a|i|i|i)
    · cases a <;> simp [vec,z]
    · simp [vec,z]
    all_goals
      have hn : s ≠ 0 := by
        intro he
        rw [he, zero_pow (by decide : 2 ≠ 0)] at hs
        have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
        exact (div_ne_zero (by exact_mod_cast hk.ne') (by norm_cast; omega) hs.symm)
      simp [vec,z,mul_div_cancel₀ _ hn,v]
  have he : graph m k *ᵥ z = s • c (-1) := by
    change block u v *ᵥ z = _
    rw [show z = vec 0 0 0 (v/s) (-(v/s)) from rfl, act]
    funext i
    rcases i with (a|i|i|i)
    · cases a <;> simp [c,vec,hv]
    all_goals simp [vec,c]
  have h₂ := pair _ _ _ (freq m k) hd he (.inl true) rfl t
  simp [c,mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_bool,vec] at h₁ h₂
  have E : evo (graph m k) t (.inl true) (.inl false) =
      Complex.exp (-t * I) * (((Real.cos t - Real.cos (freq m k * t))/2 : ℝ) : ℂ) := by
    push_cast
    rw [neg_mul]
    linear_combination h₁ / 2 + h₂ / 2
  rw [mag,E,norm_mul,← ofReal_neg,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs]

lemma separated (k : ℕ) (t : ℝ) : mag 0 k t = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · let c : Vert 0 0 → ℂ := vec 1 0 0 0 0
    have h : graph 0 0 *ᵥ c = 0 := by
      funext i
      rcases i with (a|i|i|i)
      · cases a <;> simp [graph,c,act,vec]
      all_goals exact Fin.elim0 i
    have hv : ((-t * I : ℂ) • (1 - graph 0 0)) *ᵥ c = (-t * I : ℂ) • c := by
      rw [smul_mulVec_assoc, sub_mulVec, one_mulVec, h, sub_zero]
    have e := congrFun (exp_on_vector _ _ _ hv) (.inl true)
    change ((evo (graph 0 0) t) *ᵥ c) (.inl true) = _ at e
    simp [c, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, vec] at e
    rw [mag,e,norm_zero]
  · rw [amplitude (by omega : 0 < 0+k)]
    have h : (k:ℝ) ≠ 0 := by positivity
    simp [freq,div_self h]

end TwoHubs
end
noncomputable section
open Real
namespace TwoHubs

def wave (a t : ℝ) := |(cos t - cos (a*t))/2|
def Perfect (f : ℝ → ℝ) := ∃ t : ℝ, 0 < t ∧ f t = 1
/-- Arbitrarily close transfer, including perfect transfer. -/
def Pretty (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 1 - ε < f t

lemma perfect_pretty {f : ℝ → ℝ} (h : Perfect f) : Pretty f := by
  obtain ⟨t,ht,e⟩ := h
  exact fun ε hε => ⟨t,ht,by rw [e]; linarith⟩

lemma irr_pretty {a : ℝ} (h : Irrational a) : Pretty (wave a) := by
  intro ε hε
  have hd := (dense_addSubgroupClosure_pair_iff (a := a) (b := 1)).2 (by simpa using h)
  let U := {x : ℝ | cos (x * (2*π)) < min 0 (2*ε-1)}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hn : (1/2 : ℝ) ∈ U := by
    change cos (1/2 * (2*π)) < _
    rw [show 1/2 * (2*π) = π by ring, cos_pi]
    exact lt_min (by norm_num) (by linarith)
  obtain ⟨x,hx,hu⟩ := hd.exists_mem_open ho ⟨_, hn⟩
  obtain ⟨m,n,rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
  change cos ((m • a + n • (1:ℝ)) * (2*π)) < min 0 (2*ε-1) at hu
  simp only [zsmul_eq_mul, mul_one, add_mul, cos_add_int_mul_two_pi] at hu
  let t := (m:ℝ)*(2*π)
  rw [show (m:ℝ)*a*(2*π) = a*t by unfold t; ring] at hu
  have ht : t ≠ 0 := by
    intro e
    have hh := (lt_min_iff.mp hu).1
    norm_num [e] at hh
  refine ⟨|t|,abs_pos.mpr ht,?_⟩
  have eq : wave a |t| = wave a t := by
    rcases le_total 0 t with h'|h'
    · rw [abs_of_nonneg h']
    · simp [wave,abs_of_nonpos h']
  rw [eq,wave,show cos t = 1 from cos_int_mul_two_pi m]
  exact lt_of_lt_of_le (by linarith [(lt_min_iff.mp hu).2] :
    1 - ε < (1 - cos (a*t))/2) (le_abs_self _)

lemma rat_pretty {a : ℝ} {p q : ℕ} (hq : 0 < q) (ha : a * q = p) :
    Pretty (wave a) ↔ Perfect (wave a) := by
  refine ⟨?_,perfect_pretty⟩
  intro h
  let T := (q:ℝ)*(2*π)
  have hT : 0 < T := by unfold T; positivity
  have hp : Function.Periodic (wave a) T := by
    intro x
    have e : a*T = (p:ℝ)*(2*π) := by unfold T; rw [← mul_assoc,ha]
    unfold wave
    rw [mul_add, e, cos_add_nat_mul_two_pi (a*x) p, cos_add_nat_mul_two_pi x q]
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hT.le) (show Continuous (wave a) by unfold wave; fun_prop).continuousOn
  have h1 : 1 ≤ wave a x := by
    apply le_of_not_gt
    intro hh
    obtain ⟨t,_,ht⟩ := h (1-wave a x) (by linarith)
    obtain ⟨u,hu,eq⟩ := hp.exists_mem_Ico hT t 0
    rw [zero_add] at hu
    have hb : wave a u ≤ wave a x := hmax (Set.Ico_subset_Icc_self hu)
    linarith
  have h2 : wave a x ≤ 1 := by
    unfold wave
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (abs_cos_le_one x) |>.1,
      abs_le.mp (abs_cos_le_one x) |>.2, abs_le.mp (abs_cos_le_one (a*x)) |>.1,
      abs_le.mp (abs_cos_le_one (a*x)) |>.2]
  exact ⟨x+T,add_pos_of_nonneg_of_pos hx.1 hT,(hp x).trans (le_antisymm h2 h1)⟩

lemma endpoint {x : ℝ} (hx : 0 ≤ x) (e : cos x = 1 ∨ cos x = -1) :
    ∃ n : ℕ, x = n*π := by
  obtain ⟨n,hn⟩ := sin_eq_zero_iff.mp (sin_eq_zero_iff_cos_eq.mpr e)
  have h : (0:ℝ) ≤ n := nonneg_of_mul_nonneg_left (hn.symm ▸ hx : 0 ≤ (n:ℝ)*π) pi_pos
  refine ⟨n.toNat,?_⟩
  have hh : 0 ≤ n := by exact_mod_cast h
  rw [← hn, ← Int.cast_natCast,Int.toNat_of_nonneg hh]

lemma cos_index (n : ℕ) : cos (n*π) = if n%2=0 then 1 else -1 := by
  have eq : cos (n*π) = (-1:ℝ)^n := by simpa using cos_nat_mul_pi_sub 0 n
  rw [eq]
  split
  · exact (Nat.even_iff.mpr (by assumption)).neg_one_pow
  · exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

lemma wave_exact {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    wave a t = 1 ↔ ∃ n j : ℕ, t = n*π ∧ a*n = j ∧ n%2 ≠ j%2 := by
  have aux (n j : ℕ) (e : t = n*π) (f : a*t = j*π) :
      wave a t = 1 ↔ n%2 ≠ j%2 := by
    rw [wave, f, e, cos_index, cos_index]
    split_ifs <;> norm_num <;> omega
  constructor
  · intro h
    have h₁ := abs_le.mp (abs_cos_le_one t)
    have h₂ := abs_le.mp (abs_cos_le_one (a*t))
    have h₃ : (cos t = 1 ∧ cos (a*t) = -1) ∨ (cos t = -1 ∧ cos (a*t) = 1) := by
      unfold wave at h
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with he | he
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨n,en⟩ := endpoint ht.le (h₃.imp And.left And.left)
    obtain ⟨j,ej⟩ := endpoint (mul_nonneg ha ht.le) (h₃.symm.imp And.right And.right)
    refine ⟨n,j,en,?_,(aux n j en ej).mp h⟩
    rw [en,← mul_assoc] at ej
    exact mul_right_cancel₀ pi_pos.ne' ej
  · rintro ⟨n,j,en,ej,ho⟩
    exact (aux n j en (by rw [en,← mul_assoc,ej])).mpr ho
end TwoHubs

namespace TwoHubs
variable {m k A B p q : ℕ}

lemma multiples {a : ℝ} (hq : 0 < q) (hc : p.Coprime q)
    (ha : a * q = p) (hn : 0 ≤ a) (t : ℝ) (ht : 0 < t) :
    wave a t = 1 ↔ q%2 ≠ p%2 ∧ ∃ r : ℕ, r%2=1 ∧ t = (q:ℝ)*r*π := by
  rw [wave_exact hn ht]
  constructor
  · rintro ⟨n,j,en,ej,ho⟩
    have e : p*n = q*j := by
      have h' : (p:ℝ)*n = (q:ℝ)*j := by rw [← ha,← ej]; ring
      exact_mod_cast h'
    obtain ⟨r,rfl⟩ := hc.symm.dvd_of_dvd_mul_left (show q ∣ p*n from ⟨j,e⟩)
    have hj : j = p*r := by
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [← e]; ring
    subst j
    rw [Nat.mul_mod q, Nat.mul_mod p] at ho
    have u : q%2 ≠ p%2 := fun v => ho (by rw [v])
    have v : r%2=1 := by
      by_contra hh
      have : r%2=0 := by omega
      simp [this] at ho
    exact ⟨u,r,v,by simpa using en⟩
  · rintro ⟨h,r,hr,he⟩
    refine ⟨q*r,p*r,by simpa using he,by push_cast; rw [← mul_assoc,ha],?_⟩
    rw [Nat.mul_mod q,Nat.mul_mod p,hr]
    simpa using h

lemma nonsquare {A B : ℕ} (hb : 0 < B) (hc : A.Coprime B)
    (h : ¬ (IsSquare A ∧ IsSquare B)) :
    Irrational (√((A:ℝ)/B)) := by
  let r := (A:ℚ)/B
  have h0 : 0 ≤ r := by unfold r; positivity
  have h1 : (r:ℝ) = (A:ℝ)/B := by unfold r; push_cast; rfl
  rw [← h1, irrational_sqrt_ratCast_iff_of_nonneg h0,Rat.isSquare_iff]
  have hd : 0 < (B:ℤ) := by omega
  have hc' : (A:ℤ).natAbs.Coprime (B:ℤ).natAbs := by simpa using hc
  have e : r.num = (A:ℤ) := by
    simpa [r] using Rat.num_div_eq_of_coprime hd hc'
  have f : r.den = B := by
    have : (r.den:ℤ) = B := by simpa [r] using Rat.den_div_eq_of_coprime hd hc'
    omega
  rw [e,f,Int.isSquare_natCast_iff]
  exact h

def PST (m k : ℕ) := Perfect (mag m k)
def PGST (m k : ℕ) := Pretty (mag m k)

theorem no_common (k : ℕ) : ¬ PGST 0 k ∧ ¬ PST 0 k := by
  have h : ¬ Pretty (mag 0 k) := by
    intro hp
    obtain ⟨t,_,ht⟩ := hp 1 (by norm_num)
    rw [separated] at ht
    norm_num at ht
  exact ⟨h,fun e => h (perfect_pretty e)⟩

lemma reduced (hm : 0 < m) (hb : 0 < B) (he : k*B = (m+k)*A) :
    mag m k = wave (√((A:ℝ)/B)) := by
  have e : (k:ℝ)/((m:ℝ)+k) = (A:ℝ)/B := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (A:ℝ)]
    exact_mod_cast he
  funext t
  rw [amplitude (Nat.add_pos_left hm k), freq, e, wave]

theorem square_case (hm : 0 < m) (hq : 0 < q) (hc : p.Coprime q)
    (he : k*q^2 = (m+k)*p^2) :
    (PST m k ↔ q%2 ≠ p%2) ∧ (PGST m k ↔ PST m k) ∧
    ∀ t : ℝ, 0 < t → (mag m k t = 1 ↔ q%2 ≠ p%2 ∧
      ∃ r : ℕ, r%2=1 ∧ t = (q:ℝ)*r*π) := by
  have e := reduced hm (by positivity : 0 < q^2) he
  have h : √(((p^2:ℕ):ℝ)/((q^2:ℕ):ℝ)) = (p:ℝ)/q := by
    push_cast
    rw [← div_pow,Real.sqrt_sq (by positivity)]
  rw [h] at e
  have ha : (p:ℝ)/q*q = p := div_mul_cancel₀ _ (by positivity)
  unfold PST PGST
  rw [e]
  have u := multiples hq hc ha (by positivity)
  refine ⟨⟨?_,?_⟩,rat_pretty hq ha,u⟩
  · rintro ⟨t,ht,h'⟩
    exact ((u t ht).mp h').1
  · intro h'
    have ht : 0 < (q:ℝ)*π := by positivity
    exact ⟨_,ht,(u _ ht).mpr ⟨h',1,rfl,by simp⟩⟩

theorem nonsquare_case (hm : 0 < m) (hb : 0 < B) (hc : A.Coprime B)
    (he : k*B = (m+k)*A) (h : ¬ (IsSquare A ∧ IsSquare B)) :
    PGST m k ∧ ¬ PST m k := by
  have hi := nonsquare hb hc h
  unfold PST PGST
  rw [reduced hm hb he]
  refine ⟨irr_pretty hi,?_⟩
  rintro ⟨t,ht,he'⟩
  obtain ⟨n,j,en,ej,_⟩ := (wave_exact (Real.sqrt_nonneg _) ht).mp he'
  have hn : n ≠ 0 := by intro h'; rw [en, h'] at ht; norm_num at ht
  apply (irrational_iff_ne_rational _).mp hi j n
  push_cast
  exact (eq_div_iff (by positivity)).mpr ej

end TwoHubs

namespace TwoHubs
variable {m k : ℕ}

/-- The reduced numerator and denominator have roots of opposite parity. -/
def Test (m k : ℕ) :=
  ∃ p q : ℕ, k / k.gcd (m+k) = p^2 ∧ (m+k) / k.gcd (m+k) = q^2 ∧ q%2 ≠ p%2

theorem classification (hm : 0 < m) (k : ℕ) :
    (PST m k ↔ Test m k) ∧
    (PGST m k ↔ PST m k ∨ ¬ (IsSquare (k / k.gcd (m+k)) ∧
      IsSquare ((m+k) / k.gcd (m+k)))) := by
  let g := k.gcd (m+k)
  let A := k / g
  let B := (m+k) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have ha : A*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : B*g = m+k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hp : 0 < B := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hb
    omega
  have hc : A.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have he : k*B = (m+k)*A := by
    calc
      _ = A*g*B := congrArg (· * B) ha.symm
      _ = B*g*A := by ring
      _ = _ := congrArg (· * A) hb
  by_cases h : IsSquare A ∧ IsSquare B
  · obtain ⟨p,ep⟩ := (isSquare_iff_exists_sq A).mp h.1
    obtain ⟨q,eq⟩ := (isSquare_iff_exists_sq B).mp h.2
    rw [ep,eq,Nat.coprime_pow_left_iff (by decide : 0 < 2),
      Nat.coprime_pow_right_iff (by decide : 0 < 2)] at hc
    rw [ep,eq] at he
    have hq : 0 < q := by by_contra! hu; rw [eq, Nat.eq_zero_of_le_zero hu] at hp; norm_num at hp
    obtain ⟨u,v,_⟩ := square_case hm hq hc he
    refine ⟨u.trans ⟨fun ho => ⟨p,q,ep,eq,ho⟩,?_⟩,v.trans ⟨Or.inl,fun e => e.resolve_right (not_not.mpr h)⟩⟩
    rintro ⟨r,s,er,es,ho⟩
    have hr : p = r := by nlinarith [ep.symm.trans er]
    have hs : q = s := by nlinarith [eq.symm.trans es]
    rwa [hr,hs]
  · obtain ⟨u,v⟩ := nonsquare_case hm hp hc he h
    refine ⟨⟨fun e => (v e).elim,?_⟩,⟨fun _ => Or.inr h,fun _ => u⟩⟩
    rintro ⟨p,q,ep,eq,_⟩
    exact (h ⟨(isSquare_iff_exists_sq A).mpr ⟨p,ep⟩,(isSquare_iff_exists_sq B).mpr ⟨q,eq⟩⟩).elim

theorem families (n : ℕ) :
    PST (3*(n+1)) (n+1) ∧ (PGST (n+1) (n+1) ∧ ¬ PST (n+1) (n+1)) ∧
    ¬ PGST (8*(n+1)) (n+1) := by
  have a := square_case (m := 3*(n+1)) (k := n+1) (p := 1) (q := 2)
    (by omega) (by decide) (by decide) (by ring)
  have b := nonsquare_case (m := n+1) (k := n+1) (A := 1) (B := 2)
    (by omega) (by decide) (by decide) (by ring) (fun h => Nat.prime_two.not_isSquare h.2)
  have c := square_case (m := 8*(n+1)) (k := n+1) (p := 1) (q := 3)
    (by omega) (by decide) (by decide) (by ring)
  exact ⟨a.1.mpr (by decide),b,fun h => (c.1.mp (c.2.1.mp h)) rfl⟩

end TwoHubs

#print axioms TwoHubs.no_common
#print axioms TwoHubs.amplitude
#print axioms TwoHubs.square_case
#print axioms TwoHubs.nonsquare_case
#print axioms TwoHubs.classification
#print axioms TwoHubs.families

