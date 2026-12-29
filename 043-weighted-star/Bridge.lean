import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Matrix NormedSpace
open scoped Matrix
noncomputable section
namespace Bridge

abbrev V (m : ℕ) := Bool ⊕ (Fin m ⊕ Fin m)
variable {m : ℕ}

def vec (a b c d : ℂ) : V m → ℂ :=
  Sum.elim (fun i => if i then b else a) (Sum.elim (fun _ => c) (fun _ => d))

def ket (i : Bool) : V m → ℂ := Pi.single (.inl i) 1

/-- Normalized adjacency. The center row uses bridge entry y and leaf entry w. -/
def adj (m : ℕ) (y w : ℝ) : Matrix (V m) (V m) ℂ :=
  Matrix.of (Sum.elim (fun i => if i then vec y 0 0 w else vec 0 y w 0)
    (Sum.elim (fun _ => vec w 0 0 0) (fun _ => vec 0 w 0 0)))

def lap (m : ℕ) (t : ℝ) : Matrix (V m) (V m) ℂ :=
  1 - adj m (t / (m + t)) (Real.sqrt (m + t))⁻¹

def U (A : Matrix (V m) (V m) ℂ) (s : ℝ) :=
  exp ℂ (((s : ℂ) * Complex.I) • A)

def PST (m : ℕ) (t s : ℝ) : Prop :=
  0 < s ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ U (lap m t) s *ᵥ ket false = z • ket true

def ph (s θ : ℝ) := Complex.exp (↑(s * θ) * Complex.I)

theorem evolve {A : Matrix (V m) (V m) ℂ} (s θ : ℝ) {v : V m → ℂ}
    (hv : A *ᵥ v = (θ : ℂ) • v) :
    U A s *ᵥ v = ph s θ • v := by
  letI : NormedRing (Matrix (V m) (V m) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (V m) (V m) ℂ) := Matrix.linftyOpNormedAlgebra
  let B := ((s : ℂ) * Complex.I) • A
  let z := (s : ℂ) * Complex.I * θ
  have hp (n : ℕ) : (B ^ n) *ᵥ v = (z ^ n) • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, show B *ᵥ v = z • v by
        simp only [B, z, smul_mulVec_assoc, hv, smul_smul],
        mulVec_smul, ih, smul_smul, pow_succ']
  let f : Matrix (V m) (V m) ℂ →ₗ[ℂ] (V m → ℂ) :=
    { toFun := fun C => C *ᵥ v
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec_assoc _ _ _ }
  have h := (exp_series_hasSum_exp' (𝕂 := ℂ) B).map f f.continuous_of_finiteDimensional
  have g := (exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  unfold U ph
  rw [show (↑(s * θ) : ℂ) * Complex.I = z by unfold z; push_cast; ring,
    Complex.exp_eq_exp_ℂ]
  apply h.unique
  simp only [Function.comp_def, map_smul, show ∀ n : ℕ, f (B ^ n) = (z ^ n) • v from hp,
    smul_smul]
  exact g

lemma symmetric (m : ℕ) (t s : ℝ) : (U (lap m t) s)ᵀ = U (lap m t) s := by
  have ha (y w : ℝ) : (adj m y w)ᵀ = adj m y w := by
    ext i j
    rcases i with (i|(_|_)) <;> rcases j with (j|(_|_)) <;> try rfl
    all_goals first | (cases i <;> cases j <;> rfl) | (cases i <;> rfl) | (cases j <;> rfl)
  unfold U lap
  rw [← Matrix.exp_transpose, transpose_smul, transpose_sub, transpose_one, ha]

lemma action (m : ℕ) (y w : ℝ) (a b c d : ℂ) :
    (1 - adj m y w) *ᵥ vec a b c d =
    vec (a-y*b-m*w*c) (b-y*a-m*w*d) (c-w*a) (d-w*b) := by
  rw [sub_mulVec, one_mulVec]
  funext i
  rcases i with (i|(_|_)) <;> (try cases i) <;>
    simp [adj, vec, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool] <;> ring

private lemma splitKets (x w : ℝ) :
    vec (m := m) 1 1 w w + vec x x (-w) (-w) +
      (vec 1 (-1) (-w) w + vec x (-x) w (-w)) =
      (2 * (1 + (x : ℂ))) • ket false ∧
    vec (m := m) 1 1 w w + vec x x (-w) (-w) -
      (vec 1 (-1) (-w) w + vec x (-x) w (-w)) =
      (2 * (1 + (x : ℂ))) • ket true := by
  constructor <;> funext i <;> rcases i with (i|(_|_)) <;> (try cases i) <;>
    simp [vec, ket, Pi.single_apply] <;> ring

lemma phases {y w : ℝ} (hy : y < 1) (hw : m * w * w = 1 - y)
    (s : ℝ) (A : Matrix (V m) (V m) ℂ) (hA : A = 1 - adj m y w)
    (hsym : (U A s)ᵀ = U A s) :
    (∃ z : ℂ, ‖z‖ = 1 ∧ U A s *ᵥ ket false = z • ket true) ↔
    ph s 2 = -1 ∧ ph s y = -1 := by
  let x := 1 - y
  have e : (m : ℂ) * w * w = 1 - y := by exact_mod_cast hw
  have ex : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy).ne'
  have v₀ := evolve (A := A) s 0 (v := vec 1 1 w w) (by
    rw [hA, action]
    funext i
    rcases i with (i|(_|_)) <;> (try cases i) <;> simp [vec, e])
  have v₂ := evolve (A := A) s 2 (v := vec 1 (-1) (-w) w) (by
    rw [hA, action]
    funext i
    rcases i with (i|(_|_)) <;> (try cases i) <;> simp [vec, e] <;> ring)
  have up := evolve (A := A) s (2-y) (v := vec x x (-w) (-w)) (by
    rw [hA, action]
    funext i
    rcases i with (i|(_|_)) <;> (try cases i) <;> simp [vec, x, e] <;> ring)
  have um := evolve (A := A) s y (v := vec x (-x) w (-w)) (by
    rw [hA, action]
    funext i
    rcases i with (i|(_|_)) <;> (try cases i) <;> simp [vec, x, e] <;> ring)
  have hz : ph s 0 = 1 := by simp [ph]
  constructor
  · rintro ⟨z, _, h⟩
    unfold ket at h
    rw [mulVec_single_one, hsym] at h
    have test (v : V m → ℂ) : (U A s *ᵥ v) (.inl false) = z * v (.inl true) := by
      change (U A s (.inl false)) ⬝ᵥ v = _
      rw [h, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul]
    have r := test (vec 1 1 w w)
    rw [v₀, hz] at r
    have rz : z = 1 := by simpa [vec] using r.symm
    subst z
    constructor
    · have l := test (vec 1 (-1) (-w) w)
      rw [v₂] at l
      simpa [vec] using l
    · have l := test (vec x (-x) w (-w))
      rw [um] at l
      apply mul_right_cancel₀ ex
      simpa [vec] using l
  · rintro ⟨h₂, h₁⟩
    have hp : ph s (2-y) = 1 := by
      unfold ph at *
      rw [mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h₂, h₁]
      norm_num
    refine ⟨1, norm_one, ?_⟩
    rw [one_smul]
    have hn : (2 * (1 + (x : ℂ))) ≠ 0 := by
      exact_mod_cast (show (2 * (1 + x) : ℝ) ≠ 0 by unfold x; linarith)
    apply (smul_right_injective _ hn)
    dsimp only
    obtain ⟨hl, hr⟩ := splitKets (m := m) x w
    rw [← mulVec_smul, ← hl, ← hr, mulVec_add, mulVec_add, mulVec_add, v₀, v₂,
      up, um, hz, hp, h₂, h₁, one_smul, one_smul, neg_one_smul, neg_one_smul,
      ← neg_add, sub_eq_add_neg]

theorem pst_phases {t s : ℝ} (hm : 0 < m) (ht : 0 < t) :
    PST m t s ↔ 0 < s ∧ ph s 2 = -1 ∧ ph s (t / (m + t)) = -1 := by
  have hd : 0 < (m : ℝ) + t := by positivity
  have hy : t / (m + t) < 1 := (div_lt_one hd).mpr (by exact lt_add_of_pos_left _ (by positivity))
  have hw : (m : ℝ) * (Real.sqrt (m + t))⁻¹ * (Real.sqrt (m + t))⁻¹ =
      1 - t / (m + t) := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hd.le]
    field_simp
  exact and_congr_right fun _ => phases hy hw s _ rfl (symmetric m t s)

end Bridge
end

noncomputable section
namespace Bridge
open Real

variable {m p q n a h j : ℕ} {s t : ℝ}

lemma posOdd (hn : Odd n) : 0 < n := by
  rw [Nat.odd_iff] at hn
  omega

lemma phaseNeg {u : ℝ} (hu : 0 < s * u) :
    ph s u = -1 ↔ ∃ n : ℕ, Odd n ∧ s * u = π * n := by
  unfold ph
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have hr : s * u = π * (2 * (k : ℝ) + 1) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have hk0 : (0 : ℝ) < 2 * k + 1 := pos_of_mul_pos_right (hr ▸ hu) pi_pos.le
    have hk1 : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast hk0
    have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    refine ⟨2 * k.toNat + 1, ⟨k.toNat, rfl⟩, ?_⟩
    have hc : (k.toNat : ℝ) = k := by exact_mod_cast he
    push_cast
    rw [hc, hr]
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

def tick (n : ℕ) : ℝ := π * n / 2

lemma tick_pos (hn : 0 < n) : 0 < tick n := by unfold tick; positivity

lemma tick_strict : StrictMono tick := by
  intro i j hij
  unfold tick
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hij) pi_pos)
    (by norm_num)

theorem real_times (hm : 0 < m) (ht : 0 < t) :
    PST m t s ↔ ∃ n k : ℕ, Odd n ∧ Odd k ∧ s = tick n ∧
      (n : ℝ) * t = 2 * k * (m + t) := by
  rw [pst_phases hm ht]
  have hd : 0 < (m : ℝ) + t := by positivity
  constructor
  · rintro ⟨hs, h₁, h₂⟩
    obtain ⟨n, hn, en⟩ := (phaseNeg (by positivity : 0 < s * 2)).mp h₁
    obtain ⟨k, hk, ek⟩ := (phaseNeg (by positivity : 0 < s * (t / (m + t)))).mp h₂
    have es : s = tick n := by unfold tick; linarith
    refine ⟨n, k, hn, hk, es, ?_⟩
    rw [es, tick] at ek
    field_simp at ek
    apply mul_left_cancel₀ pi_pos.ne'
    linear_combination ek
  · rintro ⟨n, k, hn, hk, rfl, he⟩
    have hs := tick_pos (posOdd hn)
    refine ⟨hs, (phaseNeg (by positivity)).mpr ⟨n, hn, ?_⟩,
      (phaseNeg (by positivity)).mpr ⟨k, hk, ?_⟩⟩
    · unfold tick; ring
    · unfold tick
      field_simp
      linear_combination π * he

lemma rational_times (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) :
    PST m ((p : ℝ) / q) s ↔ ∃ n k : ℕ, Odd n ∧ Odd k ∧ s = tick n ∧
      n * p = 2 * k * (m*q+p) := by
  rw [real_times hm (by positivity)]
  refine exists_congr fun n => exists_congr fun k =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have eq : (m : ℝ) + p / q = (m*q+p) / (q : ℝ) := by field_simp
  rw [eq, ← mul_div_assoc, ← mul_div_assoc, div_left_inj' (by positivity : (q : ℝ) ≠ 0)]
  norm_cast

def Good (h a q : ℕ) : Prop :=
  Odd h ∧ Odd q ∧ ∃ u : ℕ, Odd u ∧ a = 2*u

lemma integer_times (hb : 0 < h*q+a) (hc : Nat.Coprime a (h*q)) :
    (∃ k : ℕ, Odd n ∧ Odd k ∧ n*a = 2*k*(h*q+a)) ↔
    Good h a q ∧ ∃ j : ℕ, Odd j ∧ n = (h*q+a)*j := by
  have hc' : Nat.Coprime (h*q+a) a := Nat.coprime_add_self_left.mpr hc.symm
  constructor
  · rintro ⟨k, hn, hk, he⟩
    have hd : h*q+a ∣ n := hc'.dvd_mul_right.mp (by rw [he]; exact dvd_mul_left _ _)
    obtain ⟨j, rfl⟩ := hd
    obtain ⟨ho, hj⟩ := Nat.odd_mul.mp hn
    have ea : j*a = 2*k := by
      apply Nat.eq_of_mul_eq_mul_left hb
      rw [← mul_assoc, he, mul_comm]
    have ha : 2 ∣ a := hj.coprime_two_left.dvd_mul_left.mp (by rw [ea]; exact dvd_mul_right _ _)
    obtain ⟨u, rfl⟩ := ha
    have ek : j*u = k := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [← ea]
      ring
    have hu := (Nat.odd_mul.mp (ek.symm ▸ hk : Odd (j*u))).2
    have hhq : Odd (h*q) := (Nat.odd_add.mp ho).mpr ⟨u, two_mul u⟩
    exact ⟨⟨(Nat.odd_mul.mp hhq).1, (Nat.odd_mul.mp hhq).2, u, hu, rfl⟩, j, hj, rfl⟩
  · rintro ⟨⟨hh, hq, u, hu, rfl⟩, j, hj, rfl⟩
    refine ⟨j*u, ?_, hj.mul hu, by ring⟩
    exact (Even.odd_add (show Even (2*u) from ⟨u, two_mul u⟩) (hh.mul hq)).mul hj

end Bridge
end

noncomputable section
namespace Bridge
variable {m p q g h a : ℕ} {s : ℝ}

/-- Earliest positive transfer time, including its attainment. -/
def First (m p q : ℕ) (s : ℝ) : Prop :=
  PST m ((p : ℝ) / q) s ∧ ∀ r, PST m ((p : ℝ) / q) r → s ≤ r

lemma factored (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) (em : m = g*h) (ep : p = g*a) (hc : Nat.Coprime a (h*q)) :
    PST m ((p : ℝ) / q) s ↔
      Good h a q ∧ ∃ j : ℕ, Odd j ∧ s = tick ((h*q+a)*j) := by
  have ha : 0 < a := Nat.pos_of_mul_pos_left (ep ▸ hp : 0 < g*a)
  have hb : 0 < h*q+a := by positivity
  have cancel (n k : ℕ) : n*p = 2*k*(m*q+p) ↔ n*a = 2*k*(h*q+a) := by
    rw [em, ep, show n*(g*a) = g*(n*a) by ring,
      show 2*k*(g*h*q+g*a) = g*(2*k*(h*q+a)) by ring]
    exact ⟨Nat.eq_of_mul_eq_mul_left hg, congrArg (g * ·)⟩
  rw [rational_times hm hp hq]
  constructor
  · rintro ⟨n,k,hn,hk,rfl,he⟩
    obtain ⟨good,j,hj,rfl⟩ := (integer_times (n := n) hb hc).mp
      ⟨k,hn,hk,(cancel n k).mp he⟩
    exact ⟨good,j,hj,rfl⟩
  · rintro ⟨good,j,hj,rfl⟩
    obtain ⟨k,hn,hk,he⟩ := (integer_times (n := (h*q+a)*j) hb hc).mpr
      ⟨good,j,hj,rfl⟩
    exact ⟨_,k,hn,hk,rfl,(cancel _ k).mpr he⟩

theorem first_factored (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) (em : m = g*h) (ep : p = g*a) (hc : Nat.Coprime a (h*q)) :
    First m p q s ↔ Good h a q ∧ s = tick (h*q+a) := by
  have atOne (good : Good h a q) : PST m ((p : ℝ) / q) (tick (h*q+a)) :=
    (factored hm hp hq hg em ep hc).mpr ⟨good,1,odd_one, by rw [mul_one]⟩
  have bound (r) (hr : PST m ((p : ℝ) / q) r) : tick (h*q+a) ≤ r := by
    obtain ⟨_,j,hj,rfl⟩ := (factored hm hp hq hg em ep hc).mp hr
    exact tick_strict.monotone (Nat.le_mul_of_pos_right _ (posOdd hj))
  constructor
  · rintro ⟨hs,hmin⟩
    have good := ((factored hm hp hq hg em ep hc).mp hs).1
    exact ⟨good, le_antisymm (hmin _ (atOne good)) (bound _ hs)⟩
  · rintro ⟨good,rfl⟩
    exact ⟨atOne good,bound⟩

lemma reduce (hm : 0 < m) (hc : Nat.Coprime p q) :
    let d := Nat.gcd m p
    0 < d ∧ m = d*(m/d) ∧ p = d*(p/d) ∧ Nat.Coprime (p/d) (m/d*q) := by
  have hd := Nat.gcd_pos_of_pos_left p hm
  exact ⟨hd, (Nat.mul_div_cancel' (Nat.gcd_dvd_left m p)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right m p)).symm,
    (Nat.coprime_div_gcd_div_gcd hd).symm.mul_right
      (hc.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m p)))⟩

theorem classification (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    let d := Nat.gcd m p
    PST m ((p : ℝ) / q) s ↔ Good (m/d) (p/d) q ∧
      ∃ j : ℕ, Odd j ∧ s = tick ((m/d*q+p/d)*j) := by
  obtain ⟨hg,em,ep,co⟩ := reduce hm hc
  exact factored hm hp hq hg em ep co

theorem earliest (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    let d := Nat.gcd m p
    First m p q s ↔ Good (m/d) (p/d) q ∧ s = tick (m/d*q+p/d) := by
  obtain ⟨hg,em,ep,co⟩ := reduce hm hc
  exact first_factored hm hp hq hg em ep co

end Bridge
end

noncomputable section
namespace Bridge
variable {m p q g h : ℕ} {s : ℝ}

def G (m q : ℕ) := Nat.findGreatest (fun d => d ∣ m ∧ Nat.Coprime d q) m
def H (m q : ℕ) := m / G m q

lemma leG (hm : 0 < m) (hd : g ∣ m) (hc : Nat.Coprime g q) : g ≤ G m q :=
  Nat.le_findGreatest (P := fun d => d ∣ m ∧ Nat.Coprime d q)
    (Nat.le_of_dvd hm hd) ⟨hd,hc⟩

lemma factors (hm : 0 < m) (hq : Odd q) :
    0 < G m q ∧ Nat.Coprime (G m q) q ∧ m = G m q * H m q ∧ Odd (H m q) := by
  have h₁ : 1 ∣ m ∧ Nat.Coprime 1 q := by simp
  have hs : G m q ∣ m ∧ Nat.Coprime (G m q) q :=
    Nat.findGreatest_spec (P := fun d => d ∣ m ∧ Nat.Coprime d q) hm h₁
  have hg : 0 < G m q := leG hm h₁.1 h₁.2
  have hem : m = G m q * H m q := (Nat.mul_div_cancel' hs.1).symm
  refine ⟨hg,hs.2,hem,?_⟩
  by_contra hn
  obtain ⟨r,hr⟩ := Nat.not_odd_iff_even.mp hn
  have hd : G m q * 2 ∣ m := ⟨r, hem.trans (by rw [hr]; ring)⟩
  have he := leG hm hd (hs.2.symm.mul_right hq.coprime_two_right).symm
  omega

/-- An infinite family of reduced bridges, including the optimizer at r = 0. -/
theorem family (hm : 0 < m) (hq : Odd q) (r : ℕ) :
    let u := 1 + 2*r*(H m q*q)
    let p := G m q*(2*u)
    0 < p ∧ Nat.Coprime p q ∧ First m p q (tick (H m q*q+2*u)) := by
  obtain ⟨hg,hc,em,hh⟩ := factors hm hq
  let u := 1 + 2*r*(H m q*q)
  have hu : Odd u := ⟨r*(H m q*q), by unfold u; ring⟩
  have hc' : Nat.Coprime u (H m q*q) :=
    (Nat.coprime_add_mul_right_left 1 (H m q*q) (2*r)).mpr (by simp)
  have ha := ((hh.mul hq).coprime_two_right.mul_right hc'.symm).symm
  have hp : 0 < G m q*(2*u) := by have := posOdd hu; positivity
  exact ⟨hp,(hc.symm.mul_right (ha.of_dvd_right (dvd_mul_left q (H m q))).symm).symm,
    (first_factored hm hp (posOdd hq) hg em rfl ha).mpr ⟨⟨hh,hq,u,hu,rfl⟩,rfl⟩⟩

theorem optimum (hm : 0 < m) (hq : Odd q) :
    0 < 2*G m q ∧ Nat.Coprime (2*G m q) q ∧
      First m (2*G m q) q (tick (H m q*q+2)) := by
  simpa [mul_comm] using family hm hq 0

theorem sharp_bound (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hc : Nat.Coprime p q) (hf : First m p q s) :
    Odd q ∧ tick (H m q*q+2) ≤ s ∧ (s = tick (H m q*q+2) ↔ p = 2*G m q) := by
  obtain ⟨⟨ho,hq',u,hu,eu⟩,es⟩ := (earliest hm hp hq hc).mp hf
  obtain ⟨hg,em,ep,_⟩ := reduce hm hc
  obtain ⟨hg',_,em',_⟩ := factors hm hq'
  have gle := leG hm (Nat.gcd_dvd_left m p) (hc.of_dvd_left (Nat.gcd_dvd_right m p))
  have hle : H m q ≤ m / Nat.gcd m p := by
    apply Nat.le_of_mul_le_mul_left _ hg
    exact (Nat.mul_le_mul_right _ gle).trans (em'.symm.trans em).le
  have hle' := Nat.mul_le_mul_right q hle
  have hu' := posOdd hu
  refine ⟨hq',?_,?_⟩
  · rw [es]
    exact tick_strict.monotone (by omega)
  constructor
  · intro he
    have eq := tick_strict.injective (es.symm.trans he)
    have eh : m / Nat.gcd m p = H m q :=
      Nat.eq_of_mul_eq_mul_right hq (by omega)
    have eg : Nat.gcd m p = G m q := by
      apply Nat.eq_of_mul_eq_mul_right (posOdd ho)
      exact em.symm.trans (em'.trans (by rw [eh]))
    exact ep.trans (by rw [show p / Nat.gcd m p = 2 by omega, eg, mul_comm])
  · intro he
    subst p
    have hmin := (optimum hm hq').2.2
    exact le_antisymm (hf.2 _ hmin.1) (hmin.2 _ hf.1)

theorem unbounded (hm : 0 < m) (hq : Odd q) (B : ℝ) :
    ∃ p : ℕ, 0 < p ∧ Nat.Coprime p q ∧ ∃ s : ℝ, First m p q s ∧ B < s ∧ B < p / (q : ℝ) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (2*B/Real.pi) (B*q))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  obtain ⟨hg,_,_,hh⟩ := factors hm hq
  obtain ⟨hp,hc,hf⟩ := family hm hq r
  have hq0 := posOdd hq
  have hl : r < 2 * (1 + 2*r*(H m q*q)) := by
    have := Nat.le_mul_of_pos_right (2*r) (posOdd (hh.mul hq))
    omega
  refine ⟨_,hp,hc,_,hf,?_,?_⟩
  · unfold tick
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hr' := (div_lt_iff₀ Real.pi_pos).mp h₁
    have ht : r ≤ H m q*q+2*(1+2*r*(H m q*q)) := by omega
    have hr'' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (r : ℝ) ≤ _) Real.pi_pos.le
    linarith
  · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < q)]
    exact h₂.trans_le (Nat.cast_le.mpr (hl.le.trans (Nat.le_mul_of_pos_left _ hg)))

end Bridge
end

noncomputable section
namespace Bridge
variable {m p q e d : ℕ}

lemma feasible (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q) :
    (∃ s, PST m ((p : ℝ) / q) s) ↔ Good (m / m.gcd p) (p / m.gcd p) q := by
  constructor
  · rintro ⟨s,hs⟩
    exact ((classification hm hp hq hc).mp hs).1
  · intro h
    exact ⟨_, ((earliest hm hp hq hc).mpr ⟨h,rfl⟩).1⟩

/-- The odd parts are unrestricted, subject to the reduced fraction condition. -/
theorem dyadic (hm : 0 < m) (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (hd : Odd d) (he : m = 2^e*d) :
    (∃ s, PST m ((p : ℝ) / q) s) ↔ ∃ u : ℕ, Odd u ∧ p = 2^(e+1)*u := by
  rw [feasible hm hp hq hc]
  obtain ⟨_,em,ep,_⟩ := reduce hm hc
  have h2 : 0 < 2^e := by positivity
  have dm : 2^e ∣ m := ⟨d,he⟩
  have parts (b : ℕ) (eb : m.gcd p = 2^e*b) : Odd b ∧ Odd (m / m.gcd p) := by
    have ed : d = b * (m / m.gcd p) := by
      apply Nat.eq_of_mul_eq_mul_left h2
      rw [← he, ← mul_assoc, ← eb]
      exact em
    exact Nat.odd_mul.mp (ed ▸ hd)
  constructor
  · rintro ⟨hh,_,v,hv,ev⟩
    have hg : 2^e ∣ m.gcd p := (hh.coprime_two_left.pow_left e).dvd_mul_right.mp
      (by rw [← em]; exact dm)
    obtain ⟨b,eb⟩ := hg
    exact ⟨b*v, (parts b eb).1.mul hv, ep.trans (by rw [ev,eb,pow_succ]; ring)⟩
  · rintro ⟨u,hu,eu⟩
    rw [pow_succ, mul_assoc] at eu
    have oq := (hc.of_dvd_left (show 2 ∣ p from
      ⟨2^e*u, eu.trans (by ring)⟩)).odd_of_left
    obtain ⟨b,eb⟩ := Nat.dvd_gcd dm (show 2^e ∣ p from ⟨_,eu⟩)
    obtain ⟨ob,oh⟩ := parts b eb
    have ea : b*(p / m.gcd p) = 2*u := by
      apply Nat.eq_of_mul_eq_mul_left h2
      rw [← mul_assoc, ← eb]
      exact ep.symm.trans eu
    have dv : 2 ∣ p / m.gcd p := ob.coprime_two_left.dvd_mul_left.mp
      (by rw [ea]; exact dvd_mul_right _ _)
    obtain ⟨v,ev⟩ := dv
    have eq : b*v = u := by
      rw [ev, show b*(2*v) = 2*(b*v) by ring] at ea
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ea
    exact ⟨oh,oq,v,(Nat.odd_mul.mp (eq.symm ▸ hu : Odd (b*v))).2,ev⟩

theorem least_weight (hm : 0 < m) (hq : Odd q) (hd : Odd d) (he : m = 2^e*d) :
    Nat.Coprime (2^(e+1)) q ∧ (∃ s, PST m (((2^(e+1) : ℕ) : ℝ) / q) s) ∧
    ∀ p : ℕ, 0 < p → Nat.Coprime p q → (∃ s, PST m ((p : ℝ) / q) s) → 2^(e+1) ≤ p := by
  have hc := hq.coprime_two_left.pow_left (e+1)
  refine ⟨hc, (dyadic hm (by positivity) (posOdd hq) hc hd he).mpr
    ⟨1,odd_one,(mul_one _).symm⟩, ?_⟩
  intro p hp cp hs
  obtain ⟨u,hu,eu⟩ := (dyadic hm hp (posOdd hq) cp hd he).mp hs
  rw [eu]
  exact Nat.le_mul_of_pos_right _ (posOdd hu)

end Bridge
end

#print axioms Bridge.pst_phases
#print axioms Bridge.real_times
#print axioms Bridge.classification
#print axioms Bridge.earliest
#print axioms Bridge.optimum
#print axioms Bridge.sharp_bound
#print axioms Bridge.family
#print axioms Bridge.unbounded
#print axioms Bridge.dyadic
#print axioms Bridge.least_weight
