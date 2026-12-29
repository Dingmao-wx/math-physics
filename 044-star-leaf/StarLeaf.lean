import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Real
namespace StarLeaf

/-- Left leaves and right hub, in degree-scaled coordinates. -/
abbrev Side (m : ℕ) := (Fin m → ℝ) × ℝ

/-- One application of the neighbour average from one part to the other. -/
def step {m : ℕ} (n : ℕ) (f : Side m) : Side n :=
  (fun _ => f.2, ((∑ i, f.1 i) + f.2) / (m + 1 : ℝ))

def powers {m : ℕ} (n : ℕ) (i : Fin m) : ℕ → Side m
  | 0 => (fun j => if j = i then 1 else 0, 0)
  | k+1 => step m (step n (powers n i k))

/-- Leaf entry of the phase-stripped walk. Odd powers have opposite support. -/
def amp {m : ℕ} (n : ℕ) (i j : Fin m) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ)^k * t^(2*k) / (Nat.factorial (2*k) : ℝ) * (powers n i k).1 j

def freq (m n : ℕ) : ℝ := √((m:ℝ)*n / ((m+1:ℝ)*(n+1:ℝ)))

lemma freq_sq (m n : ℕ) :
    freq m n ^ 2 = (m:ℝ)*n / ((m+1:ℝ)*(n+1:ℝ)) :=
  Real.sq_sqrt (by positivity)

private lemma constant_step (m n : ℕ) (a b : ℝ) :
    step m (step n (((fun _ => a), b) : Side m)) =
    (fun _ => ((m:ℝ)*a+b)/(m+1), ((n:ℝ)*b+((m:ℝ)*a+b)/(m+1))/(n+1)) := by
  simp [step]

private lemma iterate_formula {m : ℕ} (n : ℕ) (i : Fin m) (k : ℕ) :
    powers n i (k+1) =
    (fun _ => 1/((m:ℝ)+n+1) + ((n:ℝ)+1)/((m:ℝ)*(m+n+1)) * (freq m n ^ 2)^(k+1),
      1/((m:ℝ)+n+1) - 1/((m:ℝ)+n+1) * (freq m n ^ 2)^(k+1)) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  induction k with
  | zero =>
    apply Prod.ext
    · funext j
      simp [powers, step, freq_sq]
      field_simp
      ring
    · simp [powers, step, freq_sq]
      field_simp
      ring
  | succ k ih =>
    rw [powers, ih, constant_step, pow_succ _ (k+1)]
    generalize (freq m n ^ 2)^(k+1) = u
    rw [freq_sq]
    apply Prod.ext
    · funext j
      field_simp
      ring
    · field_simp
      ring

theorem formula {m : ℕ} (n : ℕ) (i j : Fin m) (t : ℝ) :
    amp n i j t = (if j = i then 1 else 0) -
      ((1-cos t)/((m:ℝ)+n+1) + ((n:ℝ)+1)/((m:ℝ)*(m+n+1)) * (1-cos (freq m n*t))) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  let a : ℝ := 1/((m:ℝ)+n+1)
  let b : ℝ := ((n:ℝ)+1)/((m:ℝ)*(m+n+1))
  let c : ℝ := (if j = i then 1 else 0) - (a+b)
  have h := (((Real.hasSum_cos t).mul_right a).add
    ((Real.hasSum_cos (freq m n*t)).mul_right b)).add
    (hasSum_ite_eq (0 : ℕ) c)
  have he : amp n i j t = cos t*a + cos (freq m n*t)*b + c := by
    unfold amp
    rw [← h.tsum_eq]
    refine tsum_congr fun k => ?_
    cases k with
    | zero => simp [powers, c]
    | succ k =>
      rw [iterate_formula]
      simp only [Nat.succ_ne_zero, if_false, add_zero, mul_pow, pow_mul (freq m n)]
      unfold a b
      ring
  rw [he]
  unfold c a b
  ring

/-- Pair support in the phase-stripped walk is equivalent to unit mass here. -/
def Strict {m : ℕ} (n : ℕ) (i j : Fin m) (t : ℝ) : Prop :=
  amp n i i t ^ 2 + amp n i j t ^ 2 = 1 ∧ amp n i i t ≠ 0 ∧ amp n i j t ≠ 0

theorem no_strict {m : ℕ} (n : ℕ) (i j : Fin m) (h : j ≠ i) (t : ℝ) :
    ¬ Strict n i j t := by
  rintro ⟨hs, ha, hb⟩
  have hd : amp n i i t - amp n i j t = 1 := by
    rw [formula, formula, if_pos rfl, if_neg h]
    ring
  apply mul_ne_zero ha hb
  nlinarith [congrArg (fun x : ℝ => x^2) hd]

theorem two_gap (n : ℕ) (i j : Fin 2) (h : j ≠ i) (t : ℝ) :
    1 - |amp n i j t| =
    (2*cos (t/2)^2 + ((n:ℝ)+1)*cos (freq 2 n*t/2)^2)/(n+3) := by
  rw [formula, if_neg h, zero_sub, abs_neg, abs_of_nonneg (by
    have ht := sub_nonneg.mpr (cos_le_one t)
    have hr := sub_nonneg.mpr (cos_le_one (freq 2 n*t))
    positivity)]
  push_cast
  have hc (x : ℝ) : cos x = 2*cos (x/2)^2-1 := by
    have hx := Real.cos_two_mul (x/2)
    rwa [show 2*(x/2) = x by ring] at hx
  rw [hc t, hc (freq 2 n*t)]
  field_simp
  ring

/- Integer constraints on the reduced frequency. -/
private lemma odd_sq {p : ℕ} (hp : p % 2 = 1) : ∃ u : ℕ, p^2 = 8*u+1 := by
  obtain ⟨i, rfl⟩ : ∃ i, p = 2*i+1 := ⟨p/2, by omega⟩
  rcases (show (∃ a, i = 2*a) ∨ (∃ a, i = 2*a+1) by
    by_cases h : i%2 = 0
    · exact .inl ⟨i/2, by omega⟩
    · exact .inr ⟨i/2, by omega⟩) with ⟨a,rfl⟩|⟨a,rfl⟩
  · exact ⟨2*a^2+a, by ring⟩
  · exact ⟨2*a^2+3*a+1, by ring⟩

theorem arithmetic {n p q : ℕ} (hp : 0 < p) (cop : Nat.Coprime p q)
    (he : 2*q^2*n = 3*p^2*(n+1)) :
    p % 2 = 0 ∧ q % 2 = 1 ∧ (2*n = 3*p^2 ∨ 6*n = 3*p^2) := by
  have hl : 3*p^2 < 2*q^2 := by
    by_contra! h
    have hc := Nat.mul_le_mul_right n h
    nlinarith [show 0 < p^2 from pow_pos hp _]
  let d := 2*q^2 - 3*p^2
  have hd : d+3*p^2 = 2*q^2 := Nat.sub_add_cancel hl.le
  have hdn : d*n = 3*p^2 := by
    rw [← hd] at he
    nlinarith
  have hdiv : d ∣ 6 := by
    have a : d ∣ 6*p^2 := ⟨2*n, by nlinarith⟩
    have b : d ∣ 6*q^2 := ⟨3*(n+1), by nlinarith⟩
    have g : Nat.gcd (p^2) (q^2) = 1 :=
      (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mpr
        ((Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr cop)
    have hh := Nat.dvd_gcd a b
    rwa [Nat.gcd_mul_left, g, mul_one] at hh
  have casesD : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 6) hdiv
    have hne4 : d ≠ 4 := by intro ha; rw [ha] at hdiv; revert hdiv; decide
    have hne5 : d ≠ 5 := by intro ha; rw [ha] at hdiv; revert hdiv; decide
    omega
  have pe : p % 2 = 0 := by
    by_contra h
    obtain ⟨u, hu⟩ := odd_sq (p := p) (by omega)
    by_cases hq : q % 2 = 1
    · obtain ⟨v, hv⟩ := odd_sq hq
      omega
    · have hh : 2*q^2 = 8*(q/2)^2 := by
        have hh : q = 2*(q/2) := by omega
        conv => lhs; rw [hh]
        ring
      omega
  have qo : q % 2 = 1 := by
    have hh : 2 ∣ q → 2 ∣ Nat.gcd p q := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero pe)
    by_contra h
    have hb := hh (Nat.dvd_of_mod_eq_zero (show q % 2 = 0 by omega))
    rw [cop.gcd_eq_one] at hb
    omega
  have e : p^2 % 2 = 0 := by rw [sq, Nat.mul_mod, pe]
  exact ⟨pe, qo, by rcases casesD with h|h|h|h <;> rw [h] at hdn <;> omega⟩

theorem align {p q : ℕ} (hp : 0 < p) (cop : Nat.Coprime p q)
    (pe : p % 2 = 0) (qo : q % 2 = 1) :
    ∃ a b : ℕ, q*(2*b+1) = p*(2*a+1)+1 := by
  obtain ⟨l, hl⟩ := Nat.exists_mul_emod_eq_one_of_coprime cop.symm (by omega)
  let k := q*l/p
  have hk : q*l = p*k+1 := by
    have hh := Nat.mod_add_div (q*l) p
    rw [hl] at hh
    unfold k
    omega
  have lo : l%2 = 1 := by
    have hh := congrArg (fun x : ℕ => x%2) hk
    dsimp at hh
    rw [Nat.add_mod, Nat.mul_mod q, Nat.mul_mod p, pe, qo] at hh
    simp at hh
    omega
  by_cases ko : k%2 = 1
  · refine ⟨k/2, l/2, ?_⟩
    rwa [show 2*(l/2)+1=l by omega, show 2*(k/2)+1=k by omega]
  · refine ⟨(k+q)/2, (l+p)/2, ?_⟩
    rw [show 2*((l+p)/2)+1=l+p by omega, show 2*((k+q)/2)+1=k+q by omega]
    nlinarith

/- Distances to odd multiples of pi. -/
private lemma phase (x : ℝ) (k : ℤ) :
    sin (|x - (2*(k:ℝ)+1)*π|/2)^2 = cos (x/2)^2 := by
  have ht (z : ℝ) : sin (|z|/2)^2 = (1-cos z)/2 := by
    have h := Real.cos_two_mul' (|z|/2)
    rw [show 2*(|z|/2) = |z| by ring, Real.cos_abs] at h
    linarith [Real.sin_sq_add_cos_sq (|z|/2)]
  rw [ht, show x - (2*(k:ℝ)+1)*π = x - π - (k:ℝ)*(2*π) by ring,
    Real.cos_sub_int_mul_two_pi, Real.cos_sub_pi]
  have h := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at h
  linarith

private lemma near (x : ℝ) : ∃ k : ℤ, |x-(2*(k:ℝ)+1)*π| ≤ π := by
  have h : 0 < 2*π := by positivity
  refine ⟨⌊x/(2*π)⌋, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [(le_div_iff₀ h).mp (Int.floor_le (x/(2*π)))]
  · linarith [(div_lt_iff₀ h).mp (Int.lt_floor_add_one (x/(2*π)))]

private lemma angle_sum {A B z c : ℝ} (ha : 0 ≤ A) (ha' : A ≤ π/2)
    (hb : 0 ≤ B) (hb' : B ≤ π/2) (hz : 0 ≤ z) (hz' : z ≤ π/2)
    (hc : 1 ≤ c) (hs : z ≤ A+c*B) : sin z ≤ sin A+c*sin B := by
  have cp : 0 < c := by linarith
  have bp := Real.sin_nonneg_of_nonneg_of_le_pi hb (by linarith)
  rcases le_total z A with h|h
  · exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ha' h).trans
      (le_add_of_nonneg_right (mul_nonneg cp.le bp))
  have h0 : 0 ≤ z-A := by linarith
  have h1 : z-A ≤ π := by linarith
  have hs' := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
    (show z-A ∈ Set.Icc 0 π from ⟨h0,h1⟩)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hc |>.trans (by norm_num : (1:ℝ)/1 ≤ 1)))
    (by positivity : 0 ≤ 1/c) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hs'
  have h2 := hs'.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by have := pi_pos; exact le_trans (by linarith : -(π/2) ≤ 0) (by positivity)) hb'
    (by rw [one_div, ← div_eq_inv_mul, div_le_iff₀ cp]; linarith))
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ cp] at h2
  have h3 := mul_le_mul_of_nonneg_left (Real.cos_le_one (z-A))
    (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith))
  have h4 := mul_le_mul_of_nonneg_right (Real.cos_le_one A)
    (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  calc
    sin z = sin (A+(z-A)) := by ring_nf
    _ ≤ _ := by rw [Real.sin_add]; linarith

private lemma separate {p q : ℕ} (pe : p%2 = 0) (qo : q%2 = 1) (k l : ℤ) :
    (1:ℝ) ≤ |(p:ℝ)*(2*k+1)-(q:ℝ)*(2*l+1)| := by
  have h : (1:ℤ) ≤ |(p:ℤ)*(2*k+1)-(q:ℤ)*(2*l+1)| := by
    rw [le_abs]
    rw [show (p:ℤ)*(2*k+1)-(q:ℤ)*(2*l+1) =
      2*((p:ℤ)*k-q*l)+p-q by ring]
    omega
  exact_mod_cast h

private lemma weighted {n c S A B : ℝ} (hn : 0 < n) (hr : 2*n*c^2 = 3*(n+1))
    (hS : 0 ≤ S) (h : S ≤ A+c*B) :
    2*n*S^2/(n+3)^2 ≤ (2*A^2 + (n+1)*B^2)/(n+3) := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS h 2) (by positivity : 0 ≤ 2*n)
  have h2 : 2*n*(A+c*B)^2 ≤ (2*A^2 + (n+1)*B^2)*(n+3) := by
    have h3 := congrArg (fun z : ℝ => (n+3)*B^2*z) hr
    dsimp only at h3
    linarith only [sq_nonneg (6*A-2*n*c*B), h3]
  rw [sq (n+3), ← div_div, div_le_div_iff_of_pos_right (by positivity),
    div_le_iff₀ (by positivity)]
  exact h1.trans h2

private lemma lower {p q : ℕ} (hp : 0 < (p:ℝ)) (hpq : (p:ℝ) ≤ q)
    (pe : p%2 = 0) (qo : q%2 = 1) {n : ℝ} (hn : 0 < n)
    (hr : 2*n*((q:ℝ)/p)^2 = 3*(n+1)) (t : ℝ) :
    2*n*sin (π/(2*p))^2/(n+3)^2 ≤
    (2*cos (t/2)^2+(n+1)*cos (((p:ℝ)/q)*t/2)^2)/(n+3) := by
  have hq : 0 < (q:ℝ) := hp.trans_le hpq
  have hnat : 0 < p := by exact_mod_cast hp
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hz : π/(2*p) ≤ π/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  let y := ((p:ℝ)/q)*t
  obtain ⟨k, hk⟩ := near t
  obtain ⟨l, hl⟩ := near y
  rw [← phase t k, ← phase y l]
  apply weighted hn hr (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith [Real.pi_pos]))
  refine angle_sum (by positivity) (by linarith) (by positivity) (by linarith)
    (by positivity) hz ((one_le_div hp).mpr hpq) ?_
  have he : ((p:ℝ)*(2*k+1)-(q:ℝ)*(2*l+1))*π =
      (q:ℝ)*(y-(2*l+1)*π) - (p:ℝ)*(t-(2*k+1)*π) := by
    unfold y
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_right (separate pe qo k l) Real.pi_pos.le
  rw [one_mul, ← abs_of_pos Real.pi_pos] at h
  rw [← abs_mul, he, abs_of_pos Real.pi_pos] at h
  have hh := h.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hq] at hh
  rw [div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))]
  apply hh.trans
  apply le_of_eq
  field_simp
  ring


private lemma upper {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q)
    (pe : p%2 = 0) (qo : q%2 = 1) (n : ℝ) :
    ∃ t : ℝ, 0 < t ∧
    (2*cos (t/2)^2+(n+1)*cos (((p:ℝ)/q)*t/2)^2)/(n+3) =
      2*sin (π/(2*p))^2/(n+3) := by
  obtain ⟨a,b,hab⟩ := align hp cop pe qo
  have hh : (q:ℝ)*(2*b+1) = (p:ℝ)*(2*a+1)+1 := by exact_mod_cast hab
  let t := (2*(a:ℝ)+1)*π + π/p
  have ht : (p:ℝ)/q*t = (2*(b:ℝ)+1)*π := by
    unfold t
    field_simp
    linarith only [congrArg (fun z : ℝ => z*π*p) hh]
  refine ⟨t, by unfold t; positivity, ?_⟩
  rw [← phase t (a:ℤ), ← phase ((p:ℝ)/q*t) (b:ℤ)]
  push_cast
  rw [ht, sub_self, abs_zero, zero_div, Real.sin_zero, show t-(2*(a:ℝ)+1)*π = π/p by unfold t; ring,
      abs_of_pos (by positivity : 0 < π/(p:ℝ)), div_div, mul_comm (p:ℝ) 2]
  ring

/-- Finite-size bounds for the resonant normalized double star. -/
theorem resonant {n p q : ℕ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (cop : Nat.Coprime p q) (hf : freq 2 n = (p:ℝ)/q)
    (i j : Fin 2) (hij : j ≠ i) :
    (2*n = 3*p^2 ∨ 6*n = 3*p^2) ∧
    (∀ t : ℝ, 2*(n:ℝ)*sin (π/(2*p))^2/(n+3)^2 ≤ 1 - |amp n i j t|) ∧
    ∃ t : ℝ, 0 < t ∧ 1 - |amp n i j t| = 2*sin (π/(2*p))^2/(n+3) := by
  have hs := freq_sq 2 n
  rw [hf, div_pow] at hs
  push_cast at hs
  have hr : 2*(q:ℝ)^2*n = 3*p^2*((n:ℝ)+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hs
    linarith only [hs]
  have he : 2*q^2*n = 3*p^2*(n+1) := by exact_mod_cast hr
  obtain ⟨pe,qo,hd⟩ := arithmetic hp cop he
  have hpq : (p:ℝ) ≤ q := by
    by_contra! hc
    have h2 := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hc (Nat.cast_nonneg q) (by decide : (2:ℕ) ≠ 0))
      (by positivity : 0 < (n:ℝ))
    nlinarith [show 0 < (p:ℝ)^2 by positivity]
  have hc : 2*(n:ℝ)*((q:ℝ)/p)^2 = 3*((n:ℝ)+1) := by
    field_simp
    linarith only [hr]
  refine ⟨hd, fun t => ?_, ?_⟩
  · rw [two_gap n i j hij, hf]
    exact lower (by positivity) hpq pe qo (by positivity) hc t
  · obtain ⟨t,ht,heq⟩ := upper hp hq cop pe qo n
    exact ⟨t,ht,by rw [two_gap n i j hij, hf]; exact heq⟩

end StarLeaf

#print axioms StarLeaf.formula
#print axioms StarLeaf.no_strict
#print axioms StarLeaf.arithmetic
#print axioms StarLeaf.align
#print axioms StarLeaf.resonant
