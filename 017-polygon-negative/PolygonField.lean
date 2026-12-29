import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# A regular polygon with a negative central source

The independent coordinates are log radius t and sector phase x.
The last section identifies the finite potential with inverse squared
distances. See polygon for the count and variational thresholds.
-/
noncomputable section
open Real Finset Filter Set Topology
namespace RingField

def phase (n : ℕ) (x : ℝ) (j : ℕ) := x / n + j * (2 * π / n)
def C (n : ℕ) (x : ℝ) (j : ℕ) := cos (phase n x j)
def G (n : ℕ) (x t : ℝ) := ∑ j ∈ range n, (cosh t - C n x j)⁻¹
def D (n : ℕ) (x t : ℝ) := cosh (n*t) - cos x
def V (n : ℕ) (q x t : ℝ) := exp (-t) * G n x t / 2 - q * exp (-2*t)
def Valid (n : ℕ) (x t : ℝ) := 0 < D n x t

variable {n : ℕ} {x t : ℝ}

lemma castN (hn : 3 ≤ n) : 0 < (n : ℝ) := by
  exact_mod_cast (show 0 < n by omega)

lemma valid_ne (hn : 3 ≤ n) (ht : t ≠ 0) (x : ℝ) : Valid n x t :=
  sub_pos.mpr ((cos_le_one x).trans_lt
    (one_lt_cosh.mpr (mul_ne_zero (castN hn).ne' ht)))

lemma good_mid (n : ℕ) (t : ℝ) : Valid n π t := by
  unfold Valid D
  rw [cos_pi]
  linarith [cosh_pos (n*t)]

lemma cos_phase (hn : 3 ≤ n) (j : ℕ) (x : ℝ) :
    cos ((n : ℝ) * phase n x j) = cos x := by
  have := castN hn
  rw [show (n : ℝ)*phase n x j = x + j*(2*π) by unfold phase; field_simp]
  exact cos_add_nat_mul_two_pi x j

lemma good (hn : 3 ≤ n) (h : Valid n x t) (j : ℕ) : 0 < cosh t - C n x j := by
  by_cases ht : t = 0
  · subst t
    rw [cosh_zero]
    apply sub_pos.mpr
    apply lt_of_le_of_ne (cos_le_one _)
    intro he
    obtain ⟨k,hk⟩ := (cos_eq_one_iff _).mp he
    have hx := cos_phase hn j x
    rw [← hk,show (n:ℝ)*((k:ℝ)*(2*π)) = ((n:ℤ)*k:ℤ)*(2*π:ℝ) by push_cast; ring,
      cos_int_mul_two_pi] at hx
    simp [Valid,D,← hx] at h
  exact sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr ht))

lemma Gpos (hn : 3 ≤ n) (h : Valid n x t) : 0 < G n x t := by
  exact sum_pos (fun j _ => inv_pos.mpr (good hn h j)) (nonempty_range_iff.mpr (by omega))

private lemma resolv {w z : ℂ} (hn : 0 < n) (hw : IsPrimitiveRoot w n)
    (hz : z^n ≠ 1) :
    ∑ j ∈ range n, (1 + 2 / (z*w^j - 1)) = n * (1 + 2 / (z^n - 1)) := by
  have aux (j : ℕ) : 2 / (z*w^j - 1) * (z^n - 1) =
      2 * ∑ k ∈ range n, z^k * (w^k)^j := by
    have e : (z*w^j)^n = z^n := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, hw.pow_eq_one, one_pow, mul_one]
    have h : z*w^j ≠ 1 := fun he => hz (by rw [← e,he,one_pow])
    have eq (k : ℕ) : z^k * (w^k)^j = (z*w^j)^k := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm k]
    simp_rw [eq]
    rw [geom_sum_eq h,e]
    ring
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_add]
  congr 1
  apply mul_right_cancel₀ (sub_ne_zero.mpr hz)
  rw [sum_mul]
  simp_rw [aux]
  rw [← mul_sum,sum_comm,sum_eq_single 0]
  · rw [mul_assoc (n:ℂ) (2/(z^n-1)),div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]
    simp [mul_comm]
  · intro k hk hk0
    have hwk := ((IsPrimitiveRoot.iff hn).mp hw).2 k (Nat.pos_of_ne_zero hk0) (mem_range.mp hk)
    rw [← mul_sum,geom_sum_eq hwk,← pow_mul,mul_comm k,pow_mul,hw.pow_eq_one]
    simp
  · simp [hn]

private def Z (t y : ℝ) := Complex.exp (t + y * Complex.I)

private lemma reZ (t y : ℝ) (hd : 0 < cosh t - cos y) :
    (1 + 2 / (Z t y - 1)).re = sinh t / (cosh t - cos y) := by
  have nz : Complex.normSq (Z t y - 1) = 2 * exp t * (cosh t - cos y) := by
    rw [Complex.normSq_sub,Complex.normSq_eq_norm_sq]
    simp [Z,Complex.norm_exp,Complex.exp_re,cosh_eq,exp_neg]
    field_simp
    ring
  simp only [Complex.add_re,Complex.one_re,Complex.div_re,Complex.re_ofNat,
    Complex.im_ofNat,Complex.sub_re,nz,zero_mul,zero_div,add_zero]
  have zr : (Z t y).re = exp t * cos y := by simp [Z,Complex.exp_re]
  rw [zr]
  field_simp
  rw [sinh_eq,cosh_eq,exp_neg]
  field_simp
  ring

theorem kernel (hn : 3 ≤ n) (h : Valid n x t) :
    G n x t * sinh t = n * sinh (n*t) / D n x t := by
  have np : 0 < n := by omega
  have nn := castN hn
  have zp : Z t (x/n) ^ n = Z (n*t) x := by
    unfold Z
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    have nc : (n:ℂ) ≠ 0 := by exact_mod_cast np.ne'
    field_simp
    ring
  have nz : Z t (x/n) ^ n ≠ 1 := by
    rw [zp]
    intro e
    have a := congrArg (fun z : ℂ => ‖z‖) e
    have b := congrArg Complex.re e
    simp only [Z,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,norm_one] at a
    simp [Z,Complex.exp_re,a] at b
    unfold Valid D at h
    simp [cosh_eq,exp_neg,a,b] at h
  have f := congrArg Complex.re (resolv np (Complex.isPrimitiveRoot_exp n np.ne') nz)
  have shift (j : ℕ) : Z t (x/n)*Complex.exp (2*π*Complex.I/n)^j = Z t (phase n x j) := by
    unfold Z phase
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [Complex.re_sum,zp,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,reZ _ _ h] at f
  have term (j : ℕ) : (1+2/(Z t (phase n x j)-1)).re = (cosh t-C n x j)⁻¹*sinh t := by
    rw [reZ _ _ (good hn h j),div_eq_inv_mul]
    rfl
  simp_rw [shift,term] at f
  rw [G,sum_mul,f,mul_div_assoc]
  rfl
end RingField
namespace RingField

variable {n : ℕ} {x t : ℝ}

/- First and second derivatives of the angular kernel. -/
def J (n : ℕ) (x t : ℝ) := ∑ j ∈ range n, -sinh t / (cosh t - C n x j)^2
def K (n : ℕ) (x t : ℝ) := ∑ j ∈ range n,
  (-cosh t / (cosh t - C n x j)^2 + 2*sinh t^2 / (cosh t - C n x j)^3)
def Q (n : ℕ) (x t : ℝ) := exp t * (G n x t - J n x t) / 4
def E (n : ℕ) (t : ℝ) := exp t * G n π t / 2

lemma gDer (hn : 3 ≤ n) (h : Valid n x t) : HasDerivAt (G n x) (J n x t) t := by
  apply HasDerivAt.sum (A := fun j u => (cosh u - C n x j)⁻¹)
  intro j _
  convert ((hasDerivAt_cosh t).sub_const (C n x j)).inv (good hn h j).ne' using 1

lemma jDer (hn : 3 ≤ n) (h : Valid n x t) : HasDerivAt (J n x) (K n x t) t := by
  apply HasDerivAt.sum (A := fun j u => -sinh u / (cosh u - C n x j)^2)
  intro j _
  have := good hn h j
  convert (hasDerivAt_sinh t).neg.div (((hasDerivAt_cosh t).sub_const (C n x j)).pow 2)
    (by positivity) using 1
  dsimp
  field_simp
  ring

lemma qDer (hn : 3 ≤ n) (h : Valid n x t) :
    HasDerivAt (Q n x) (exp t * (G n x t - K n x t) / 4) t := by
  convert ((hasDerivAt_exp t).mul ((gDer hn h).sub (jDer hn h))).div_const 4 using 1
  ring

lemma vDer (hn : 3 ≤ n) (h : Valid n x t) (q : ℝ) :
    HasDerivAt (V n q x) (2 * exp (-2*t) * (q - Q n x t)) t := by
  have d := hasDerivAt_id' t
  convert ((d.neg.exp.mul (gDer hn h)).div_const 2).sub
    (((d.const_mul (-2)).exp).const_mul q) using 1
  dsimp
  unfold Q
  rw [show -2*t = -t + -t by ring,exp_add,exp_neg]
  field_simp
  ring

lemma eDer (hn : 3 ≤ n) (t : ℝ) :
    HasDerivAt (E n) (2 * exp (2*t) * Q n π (-t)) t := by
  convert ((hasDerivAt_exp t).mul (gDer hn (good_mid n t))).div_const 2 using 1
  have j : J n π (-t) = -J n π t := by simp [J,neg_div]
  have g : G n π (-t) = G n π t := by simp [G]
  unfold Q
  rw [g,j,two_mul t,exp_add,exp_neg]
  field_simp
  ring

lemma weight (n : ℕ) (t : ℝ) :
    E n t - Q n π t = exp (2*t) * Q n π (-t) := by
  have j : J n π (-t) = -J n π t := by simp [J,neg_div]
  have g : G n π (-t) = G n π t := by simp [G]
  unfold E Q
  rw [g,j,two_mul t,exp_add,exp_neg]
  field_simp
  ring

lemma validNear (h : Valid n x t) : ∀ᶠ u in 𝓝 t, Valid n x u :=
  (show Continuous (D n x) by unfold D; fun_prop).continuousAt.eventually (lt_mem_nhds h)

lemma onCircle (hn : 3 ≤ n) (h : Valid n x 0) :
    G n x 0 = (n:ℝ)^2 / D n x 0 := by
  have d := (hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)
  have he : (fun t => G n x t * sinh t) =ᶠ[𝓝 0]
      fun t => n * sinh (n*t) / (cosh (n*t) - cos x) :=
    (validNear h).mono fun _ hu => kernel hn hu
  have e := ((gDer hn h).mul (hasDerivAt_sinh 0)).unique
    (((d.sinh.const_mul (n:ℝ)).div (d.cosh.sub_const (cos x)) (ne_of_gt h)).congr_of_eventuallyEq he)
  have : 0 < 1 - cos x := by simpa [Valid,D] using h
  simp [D] at e ⊢
  rw [e]
  field_simp
  ring

def num (n : ℕ) (t : ℝ) := if t = 0 then (n:ℝ)^2 else n * sinh (n*t) / sinh t

lemma formula (hn : 3 ≤ n) (h : Valid n x t) : G n x t = num n t / D n x t := by
  unfold num
  split_ifs with ht
  · subst t; exact onCircle hn h
  have a := kernel hn h
  have nz : sinh t ≠ 0 := by simpa using ht
  rw [← mul_div_cancel_right₀ (G n x t) nz,a,div_right_comm]

lemma angular (hn : 3 ≤ n) (h : Valid n x t) (q : ℝ) :
    deriv (fun y => V n q y t) x = 0 ↔ sin x = 0 := by
  have hd : 0 < D n x t := h
  have hp : 0 < num n t := by
    have a := Gpos hn h
    rw [formula hn h] at a
    exact (div_pos_iff_of_pos_right hd).mp a
  have d := (((hasDerivAt_const x (num n t)).div
    ((hasDerivAt_cos x).const_sub (cosh (n*t))) hd.ne').const_mul (exp (-t))).div_const 2
  have near : ∀ᶠ y in 𝓝 x, Valid n y t :=
    (show Continuous (fun y => D n y t) by unfold D; fun_prop).continuousAt.eventually
      (lt_mem_nhds hd)
  have e := (d.sub_const (q*exp (-2*t))).congr_of_eventuallyEq
    (f₁ := fun y => V n q y t) (near.mono (fun y hy => by
      change V n q y t = _
      rw [V,formula hn hy]; rfl))
  rw [e.deriv]
  change 0 < cosh (n*t) - cos x at hd
  simp [div_eq_zero_iff,hp.ne',hd.ne']

lemma qzero (hn : 3 ≤ n) : Q n π 0 = (n:ℝ)^2 / 8 := by
  rw [Q,onCircle hn (good_mid n 0)]
  simp [J,D]
  ring
end RingField
namespace RingField

/- Two positive factors determine the sign change on an edge bisector. -/
def H (n : ℕ) (t : ℝ) :=
  (sinh (n*t) - n*sinh t*cosh t)/sinh t^3
def ratio (a t : ℝ) := sinh (a*t)/sinh t
def L (n : ℕ) (t : ℝ) := sinh t * (cosh (n*t/2) / sinh (n*t/2))
def R (n : ℕ) (t : ℝ) := H n t * L n t / (n:ℝ)^2

private lemma cothRise :
    StrictMonoOn (fun u : ℝ => u*cosh u / sinh u) (Ioi 0) := by
  have hd (u : ℝ) (hu : 0 < u) :=
    ((hasDerivAt_id' u).mul (hasDerivAt_cosh u)).div (hasDerivAt_sinh u)
      (sinh_pos_iff.mpr hu).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  intro u hu
  rw [interior_Ioi,Set.mem_Ioi] at hu
  rw [(hd u hu).deriv]
  apply div_pos _ (by positivity)
  have h := self_lt_sinh_iff.mpr (show 0 < 2*u by positivity)
  rw [sinh_two_mul] at h
  linarith only [h, congrArg (fun z => u*z) (cosh_sq_sub_sinh_sq u)]

lemma ratioMono {a : ℝ} (ha : 1 ≤ a) : MonotoneOn (ratio a) (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) := ((hasDerivAt_id' t).const_mul a).sinh.div
    (hasDerivAt_sinh t) (sinh_pos_iff.mpr ht).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t h => (hd t h).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t h => (hd t h).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Ioi,Set.mem_Ioi] at ht
  have hta : t ≤ a*t := le_mul_of_one_le_left ht.le ha
  have ht' := ht.trans_le hta
  have h := cothRise.monotoneOn (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr ht') hta
  have h' := (div_le_div_iff₀ (sinh_pos_iff.mpr ht) (sinh_pos_iff.mpr ht')).mp h
  unfold ratio
  rw [(hd t ht).deriv]
  apply div_nonneg _ (sq_nonneg _)
  apply nonneg_of_mul_nonneg_left _ ht
  linarith only [h']

private lemma Hstep (n : ℕ) (t : ℝ) (ht : 0 < t) :
    H (n+2) t = H n t + 4 * ratio ((n:ℝ)/2+1) t * ratio (n/2:ℝ) t := by
  have h : sinh (((n:ℝ)+2)*t) - sinh (n*t) =
      2 * cosh (n*t+t) * sinh t := by
    rw [show ((n:ℝ)+2)*t = (n*t+t)+t by ring,sinh_add,cosh_add,sinh_add]
    linear_combination sinh (n*t) * cosh_sq_sub_sinh_sq t
  have g : cosh (n*t+t) - cosh t =
      2 * sinh ((n/2+1:ℝ)*t) * sinh ((n/2:ℝ)*t) := by
    have g₁ := cosh_add ((n/2+1:ℝ)*t) ((n/2:ℝ)*t)
    have g₂ := cosh_sub ((n/2+1:ℝ)*t) ((n/2:ℝ)*t)
    rw [show (n/2+1:ℝ)*t+(n/2:ℝ)*t=n*t+t by ring] at g₁
    rw [show (n/2+1:ℝ)*t-(n/2:ℝ)*t=t by ring] at g₂
    linarith
  unfold H ratio
  push_cast
  rw [show sinh (((n:ℝ)+2)*t) = sinh (n*t) + 2*cosh (n*t+t)*sinh t by linarith only [h],
    show cosh (n*t+t) = cosh t + 2*sinh ((n/2+1:ℝ)*t)*sinh ((n/2:ℝ)*t) by linarith only [g]]
  field_simp [(sinh_pos_iff.mpr ht).ne']
  ring

private lemma H3 (t : ℝ) (ht : 0 < t) :
    H 3 t = 4 - 3/(cosh t+1) := by
  unfold H
  norm_num
  rw [show 3*t=2*t+t by ring,sinh_add,sinh_two_mul,cosh_two_mul]
  field_simp
  linear_combination (3*sinh t*cosh t + 3*sinh t - 3*sinh t) * cosh_sq_sub_sinh_sq t

lemma Hmono (n : ℕ) (hn : 2 ≤ n) : MonotoneOn (H n) (Ioi 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs t ht hst
    change 0 < s at hs
    change 0 < t at ht
    by_cases e : n = 2
    · subst n; simp [H,sinh_two_mul,mul_assoc]
    by_cases f : n = 3
    · rw [f,H3 s hs,H3 t ht]
      have hc := cosh_strictMonoOn.monotoneOn (mem_Ici.mpr hs.le) (mem_Ici.mpr ht.le) hst
      gcongr
    obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
    have hm : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have ha : 1 ≤ (m:ℝ)/2 := by linarith
    have hb : 1 ≤ (m:ℝ)/2+1 := by linarith
    rw [Hstep m s hs,Hstep m t ht]
    have hp (a : ℝ) (h : 1 ≤ a) (u : ℝ) (hu : 0 < u) : 0 < ratio a u := by
      have : 0 < a := by linarith
      unfold ratio
      positivity
    exact add_le_add (ih m (by omega) (by omega) hs ht hst)
      (mul_le_mul (mul_le_mul_of_nonneg_left (ratioMono hb hs ht hst) (by norm_num))
        (ratioMono ha hs ht hst) (hp _ ha s hs).le
        (mul_nonneg (by norm_num) (hp _ hb t ht).le))

lemma Hpos {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) : 0 < H n t := by
  have h : StrictMonoOn (fun x : ℝ => sinh x - x*cosh (2*t)) (Ici (2*t)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · fun_prop
    intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [((hasDerivAt_sinh x).sub ((hasDerivAt_id' x).mul_const (cosh (2*t)))).deriv]
    have e := cosh_strictMonoOn (mem_Ici.mpr (show 0 ≤ 2*t by positivity))
      (mem_Ici.mpr (by linarith : 0 ≤ x)) hx
    linarith
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : 2*t < (n:ℝ)*t := mul_lt_mul_of_pos_right (by linarith) ht
  have a := h left_mem_Ici (mem_Ici.mpr hb.le) hb
  have h2 : 0 < 2*t*cosh (2*t) - sinh (2*t) := by
    have m : StrictMonoOn (fun x : ℝ => x*cosh x - sinh x) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · fun_prop
      intro x hx
      rw [interior_Ici,Set.mem_Ioi] at hx
      rw [(((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).deriv]
      simpa using mul_pos hx (sinh_pos_iff.mpr hx)
    simpa using m left_mem_Ici (mem_Ici.mpr (by positivity : 0 ≤ 2*t)) (by positivity)
  have z := mul_pos (show 0 < (n:ℝ)-2 by linarith) h2
  dsimp at a
  rw [sinh_two_mul] at z a
  unfold H
  apply div_pos _ (by positivity)
  linarith only [a,z]

end RingField
namespace RingField
variable {n : ℕ} {t : ℝ}

lemma Lpos (hn : 3 ≤ n) (ht : 0 < t) : 0 < L n t := by
  have := castN hn
  unfold L
  positivity

private lemma scBound (ht : 0 < t) : sinh t < t*cosh t := by
  have m : StrictMonoOn (fun x : ℝ => x*cosh x - sinh x) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · fun_prop
    intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [(((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).deriv]
    simpa using mul_pos hx (sinh_pos_iff.mpr hx)
  simpa [sub_pos] using m left_mem_Ici (mem_Ici.mpr ht.le) ht

lemma Lmono (hn : 3 ≤ n) : StrictMonoOn (L n) (Ioi 0) := by
  have np := castN hn
  have d (u : ℝ) := ((hasDerivAt_id' u).const_mul (n:ℝ)).div_const 2
  have hd (u : ℝ) (hu : 0 < u) := (hasDerivAt_sinh u).mul
    ((d u).cosh.div (d u).sinh (by positivity))
  unfold L
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  intro u hu
  rw [interior_Ioi,Set.mem_Ioi] at hu
  rw [(hd u hu).deriv]
  have a := self_lt_sinh_iff.mpr (show 0 < (n:ℝ)*u by positivity)
  rw [show (n:ℝ)*u = 2*(n*u/2) by ring,sinh_two_mul] at a
  have b := mul_lt_mul_of_pos_left (scBound hu) np
  have c := mul_lt_mul_of_pos_right a (cosh_pos u)
  have hs : 0 < sinh (n*u/2) := by positivity
  have key : 0 < 2*cosh u*sinh (n*u/2)*cosh (n*u/2) - n*sinh u := by
    linarith only [b,c]
  apply lt_of_lt_of_eq (div_pos key (show 0 < 2*sinh (n*u/2)^2 by positivity))
  have hcs := cosh_sq_sub_sinh_sq (n*u/2)
  generalize sinh (n*u/2) = s, cosh (n*u/2) = z at *
  field_simp
  ring_nf
  simp only [show z^2 = 1+s^2 by linarith only [hcs]]
  ring

lemma Rmono (hn : 3 ≤ n) : StrictMonoOn (R n) (Ioi 0) := by
  intro s hs t ht hst
  have := castN hn
  exact div_lt_div_of_pos_right (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (Hmono n (by omega) hs ht hst.le) (Lmono hn hs ht hst)
    (Lpos hn hs).le (Hpos hn ht)) (by positivity)

lemma Rlarge (hn : 3 ≤ n) : ∃ t : ℝ, 0 < t ∧ 1 < R n t := by
  have hp := Hpos hn (show (0:ℝ) < 1 by norm_num)
  have np := castN hn
  obtain ⟨t,h⟩ := exists_gt (max 1 ((n:ℝ)^2 / H n 1))
  have h1 := (le_max_left _ _).trans_lt h
  have ht : 0 < t := by linarith
  have hz : 0 < (n:ℝ)*t/2 := by positivity
  have hl : t < L n t := by
    apply (self_lt_sinh_iff.mpr ht).trans_le
    apply le_mul_of_one_le_right (by positivity)
    rw [one_le_div (sinh_pos_iff.mpr hz)]
    rw [sinh_eq,cosh_eq]
    linarith [exp_pos (-(n*t/2))]
  refine ⟨t,ht,?_⟩
  unfold R
  rw [one_lt_div (by positivity)]
  have h2 := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt h)
  rw [mul_comm] at h2
  exact h2.trans_le (mul_le_mul (Hmono n (by omega) (by norm_num : (1:ℝ) ∈ Set.Ioi 0)
    ht h1.le) hl.le ht.le (Hpos hn ht).le)
end RingField
namespace RingField

variable {n : ℕ} {t x : ℝ}

/- The even function B controls the derivative of Q. -/
def B (n : ℕ) (x t : ℝ) := K n x t - G n x t

lemma bendEven (n : ℕ) (x t : ℝ) : B n x (-t) = B n x t := by
  simp [B,K,G]

lemma bendCont (hn : 3 ≤ n) : Continuous (B n π) := by
  have h (t : ℝ) (j : ℕ) := (good hn (good_mid n t) j).ne'
  unfold B K G
  fun_prop (disch := intros; first | apply pow_ne_zero; apply h | apply h)

lemma bendZero (hn : 3 ≤ n) : B n π 0 < 0 := by
  apply sub_neg.mpr
  apply lt_of_le_of_lt _ (Gpos hn (good_mid n 0))
  apply Finset.sum_nonpos
  intro j _
  have h := good hn (good_mid n 0) j
  rw [sinh_zero,cosh_zero]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

private lemma transport (hn : 3 ≤ n)
    (f p l : ℝ → ℝ) (ht : 0 < t)
    (eq : ∀ u, 0 < u → G n x u * sinh u = n * f u)
    (d : ∀ u, 0 < u → HasDerivAt f (p u) u)
    (dd : ∀ u, 0 < u → HasDerivAt p (l u) u) :
    B n x t * sinh t ^ 3 =
    n * (sinh t ^ 2 * l t - 2*sinh t*cosh t*p t + 2*f t) := by
  have d1 (u : ℝ) (hu : 0 < u) :
      J n x u * sinh u + G n x u * cosh u = n * p u :=
    ((gDer hn (valid_ne hn hu.ne' x)).mul (hasDerivAt_sinh u)).unique
      (((d u hu).const_mul (n:ℝ)).congr_of_eventuallyEq
        ((eventually_gt_nhds hu).mono fun v hv => eq v hv))
  have hv := valid_ne hn ht.ne' x
  have d2 := (((jDer hn hv).mul (hasDerivAt_sinh t)).add
    ((gDer hn hv).mul (hasDerivAt_cosh t))).unique
      (((dd t ht).const_mul (n:ℝ)).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun v h => d1 v h))
  unfold B
  linear_combination (sinh t)^2*d2 - (2*sinh t*cosh t)*d1 t ht + 2*eq t ht +
    (2*G n x t*sinh t)*cosh_sq_sub_sinh_sq t

lemma halfS (z : ℝ) : sinh z = 2 * sinh (z/2) * cosh (z/2) := by
  simpa only [show 2*(z/2) = z by ring] using sinh_two_mul (z/2)

lemma halfC (z : ℝ) : cosh z = cosh (z/2)^2 + sinh (z/2)^2 := by
  simpa only [show 2*(z/2) = z by ring] using cosh_two_mul (z/2)

private lemma halfPlus (z : ℝ) : cosh z + 1 = 2 * cosh (z/2)^2 := by
  linarith [halfC z,cosh_sq_sub_sinh_sq (z/2)]
private lemma halfMinus (z : ℝ) : cosh z - 1 = 2 * sinh (z/2)^2 := by
  linarith [halfC z,cosh_sq_sub_sinh_sq (z/2)]

lemma bendVertex (hn : 3 ≤ n) (ht : 0 < t) : 0 < B n 0 t := by
  have np := castN hn
  let f := fun u : ℝ => cosh (n*u/2) / sinh (n*u/2)
  let p := fun u : ℝ => -(n:ℝ) / (2*sinh (n*u/2)^2)
  let l := fun u : ℝ => (n:ℝ)^2 * cosh (n*u/2) / (2*sinh (n*u/2)^3)
  have dv (u : ℝ) := ((hasDerivAt_id' u).const_mul (n:ℝ)).div_const 2
  have e : B n 0 t * sinh t ^ 3 =
      n * (sinh t ^ 2 * l t - 2*sinh t*cosh t*p t + 2*f t) := by
    apply transport hn f p l ht
    · intro u hu
      rw [kernel hn (valid_ne hn hu.ne' 0),D,cos_zero,halfMinus,halfS]
      unfold f
      field_simp
      ring
    · intro u hu
      convert (dv u).cosh.div (dv u).sinh (by positivity) using 1
      unfold p
      field_simp
      linear_combination (2*(n:ℝ)*sinh (n*u/2)^2) * cosh_sq_sub_sinh_sq (n*u/2)
    · intro u hu
      convert (hasDerivAt_const u (-(n:ℝ))).div (((dv u).sinh.pow 2).const_mul 2)
        (by positivity) using 1
      unfold l
      try dsimp
      field_simp
      ring
  apply pos_of_mul_pos_left _ (show 0 ≤ sinh t ^ 3 by positivity)
  rw [e,sub_eq_add_neg,← mul_neg]
  unfold p l f
  rw [neg_div,neg_neg]
  positivity

lemma bendMid (hn : 3 ≤ n) (ht : 0 < t) :
    B n π t = ((n:ℝ)^3*sinh (n*t/2)/(2*sinh t*cosh (n*t/2)^3))*(2*R n t-1) := by
  have np := castN hn
  let f := fun u : ℝ => sinh (n*u/2) / cosh (n*u/2)
  let p := fun u : ℝ => (n:ℝ) / (2*cosh (n*u/2)^2)
  let l := fun u : ℝ => -(n:ℝ)^2 * sinh (n*u/2) / (2*cosh (n*u/2)^3)
  have dv (u : ℝ) := ((hasDerivAt_id' u).const_mul (n:ℝ)).div_const 2
  have e : B n π t * sinh t ^ 3 =
      n * (sinh t ^ 2 * l t - 2*sinh t*cosh t*p t + 2*f t) := by
    apply transport hn f p l ht
    · intro u hu
      rw [kernel hn (good_mid n u),D,cos_pi,sub_neg_eq_add,halfPlus,halfS]
      unfold f
      field_simp
      ring
    · intro u hu
      convert (dv u).sinh.div (dv u).cosh (by positivity) using 1
      unfold p
      field_simp
      linear_combination -(n:ℝ) * cosh_sq_sub_sinh_sq (n*u/2)
    · intro u hu
      convert (hasDerivAt_const u (n:ℝ)).div (((dv u).cosh.pow 2).const_mul 2)
        (by positivity) using 1
      unfold l
      try dsimp
      field_simp
      ring
  apply mul_right_cancel₀ (show sinh t ^ 3 ≠ 0 by positivity)
  rw [e]
  unfold R H L f p l
  rw [halfS ((n:ℝ)*t)]
  field_simp
  ring

theorem crossing (hn : 3 ≤ n) : ∃ a : ℝ, 0 < a ∧
    (∀ t, |t| < a → B n π t < 0) ∧ (∀ t, a < |t| → 0 < B n π t) := by
  have np := castN hn
  obtain ⟨u,hu,hr⟩ := Rlarge hn
  have hb : 0 < B n π u := by
    rw [bendMid hn hu]
    exact mul_pos (by positivity) (by linarith)
  obtain ⟨a,ha,h0⟩ := intermediate_value_Ioo hu.le (bendCont hn).continuousOn
    (show (0:ℝ) ∈ Ioo (B n π 0) (B n π u) from ⟨bendZero hn,hb⟩)
  have hap := ha.1
  rw [bendMid hn hap,mul_eq_zero] at h0
  have eq := h0.resolve_left (by positivity)
  have ev (t : ℝ) : B n π t = B n π |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,bendEven]
  refine ⟨a,hap,?_,?_⟩
  · intro t ht
    by_cases h : t = 0
    · subst t; exact bendZero hn
    have hp := abs_pos.mpr h
    have he := Rmono hn hp hap ht
    rw [ev,bendMid hn hp]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  · intro t ht
    have hp := hap.trans ht
    have he := Rmono hn hap hp ht
    rw [ev,bendMid hn hp]
    exact mul_pos (by positivity) (by linarith)
end RingField
namespace RingField

variable {n : ℕ} {t x : ℝ}

/- Reciprocal radius estimates at both ends. -/
private def W (n : ℕ) (x y : ℝ) (j : ℕ) := 1+y^2-2*y*C n x j
private def F (n : ℕ) (x y : ℝ) := ∑ j ∈ range n, 1 / W n x y j
private def P (n : ℕ) (x y : ℝ) := ∑ j ∈ range n, (1-y*C n x j) / W n x y j ^ 2

lemma ends (hn : 3 ≤ n) (x : ℝ) :
    Tendsto (Q n x) atTop (𝓝 (n:ℝ)) ∧
    Tendsto (fun t => exp t * G n x t / 2) atTop (𝓝 (n:ℝ)) ∧
    Tendsto (fun t => Q n x (-t)) atTop (𝓝 0) := by
  have h0 (j : ℕ) : W n x 0 j ≠ 0 := by simp [W]
  have hf : ContinuousAt (F n x) 0 := by
    unfold F W
    fun_prop (disch := apply h0)
  have hp : ContinuousAt (P n x) 0 := by
    unfold P W
    fun_prop (disch := first | apply pow_ne_zero; apply h0 | apply h0)
  have y0 : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hw (u : ℝ) (j : ℕ) :
      W n x (exp (-u)) j = 2*exp (-u)*(cosh u - C n x j) := by
    rw [W,cosh_eq,exp_neg]
    field_simp
    ring
  have e : Tendsto (fun t => exp t * G n x t / 2) atTop (𝓝 (n:ℝ)) := by
    have h : F n x 0 = (n:ℝ) := by simp [F,W]
    have b := hf.tendsto.comp y0
    rw [h] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    change F n x (exp (-u)) = _
    rw [F,G,mul_sum,div_eq_mul_inv _ (2:ℝ),sum_mul]
    apply sum_congr rfl
    intro j _
    have := good hn (valid_ne hn hu.ne' x) j
    rw [hw,exp_neg]
    field_simp
    ring
  have q : Tendsto (Q n x) atTop (𝓝 (n:ℝ)) := by
    have h : P n x 0 = (n:ℝ) := by simp [P,W]
    have b := hp.tendsto.comp y0
    rw [h] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    change P n x (exp (-u)) = _
    rw [P,Q,G,J,← sum_sub_distrib,mul_sum,div_eq_mul_inv _ (4:ℝ),sum_mul]
    apply sum_congr rfl
    intro j _
    have := good hn (valid_ne hn hu.ne' x) j
    rw [hw,exp_neg]
    field_simp
    rw [cosh_eq,sinh_eq,exp_neg]
    field_simp
    ring
  refine ⟨q,e,?_⟩
  have b := (y0.pow 2).mul (e.sub q)
  simp only [sub_self,mul_zero] at b
  refine b.congr' (Eventually.of_forall (fun u => ?_))
  have j : J n x (-u) = -J n x u := by simp [J,neg_div]
  have g : G n x (-u) = G n x u := by simp [G]
  dsimp
  rw [Q,Q,g,j,exp_neg]
  field_simp
  ring

lemma high (hn : 3 ≤ n) (q : ℝ) : ∃ u : ℝ, 0 < u ∧ q < Q n 0 u := by
  have near : ∀ᶠ u in 𝓝[>] (0:ℝ), cosh u - 1 < 1/(4*(|q|+1)) := by
    have h : cosh 0 - 1 < 1/(4*(|q|+1)) := by rw [cosh_zero,sub_self]; positivity
    exact ((continuous_cosh.continuousAt.sub_const 1).eventually
      (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,hc⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and near).exists
  change 0 < u at hu
  have hv := valid_ne hn hu.ne' 0
  have hG : 4*(|q|+1) < G n 0 u := by
    have a : (cosh u - C n 0 0)⁻¹ ≤ G n 0 u :=
      single_le_sum (f := fun j => (cosh u-C n 0 j)⁻¹)
        (fun j _ => (inv_pos.mpr (good hn hv j)).le) (mem_range.mpr (by omega))
    simp only [C,phase,zero_div,Nat.cast_zero,zero_mul,add_zero,cos_zero] at a
    apply lt_of_lt_of_le _ a
    rw [← one_div,lt_div_iff₀ (sub_pos.mpr (one_lt_cosh.mpr hu.ne'))]
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp hc
  have hJ : J n 0 u ≤ 0 := sum_nonpos fun _ _ =>
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sinh_pos_iff.mpr hu).le) (sq_nonneg _)
  refine ⟨u,hu,?_⟩
  rw [Q,lt_div_iff₀ (by norm_num : (0:ℝ)<4)]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left (sub_nonneg.mpr (hJ.trans (Gpos hn hv).le))
    (one_le_exp_iff.mpr hu.le))
  linarith [le_abs_self q]
end RingField
namespace RingField
variable {n : ℕ} {a b q x t : ℝ}

lemma tailBound {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c))
    (hd : ∀ u v, t ≤ u → u < v → f v < f u) : c < f t := by
  obtain ⟨u,hu⟩ := exists_gt t
  apply lt_of_le_of_lt _ (hd t u le_rfl hu)
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop u] with v hv
  exact (hd u v hu.le hv).le

lemma downRoot {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f atTop (𝓝 c))
    (hf : ContinuousOn f (Ici t)) (hc : c < q) (ht : q < f t) :
    ∃ u, t < u ∧ f u = q := by
  obtain ⟨v,hv,he⟩ := ((eventually_gt_atTop t).and (h.eventually (gt_mem_nhds hc))).exists
  obtain ⟨u,hu,eq⟩ := intermediate_value_Ioo' hv.le (hf.mono Icc_subset_Ici_self)
    (show q ∈ Ioo (f v) (f t) from ⟨he,ht⟩)
  exact ⟨u,hu.1,eq⟩

lemma qdown (hn : 3 ≤ n) {s : Set ℝ} (hs : Convex ℝ s)
    (hv : ∀ t ∈ s, Valid n x t) (hb : ∀ t ∈ interior s, 0 < B n x t) :
    StrictAntiOn (Q n x) s := by
  apply strictAntiOn_of_deriv_neg hs
  · exact fun t ht => (qDer hn (hv t ht)).continuousAt.continuousWithinAt
  intro t ht
  rw [(qDer hn (hv t (interior_subset ht))).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr
    (sub_pos.mp (hb t ht)))) (by norm_num)

lemma vdec (hn : 3 ≤ n) : StrictAntiOn (Q n 0) (Ioi 0) ∧
    StrictAntiOn (Q n 0) (Iio 0) := by
  constructor
  · apply qdown hn (convex_Ioi _) (fun t ht => valid_ne hn (ne_of_gt ht) 0)
    rw [interior_Ioi]
    exact fun t ht => bendVertex hn ht
  · apply qdown hn (convex_Iio _) (fun t ht => valid_ne hn (ne_of_lt ht) 0)
    rw [interior_Iio]
    intro t ht
    rw [← bendEven]
    exact bendVertex hn (neg_pos.mpr ht)

lemma vertex (hn : 3 ≤ n) (hq : 0 < q) :
    (∀ t, Valid n 0 t → Q n 0 t = q → (n:ℝ) < q ∧ 0 < t) ∧
    ((n:ℝ) < q → ∃! t, Valid n 0 t ∧ Q n 0 t = q) := by
  obtain ⟨ha,hb⟩ := vdec hn
  obtain ⟨hh,_,hl⟩ := ends hn 0
  have h (t : ℝ) (hv : Valid n 0 t) (he : Q n 0 t = q) : (n:ℝ) < q ∧ 0 < t := by
    rcases lt_trichotomy 0 t with ht|ht|ht
    · rw [← he]
      exact ⟨tailBound hh (fun u v hu hv => ha (ht.trans_le hu) ((ht.trans_le hu).trans hv) hv),ht⟩
    · subst t; simp [Valid,D] at hv
    · have h0 : 0 < - Q n 0 t := by
        have e : Tendsto (fun u => - Q n 0 (-u)) atTop (𝓝 0) := by simpa using hl.neg
        have b := tailBound (t := -t) e (fun u v hu hv =>
          neg_lt_neg (hb (Set.mem_Iio.mpr (by linarith : -v < 0))
            (Set.mem_Iio.mpr (by linarith : -u < 0)) (neg_lt_neg hv)))
        simpa using b
      linarith
  refine ⟨h,fun hm => ?_⟩
  obtain ⟨u,hu,he⟩ := high hn q
  obtain ⟨v,hv,hqv⟩ := downRoot hh (fun t ht =>
    (qDer hn (valid_ne hn (hu.trans_le ht).ne' 0)).continuousAt.continuousWithinAt) hm he
  have vp := hu.trans hv
  refine ⟨v,⟨valid_ne hn vp.ne' 0,hqv⟩,?_⟩
  rintro t ⟨ht,eq⟩
  exact ha.injOn (h t ht eq).2 vp (eq.trans hqv.symm)

structure Arc (n : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  left : StrictAntiOn (Q n π) (Iic (-a))
  rise : StrictMonoOn (Q n π) (Icc (-a) a)
  right : StrictAntiOn (Q n π) (Ici a)

lemma arc (hn : 3 ≤ n) : ∃ a, Arc n a := by
  obtain ⟨a,ha,l,r⟩ := crossing hn
  refine ⟨a,ha,?_,?_,?_⟩
  · apply qdown hn (convex_Iic _) (fun t _ => good_mid n t)
    rw [interior_Iic]
    intro t ht
    exact r t (lt_of_lt_of_le (show a < -t by rw [Set.mem_Iio] at ht; linarith) (neg_le_abs t))
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t _ => (qDer hn (good_mid n t)).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc,Set.mem_Ioo] at ht
    rw [(qDer hn (good_mid n t)).deriv]
    exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr
      (sub_neg.mp (l t (abs_lt.mpr ht))))) (by norm_num)
  · apply qdown hn (convex_Ici _) (fun t _ => good_mid n t)
    rw [interior_Ici]
    exact fun t ht => r t (lt_of_lt_of_le ht (le_abs_self _))

lemma Arc.low (h : Arc n a) (hn : 3 ≤ n) (ht : t ≤ -a) : Q n π t < 0 := by
  have e : Tendsto (fun u => - Q n π (-u)) atTop (𝓝 0) := by simpa using (ends hn π).2.2.neg
  have b := tailBound (t := -t) e (fun u v hu hv =>
    neg_lt_neg (h.left (mem_Iic.mpr (by linarith : -v ≤ -a))
      (mem_Iic.mpr (by linarith : -u ≤ -a)) (neg_lt_neg hv)))
  simpa using b

lemma Arc.high (h : Arc n a) (hn : 3 ≤ n) (ht : a ≤ t) : (n:ℝ) < Q n π t :=
  tailBound (ends hn π).1 fun _ _ hu hv => h.right (ht.trans hu) ((ht.trans hu).trans hv.le) hv

lemma Arc.peak (h : Arc n a) (hn : 3 ≤ n) (ht : t ≠ a) : Q n π t < Q n π a := by
  have ha := h.pos
  rcases lt_or_gt_of_ne ht with e|e
  · rcases le_total t (-a) with g|g
    · exact (h.low hn g).trans ((castN hn).trans (h.high hn le_rfl))
    exact h.rise ⟨g,e.le⟩ ⟨by linarith,le_rfl⟩ e
  exact h.right left_mem_Ici e.le e

lemma qcont (hn : 3 ≤ n) : Continuous (Q n π) :=
  continuous_iff_continuousAt.mpr fun t => (qDer hn (good_mid n t)).continuousAt

lemma Arc.roots (h : Arc n a) (hn : 3 ≤ n) (hq : 0 ≤ q) (hm : q < Q n π a) :
    (∃! t, t ∈ Ioo (-a) a ∧ Q n π t = q) ∧
    ((n:ℝ) < q → ∃! t, a < t ∧ Q n π t = q) := by
  have ha := h.pos
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo (by linarith : -a ≤ a)
    (qcont hn).continuousOn (show q ∈ Ioo (Q n π (-a)) (Q n π a) from
      ⟨(h.low hn le_rfl).trans_le hq,hm⟩)
  refine ⟨⟨t,⟨ht,e⟩,?_⟩,?_⟩
  · rintro y ⟨hy,ey⟩
    exact h.rise.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self ht) (ey.trans e.symm)
  · intro hq'
    obtain ⟨v,hv,ev⟩ := downRoot (ends hn π).1 (qcont hn).continuousOn hq' hm
    refine ⟨v,⟨hv,ev⟩,?_⟩
    rintro y ⟨hy,ey⟩
    exact h.right.injOn hy.le hv.le (ey.trans ev.symm)
end RingField

namespace RingField

variable {n : ℕ} {q a x t : ℝ}

/-- One half-open sector, in coordinates (phase, log radius). -/
def Sector (n : ℕ) (q : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc (-π) π ∧ Valid n p.1 p.2 ∧
    deriv (fun y => V n q y p.2) p.1 = 0 ∧ deriv (V n q p.1) p.2 = 0}

/-- A sector index and the two local coordinates specify a point of the punctured plane. -/
def Equilibria (n : ℕ) (q : ℝ) := (univ : Set (Fin n)) ×ˢ Sector n q

theorem sector (hn : 3 ≤ n) (q x t : ℝ) :
    (x,t) ∈ Sector n q ↔
    (x = 0 ∧ Valid n 0 t ∧ Q n 0 t = q) ∨ (x = π ∧ Q n π t = q) := by
  have d (h : Valid n x t) :
      deriv (V n q x) t = 0 ↔ Q n x t = q := by
    rw [(vDer hn h q).deriv,mul_eq_zero,or_iff_right (by positivity),sub_eq_zero,eq_comm]
  constructor
  · rintro ⟨hx,hv,hs,hr⟩
    have he := (angular hn hv q).mp hs
    have hq := (d hv).mp hr
    rcases hx.2.eq_or_lt with e|e
    · exact Or.inr ⟨e,by rwa [← e]⟩
    have h := (sin_eq_zero_iff_of_lt_of_lt hx.1 e).mp he
    change x = 0 at h
    subst x
    exact Or.inl ⟨rfl,hv,hq⟩
  · rintro (⟨rfl,hv,he⟩|⟨rfl,he⟩)
    · exact ⟨⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩,hv,(angular hn hv q).mpr sin_zero,
        (d hv).mpr he⟩
    · exact ⟨⟨by linarith [pi_pos],le_rfl⟩,good_mid n t,(angular hn (good_mid n t) q).mpr
        sin_pi,(d (good_mid n t)).mpr he⟩

lemma Arc.inner (h : Arc n a) (hn : 3 ≤ n) (hq : 0 < q) (_hm : q < Q n π a)
    {u : ℝ} (hu : u ∈ Ioo (-a) a) (e : Q n π u = q)
    (ht : t ≤ a) (he : Q n π t = q) : t = u := by
  rcases lt_or_ge t (-a) with g|g
  · linarith [h.low hn g.le]
  exact h.rise.injOn ⟨g,ht⟩ (Ioo_subset_Icc_self hu) (he.trans e.symm)

theorem diagram (hn : 3 ≤ n) (h : Arc n a) (hq : 0 < q) :
    (Sector n q).Finite ∧
    (Sector n q).ncard = if q ≤ (n:ℝ) then 1 else
      if q < Q n π a then 3 else if q = Q n π a then 2 else 1 := by
  have hm := h.high hn (le_refl a)
  obtain ⟨vonly,vroot⟩ := vertex hn hq
  by_cases low : q ≤ (n:ℝ)
  · rw [if_pos low]
    have l := low.trans_lt hm
    obtain ⟨u,⟨hu,eu⟩,_⟩ := (h.roots hn hq.le l).1
    have mid (t : ℝ) : Q n π t = q ↔ t = u := by
      refine ⟨fun he => ?_,fun e => e.symm ▸ eu⟩
      rcases le_total t a with ht|ht
      · exact h.inner hn hq l hu eu ht he
      linarith [h.high hn ht]
    have s : Sector n q = {(π,u)} := by
      ext ⟨x,t⟩
      rw [sector hn,mid]
      have nv : ¬ (Valid n 0 t ∧ Q n 0 t = q) := fun e => not_lt_of_ge low (vonly t e.1 e.2).1
      simp [nv]
    rw [s]
    simp
  rw [if_neg low]
  obtain ⟨w,hw,uw⟩ := vroot (lt_of_not_ge low)
  have ver (t : ℝ) : (Valid n 0 t ∧ Q n 0 t = q) ↔ t = w :=
    ⟨uw t,fun e => e.symm ▸ hw⟩
  have nz (z : ℝ) : ((0:ℝ),w) ≠ (π,z) := fun e => pi_pos.ne (congrArg Prod.fst e)
  split_ifs with l e
  · obtain ⟨⟨u,⟨hu,eu⟩,_⟩,r⟩ := h.roots hn hq.le l
    obtain ⟨v,⟨hv,ev⟩,uv⟩ := r (lt_of_not_ge low)
    have mid (t : ℝ) : Q n π t = q ↔ t = u ∨ t = v := by
      refine ⟨fun he => ?_,?_⟩
      · rcases le_or_gt t a with ht|ht
        · exact Or.inl (h.inner hn hq l hu eu ht he)
        exact Or.inr (uv t ⟨ht,he⟩)
      rintro (rfl|rfl) <;> assumption
    have s : Sector n q = {(0,w),(π,u),(π,v)} := by
      ext ⟨x,t⟩
      rw [sector hn,mid,ver]
      simp [and_or_left]
    have ne : (π,u) ≠ (π,v) := fun e => (hu.2.trans hv).ne (congrArg Prod.snd e)
    rw [s,ncard_insert_of_not_mem (by simp [nz]),ncard_pair ne]
    exact ⟨by simp,rfl⟩
  · have mid (t : ℝ) : Q n π t = q ↔ t = a := by
      refine ⟨fun he => ?_,fun g => g.symm ▸ e.symm⟩
      exact Classical.byContradiction (fun g => (h.peak hn g).ne (he.trans e))
    have s : Sector n q = {(0,w),(π,a)} := by
      ext ⟨x,t⟩
      rw [sector hn,mid,ver]
      simp
    rw [s,ncard_pair (nz a)]
    exact ⟨by simp,rfl⟩
  · have mid (t : ℝ) : Q n π t ≠ q := by
      intro he
      by_cases g : t = a
      · subst t; exact e he.symm
      linarith [h.peak hn g]
    have s : Sector n q = {(0,w)} := by
      ext ⟨x,t⟩
      rw [sector hn,ver]
      simp [mid]
    rw [s]
    simp

theorem count (hn : 3 ≤ n) (h : Arc n a) (hq : 0 < q) :
    (Equilibria n q).Finite ∧ (Equilibria n q).ncard =
    if q ≤ (n:ℝ) then n else if q < Q n π a then 3*n else
      if q = Q n π a then 2*n else n := by
  obtain ⟨hf,hc⟩ := diagram hn h hq
  refine ⟨finite_univ.prod hf,?_⟩
  rw [Equilibria, ← Nat.card_coe_set_eq,Nat.card_congr (Equiv.Set.prod ..),Nat.card_prod,
    Nat.card_coe_set_eq,Nat.card_coe_set_eq,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin,hc]
  split_ifs <;> ring
end RingField
namespace RingField

variable {n : ℕ} {q a b x t : ℝ}

structure Ridge (n : ℕ) (a b : ℝ) : Prop where
  arc : Arc n a
  pos : 0 < b
  lt : b < a
  zero : Q n π (-b) = 0
  up : StrictMonoOn (E n) (Iic b)
  down : StrictAntiOn (E n) (Ici b)

lemma ridge (hn : 3 ≤ n) : ∃ a b, Ridge n a b := by
  obtain ⟨a,h⟩ := arc hn
  have ha := h.pos
  have p : 0 < Q n π 0 := by rw [qzero hn]; have := castN hn; positivity
  obtain ⟨u,hu,h0⟩ := intermediate_value_Ioo (by linarith : -a ≤ 0)
    (qcont hn).continuousOn (show (0:ℝ) ∈ Ioo (Q n π (-a)) (Q n π 0) from ⟨h.low hn le_rfl,p⟩)
  obtain ⟨hu1,hu2⟩ := hu
  have hi : u ∈ Icc (-a) a := ⟨hu1.le,(hu2.trans ha).le⟩
  have ec : Continuous (E n) :=
    continuous_iff_continuousAt.mpr fun t => (eDer hn t).continuousAt
  refine ⟨a,-u,h,neg_pos.mpr hu2,by linarith,by simpa using h0,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) ec.continuousOn
    intro t ht
    rw [interior_Iic,Set.mem_Iio] at ht
    rw [(eDer hn t).deriv]
    apply mul_pos (by positivity)
    rcases le_total (-t) a with g|g
    · rw [← h0]
      exact h.rise hi ⟨by linarith,g⟩ (by linarith)
    exact (castN hn).trans (h.high hn g)
  · apply strictAntiOn_of_deriv_neg (convex_Ici _) ec.continuousOn
    intro t ht
    rw [interior_Ici,Set.mem_Ioi] at ht
    rw [(eDer hn t).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    rcases le_total (-t) (-a) with g|g
    · exact h.low hn g
    rw [← h0]
    exact h.rise ⟨g,by linarith⟩ hi (by linarith)

theorem Ridge.peak (h : Ridge n a b) (ht : t ≠ b) : E n t < E n b := by
  rcases lt_or_gt_of_ne ht with e|e
  · exact h.up e.le right_mem_Iic e
  exact h.down left_mem_Ici e.le e

theorem Ridge.levels (h : Ridge n a b) (hn : 3 ≤ n) :
    E n b = Q n π b ∧ max (n:ℝ) ((n:ℝ)^2/8) < E n b ∧ E n b < Q n π a := by
  have he := weight n b
  rw [h.zero,mul_zero,sub_eq_zero] at he
  have ht : (n:ℝ) < E n b := tailBound (f := E n) (ends hn π).2.1
    (fun _ _ hu hv => h.down hu (hu.trans hv.le) hv)
  have hp := h.pos
  have hl := h.lt
  refine ⟨he,max_lt ht ?_,he.trans_lt (h.arc.peak hn hl.ne)⟩
  rw [he,← qzero hn]
  exact h.arc.rise ⟨by linarith,by linarith⟩ ⟨by linarith,hl.le⟩ hp

lemma circleMin (hn : 3 ≤ n) (hv : Valid n x t) (q : ℝ) : V n q π t ≤ V n q x t := by
  have hp : 0 < num n t := by
    have a := Gpos hn hv
    rw [formula hn hv] at a
    exact (div_pos_iff_of_pos_right (show 0 < D n x t from hv)).mp a
  have hd : D n x t ≤ D n π t := by
    rw [D,D,cos_pi]
    exact sub_le_sub_left (neg_one_le_cos x) _
  unfold V
  rw [formula hn hv,formula hn (good_mid n t)]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp.le hv hd) (exp_pos _).le)
    (by norm_num)) _

lemma minEq (n : ℕ) (q t : ℝ) : V n q π t = exp (-2*t) * (E n t - q) := by
  rw [V,E,show -2*t = -t + -t by ring,exp_add,exp_neg]
  field_simp
  ring

def PositiveCircle (n : ℕ) (q t : ℝ) :=
  ∀ x : ℝ, Valid n x t → 0 < V n q x t

lemma barrier (hn : 3 ≤ n) (q t : ℝ) : PositiveCircle n q t ↔ q < E n t := by
  have e : 0 < V n q π t ↔ q < E n t := by
    rw [minEq,mul_pos_iff_of_pos_left (exp_pos _),sub_pos]
  exact ⟨fun h => e.mp (h π (good_mid n t)),fun h _ hv => (e.mpr h).trans_le (circleMin hn hv q)⟩

theorem Ridge.shield (h : Ridge n a b) (hn : 3 ≤ n) (q : ℝ) :
    (∃ t, PositiveCircle n q t) ↔ q < E n b := by
  constructor
  · rintro ⟨t,ht⟩
    have he := (barrier hn q t).mp ht
    by_cases e : t = b
    · rwa [← e]
    exact he.trans (h.peak e)
  exact fun hq => ⟨b,(barrier hn q b).mpr hq⟩

theorem Ridge.floor (h : Ridge n a b) (hn : 3 ≤ n) (hq : 0 < q)
    (ht : (x,t) ∈ Sector n q) : -b < t := by
  rcases (sector hn q x t).mp ht with ⟨_,hv,he⟩|⟨_,he⟩
  · exact (neg_lt_zero.mpr h.pos).trans ((vertex hn hq).1 t hv he).2
  have hp := h.pos
  have hl := h.lt
  by_contra! hh
  rcases le_total t (-a) with l|l
  · linarith [h.arc.low hn l]
  have e := h.arc.rise.monotoneOn (show t ∈ Icc (-a) a from ⟨l,by linarith⟩)
    (show -b ∈ Icc (-a) a from ⟨by linarith,by linarith⟩) hh
  linarith [h.zero]

/-- The exact planar diagram. The fold level is Q n π a and the
strict positivity threshold on circles is E n b. -/
theorem polygon (hn : 3 ≤ n) :
    ∃ a b : ℝ, Ridge n a b ∧
    (∀ t, t ≠ a → Q n π t < Q n π a) ∧
    (∀ t, t ≠ b → E n t < E n b) ∧
    E n b = Q n π b ∧ max (n:ℝ) ((n:ℝ)^2/8) < E n b ∧ E n b < Q n π a ∧
    ∀ q : ℝ, 0 < q →
      ((∃ t, PositiveCircle n q t) ↔ q < E n b) ∧
      (∀ x t, (x,t) ∈ Sector n q → -b < t) ∧
      (Equilibria n q).Finite ∧ (Equilibria n q).ncard =
        if q ≤ (n:ℝ) then n else if q < Q n π a then 3*n else
          if q = Q n π a then 2*n else n := by
  obtain ⟨a,b,h⟩ := ridge hn
  obtain ⟨he,hl,hu⟩ := h.levels hn
  exact ⟨a,b,h,fun _ => h.arc.peak hn,fun _ => h.peak,he,hl,hu,
    fun q hq => ⟨h.shield hn q,fun _ _ => h.floor hn hq,count hn h.arc hq⟩⟩

#print axioms polygon
end RingField
namespace RingField

variable {n : ℕ} {a b t x y q : ℝ}

/- Uniform radial bounds at arbitrary phases. -/
lemma compareQ (hn : 3 ≤ n) (hx : Valid n x t) (hy : Valid n y t) :
    Q n x t * D n x t - Q n y t * D n y t =
      exp t / 4 * (sinh (n*t)*n) * (G n x t - G n y t) := by
  have p (s z : ℝ) (h : Valid n z s) : G n z s * D n z s = num n s := by
    rw [formula hn h,div_mul_cancel₀ _ (ne_of_gt h)]
  have e : (fun s => G n y s * D n y s) =ᶠ[𝓝 t] (fun s => G n x s * D n x s) := by
    filter_upwards [validNear hx,validNear hy] with s h1 h2
    rw [p s y h2,p s x h1]
  have d (z : ℝ) (h : Valid n z t) :
      HasDerivAt (fun s => G n z s * D n z s)
        (J n z t * D n z t + G n z t * (sinh (n*t)*n)) t := by
    convert (gDer hn h).mul (((hasDerivAt_id' t).const_mul (n:ℝ)).cosh.sub_const
      (cos z)) using 1
    simp [D]
  have ee := ((d x hx).congr_of_eventuallyEq e).unique (d y hy)
  unfold Q
  linear_combination exp t/4 * (p t x hx) - exp t/4 * (p t y hy) - exp t/4 * ee

lemma compareG (hn : 3 ≤ n) (hx : Valid n x t) (hy : Valid n y t)
    (h : cos y ≤ cos x) : G n y t ≤ G n x t := by
  have a := Gpos hn hx
  rw [formula hn hx] at a
  have hp := (div_pos_iff_of_pos_right (show 0 < D n x t from hx)).mp a
  rw [formula hn hx,formula hn hy]
  exact div_le_div_of_nonneg_left hp.le hx (sub_le_sub_left h _)

theorem innerWall (hn : 3 ≤ n) (h : Ridge n a b) (hq : 0 < q)
    (ht : t ≤ -b) (x : ℝ) : 0 < deriv (V n q x) t := by
  have tn := ht.trans_lt (neg_lt_zero.mpr h.pos)
  have hx := valid_ne hn tn.ne x
  have hg := compareG hn hx (good_mid n t) (by rw [cos_pi]; exact neg_one_le_cos _)
  have hb : Q n π t ≤ 0 := by
    rw [← h.zero]
    rcases le_total t (-a) with l|l
    · rw [h.zero]; exact (h.arc.low hn l).le
    have hp := h.pos
    have hl := h.lt
    exact h.arc.rise.monotoneOn ⟨l,by linarith⟩ ⟨by linarith,by linarith⟩ ht
  have hq0 : Q n x t ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (show 0 < D n x t from hx)
    apply le_trans _ (mul_nonpos_of_nonpos_of_nonneg hb (le_of_lt (good_mid n t)))
    rw [← sub_nonpos,compareQ hn hx (good_mid n t)]
    have hs : sinh (n*t) < 0 := sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (castN hn) tn)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg hs.le (castN hn).le)) (sub_nonneg.mpr hg)
  rw [(vDer hn hx q).deriv]
  exact mul_pos (by positivity) (sub_pos.mpr (hq0.trans_lt hq))

lemma outerCompare (hn : 3 ≤ n) (ht : 0 < t) (h : cos y ≤ cos x)
    (hp : 0 < Q n y t) : Q n y t ≤ Q n x t := by
  have hx := valid_ne hn ht.ne' x
  have hy := valid_ne hn ht.ne' y
  have hg := compareG hn hx hy h
  apply le_of_mul_le_mul_right _ (show 0 < D n x t from hx)
  apply le_trans (mul_le_mul_of_nonneg_left (show D n x t ≤ D n y t from
    sub_le_sub_left h _) hp.le)
  rw [← sub_nonneg,compareQ hn hx hy]
  have := castN hn
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hg)

theorem outerWall (hn : 3 ≤ n) (h : Ridge n a b) (ht : 0 < t) (x : ℝ) :
    Q n π t ≤ Q n x t ∧ Q n x t ≤ Q n 0 t := by
  have p : 0 < Q n π t := by
    have ha := h.arc.pos
    rcases le_total a t with l|l
    · exact (castN hn).trans (h.arc.high hn l)
    apply lt_trans _ (h.arc.rise (show (0:ℝ) ∈ Icc (-a) a from ⟨by linarith,ha.le⟩)
      (show t ∈ Icc (-a) a from ⟨by linarith,l⟩) ht)
    rw [qzero hn]
    have := castN hn
    positivity
  have e := outerCompare hn ht (show cos π ≤ cos x by rw [cos_pi]; exact neg_one_le_cos _) p
  exact ⟨e,outerCompare hn ht (by rw [cos_zero]; exact cos_le_one _) (p.trans_le e)⟩

#print axioms innerWall
#print axioms outerWall
end RingField
namespace RingField
variable {n : ℕ} {a b q : ℝ}

theorem outerLimit (hn : 3 ≤ n) (h : Ridge n a b) (hq : (n:ℝ) < q) :
    ∃ w : ℝ, 0 < w ∧ (0,w) ∈ Sector n q ∧
      (∀ t : ℝ, w < t → ∀ x : ℝ, 0 < deriv (V n q x) t) ∧
      (∀ x t, (x,t) ∈ Sector n q → t ≤ w) := by
  have hp := (castN hn).trans hq
  obtain ⟨v,root⟩ := vertex hn hp
  obtain ⟨w,⟨hw,ew⟩,_⟩ := root hq
  have wp := (v w hw ew).2
  have m (t : ℝ) (ht : w < t) (x : ℝ) : 0 < deriv (V n q x) t := by
    have p := wp.trans ht
    have l := (outerWall hn h p x).2.trans_lt ((vdec hn).1 wp p ht)
    rw [(vDer hn (valid_ne hn p.ne' x) q).deriv]
    exact mul_pos (by positivity) (sub_pos.mpr (l.trans_eq ew))
  refine ⟨w,wp,(sector hn q 0 w).mpr (Or.inl ⟨rfl,hw,ew⟩),m,?_⟩
  intro x t he
  exact le_of_not_gt fun ht => (m t ht x).ne he.2.2.2.symm

#print axioms outerLimit
end RingField
namespace RingField

/-- The finite sum in the original inverse-square normalization. -/
theorem distanceFormula {n : ℕ} (hn : 3 ≤ n) (q x t : ℝ) (h : Valid n x t) :
    V n q x t = (∑ j ∈ range n, 1 / (1 + (exp t)^2 - 2*exp t*cos (phase n x j)))
      - q / (exp t)^2 := by
  have e : q * exp (-2*t) = q / (exp t)^2 := by
    rw [show -2*t = -t + -t by ring,exp_add,exp_neg]
    field_simp
    exact Or.inl (sq _)
  rw [V,e,G,mul_sum,div_eq_mul_inv _ (2:ℝ),sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  have hp := good hn h j
  have f : 1 + (exp t)^2 - 2*exp t*cos (phase n x j) =
      2*exp t*(cosh t-C n x j) := by
    rw [cosh_eq,exp_neg,C]
    field_simp
    ring
  rw [f,exp_neg]
  field_simp
  ring

theorem regularPhase {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc (-π) π) (t : ℝ) :
    Valid n x t ↔ t ≠ 0 ∨ x ≠ 0 := by
  by_cases ht : t = 0
  · subst t
    have h1 : -(2*π) < x := by linarith [hx.1,pi_pos]
    have h2 : x < 2*π := by linarith [hx.2,pi_pos]
    have c := cos_eq_one_iff_of_lt_of_lt h1 h2
    simp only [Valid,D,mul_zero,cosh_zero,sub_pos,ne_eq,not_true_eq_false,false_or]
    exact (lt_iff_le_and_ne.trans (and_iff_right (cos_le_one _))).trans (not_congr c)
  exact iff_of_true (valid_ne hn ht x) (Or.inl ht)

#print axioms distanceFormula
#print axioms regularPhase
#print axioms sector
#print axioms qzero
#print axioms Arc.roots
#print axioms Ridge.levels
#print axioms Ridge.peak
#print axioms barrier
end RingField
end
