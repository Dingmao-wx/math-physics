import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
/-!
# Inertia of a regular pentagon for a two-power potential

The main results are Mie.classification, Mie.mode_formula and Mie.soft_mode.
The Hessian is evaluated by differentiating twice along each straight line.
The five modes have independent complex coordinates, hence ten real coordinates.
-/
set_option maxHeartbeats 800000

noncomputable section
namespace Mie
open Filter Topology Complex

/-- First and second derivatives at the origin, with a local derivative witness. -/
def Jet (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ x in 𝓝 0, HasDerivAt f (g x) x) ∧ g 0 = a ∧ HasDerivAt g b 0

variable {f g : ℝ → ℝ} {a b c d : ℝ}

theorem Jet.derivatives (h : Jet f a b) :
    HasDerivAt f a 0 ∧ HasDerivAt (deriv f) b 0 := by
  obtain ⟨u,hu,rfl,hd⟩ := h
  exact ⟨hu.self_of_nhds, hd.congr_of_eventuallyEq (hu.mono fun _ hx => hx.deriv)⟩

theorem Jet.add (h : Jet f a b) (k : Jet g c d) :
    Jet (fun x => f x + g x) (a+c) (b+d) := by
  obtain ⟨u,hu,rfl,hd⟩ := h
  obtain ⟨v,hv,rfl,he⟩ := k
  exact ⟨fun x => u x + v x, (hu.and hv).mono (fun _ hx => hx.1.add hx.2), rfl, hd.add he⟩

theorem Jet.sub (h : Jet f a b) (k : Jet g c d) :
    Jet (fun x => f x - g x) (a-c) (b-d) := by
  obtain ⟨u,hu,rfl,hd⟩ := h
  obtain ⟨v,hv,rfl,he⟩ := k
  exact ⟨fun x => u x - v x, (hu.and hv).mono (fun _ hx => hx.1.sub hx.2), rfl, hd.sub he⟩

def poly (z : ℂ) (x : ℝ) := 1 + 2*z.re*x + normSq z*x^2

lemma polyD (z : ℂ) (x : ℝ) :
    HasDerivAt (poly z) (2*z.re+2*normSq z*x) x := by
  unfold poly
  convert (((hasDerivAt_id' x).const_mul (2*z.re)).const_add 1).add
    (((hasDerivAt_id' x).pow 2).const_mul (normSq z)) using 1
  norm_num
  ring

lemma onePower (z : ℂ) (p A : ℝ) :
    Jet (fun x => A * poly z x ^ (-p/2))
      (-(p*A)*z.re)
      ((p*(p*A)*normSq z + (p+2)*(p*A)*(z^2).re)/2) := by
  have hp : poly z 0 = 1 := by simp [poly]
  have h0 : poly z 0 ≠ 0 := by simp [hp]
  refine ⟨fun x => A * ((2*z.re+2*normSq z*x)*(-p/2)*poly z x ^ (-p/2-1)), ?_, ?_, ?_⟩
  · filter_upwards [(polyD z 0).continuousAt.eventually_ne h0] with x hx
    exact ((polyD z x).rpow_const (p := -p/2) (Or.inl hx)).const_mul A
  · simp only [hp, Real.one_rpow]; ring
  · have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*normSq z)).const_add
      (2*z.re)).mul_const (-p/2)).mul
        ((polyD z 0).rpow_const (p := -p/2-1) (Or.inl h0))
    convert hd.const_mul A using 1
    simp only [hp, Real.one_rpow, pow_two, mul_re, normSq_apply]
    ring

lemma normPower (z : ℂ) (p x : ℝ) :
    ‖1 + (x:ℂ)*z‖ ^ (-p) = poly z x ^ (-p/2) := by
  have hs : poly z x = ‖1 + (x:ℂ)*z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [poly, Complex.normSq_apply]
    ring
  rw [hs, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

def V (p q r : ℝ) := r ^ (-p) - r ^ (-q)
def mass (p r : ℝ) := p * r ^ (-p)
def T (p q r : ℝ) := mass q r - mass p r
def H (p q r : ℝ) := p * mass p r - q * mass q r
def B (p q r : ℝ) := H p q r - 2*T p q r

theorem pairJet (p q r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    Jet (fun x : ℝ => V p q (r * ‖1+(x:ℂ)*z‖))
      (T p q r*z.re) ((H p q r*normSq z + B p q r*(z^2).re)/2) := by
  simp only [V, Real.mul_rpow hr (norm_nonneg _), normPower]
  convert (onePower z p (r ^ (-p))).sub (onePower z q (r ^ (-q))) using 1 <;>
    simp only [T,B,H,mass] <;> ring

end Mie

noncomputable section
namespace Mie
open Finset AddChar Complex
open scoped ComplexConjugate
abbrev I5 := ZMod 5
abbrev Modes := I5 → ℂ
abbrev W : AddChar I5 ℂ := ZMod.stdAddChar

lemma five {A : Type*} [AddCommMonoid A] (f : I5 → A) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (univ : Finset I5) = {0,1,2,3,4} by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ac_rfl

@[simp] lemma Wnorm (j : I5) : ‖W j‖ = 1 := Circle.norm_coe _
lemma Wconj (j : I5) : conj (W j) = W (-j) := by
  apply mul_left_cancel₀ (show W j ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [mul_conj, normSq_eq_norm_sq, Wnorm, ← map_add_eq_mul]
  simp

lemma Wsum (k : I5) : ∑ j : I5, W (k*j) = if k=0 then (5:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 5 h)

def wave (a : Modes) (j : I5) := ∑ k, W (k*j) * a k

lemma wave_dft (a : Modes) (j : I5) : wave a j = ZMod.dft a (-j) := by
  simp [wave, ZMod.dft_apply]

def waves : Modes ≃ₗ[ℝ] Modes :=
  ((ZMod.dft : Modes ≃ₗ[ℂ] Modes).trans
    (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.neg I5))).restrictScalars ℝ

lemma waves_apply (a : Modes) (j : I5) : waves a j = wave a j := by
  rw [wave_dft]; rfl

lemma firstMoment (a : Modes) : ∑ j, wave a j = 5*a 0 := by
  unfold wave
  rw [sum_comm]
  simp only [← sum_mul, Wsum, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

lemma productMoment (a b : Modes) :
    ∑ j, wave a j * wave b j = 5 * ∑ k, a k * b (-k) := by
  have step (k l j : I5) : W (k*j)*a k * (W (l*j)*b l) =
      W ((l+k)*j) * (a k*b l) := by
    rw [add_mul, map_add_eq_mul]; ring
  simp only [wave, sum_mul]
  simp only [mul_sum, step]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, Wsum, add_eq_zero_iff_eq_neg, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]

lemma powerMoment (a : Modes) : ∑ j, normSq (wave a j) = 5 * ∑ k, normSq (a k) := by
  let b : Modes := fun k => conj (a (-k))
  have hb (j : I5) : wave b j = conj (wave a j) := by
    unfold wave
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg I5) _ _ fun i => ?_
    simp [b, Wconj]
  have h := productMoment a b
  simp only [hb, b, neg_neg, mul_conj] at h
  exact_mod_cast h

def t : ℝ := 1 + 2*(W 1).re
def shape (l : I5) := 1 + 2*(W l).re

lemma shapeC (l : I5) : (shape l : ℂ) = 1 + W l + W (-l) := by
  rw [← Wconj]
  apply Complex.ext <;> simp [shape]; ring

lemma t_gt : 1 < t := by
  have hw : W 1 = Complex.exp ((↑(2*Real.pi/5 : ℝ) : ℂ)*Complex.I) := by
    have h := ZMod.stdAddChar_coe (N := 5) 1
    norm_num at h
    rw [show W 1 = _ from h]
    push_cast
    congr 1
    ring
  unfold t
  rw [hw, Complex.exp_re]; simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, Real.exp_zero, one_mul]
  have h := Real.pi_pos
  linarith [Real.cos_pos_of_mem_Ioo (x := 2*Real.pi/5) ⟨by linarith, by linarith⟩]

lemma shapes : shape 2 = 1-t ∧ t^2 = t+1 := by
  have h := Wsum 1
  rw [five] at h
  simp only [one_mul, map_zero_eq_one, if_neg (by decide : (1:I5) ≠ 0)] at h
  have ht : (t : ℂ) = 1+W 1+W 4 := by
    rw [show t = shape 1 from rfl, shapeC, show -(1 : I5) = 4 by decide]
  constructor
  · apply Complex.ofReal_injective
    rw [shapeC, show -(2 : I5) = 3 by decide, ofReal_sub, ofReal_one, ht]
    linear_combination h
  · have h1 : W 1 ^ 2 = W 2 := by rw [sq, ← map_add_eq_mul, show (1:I5)+1=2 by decide]
    have h4 : W 4 ^ 2 = W 3 := by rw [sq, ← map_add_eq_mul, show (4:I5)+4=3 by decide]
    have h14 : W 1 * W 4 = 1 := by
      rw [← map_add_eq_mul, show (1:I5)+4=0 by decide, map_zero_eq_one]
    apply Complex.ofReal_injective
    rw [ofReal_pow, ofReal_add, ofReal_one, ht]
    linear_combination h1 + h4 + 2*h14 + h

end Mie

noncomputable section
namespace Mie
open Set

def A (p : ℝ) := 1+t^(-p)
def scale (p q : ℝ) := (p*A p/(q*A q))^((p-q)⁻¹)
def radial (p q s : ℝ) := A p*s^(-p) - A q*s^(-q)
def K (p s : ℝ) := A p * mass p s
def f (p : ℝ) := t^(-p)/A p
def Y (p q : ℝ) := (f q-f p)/(p-q)
def X (p q : ℝ) := f p - q*Y p q
def Z (p q : ℝ) := X p q - 2*Y p q
def C (p q : ℝ) := t^2 - (2*t-1)*X p q
def M (p q : ℝ) := t - (2*t-1)*Z p q
/-- Determinant of either real copy of the coupled block. -/
def disc (p q : ℝ) := 5 * Z p q * (1-Z p q) - 2*(2*t-1)*Y p q

lemma tpos : 0 < t := lt_trans zero_lt_one t_gt
lemma Apos (p : ℝ) : 0 < A p := add_pos zero_lt_one (Real.rpow_pos_of_pos tpos _)
lemma Kpos {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : 0 < K p s :=
  mul_pos (Apos _) (mul_pos hp (Real.rpow_pos_of_pos hs _))

variable {p q s : ℝ}

theorem scale_spec (hq : 0 < q) (h : q < p) :
    0 < scale p q ∧ K p (scale p q) = K q (scale p q) ∧
    ∀ r : ℝ, 0 < r → r ≠ scale p q → radial p q (scale p q) < radial p q r := by
  have ha := mul_pos (hq.trans h) (Apos p)
  have hb := mul_pos hq (Apos q)
  have hd := sub_pos.mpr h
  let u := scale p q
  have hu : 0 < u := Real.rpow_pos_of_pos (div_pos ha hb) _
  have he : u^(p-q)*(q*A q) = p*A p := by
    unfold u scale
    rw [Real.rpow_inv_rpow (div_pos ha hb).le hd.ne', div_mul_cancel₀ _ hb.ne']
  have powid (r : ℝ) (hr : 0 < r) : r^(-q) = r^(-p)*r^(p-q) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  refine ⟨hu, ?_, ?_⟩
  · change A p * (p * u ^ (-p)) = A q * (q * u ^ (-q))
    rw [powid u hu]
    linear_combination -u^(-p)*he
  have derivR (r : ℝ) (hr : 0 < r) : HasDerivAt (radial p q)
      (r ^ (-p-1) * (q*A q) * (r^(p-q)-u^(p-q))) r := by
    have hpow : r ^ (-q-1) = r ^ (-p-1) * r^(p-q) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    unfold radial
    convert ((Real.hasDerivAt_rpow_const (p := -p) (Or.inl hr.ne')).const_mul
      (A p)).sub ((Real.hasDerivAt_rpow_const (p := -q) (Or.inl hr.ne')).const_mul (A q)) using 1
    rw [hpow]
    linear_combination -r^(-p-1)*he
  intro r hr hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have ha' : StrictAntiOn (radial p q) (Icc r u) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · exact fun x hx => (derivR _ (hr.trans_le hx.1)).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro x hx
      have hx0 := hr.trans hx.1
      rw [(derivR _ hx0).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hx0 _) hb)
        (sub_neg.mpr (Real.rpow_lt_rpow hx0.le hx.2 hd))
    exact ha' (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
  · have hm : StrictMonoOn (radial p q) (Icc u r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x hx => (derivR _ (hu.trans_le hx.1)).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro x hx
      have hx0 := hu.trans hx.1
      rw [(derivR _ hx0).deriv]
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) hb)
        (sub_pos.mpr (Real.rpow_lt_rpow hu.le hx.1 hd))
    exact hm (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl

theorem signs (hq : 0 < q) (h : q < p) : 0 < C p q ∧ 0 < M p q := by
  have h1 := Real.rpow_pos_of_pos tpos (-p)
  have h2 := Real.rpow_pos_of_pos tpos (-q)
  have hl : t^(-p) < t^(-q) := Real.rpow_lt_rpow_of_exponent_lt t_gt (neg_lt_neg h)
  have hu : t^(-p) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt t_gt (neg_neg_of_pos (hq.trans h))
  have hf : f p < f q := by
    rw [f, f, div_lt_div_iff₀ (Apos _) (Apos _)]
    unfold A; nlinarith
  have hy := div_pos (sub_pos.mpr hf) (sub_pos.mpr h)
  change 0 < Y p q at hy
  have hx : X p q < 1/2 := by
    have hf' : f p < 1/2 := by
      rw [f, div_lt_iff₀ (Apos _)]
      unfold A; linarith
    exact (sub_lt_self _ (mul_pos hq hy)).trans hf'
  have ht := t_gt
  have ht' : 0 < 2*t-1 := by linarith
  unfold C M Z
  constructor
  · nlinarith [shapes.2, mul_lt_mul_of_pos_left hx ht']
  · nlinarith [mul_lt_mul_of_pos_left (show X p q - 2*Y p q < 1/2 by linarith) ht']

theorem det (p q : ℝ) : C p q - M p q ^ 2 = disc p q := by
  unfold C M disc
  have hx : X p q = Z p q + 2*Y p q := by unfold Z; ring
  rw [hx]
  linear_combination (4*Z p q-4*Z p q^2)*shapes.2

end Mie


noncomputable section
namespace Mie
open Complex Finset AddChar
open scoped ComplexConjugate
set_option maxHeartbeats 800000

def coeff (l : I5) (a : Modes) : Modes := fun k =>
  if k = 0 then a 1 else if k = 1 then (1+W l)*a 2 else
  if k = 2 then (W l * (shape l : ℂ))*a 3 else
  if k = 3 then -W (-l)*a 4 else 0

lemma invW (l : I5) : W l * W (-l) = 1 := by rw [← map_add_eq_mul]; simp

lemma W2 (j : I5) : W (2*j) = W j ^ 2 := by rw [two_mul, map_add_eq_mul,sq]
lemma W3 (j : I5) : W (3*j) = W j ^ 3 := by
  rw [show (3:I5)*j=2*j+j by ring, map_add_eq_mul, W2]; ring

lemma chord (a : Modes) (j l : I5) :
    wave a (j+l) - wave a j = W j * (W l - 1) * wave (coeff l a) j := by
  have h4 : W (4*l) = W (-l) := by rw [show (4:I5) = -1 by decide, neg_one_mul]
  simp only [wave, five, mul_add, map_add_eq_mul, zero_mul, one_mul, map_zero_eq_one,
    W2, W3, h4, coeff, if_true, if_neg (by decide : (1:I5) ≠ 0),
    if_neg (by decide : (2:I5) ≠ 0), if_neg (by decide : (2:I5) ≠ 1),
    if_neg (by decide : (3:I5) ≠ 0), if_neg (by decide : (3:I5) ≠ 1),
    if_neg (by decide : (3:I5) ≠ 2), if_neg (by decide : (4:I5) ≠ 0),
    if_neg (by decide : (4:I5) ≠ 1), if_neg (by decide : (4:I5) ≠ 2),
    if_neg (by decide : (4:I5) ≠ 3), shapeC]
  have hj : W (4*j) = W j ^ 4 := by
    rw [show (4:I5)*j=2*j+2*j by ring, map_add_eq_mul,W2]; ring
  rw [hj]
  linear_combination (W j^4 * a 4 - W j^3 * (W l-1)*a 3)*invW l

lemma shape_sq {l : I5} (hl : l = 1 ∨ l = 2) : shape l ^ 2 = shape l + 1 := by
  rcases hl with rfl | rfl
  · exact shapes.2
  rw [shapes.1]; linarith [shapes.2]

lemma side_norm {l : I5} (hl : l = 1 ∨ l = 2) :
    normSq (1+W l) = shape l ^ 2 := by
  rw [shape_sq hl]
  have h : normSq (W l) = 1 := by rw [normSq_eq_norm_sq, Wnorm]; norm_num
  simp only [shape, normSq_apply,add_re,add_im,one_re,one_im] at h ⊢
  linarith

def nsum (g : ℝ) (a : Modes) := normSq (a 1) + g^2*(normSq (a 2)+normSq (a 3))+normSq (a 4)
def rsum (g : ℝ) (a : Modes) := ((a 1)^2).re - 2*g*(a 3*a 4).re

lemma normCoeff {l : I5} (hl : l = 1 ∨ l = 2) (a : Modes) :
    ∑ k, normSq (coeff l a k) = nsum (shape l) a := by
  have h (j : I5) : normSq (W j) = 1 := by rw [normSq_eq_norm_sq, Wnorm]; norm_num
  rw [five]
  simp only [coeff, map_mul, h, side_norm hl, nsum, normSq_ofReal, normSq_neg, map_zero, if_true, if_false, show (1:I5) ≠ 0 by decide,
    show (2:I5) ≠ 1 by decide, show (3:I5) ≠ 1 by decide, show (3:I5) ≠ 2 by decide,
    show (4:I5) ≠ 1 by decide, show (4:I5) ≠ 2 by decide, show (4:I5) ≠ 3 by decide,
    show (2:I5) ≠ 0 by decide, show (3:I5) ≠ 0 by decide, show (4:I5) ≠ 0 by decide]
  ring

lemma prodCoeff (l : I5) (a : Modes) :
    ∑ k, coeff l a k * coeff l a (-k) =
      (a 1)^2 - 2*(shape l : ℂ)*(a 3*a 4) := by
  rw [five, neg_zero, show -(1:I5) = 4 by decide, show -(2:I5) = 3 by decide,
    show -(3:I5) = 2 by decide, show -(4:I5) = 1 by decide]
  simp [coeff, show (2:I5) ≠ 1 by decide, show (3:I5) ≠ 1 by decide, show (3:I5) ≠ 2 by decide,
    show (4:I5) ≠ 1 by decide, show (4:I5) ≠ 2 by decide, show (4:I5) ≠ 3 by decide,
    show (2:I5) ≠ 0 by decide, show (3:I5) ≠ 0 by decide, show (4:I5) ≠ 0 by decide]
  linear_combination -2*(shape l : ℂ)*a 3*a 4*invW l


def base (s : ℝ) : ℂ := (s:ℂ)/(W 1-1)
def reg (s : ℝ) (j : I5) := base s * W j
def line (s : ℝ) (a : Modes) (x : ℝ) (j : I5) :=
  reg s j + (x:ℂ) * (base s * wave a j)
/-- One of the two families of five unordered pairs, indexed by step length. -/
def shell (p q : ℝ) (l : I5) (u : Modes) :=
  ∑ j, V p q ‖u (j+l)-u j‖
def energy (p q : ℝ) (u : Modes) := shell p q 1 u + shell p q 2 u

lemma wne : W 1 - 1 ≠ 0 := by
  intro h
  have ht := t_gt
  rw [t, sub_eq_zero.mp h, one_re] at ht
  have he := shapes.2
  rw [t, sub_eq_zero.mp h, one_re] at he
  norm_num at he

lemma lengths {s : ℝ} (hs : 0 < s) :
    ‖base s * (W 1-1)‖ = s ∧ ‖base s * (W 2-1)‖ = t*s := by
  have h : base s * (W 1-1) = (s:ℂ) := div_mul_cancel₀ _ wne
  have hn : ‖1+W 1‖ = t := by
    have he := side_norm (l := 1) (Or.inl rfl)
    rw [normSq_eq_norm_sq, show shape 1 = t from rfl] at he
    exact (sq_eq_sq₀ (norm_nonneg _) tpos.le).mp he
  have he : W 2 - 1 = (W 1-1)*(1+W 1) := by
    rw [show W 2 = W 1 ^ 2 by simpa using W2 1]; ring
  rw [he, ← mul_assoc, h, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_comm s]
  exact ⟨rfl,rfl⟩

lemma line_dist (s x : ℝ) (a : Modes) (l j : I5) :
    ‖line s a x (j+l) - line s a x j‖ =
    ‖base s * (W l-1)‖ * ‖1 + (x:ℂ)*wave (coeff l a) j‖ := by
  have eq : line s a x (j+l) - line s a x j =
      base s * (W l-1) * W j * (1 + (x:ℂ)*wave (coeff l a) j) := by
    unfold line reg
    rw [map_add_eq_mul]
    linear_combination (x:ℂ)*base s*chord a j l
  rw [eq, norm_mul, norm_mul (base s * _), Wnorm, mul_one]

lemma radial_eq (p q s : ℝ) (hs : 0 < s) :
    energy p q (reg s) = 5 * radial p q s := by
  have h (l j : I5) : ‖reg s (j+l)-reg s j‖ = ‖base s*(W l-1)‖ := by
    simpa [line] using line_dist s 0 0 l j
  simp only [energy, shell, h, (lengths hs).1, (lengths hs).2, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul, V, Real.mul_rpow tpos.le hs.le, radial, A]
  push_cast
  ring


lemma sumJet (u : I5 → ℝ → ℝ) (a b : I5 → ℝ) (h : ∀ j, Jet (u j) (a j) (b j)) :
    Jet (fun x => ∑ j, u j x) (∑ j, a j) (∑ j, b j) := by
  simp only [five]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).add (h 4)

def curvature (p q r g : ℝ) (a : Modes) :=
  5/2 * (H p q r * nsum g a + B p q r * rsum g a)

theorem shellJet (p q s r : ℝ) {l : I5} (hl : l = 1 ∨ l = 2)
    (hr : ‖base s * (W l-1)‖ = r) (a : Modes) :
    Jet (fun x => shell p q l (line s a x)) (5*T p q r*(a 1).re)
      (curvature p q r (shape l) a) := by
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  let b := coeff l a
  have hr1 : ∑ j, (wave b j).re = 5*(a 1).re := by
    rw [← Complex.re_sum,firstMoment]
    simp [b,coeff]
  have hr2 : ∑ j, ((wave b j)^2).re = 5*rsum (shape l) a := by
    rw [← Complex.re_sum]
    simp only [sq,productMoment, b,prodCoeff]
    simp [rsum, sq, mul_re, mul_im]
  have hn : ∑ j, normSq (wave b j) = 5*nsum (shape l) a := by
    rw [powerMoment, normCoeff hl]
  simp only [shell, line_dist, hr]
  have h := sumJet _ _ _ (fun j => pairJet p q r hr0 (wave b j))
  rw [← mul_sum, hr1, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hn, hr2] at h
  unfold curvature
  convert h using 1 <;> ring

end Mie


noncomputable section
namespace Mie
open Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

lemma masses {p s : ℝ} (hs : 0 < s) :
    mass p (t*s) = K p s*f p ∧ mass p s = K p s*(1-f p) := by
  have he : K p s*f p = mass p s*t^(-p) := by
    unfold K f
    field_simp [(Apos p).ne']
    ring
  rw [he, mul_sub, he, mul_one]
  unfold K A mass
  rw [Real.mul_rpow tpos.le hs.le]
  constructor <;> ring

lemma factors {p q s : ℝ} (hs : 0 < s) (h : q < p) (hk : K p s = K q s) :
    T p q s = -(K p s*(p-q))*Y p q ∧
    T p q (t*s) = K p s*(p-q)*Y p q ∧
    H p q s = K p s*(p-q)*(1-X p q) ∧
    H p q (t*s) = K p s*(p-q)*X p q := by
  have hy : (p-q)*Y p q = f q-f p := mul_div_cancel₀ _ (sub_pos.mpr h).ne'
  have hp := masses (p := p) hs
  have hq := masses (p := q) hs
  simp only [T,H,hp.1,hp.2,hq.1,hq.2, ← hk,X]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination K p s*hy
  · linear_combination -K p s*hy
  · linear_combination -K p s*q*hy
  · linear_combination K p s*q*hy

def block (p q : ℝ) (a : Modes) :=
  2*(a 1).re^2 + C p q*(normSq (a 2)+normSq (a 3)) + normSq (a 4)
    - 2*M p q*(a 3*a 4).re

lemma combine (a : Modes) (p q k : ℝ) :
    5/2*(k*(1-X p q)*nsum t a + (k*(1-X p q)-2*(-k*Y p q))*rsum t a) +
    5/2*(k*X p q*nsum (1-t) a + (k*X p q-2*(k*Y p q))*rsum (1-t) a)
      = 5/2*k*block p q a := by
  have he : ((a 1)^2).re = 2*(a 1).re^2 - normSq (a 1) := by
    rw [sq,mul_re,normSq_apply]; ring
  simp only [nsum,rsum,he,block,C,M,Z]
  ring

theorem energyJet {p q s : ℝ} (a : Modes) (hs : 0 < s) (h : q < p) (hk : K p s = K q s) :
    Jet (fun x => energy p q (line s a x)) 0 (5/2*(K p s*(p-q))*block p q a) := by
  have j := (shellJet p q s s (Or.inl rfl) (lengths hs).1 a).add
    (shellJet p q s (t*s) (Or.inr rfl) (lengths hs).2 a)
  obtain ⟨h1,h2,h3,h4⟩ := factors hs h hk
  simp only [curvature, B, h1,h2,h3,h4, show shape 1 = t from rfl, shapes.1, combine] at j
  convert j using 1
  ring

def shear (m : ℝ) (a : Modes) : Modes := fun j =>
  if j = 4 then a 4 + (m:ℂ)*conj (a 3) else a j

def shearEquiv (m : ℝ) : Modes ≃ₗ[ℝ] Modes where
  toFun := shear m
  invFun := shear (-m)
  left_inv := by
    intro a; funext j; by_cases h : j = 4 <;>
      simp [shear,h,show (3:I5) ≠ 4 by decide]
  right_inv := by
    intro a; funext j; by_cases h : j = 4 <;>
      simp [shear,h,show (3:I5) ≠ 4 by decide]
  map_add' := by
    intro a b; funext j; by_cases h : j = 4 <;> simp [shear,h]; ring
  map_smul' := by
    intro r a; funext j; by_cases h : j = 4 <;> simp [shear,h,Complex.real_smul]; ring

def diag (p q : ℝ) (a : Modes) :=
  2*(a 1).re^2 + C p q*normSq (a 2) + normSq (a 4) + disc p q * normSq (a 3)

lemma completed (a : Modes) (p q : ℝ) :
    block p q (shear (M p q) a) = diag p q a := by
  simp only [block,diag, shear, if_true, if_neg (show (1:I5) ≠ 4 by decide),
    if_neg (show (2:I5) ≠ 4 by decide), if_neg (show (3:I5) ≠ 4 by decide),
    ← det, normSq_apply, add_re,add_im,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im]
  ring


def dilation (s : ℝ) (hs : 0 < s) : Modes ≃ₗ[ℝ] Modes where
  toFun a j := base s*a j
  invFun a j := a j / base s
  left_inv := by
    have hb : base s ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hs.ne') wne
    intro a; funext j; exact mul_div_cancel_left₀ _ hb
  right_inv := by
    have hb : base s ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hs.ne') wne
    intro a; funext j; exact mul_div_cancel₀ _ hb
  map_add' := by intro a b; funext j; exact mul_add _ _ _
  map_smul' := by intro r a; funext j; simp [Complex.real_smul]; ring

/-- Undo completion of the square, synthesize the wave and scale to physical units. -/
def frame (p q s : ℝ) (hs : 0 < s) : Modes ≃ₗ[ℝ] Modes :=
  (shearEquiv (M p q)).trans (waves.trans (dilation s hs))

lemma frame_line (p q s : ℝ) (hs : 0 < s) (a : Modes) (x : ℝ) :
    reg s + x • frame p q s hs a = line s (shear (M p q) a) x := by
  funext j
  change reg s j + x • (base s * waves (shear (M p q) a) j) = _
  rw [waves_apply, Complex.real_smul]; rfl

/-- Each pair of entries is the real and imaginary diagonal coefficient in one mode. -/
structure Weights where
  r0 : ℝ
  i0 : ℝ
  r1 : ℝ
  i1 : ℝ
  r2 : ℝ
  i2 : ℝ
  r3 : ℝ
  i3 : ℝ
  r4 : ℝ
  i4 : ℝ

def Weights.form (w : Weights) (a : Modes) : ℝ :=
  w.r0*(a 0).re^2 + w.i0*(a 0).im^2 + w.r1*(a 1).re^2 + w.i1*(a 1).im^2 +
  w.r2*(a 2).re^2 + w.i2*(a 2).im^2 + w.r3*(a 3).re^2 + w.i3*(a 3).im^2 +
  w.r4*(a 4).re^2 + w.i4*(a 4).im^2

def Weights.entries (w : Weights) :=
  [w.r0,w.i0,w.r1,w.i1,w.r2,w.i2,w.r3,w.i3,w.r4,w.i4]

def Weights.inertia (w : Weights) : ℕ × ℕ × ℕ :=
  (w.entries.countP (fun x => decide (0 < x)), w.entries.countP (fun x => decide (x < 0)),
   w.entries.countP (fun x => decide (x = 0)))

def weights (p q : ℝ) : Weights :=
  ⟨0,0,2,0,C p q,C p q,disc p q,disc p q,1,1⟩

lemma weights_form (a : Modes) (p q : ℝ) : (weights p q).form a = diag p q a := by
  simp [Weights.form,weights,diag,normSq_apply]
  ring

def region (p q : ℝ) : ℕ × ℕ × ℕ :=
  if 0 < disc p q then (7,0,3) else if disc p q = 0 then (5,0,5) else (5,2,3)

lemma count {p q : ℝ} (hq : 0 < q) (h : q < p) :
    (weights p q).inertia = region p q := by
  have hc := (signs hq h).1
  rcases lt_trichotomy 0 (disc p q) with hd | hd | hd
  · norm_num [Weights.inertia,Weights.entries,weights,region,List.countP_cons,
      hc,hc.ne',not_lt.mpr hc.le,hd,hd.ne',not_lt.mpr hd.le]
  · norm_num [Weights.inertia,Weights.entries,weights,region,List.countP_cons,
      hc,hc.ne',not_lt.mpr hc.le,←hd]
  · norm_num [Weights.inertia,Weights.entries,weights,region,List.countP_cons,
      hc,hc.ne',not_lt.mpr hc.le,hd,hd.ne,not_lt.mpr hd.le]


/-- A full congruence certificate: the frame is an invertible real linear map,
and the multiplier is positive. Derivatives are taken on actual straight lines. -/
theorem classification {p q : ℝ} (hq : 0 < q) (h : q < p) :
    let s := scale p q
    (∀ r : ℝ, 0 < r → r ≠ s → energy p q (reg s) < energy p q (reg r)) ∧
    (weights p q).inertia = region p q ∧ 0 < C p q ∧ 0 < M p q ∧
    ∃ hs : 0 < s, 0 < 5/2*(K p s*(p-q)) ∧ ∀ a : Modes,
      let path := fun x : ℝ => energy p q (reg s + x • frame p q s hs a)
      HasDerivAt path 0 0 ∧
      HasDerivAt (deriv path) (5/2*(K p s*(p-q))*(weights p q).form a) 0 := by
  obtain ⟨hs,hk,hm⟩ := scale_spec hq h
  refine ⟨?_,count hq h,(signs hq h).1,(signs hq h).2,hs,
    mul_pos (by norm_num) (mul_pos (Kpos (hq.trans h) hs) (sub_pos.mpr h)),?_⟩
  · intro r hr hn
    rw [radial_eq p q _ hs, radial_eq p q _ hr]
    exact mul_lt_mul_of_pos_left (hm r hr hn) (by norm_num)
  intro a
  have he := energyJet (shear (M p q) a) hs h hk
  rw [completed, ← weights_form] at he
  simp only [frame_line]
  exact he.derivatives

#print axioms Mie.classification
end Mie

namespace Mie
open Complex
open scoped ComplexConjugate

def soft (u : ℂ) : Modes := fun j => if j = 3 then u else 0

theorem mode_formula {p q s : ℝ} (hs : 0 < s) (u : ℂ) (j : I5) :
    frame p q s hs (soft u) j =
    base s * W j * (W (2*j)*u + W (-(2*j))*(M p q:ℂ)*conj u) := by
  change base s * waves (shear (M p q) (soft u)) j = _
  have h3 : W (3*j) = W j * W (2*j) := by
    rw [← AddChar.map_add_eq_mul, show j+2*j=3*j by ring]
  have h4 : W (4*j) = W j * W (-(2*j)) := by
    rw [← AddChar.map_add_eq_mul, show (4:I5) = -1 by decide, show -1*j=j + -(2*j) by ring]
  rw [waves_apply, wave, five]
  simp only [shear,soft,h3,h4, if_true, if_neg (show (0:I5) ≠ 4 by decide),
    if_neg (show (1:I5) ≠ 4 by decide), if_neg (show (2:I5) ≠ 4 by decide),
    if_neg (show (3:I5) ≠ 4 by decide), if_neg (show (4:I5) ≠ 3 by decide),
    if_neg (show (0:I5) ≠ 3 by decide), if_neg (show (1:I5) ≠ 3 by decide),
    if_neg (show (2:I5) ≠ 3 by decide)]
  ring

def second (p q s : ℝ) (v : Modes) :=
  deriv (deriv (fun x : ℝ => energy p q (reg s + x • v))) 0

/-- At the transition the whole co-rotating harmonic is in the radical.
On the negative side it is a negative definite plane. -/
theorem soft_mode {p q : ℝ} (hq : 0 < q) (h : q < p) :
    let s := scale p q
    ∃ hs : 0 < s, ∀ u : ℂ,
      (disc p q = 0 → ∀ v : Modes,
        second p q s (v + frame p q s hs (soft u)) = second p q s v) ∧
      (disc p q < 0 → u ≠ 0 → second p q s (frame p q s hs (soft u)) < 0) := by
  obtain ⟨_,_,_,_,hs,hk,hf⟩ := classification hq h
  refine ⟨hs, fun u => ?_⟩
  have he (a : Modes) : second p q (scale p q) (frame p q _ hs a) =
      5/2*(K p (scale p q)*(p-q))*diag p q a := by
    rw [← weights_form]
    exact (hf a).2.deriv
  have h1 : (1:I5) ≠ 3 := by decide
  have h2 : (2:I5) ≠ 3 := by decide
  have h4 : (4:I5) ≠ 3 := by decide
  constructor
  · intro hd v
    obtain ⟨a,rfl⟩ := (frame p q _ hs).surjective v
    rw [← map_add, he, he]
    simp [diag,soft,h1,h2,h4,hd]
  · intro hd hu
    rw [he]
    apply mul_neg_of_pos_of_neg hk
    simpa [diag,soft,h1,h2,h4] using mul_neg_of_neg_of_pos hd (Complex.normSq_pos.mpr hu)

#print axioms Mie.mode_formula
#print axioms Mie.soft_mode
end Mie
