import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.FunProp

/-! # Endpoint damping on a fixed-end trimer

The scalar pencil uses squared contrast t. The spectrum is represented by
its maximal real part. The quartic generates a finite set of positive
parameters where a root lies on the unperturbed spectral boundary.
The final theorem uses the original feasible contrast d.
-/

noncomputable section
open Polynomial Filter Topology
open scoped ComplexConjugate
namespace Trimer

def A (a : ℝ) (z : ℂ) := z^2 + a*z + 2
def Q (b : ℝ) (z : ℂ) := z^2 * A b z
def P (a b t : ℝ) (z : ℂ) :=
  A a z * (A a z * A b z - 2) - t * Q b z

theorem pencil (a b d : ℝ) (z : ℂ) :
    A (a+d) z * (A b z * A (a-d) z - 1) - A (a-d) z = P a b (d^2) z := by
  unfold P Q A
  push_cast
  ring

def quad (a : ℝ) : ℂ[X] := X^2 + C (a : ℂ)*X + 2
def poly (a b t : ℝ) : ℂ[X] :=
  quad a * (quad a * quad b - 2) - C (t : ℂ) * (X^2 * quad b)

variable (a b t : ℝ)
@[simp] theorem value (z : ℂ) : (poly a b t).eval z = P a b t z := by
  simp [poly, quad, P, Q, A]
theorem mon : (poly a b t).Monic := by
  unfold poly quad
  monicity!
theorem deg : (poly a b t).natDegree = 6 := by
  unfold poly quad
  compute_degree!
theorem splitC (p : ℂ[X]) : p.Splits (RingHom.id ℂ) := by
  exact IsAlgClosed.splits_codomain p
theorem count : (poly a b t).roots.card = 6 := by
  simpa [deg] using (natDegree_eq_card_roots (splitC (poly a b t))).symm
theorem root (z : ℂ) : z ∈ (poly a b t).roots ↔ P a b t z = 0 := by
  rw [mem_roots (mon a b t).ne_zero, IsRoot.def, value]

theorem rightmost : ∃ s : ℝ, (∃ z, P a b t z = 0 ∧ z.re = s) ∧
    ∀ z, P a b t z = 0 → z.re ≤ s := by
  classical
  have h : (poly a b t).roots.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < (poly a b t).roots.card by rw [count]; decide)
    exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image _ Complex.re h
  simp only [Multiset.mem_toFinset, root] at hx hm
  exact ⟨_, ⟨x,hx,rfl⟩, hm⟩
def alpha := (rightmost a b t).choose
theorem attains : ∃ z, P a b t z = 0 ∧ z.re = alpha a b t :=
  (rightmost a b t).choose_spec.1
theorem upper (z : ℂ) (hz : P a b t z = 0) : z.re ≤ alpha a b t :=
  (rightmost a b t).choose_spec.2 z hz

theorem product_bound (z : ℂ) (r : ℝ) (hr : 0 < r) (l : Multiset ℂ)
    (hl : ∀ w ∈ l, r ≤ ‖z-w‖) :
    r ^ l.card ≤ ‖(l.map fun w => z-w).prod‖ := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (hl x (by simp)) (ih fun w hw => hl w (Multiset.mem_cons_of_mem hw))
      (pow_nonneg hr.le _) (norm_nonneg _)

theorem gap (z : ℂ) {r : ℝ} (hr : 0 < r) (hz : alpha a b t + r ≤ z.re) :
    r^6 ≤ ‖P a b t z‖ := by
  rw [← value, eval_eq_prod_roots_sub_of_monic_of_splits_id (mon a b t) (splitC _),
      ← count a b t]
  apply product_bound z r hr
  intro w hw
  have h := upper a b t w ((root a b t w).mp hw)
  apply le_trans _ (Complex.re_le_norm (z-w))
  rw [Complex.sub_re]
  linarith

theorem cBound : Continuous (fun t => ((poly a b t).cauchyBound : ℝ)) := by
  simp only [cauchyBound, deg, (mon a b _).leadingCoeff, nnnorm_one, div_one,
    NNReal.coe_add, NNReal.coe_one]
  apply Continuous.add _ continuous_const
  apply Continuous.comp (show Continuous (fun x : NNReal => (x : ℝ)) from NNReal.continuous_coe)
  apply Continuous.finset_sup_apply (f := fun (i : ℕ) (t : ℝ) => ‖(poly a b t).coeff i‖₊)
  intro i _
  simp only [poly, coeff_sub, coeff_C_mul]
  fun_prop

theorem alpha_cont : Continuous (alpha a b) := by
  rw [continuous_iff_continuousAt]
  intro u
  let R : ℝ := (poly a b u).cauchyBound + (1 : ℝ)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨x, _, hx⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    (show Continuous (fun z => ‖Q b z‖) by unfold Q A; fun_prop).continuousOn
  have bd (v : ℝ) (hv : ((poly a b v).cauchyBound : ℝ) < R)
      (z : ℂ) (hz : P a b v z = 0) : ‖Q b z‖ ≤ ‖Q b x‖ := by
    have hz' : (poly a b v).IsRoot z := by rwa [IsRoot.def, value]
    have hh := hz'.norm_lt_cauchyBound (mon a b v).ne_zero
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (show ‖z‖ ≤ ((poly a b v).cauchyBound : ℝ) from hh.le) hv.le
  have hu : ((poly a b u).cauchyBound : ℝ) < R := by unfold R; linarith
  rw [Metric.continuousAt_iff']
  intro r hr
  have ev : ∀ᶠ v : ℝ in 𝓝 u, |v-u| * ‖Q b x‖ < r^6 :=
    (show Continuous (fun v : ℝ => |v-u| * ‖Q b x‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using pow_pos hr 6))
  filter_upwards [ev, (cBound a b).continuousAt.eventually (gt_mem_nhds hu)] with v hv hv'
  have cmp (i j : ℝ) (hi : ((poly a b i).cauchyBound : ℝ) < R)
      (hij : |i-j| * ‖Q b x‖ < r^6) : alpha a b i < alpha a b j + r := by
    by_contra! hn
    obtain ⟨z, hz, he⟩ := attains a b i
    have hg := gap a b j z hr (by rw [he]; exact hn)
    have eq : P a b j z = ((i-j : ℝ) : ℂ) * Q b z := by
      push_cast
      unfold P at hz ⊢
      linear_combination hz
    rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hg
    exact (not_lt_of_ge (hg.trans (mul_le_mul_of_nonneg_left (bd i hi z hz)
      (abs_nonneg _)))) hij
  rw [Real.dist_eq, abs_lt]
  have h1 := cmp v u hv' hv
  rw [abs_sub_comm] at hv
  have h2 := cmp u v hu hv
  constructor <;> linarith

/-- Elimination polynomial, evaluated at the squared modulus. -/
def F (a b s : ℝ) (u : ℂ) :=
  (((s:ℂ)+a)*u^2-2*a*u-2*s) *
   (u^2+(2*(b:ℂ)*s+(b:ℂ)^2-4)*u+8*(s:ℂ)^2+4*b*s+4) +
   ((a:ℂ)-b)*u*(4*(s:ℂ)^2-u+2*b*s+2)
def fp (a b s : ℝ) : ℂ[X] :=
  (C ((s:ℂ)+a)*X^2-C (2*(a:ℂ))*X-C (2*(s:ℂ))) *
  (X^2+C (2*(b:ℂ)*s+(b:ℂ)^2-4)*X+C (8*(s:ℂ)^2+4*b*s+4)) +
  C ((a:ℂ)-b)*X*(C (4*(s:ℂ)^2)-X+C (2*(b:ℂ)*s)+2)

theorem fp_eval (s : ℝ) (u : ℂ) : (fp a b s).eval u = F a b s u := by
  simp [fp, F, add_assoc]
theorem fp_deg (s : ℝ) (h : (s:ℂ)+a ≠ 0) : (fp a b s).natDegree = 4 := by
  unfold fp
  have h' : s+a ≠ 0 := fun e => h (by exact_mod_cast e)
  compute_degree!
set_option maxHeartbeats 800000 in
theorem elim (s : ℝ) (z w : ℂ) (hw : w = 2*s-z) :
    P a b 0 z * Q b w - P a b 0 w * Q b z =
    2*(z-w)*F a b s (z*w) := by
  subst w
  unfold P Q A F
  push_cast
  ring

theorem baseline (a b : ℝ) : -a / 2 ≤ alpha a b 0 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((a:ℂ)^2/4 - 2) (n := 2) (by decide)
  have h₁ : A a (-(a:ℂ)/2+w) = 0 := by unfold A; linear_combination hw
  have h₂ : A a (-(a:ℂ)/2-w) = 0 := by unfold A; linear_combination hw
  have u := upper a b 0 _ (show P a b 0 (-(a:ℂ)/2+w) = 0 by simp [P,h₁])
  have v := upper a b 0 _ (show P a b 0 (-(a:ℂ)/2-w) = 0 by simp [P,h₂])
  simp [Complex.div_re] at u v
  linarith

/-- Shifted quartic for uniform damping at zero contrast. -/
def G (a t : ℝ) : ℂ[X] :=
  X^4 + C ((4-a^2/2-t : ℝ) : ℂ)*X^2 + C ((a*t : ℝ) : ℂ)*X +
    C (((2-a^2/4)^2-2-t*a^2/4 : ℝ) : ℂ)

theorem Gval (a t : ℝ) (z : ℂ) :
    P a a t (z-a/2) = A a (z-a/2) * (G a t).eval z := by
  simp [P,A,Q,G]
  ring

lemma reSum (l : Multiset ℂ) (h : ∀ z ∈ l, z.re ≤ 0) :
    l.sum.re ≤ 0 ∧ (l.sum.re = 0 → ∀ z ∈ l, z.re = 0) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    have hx := h x (by simp)
    obtain ⟨hl,he⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.sum_cons, Complex.add_re]
    refine ⟨add_nonpos hx hl, fun e z hz => ?_⟩
    rcases Multiset.mem_cons.mp hz with rfl | hz'
    · linarith
    · exact he (by linarith) z hz'

lemma zero_prod (l : Multiset ℂ) (h : ∀ z ∈ l, z = 0) (x : ℂ) :
    (l.map fun z => x-z).prod = x ^ l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons z l ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)), h z (by simp), sub_zero]

theorem uniform_worse (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    -a / 2 < alpha a a t := by
  by_contra! hn
  have hm : (G a t).Monic := by unfold G; monicity!
  have hd : (G a t).natDegree = 4 := by unfold G; compute_degree!
  have hs : (G a t).roots.sum = 0 := by
    have e := sum_roots_eq_nextCoeff_of_monic_of_split hm (splitC _)
    have h0 : (G a t).nextCoeff = 0 := by
      rw [nextCoeff, hd]
      simp only [G, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      norm_num
    rwa [h0, eq_comm, neg_eq_zero] at e
  have left (z : ℂ) (hz : z ∈ (G a t).roots) : z.re ≤ 0 := by
    have h := (mem_roots hm.ne_zero).mp hz
    rw [IsRoot.def] at h
    have hh := (upper a a t (z-a/2) (by rw [Gval, h, mul_zero])).trans hn
    simp [Complex.div_re] at hh
    linarith
  have zero (z : ℂ) (hz : z ∈ (G a t).roots) : z = 0 := by
    have hr := (reSum _ left).2 (by rw [hs]; rfl) z hz
    have h := (mem_roots hm.ne_zero).mp hz
    rw [IsRoot.def] at h
    have hi := congrArg Complex.im h
    simp [G, pow_succ, Complex.mul_re, Complex.mul_im, hr] at hi
    apply Complex.ext hr
    change z.im = 0
    simpa [mul_eq_zero, ha.ne', ht.ne'] using hi
  have cnt : (G a t).roots.card = 4 := by
    simpa [hd] using (natDegree_eq_card_roots (splitC (G a t))).symm
  have e (x : ℂ) : (G a t).eval x = x^4 := by
    rw [eval_eq_prod_roots_sub_of_monic_of_splits_id hm (splitC _), zero_prod _ zero,
      cnt]
  have eq := (e 1).trans (show (1:ℂ)^4 = (-1:ℂ)^4 by norm_num)
  have h := eq.trans (e (-1)).symm
  simp [G] at h
  have bad : (a:ℂ)*t = 0 := by linear_combination h / 2
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr ht.ne')) bad

def Common (a b : ℝ) : Prop :=
  ∃ z : ℂ, P a b 0 z = 0 ∧ z.re = alpha a b 0 ∧ Q b z = 0

theorem common_worse {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) (hc : Common a b) :
    alpha a b 0 < alpha a b t := by
  obtain ⟨z,hz,he,hq⟩ := hc
  have nz : z ≠ 0 := by
    rintro rfl
    norm_num [P,A,Q] at hz
  have hb : A b z = 0 := (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ nz)
  have hA : A a z = 0 := by simpa [P,hb] using hz
  have hab : a = b := by
    have e : ((a:ℂ)-b)*z = 0 := by unfold A at hA hb; linear_combination hA - hb
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nz))
  subst b
  by_cases hi : z.im = 0
  · have ez : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have e : z.re^2+a*z.re+2 = 0 := by
      apply Complex.ofReal_injective
      push_cast
      rw [ez]
      exact hA
    have neg : z.re < 0 := by
      apply lt_of_not_ge
      intro hp
      have hm := mul_nonneg ha.le hp
      nlinarith
    let f := fun x : ℝ => (x^2+a*x+2)^2-2
    obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo neg.le
      (show Continuous f by unfold f; fun_prop).continuousOn
      (show (0:ℝ) ∈ Set.Ioo (f z.re) (f 0) by unfold f; rw [e]; norm_num)
    have hy0 : A a y * A a y - 2 = 0 := by
      unfold f at hy'
      unfold A
      rw [← sq]
      exact_mod_cast hy'
    have hu := upper a a 0 y (by simp [P,hy0])
    rw [Complex.ofReal_re, ← he] at hu
    exact (not_lt_of_ge hu hy.1).elim
  · have h := congrArg Complex.im hA
    simp [A, sq, Complex.mul_im] at h
    have e : (2*z.re+a)*z.im = 0 := by linear_combination h
    have := (mul_eq_zero.mp e).resolve_right hi
    linarith [uniform_worse a t ha ht]

open scoped Classical

/-- Candidates before reality and gain checks. -/
def slots (a b s : ℝ) : Finset ℂ :=
  insert ((s:ℂ)^2) (fp a b s).roots.toFinset
def liftZ (s : ℝ) (u : ℂ) : ℂ := ⟨s, Real.sqrt (u.re - s^2)⟩
def gain (a b : ℝ) (z : ℂ) := (P a b 0 z / Q b z).re
def values (a b s : ℝ) : Finset ℝ :=
  (((slots a b s).image (liftZ s)).filter
    (fun z => Q b z ≠ 0 ∧ P a b (gain a b z) z = 0)).image (gain a b)
def cuts (a b : ℝ) := (values a b (alpha a b 0)).filter (fun t => 0 < t)
def Cross (a b s t : ℝ) := ∃ z : ℂ, P a b t z = 0 ∧ z.re = s

variable {a b s t : ℝ}

theorem reflected {z : ℂ} (hz : P a b t z = 0) : P a b t (conj z) = 0 := by
  have h := congrArg (fun w : ℂ => conj w) hz
  simpa [P,A,Q, map_ofNat] using h
theorem upper_half (hc : Cross a b s t) :
    ∃ z : ℂ, P a b t z = 0 ∧ z.re = s ∧ 0 ≤ z.im := by
  obtain ⟨z,hz,he⟩ := hc
  rcases le_total 0 z.im with h|h
  · exact ⟨z,hz,he,h⟩
  · exact ⟨conj z, reflected hz, he, by simpa using h⟩

theorem at_gain {z : ℂ} (hz : P a b t z = 0) : P a b 0 z = t * Q b z := by
  simpa [P] using (sub_eq_zero.mp hz : A a z * (A a z * A b z - 2) = t * Q b z)

theorem in_slots (hh : (s:ℂ)+a ≠ 0) {z : ℂ} (hz : P a b t z = 0)
    (he : z.re = s) : z * conj z ∈ slots a b s := by
  have eq : conj z = 2*(s:ℂ)-z := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    linarith
  rw [slots, Finset.mem_insert]
  by_cases hi : z = conj z
  · left
    have e : z = s := by
      apply Complex.ext
      · exact he
      · exact Complex.conj_eq_iff_im.mp hi.symm
    rw [← hi,e,sq]
  right
  have hn : fp a b s ≠ 0 := by
    intro h
    have := fp_deg a b s hh
    simp [h] at this
  rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, fp_eval]
  have h := elim a b s z (conj z) eq
  rw [at_gain hz, at_gain (reflected hz)] at h
  apply (mul_eq_zero.mp (show 2*(z-conj z)*F a b s (z*conj z) = 0 by
    rw [← h]; ring)).resolve_left
  exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hi)

theorem positive_lead (ha : 0 < a) (b : ℝ) : (alpha a b 0 : ℂ)+a ≠ 0 := by
  have h : alpha a b 0 + a ≠ 0 := by linarith [baseline a b]
  exact_mod_cast h

theorem values_iff (ha : 0 < a) (hn : ¬Common a b) :
    t ∈ values a b (alpha a b 0) ↔ Cross a b (alpha a b 0) t := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hm,_,hp⟩ := Finset.mem_filter.mp hz
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨_,hp,rfl⟩
  intro h
  obtain ⟨z,hz,he,hi⟩ := upper_half h
  have hq : Q b z ≠ 0 := by
    intro q
    exact hn ⟨z,by rw [at_gain hz,q,mul_zero],he,q⟩
  have hg : gain a b z = t := by
    rw [gain, at_gain hz,mul_div_cancel_right₀ _ hq, Complex.ofReal_re]
  refine Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨?_,hq,by rwa [hg]⟩,hg⟩
  refine Finset.mem_image.mpr ⟨z * conj z,in_slots (positive_lead ha b) hz he,?_⟩
  apply Complex.ext
  · exact he.symm
  · change Real.sqrt ((z*conj z).re - (alpha a b 0)^2) = z.im
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,← he,
      show z.re * z.re - z.im * -z.im - z.re^2 = z.im^2 by ring,
      Real.sqrt_sq hi]

theorem cuts_iff (ha : 0 < a) (hn : ¬Common a b) :
    t ∈ cuts a b ↔ Cross a b (alpha a b 0) t ∧ 0 < t := by
  rw [cuts, Finset.mem_filter, values_iff ha hn]

theorem four (ha : 0 < a) (hn : ¬Common a b) : (cuts a b).card ≤ 4 := by
  let s := alpha a b 0
  have hv : (values a b s).card ≤ 5 := by
    have h := card_roots' (fp a b s)
    rw [fp_deg a b s (positive_lead ha b)] at h
    have hs : (slots a b s).card ≤ 5 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans h) 1)
    unfold values
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (Finset.card_image_le.trans hs))
  have hz : (0:ℝ) ∈ values a b s := (values_iff ha hn).mpr (attains a b 0)
  have hsub : cuts a b ⊆ (values a b s).erase 0 := by
    intro i hi
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨hp.ne', hm⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hz] at h
  omega

open scoped Classical

/-- Right endpoint of the first test interval in the squared contrast. -/
def window (a b : ℝ) : ℝ :=
  (insert (a^2) (cuts a b)).min' (Finset.insert_nonempty _ _)

def FavoursSymmetry (a b : ℝ) : Prop :=
  Common a b ∨ alpha a b 0 < alpha a b (window a b / 2)

def Optimal (a b : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 ≤ d → d ≤ a → d < ε →
    alpha a b 0 ≤ alpha a b (d^2)

variable {a b : ℝ}
theorem window_bounds (ha : 0 < a) (b : ℝ) :
    0 < window a b ∧ window a b ≤ a^2 ∧ ∀ t ∈ cuts a b, window a b ≤ t := by
  have hm : window a b ∈ insert (a^2) (cuts a b) := Finset.min'_mem _ _
  refine ⟨?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun t ht => Finset.min'_le _ _ (Finset.mem_insert_of_mem ht)⟩
  rcases Finset.mem_insert.mp hm with h|h
  · rw [h]; positivity
  · exact (Finset.mem_filter.mp h).2

theorem interval {l r : ℝ} (ha : 0 < a) (hn : ¬Common a b) (hl : 0 ≤ l)
    (free : ∀ t ∈ Set.Ioo l r, t ∉ cuts a b)
    {x y : ℝ} (hx : x ∈ Set.Ioo l r) (hy : y ∈ Set.Ioo l r)
    (order : alpha a b 0 ≤ alpha a b x) : alpha a b 0 < alpha a b y := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := isPreconnected_Ioo.intermediate_value hy hx
    (alpha_cont a b).continuousOn (show alpha a b 0 ∈ Set.Icc (alpha a b y) (alpha a b x)
      from ⟨h,order⟩)
  apply free t ht
  apply (cuts_iff ha hn).mpr
  obtain ⟨z,hz,he'⟩ := attains a b t
  exact ⟨⟨z,hz,he'.trans he⟩,hl.trans_lt ht.1⟩

theorem classify (ha : 0 < a) {t : ℝ} (ht : 0 < t) (ht' : t < window a b) :
    (FavoursSymmetry a b → alpha a b 0 < alpha a b t) ∧
    (¬FavoursSymmetry a b → alpha a b t < alpha a b 0) := by
  by_cases hc : Common a b
  · exact ⟨fun _ => common_worse ha ht hc, fun h => (h (Or.inl hc)).elim⟩
  have free : ∀ u ∈ Set.Ioo 0 (window a b), u ∉ cuts a b :=
    fun u hu hm => not_lt_of_ge ((window_bounds ha b).2.2 u hm) hu.2
  have hm : window a b / 2 ∈ Set.Ioo 0 (window a b) :=
    ⟨by linarith, by linarith⟩
  have h : t ∈ Set.Ioo 0 (window a b) := ⟨ht,ht'⟩
  refine ⟨fun hf => interval ha hc le_rfl free hm h (hf.resolve_left hc).le, ?_⟩
  intro hn
  exact lt_of_not_ge (fun ho => hn (Or.inr (interval ha hc le_rfl free h hm ho)))

theorem direction (ha : 0 < a) {d : ℝ} (hd : 0 < d) (h : d < Real.sqrt (window a b)) :
    d ≤ a ∧ (alpha a b ((-d)^2) = alpha a b (d^2)) ∧
    (FavoursSymmetry a b → alpha a b 0 < alpha a b (d^2)) ∧
    (¬FavoursSymmetry a b → alpha a b (d^2) < alpha a b 0) := by
  have ht : d^2 < window a b := (Real.lt_sqrt hd.le).mp h
  have hm := (window_bounds ha b).2.1
  exact ⟨by nlinarith, by rw [neg_sq], classify ha (by positivity) ht⟩

theorem main (ha : 0 ≤ a) (b : ℝ) : Optimal a b ↔ a = 0 ∨ FavoursSymmetry a b := by
  rcases ha.eq_or_lt with h|h
  · subst a
    refine ⟨fun _ => Or.inl rfl, fun _ => ⟨1,one_pos,?_⟩⟩
    intro d hd hd' _
    simp [le_antisymm hd' hd]
  have hp := Real.sqrt_pos.mpr (window_bounds h b).1
  constructor
  · rintro ⟨ε,hε,he⟩
    by_contra! hn
    obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hε hp)
    obtain ⟨de,ds⟩ := lt_min_iff.mp hd'
    obtain ⟨da,_,_,hw⟩ := direction h hd ds
    exact (not_lt_of_ge (he d hd.le da de)) (hw hn.2)
  · intro cond
    refine ⟨_,hp,fun d hd _ ds => ?_⟩
    rcases hd.eq_or_lt with he|he
    · simp [← he]
    exact ((direction h he ds).2.2.1 (cond.resolve_left h.ne')).le
end Trimer

#print axioms Trimer.pencil
#print axioms Trimer.alpha_cont
#print axioms Trimer.elim
#print axioms Trimer.common_worse
#print axioms Trimer.cuts_iff
#print axioms Trimer.four
#print axioms Trimer.window_bounds
#print axioms Trimer.interval
#print axioms Trimer.classify
#print axioms Trimer.direction
#print axioms Trimer.main

