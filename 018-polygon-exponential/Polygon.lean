import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Polygon
open Real Finset Polynomial
set_option maxHeartbeats 600000

/-! The angular interpolation argument. Jet n f records positivity of the
n-th derivative on the projection interval, with lower derivatives supplied
recursively. The nodes lie in the closed unit interval in absolute value. -/

def gap (r x : ℝ) := 1+r^2-2*r*x
def D (r x : ℝ) := √(gap r x)
def W (k r x : ℝ) := exp (-k * D r x) / D r x

theorem gap_pos {r x : ℝ} (hr : 0 < r) (hr1 : r < 1) (hx : x ≤ 1) :
    0 < gap r x := by
  unfold gap
  nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

def Jet : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x ≤ 1, 0 < f x
  | n+1, f => ∃ g, (∀ x ≤ 1, HasDerivAt f (g x) x) ∧ Jet n g

theorem Jet.add {n : ℕ} {f g : ℝ → ℝ} (hf : Jet n f) (hg : Jet n g) :
    Jet n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    rw [Jet] at *
    exact fun x hx => add_pos (hf x hx) (hg x hx)
  | succ n ih =>
    rw [Jet] at *
    obtain ⟨u,hu,hu'⟩ := hf
    obtain ⟨v,hv,hv'⟩ := hg
    exact ⟨_, fun x hx => (hu x hx).add (hv x hx), ih hu' hv'⟩

theorem Jet.scale {n : ℕ} {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hf : Jet n f) :
    Jet n (fun x => a * f x) := by
  induction n generalizing f with
  | zero =>
    rw [Jet] at *
    exact fun x hx => mul_pos ha (hf x hx)
  | succ n ih =>
    rw [Jet] at *
    obtain ⟨u,hu,hu'⟩ := hf
    exact ⟨_, fun x hx => (hu x hx).const_mul a, ih hu'⟩

def powerW (k r : ℝ) (m : ℕ) (x : ℝ) := exp (-k * D r x) / D r x ^ m

theorem powerW_jet {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hr1 : r < 1)
    (n m : ℕ) : Jet n (powerW k r (m+1)) := by
  induction n generalizing m with
  | zero =>
    rw [Jet]
    intro x hx
    exact div_pos (exp_pos _) (pow_pos (sqrt_pos.mpr (gap_pos hr hr1 hx)) _)
  | succ n ih =>
    rw [Jet]
    refine ⟨_, ?_, Jet.add (Jet.scale (mul_pos hk hr) (ih (m+1)))
      (Jet.scale (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m) : (0:ℝ) < _) hr) (ih (m+2)))⟩
    intro x hx
    have h := gap_pos hr hr1 hx
    have hd : 0 < D r x := sqrt_pos.mpr h
    have hd' : HasDerivAt (D r) (-r / D r x) x := by
      have dg : HasDerivAt (gap r) (0 - 2*r*1) x :=
        (hasDerivAt_const x (1+r^2)).sub ((hasDerivAt_id' x).const_mul (2*r))
      convert dg.sqrt h.ne' using 1
      unfold D
      ring
    unfold powerW
    convert (((hd'.const_mul (-k)).exp).div (hd'.pow (m+1))
      (pow_ne_zero _ hd.ne')) using 1
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring



theorem Jet.bound {n : ℕ} {f : ℝ → ℝ} (hf : Jet n f) (p : ℝ[X])
    (hp : p.degree < (n : WithBot ℕ)) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ≤ 1 ∧ f x = p.eval x) : s.card ≤ n := by
  classical
  induction n generalizing f p s with
  | zero =>
    rw [degree_lt_iff_coeff_zero] at hp
    have h0 : p = 0 := by
      ext i
      simpa using hp i (Nat.zero_le _)
    rw [Jet] at hf
    have : s = ∅ := by
      ext x
      simp
      intro hx
      have h := (hs x hx).2
      rw [h0, eval_zero] at h
      exact (hf x (hs x hx).1).ne' h
    simp [this]
  | succ n ih =>
    rw [Jet] at hf
    obtain ⟨g,hg,hg'⟩ := hf
    have dp : p.derivative.degree < (n : WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero] at hp ⊢
      intro m hm
      rw [coeff_derivative, hp _ (by omega), zero_mul]
    have ex (x y : ℝ) : ∃ z : ℝ, x ∈ s → y ∈ s → x < y →
        x < z ∧ z < y ∧ g z = p.derivative.eval z := by
      by_cases e : x ∈ s ∧ y ∈ s ∧ x < y
      · obtain ⟨a,b,c⟩ := e
        have hd (w : ℝ) (hw : w ≤ 1) :
            HasDerivAt (fun t => f t - p.eval t) (g w - p.derivative.eval w) w :=
          (hg w hw).sub (p.hasDerivAt w)
        obtain ⟨z,hz,h⟩ := exists_deriv_eq_zero (f := fun t => f t - p.eval t) c
          (fun w hw => (hd w (hw.2.trans (hs y b).1)).continuousAt.continuousWithinAt)
          (by simp [(hs x a).2, (hs y b).2])
        exact ⟨z,fun _ _ _ => ⟨hz.1,hz.2,sub_eq_zero.mp
          ((hd z (hz.2.le.trans (hs y b).1)).deriv.symm.trans h)⟩⟩
      · exact ⟨0,fun a b c => (e ⟨a,b,c⟩).elim⟩
    choose u hu using ex
    let t := ((s ×ˢ s).image (fun q => u q.1 q.2)).filter
      (fun z => z ≤ 1 ∧ g z = p.derivative.eval z)
    have lb : s.card ≤ (t \ s).card + 1 := by
      apply card_le_diff_of_interleaved
      intro x hx y hy hxy _
      obtain ⟨a,b,c⟩ := hu x y hx hy hxy
      refine ⟨u x y,mem_filter.mpr ⟨?_,b.le.trans (hs y hy).1,c⟩,a,b⟩
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    exact lb.trans (Nat.add_le_add_right ((card_mono sdiff_subset).trans
      (ih hg' p.derivative dp t (fun _ hz => (mem_filter.mp hz).2))) 1)

theorem Jet.weighted {f : ℝ → ℝ} {n : ℕ} (hn : 3 ≤ n) (hf : Jet (n-1) f)
    (x w : ℕ → ℝ) (hx : Set.InjOn x (range n)) (hb : ∀ i, x i ≤ 1)
    (hw : w 0 ≠ 0)
    (hm : ∀ m : ℕ, m+1 < n → ∑ i ∈ range n, w i * x i ^ m = 0) :
    ∑ i ∈ range n, w i * f (x i) ≠ 0 := by
  classical
  intro he
  let s := (range n).erase 0
  have hz : 0 ∈ range n := mem_range.mpr (by omega)
  have hi : Set.InjOn x s := hx.mono (fun _ h => (mem_erase.mp h).2)
  let p := Lagrange.interpolate s x (fun i => f (x i))
  have hp : p.degree < ((n-1 : ℕ) : WithBot ℕ) := by
    simpa only [s, card_erase_of_mem hz, card_range] using
      Lagrange.degree_interpolate_lt (fun i => f (x i)) hi
  have hval (i : ℕ) (h : i ∈ s) : p.eval (x i) = f (x i) :=
    Lagrange.eval_interpolate_at_node _ hi h
  have hd : p.natDegree < n-1 := by
    by_cases h : p = 0
    · rw [h,natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt h).mpr hp
  have hsum : ∑ i ∈ range n, w i * p.eval (x i) = 0 := by
    simp_rw [eval_eq_sum_range' hd, Finset.mul_sum, mul_left_comm (w _) (p.coeff _)]
    rw [sum_comm]
    exact sum_eq_zero fun m h => by
      rw [← Finset.mul_sum, hm m (by have := mem_range.mp h; omega), mul_zero]
  have h0 : f (x 0) = p.eval (x 0) := by
    rw [← sum_erase_add _ _ hz] at he hsum
    have heq : ∑ i ∈ s, w i * p.eval (x i) = ∑ i ∈ s, w i * f (x i) :=
      sum_congr rfl fun i h => by rw [hval i h]
    have hh := he.trans hsum.symm
    rw [show (range n).erase 0 = s from rfl, heq] at hh
    exact mul_left_cancel₀ hw (add_left_cancel hh)
  have b := hf.bound p hp ((range n).image x) (by
    intro t ht
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
    refine ⟨hb i, ?_⟩
    by_cases h : i = 0
    · subst i; exact h0
    exact (hval i (mem_erase.mpr ⟨h,hi'⟩)).symm)
  rw [card_image_of_injOn hx, card_range] at b
  omega
end Polygon

end


noncomputable section
namespace Polygon
open Real Finset
set_option maxHeartbeats 600000

/-! Angles in the closed dihedral chamber and their discrete moments. -/

def step (n : ℕ) := π / (n : ℝ)
def angle (n : ℕ) (t : ℝ) (i : ℕ) := t + 2*i*step n
def torque (n : ℕ) (k r t : ℝ) :=
  ∑ i ∈ range n, sin (angle n t i) * W k r (cos (angle n t i))
def force (n : ℕ) (k r t : ℝ) :=
  ∑ i ∈ range n, (cos (angle n t i)-r) * W k r (cos (angle n t i))

theorem step_spec {n : ℕ} (hn : 3 ≤ n) :
    0 < step n ∧ (n:ℝ) * step n = π := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold step
  exact ⟨div_pos pi_pos h, mul_div_cancel₀ _ h.ne'⟩

theorem step_lt {n m : ℕ} (hn : 3 ≤ n) (hm : m < n) :
    (m:ℝ) * step n < π := by
  rw [← (step_spec hn).2]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) (step_spec hn).1

theorem harmonic {n m : ℕ} (hn : 3 ≤ n) (hm : m < n) (t : ℝ) :
    ∑ i ∈ range n, sin ((m:ℝ) * angle n t i) = 0 := by
  by_cases hz : m = 0
  · simp [hz]
  have h : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos h (step_spec hn).1) (step_lt hn hm)
  let c (i : ℕ) := cos (m * angle n t i - m * step n)
  have hc (i : ℕ) : c (i+1) - c i =
      (-2 * sin (m * step n)) * sin (m * angle n t i) := by
    unfold c
    rw [cos_sub_cos, show (m * angle n t (i+1) - m * step n + (m * angle n t i - m * step n))/2
      = m * angle n t i by unfold angle; push_cast; ring,
      show (m * angle n t (i+1) - m * step n - (m * angle n t i - m * step n))/2
      = m * step n by unfold angle; push_cast; ring]
    ring
  have he : c n = c 0 := by
    unfold c
    rw [show (m:ℝ) * angle n t n - m * step n =
        m * angle n t 0 - m * step n + m * (2*π) by
          unfold angle
          rw [← (step_spec hn).2]
          push_cast
          ring, cos_add_nat_mul_two_pi]
  apply (mul_eq_zero.mp (show (-2 * sin (m * step n)) *
    (∑ i ∈ range n, sin ((m:ℝ) * angle n t i)) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) hp.ne')
  rw [Finset.mul_sum]
  simp_rw [← hc]
  rw [sum_range_sub, he, sub_self]

theorem moment {n : ℕ} (hn : 3 ≤ n) (t : ℝ) (p m : ℕ) (hm : m+p < n) :
    ∑ i ∈ range n, sin (m * angle n t i) * cos (angle n t i) ^ p = 0 := by
  induction p generalizing m with
  | zero => simpa using harmonic hn (by omega : m < n) t
  | succ p ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h (i : ℕ) :
          sin (((m+1:ℕ):ℝ) * angle n t i) * cos (angle n t i) ^ (p+1) =
          (sin (((m+2:ℕ):ℝ) * angle n t i) * cos (angle n t i)^p +
           sin (m * angle n t i) * cos (angle n t i)^p) / 2 := by
        have ss (x y : ℝ) : sin x + sin y = 2 * sin ((x+y)/2) * cos ((x-y)/2) := by
          simpa only [sin_neg, sub_eq_add_neg, neg_neg] using sin_sub_sin x (-y)
        rw [← add_mul, ss]
        push_cast
        rw [show (((m:ℝ)+2)*angle n t i + m*angle n t i)/2 =
          (m+1:ℝ)*angle n t i by ring,
          show (((m:ℝ)+2)*angle n t i - m*angle n t i)/2 = angle n t i by ring,
          pow_succ]
        ring
      simp_rw [h]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, sum_add_distrib, ih (m+2) (by omega), ih m (by omega)]
      norm_num

theorem cos_distinct {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (ha : t < step n) :
    Set.InjOn (fun i => cos (angle n t i)) (range n) := by
  have h (i j : ℕ) (hij : i < j) (hj : j < n) :
      cos (angle n t j) ≠ cos (angle n t i) := by
    have hp := (step_spec hn).1
    have hπ := (step_spec hn).2
    have h1 : (i:ℝ)*step n < j*step n :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hij) hp
    have h2 := step_lt hn hj
    have hh : 0 ≤ (i:ℝ)*step n := by positivity
    have hd : 0 < sin ((angle n t j - angle n t i)/2) := by
      apply sin_pos_of_pos_of_lt_pi <;> unfold angle <;> linarith
    have hs : sin ((angle n t j + angle n t i)/2) ≠ 0 := by
      by_cases hle : i+j < n
      · have he : ((i:ℝ)+j+1)*step n ≤ (n:ℝ)*step n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i+j+1 ≤ n)) hp.le
        exact (sin_pos_of_pos_of_lt_pi (by unfold angle; linarith) (by unfold angle; linarith)).ne'
      · have hl : (n:ℝ)*step n ≤ (i+j:ℝ)*step n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_lt hle) hp.le
        have hu : ((j:ℝ)+1)*step n ≤ (n:ℝ)*step n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j+1 ≤ n)) hp.le
        have he : 0 < sin ((angle n t j + angle n t i)/2 - π) := by
          apply sin_pos_of_pos_of_lt_pi <;> unfold angle <;> linarith
        rw [sin_sub_pi] at he
        linarith
    rw [← sub_ne_zero, cos_sub_cos]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs) hd.ne'
  intro i hi j hj he
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (h i j hij (mem_range.mp hj) he.symm).elim
  · exact hij
  · exact (h j i hij (mem_range.mp hi) he).elim

theorem torque_ne {n : ℕ} (hn : 3 ≤ n) {k r t : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hu : r < 1) (ht : 0 < t) (ha : t < step n) : torque n k r t ≠ 0 := by
  have hf : Jet (n-1) (W k r) := by
    have eq : W k r = powerW k r (0+1) := by funext x; simp [W,powerW]
    rw [eq]
    exact powerW_jet hk hr hu (n-1) 0
  refine hf.weighted hn _ (fun i => sin (angle n t i)) (cos_distinct hn ht ha)
    (fun i => cos_le_one _) ?_ ?_
  · have h := step_lt hn (show 1 < n by omega)
    simp only [Nat.cast_one, one_mul] at h
    simpa [angle] using (sin_pos_of_pos_of_lt_pi ht (ha.trans h)).ne'
  · intro m hm
    simpa using moment hn t m 1 (by omega)
end Polygon
namespace Polygon
noncomputable section
open Real Finset

theorem cancel_reflection {m : ℕ} (u : ℕ → ℝ) (f : ℝ → ℝ)
    (h : ∀ i < m, u (m-1-i) = 2*π - u i) :
    ∑ i ∈ range m, sin (u i) * f (cos (u i)) = 0 := by
  let g (i : ℕ) := sin (u i) * f (cos (u i))
  have hsum : (∑ i ∈ range m, g i) = -∑ i ∈ range m, g i := by
    calc
      _ = ∑ i ∈ range m, g (m-1-i) := (sum_range_reflect g m).symm
      _ = _ := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun i hi => by
          unfold g
          rw [h i (mem_range.mp hi),sin_two_pi_sub,cos_two_pi_sub,neg_mul]
  change ∑ i ∈ range m, g i = 0
  linarith

theorem torque_edge {n : ℕ} (hn : 3 ≤ n) (k r : ℝ) : torque n k r (step n) = 0 := by
  apply cancel_reflection
  intro i hi
  unfold angle
  rw [Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← (step_spec hn).2]
  ring

theorem torque_vertex {n : ℕ} (hn : 3 ≤ n) (k r : ℝ) : torque n k r 0 = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    unfold torque
    rw [sum_range_succ',show angle (n+1) 0 0 = 0 by simp [angle],sin_zero,zero_mul,add_zero]
    apply cancel_reflection (u := fun i => angle (n+1) 0 (i+1))
    intro i hi
    dsimp [angle]
    rw [Nat.cast_add, Nat.cast_sub (by omega : i ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_add, Nat.cast_one, ← (step_spec hn).2]
    push_cast
    ring

theorem localization {n : ℕ} (hn : 3 ≤ n) {k r t : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hu : r < 1) (ht : 0 ≤ t) (ha : t ≤ step n) :
    torque n k r t = 0 ↔ t = 0 ∨ t = step n := by
  constructor
  · intro h
    by_contra e
    exact torque_ne hn hk hr hu (lt_of_le_of_ne ht (fun a => e (.inl a.symm)))
      (lt_of_le_of_ne ha (fun a => e (.inr a))) h
  · rintro (rfl|rfl)
    · exact torque_vertex hn k r
    · exact torque_edge hn k r
end
end Polygon

end

noncomputable section
namespace Polygon
open Real Finset
open scoped Topology
set_option maxHeartbeats 600000

/-! The tilted radial force is strictly increasing in the scale parameter. -/

theorem cos_sum {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    ∑ i ∈ Finset.range n, cos (angle n t i) = 0 := by
  have h := harmonic hn (by omega : 1 < n) (t+π/2)
  have he (i : ℕ) : angle n (t+π/2) i = angle n t i + π/2 := by unfold angle; ring
  simpa only [Nat.cast_one,one_mul,he,sin_add_pi_div_two] using h

theorem cos_sq_sum {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    ∑ i ∈ Finset.range n, cos (angle n t i)^2 = (n:ℝ)/2 := by
  have h := harmonic hn (by omega : 2 < n) (t+π/4)
  have he (i : ℕ) : ((2:ℕ):ℝ)*angle n (t+π/4) i = 2*angle n t i + π/2 := by
    unfold angle; push_cast; ring
  simp only [he,sin_add_pi_div_two,cos_two_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_const,card_range,nsmul_eq_mul,mul_one] at h
  linarith

theorem gap_bounds {r c : ℝ} (hr : 0 < r) (hu : r < 1)
    (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    0 < D r c ∧ 1-r ≤ D r c ∧ D r c ≤ 1+r ∧ r-c ≤ D r c := by
  have hd : 0 < D r c := sqrt_pos.mpr (gap_pos hr hu h2)
  have hs : (D r c)^2 = 1+r^2-2*r*c := sq_sqrt (gap_pos hr hu h2).le
  exact ⟨hd,by nlinarith,by nlinarith,by nlinarith⟩

theorem proj_bound {r c : ℝ} (hr : 0 < r) (hu : r < 1)
    (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    (c-r) / D r c ≤ c ∧ ((c-r) / D r c = c → c^2 = 1) := by
  obtain ⟨h,a,b,_⟩ := gap_bounds hr hu h1 h2
  rw [div_le_iff₀ h, div_eq_iff h.ne']
  rcases le_total 0 c with hc|hc
  · have e := mul_le_mul_of_nonneg_left a hc
    refine ⟨by nlinarith, fun q => ?_⟩
    have : c = 1 := by nlinarith
    rw [this,one_pow]
  · have e := mul_le_mul_of_nonpos_left b hc
    refine ⟨by nlinarith, fun q => ?_⟩
    have : c = -1 := by nlinarith
    rw [this]; norm_num

theorem zero_neg {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hu : r < 1) (t : ℝ) :
    force n 0 r t < 0 := by
  have h (i : ℕ) := proj_bound hr hu (neg_one_le_cos (angle n t i)) (cos_le_one _)
  obtain ⟨i,hi,he⟩ : ∃ i ∈ Finset.range n, cos (angle n t i)^2 ≠ 1 := by
    by_contra! bad
    have hsum := cos_sq_sum hn t
    rw [sum_congr rfl bad, sum_const, card_range,nsmul_eq_mul,mul_one] at hsum
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  unfold force W
  simp only [neg_zero, zero_mul, exp_zero,← mul_div_assoc, mul_one]
  exact (Finset.sum_lt_sum (fun j _ => (h j).1)
    ⟨i,hi,lt_of_le_of_ne (h i).1 (fun q => he ((h i).2 q))⟩).trans_eq (cos_sum hn t)

def scale (r : ℝ) := √(1-r^2)
def term (r c k : ℝ) := (c-r) / D r c * exp (k*(scale r - D r c))
def tilted (n : ℕ) (r t k : ℝ) := ∑ i ∈ Finset.range n, term r (cos (angle n t i)) k

theorem tilt_eq (n : ℕ) (r t k : ℝ) :
    tilted n r t k = exp (k * scale r) * force n k r t := by
  unfold tilted force
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  unfold term W
  rw [mul_sub,exp_sub,neg_mul,exp_neg]
  ring

theorem offset {r c : ℝ} (hr : 0 < r) (hu : r < 1) (hc : c ≤ 1) :
    (r < c → D r c < scale r) ∧ (c < r → scale r < D r c) := by
  unfold scale D gap
  have h : 0 < 1-r^2 := by nlinarith
  constructor
  · intro e
    exact Real.sqrt_lt_sqrt (gap_pos hr hu hc).le (by nlinarith)
  · intro e
    exact Real.sqrt_lt_sqrt h.le (by nlinarith)

theorem term_order {r c : ℝ} (hr : 0 < r) (hu : r < 1) (hc : c ≤ 1) :
    Monotone (term r c) ∧ (r < c → StrictMono (term r c)) := by
  have hd : 0 < D r c := sqrt_pos.mpr (gap_pos hr hu hc)
  obtain ⟨hp,hm⟩ := offset hr hu hc
  rcases lt_trichotomy r c with h|h|h
  · have hs : StrictMono (term r c) := by
      intro x y hxy
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
        (mul_lt_mul_of_pos_right hxy (sub_pos.mpr (hp h)))) (div_pos (sub_pos.mpr h) hd)
    exact ⟨hs.monotone,fun _ => hs⟩
  · subst c
    simp [term, Monotone]
  · refine ⟨fun x y hxy => ?_, fun he => ((not_le.mpr h) he.le).elim⟩
    exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_right hxy (sub_nonpos.mpr (hm h).le)))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hd.le)

theorem tilt_order {n : ℕ} (hn : 3 ≤ n) {r t : ℝ} (hr : 0 < r) (hb : r < cos t) :
    StrictMono (tilted n r t) := by
  have hu := hb.trans_le (cos_le_one t)
  have h (i : ℕ) := term_order hr hu (cos_le_one (angle n t i))
  intro x y hxy
  exact Finset.sum_lt_sum (fun i _ => (h i).1 hxy.le)
    ⟨0,mem_range.mpr (by omega), (h 0).2 (by simpa [angle]) hxy⟩

theorem tilt_large {n : ℕ} (hn : 3 ≤ n) {r t : ℝ} (hr : 0 < r) (hb : r < cos t) :
    ∃ k > 0, 0 < tilted n r t k := by
  have hu := hb.trans_le (cos_le_one t)
  have hd : 0 < D r (cos t) := sqrt_pos.mpr (gap_pos hr hu (cos_le_one t))
  let a := (cos t-r) / D r (cos t)
  let b := scale r - D r (cos t)
  have ha : 0 < a := div_pos (sub_pos.mpr hb) hd
  have hbp : 0 < b := sub_pos.mpr ((offset hr hu (cos_le_one _)).1 hb)
  let k := ((n:ℝ)+1) / a / b
  have hk : 0 < k := by unfold k; positivity
  have h0 : (n:ℝ) < term r (cos (angle n t 0)) k := by
    rw [show angle n t 0 = t by simp [angle]]
    change (n:ℝ) < a * exp (k*b)
    have he : a*(k*b) = (n:ℝ)+1 := by unfold k; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (k*b)) ha.le]
  have hlow (i : ℕ) : -1 ≤ term r (cos (angle n t i)) k := by
    apply le_trans _ ((term_order hr hu (cos_le_one _)).1 hk.le)
    obtain ⟨hp,_,_,he⟩ := gap_bounds hr hu (neg_one_le_cos (angle n t i)) (cos_le_one _)
    simp only [term,zero_mul,exp_zero,mul_one]
    rw [le_div_iff₀ hp]
    linarith
  have hz : 0 ∈ Finset.range n := mem_range.mpr (by omega)
  refine ⟨k,hk,?_⟩
  unfold tilted
  rw [← sum_erase_add _ _ hz]
  have he := Finset.sum_le_sum (s := (Finset.range n).erase 0) (fun i _ => hlow i)
  rw [sum_const,card_erase_of_mem hz,card_range,nsmul_eq_mul] at he
  have hcast : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
  linarith
end Polygon
end


noncomputable section
namespace Polygon
open Real Finset
open Set (Icc Ioo)
open scoped Topology

/-! K is the unique scale at a given admissible radius. Its values outside
the open radial interval are never used. -/

def K (n : ℕ) (t r : ℝ) := Function.invFun (tilted n r t) 0

theorem tilt_cont (n : ℕ) (r t : ℝ) : Continuous (tilted n r t) := by
  unfold tilted term
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuous_id.mul continuous_const).rexp)

theorem threshold {n : ℕ} (hn : 3 ≤ n) {r t : ℝ} (hr : 0 < r) (hb : r < cos t) :
    0 < K n t r ∧ tilted n r t (K n t r) = 0 := by
  have h0 : tilted n r t 0 < 0 := by
    rw [tilt_eq]
    exact mul_neg_of_pos_of_neg (exp_pos _) (zero_neg hn hr (hb.trans_le (cos_le_one _)) _)
  obtain ⟨u,hu,he⟩ := tilt_large hn hr hb
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc hu.le (tilt_cont n r t).continuousOn
    (show (0:ℝ) ∈ Icc (tilted n r t 0) (tilted n r t u) from ⟨h0.le,he.le⟩)
  have hh : tilted n r t (K n t r) = 0 := Function.invFun_eq ⟨v,hv⟩
  exact ⟨(tilt_order hn hr hb).lt_iff_lt.mp (h0.trans_eq hh.symm),hh⟩

theorem compare_force {n : ℕ} (hn : 3 ≤ n) {r t : ℝ} (hr : 0 < r)
    (hb : r < cos t) (k : ℝ) :
    (force n k r t = 0 ↔ K n t r = k) ∧
    (0 ≤ force n k r t ↔ K n t r ≤ k) ∧ (force n k r t ≤ 0 ↔ k ≤ K n t r) := by
  have hm := tilt_order hn hr hb
  have hz := (threshold hn hr hb).2
  have hp := exp_pos (k * scale r)
  constructor
  · symm
    rw [← hm.injective.eq_iff, hz, tilt_eq, eq_comm (a := (0:ℝ)), mul_eq_zero, or_iff_right hp.ne']
  constructor
  · symm
    rw [← hm.le_iff_le,hz,tilt_eq,mul_nonneg_iff_of_pos_left hp]
  · symm
    rw [← hm.le_iff_le,hz,tilt_eq]
    exact ⟨fun e => le_of_not_gt (fun u => (not_lt.mpr e) (mul_pos hp u)),
      fun e => mul_nonpos_of_nonneg_of_nonpos hp.le e⟩

theorem force_cont (n : ℕ) (k t : ℝ) :
    ContinuousOn (fun r => force n k r t) (Ioo 0 (cos t)) := by
  unfold force
  apply continuousOn_finset_sum
  intro i _ r hr
  apply ContinuousAt.continuousWithinAt
  have hd : 0 < D r (cos (angle n t i)) :=
    sqrt_pos.mpr (gap_pos hr.1 (hr.2.trans_le (cos_le_one _)) (cos_le_one _))
  have hc : ContinuousAt (fun u => D u (cos (angle n t i))) r := by
    unfold D gap
    fun_prop
  exact (continuousAt_const.sub continuousAt_id).mul
    (((continuousAt_const.mul hc).rexp).div hc hd.ne')

def spectrum (n : ℕ) (t : ℝ) := K n t '' Ioo 0 (cos t)

theorem spectrum_interval {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    Set.OrdConnected (spectrum n t) := by
  constructor
  rintro a ⟨x,hx,rfl⟩ b ⟨y,hy,rfl⟩ k ⟨h1,h2⟩
  have hn1 := ((compare_force hn hy.1 hy.2 k).2.2).mpr h2
  have hn2 := ((compare_force hn hx.1 hx.2 k).2.1).mpr h1
  obtain ⟨z,hz,he⟩ := isPreconnected_Ioo.intermediate_value hy hx
    (force_cont n k t) (show (0:ℝ) ∈ Icc (force n k y t) (force n k x t) from ⟨hn1,hn2⟩)
  exact ⟨z,hz,(compare_force hn hz.1 hz.2 k).1.mp he⟩

theorem spectrum_lb {n : ℕ} (hn : 3 ≤ n) (t : ℝ) : BddBelow (spectrum n t) := by
  refine ⟨0,?_⟩
  rintro a ⟨x,hx,rfl⟩
  exact (threshold hn hx.1 hx.2).1.le

theorem threshold_test {n : ℕ} (hn : 3 ≤ n) (t k : ℝ) (ht : 0 < cos t) :
    (∃ r ∈ Ioo 0 (cos t), force n k r t = 0) ↔
    (sInf (spectrum n t) < k ∨ (k = sInf (spectrum n t) ∧ IsLeast (spectrum n t) k)) ∧
    (¬ BddAbove (spectrum n t) ∨ k < sSup (spectrum n t) ∨
      (k = sSup (spectrum n t) ∧ IsGreatest (spectrum n t) k)) := by
  have ne : (spectrum n t).Nonempty := (Set.nonempty_Ioo.mpr ht).image _
  have hl := spectrum_lb hn t
  constructor
  · rintro ⟨r,hr,he⟩
    have hk : k ∈ spectrum n t := ⟨r,hr,(compare_force hn hr.1 hr.2 k).1.mp he⟩
    constructor
    · rcases (csInf_le hl hk).lt_or_eq with h|h
      · exact .inl h
      · exact .inr ⟨h.symm,hk,fun a ha => h.symm.trans_le (csInf_le hl ha)⟩
    · by_cases hu : BddAbove (spectrum n t)
      · right
        rcases (le_csSup hu hk).lt_or_eq with h|h
        · exact .inl h
        · exact .inr ⟨h, hk, fun a ha => (le_csSup hu ha).trans_eq h.symm⟩
      exact .inl hu
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx,hxk⟩ : ∃ x ∈ spectrum n t, x ≤ k := by
      rcases h1 with h|h
      · obtain ⟨x,hx,hxk⟩ := exists_lt_of_csInf_lt ne h
        exact ⟨x,hx,hxk.le⟩
      · exact ⟨k,h.2.1,le_rfl⟩
    obtain ⟨y,hy,hky⟩ : ∃ y ∈ spectrum n t, k ≤ y := by
      rcases h2 with h|h|h
      · obtain ⟨y,hy,hky⟩ := not_bddAbove_iff.mp h k
        exact ⟨y,hy,hky.le⟩
      · obtain ⟨y,hy,hky⟩ := exists_lt_of_lt_csSup ne h
        exact ⟨y,hy,hky.le⟩
      · exact ⟨k,h.2.1,le_rfl⟩
    have hmem : k ∈ spectrum n t := (spectrum_interval hn t).out hx hy ⟨hxk,hky⟩
    obtain ⟨z,hz,he⟩ := hmem
    exact ⟨z,hz,(compare_force hn hz.1 hz.2 k).1.mpr he⟩
end Polygon
end


noncomputable section
namespace Polygon
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 600000

/-! A common crossing criterion for the two square axes. -/

structure Curve (b : ℝ) (f g : ℝ → ℝ) : Prop where
  start : f 0 = 0
  diff : ∀ r ∈ Ico 0 b, HasDerivAt f (g r) r
  inc : StrictMonoOn g (Ico 0 b)

variable {b r : ℝ} {f g : ℝ → ℝ}

theorem Curve.cross (h : Curve b f g) (hr : r ∈ Ioo 0 b) (he : f r = 0) :
    g 0 < 0 ∧ ∀ y ∈ Ioc r b, ContinuousAt f y → 0 < f y := by
  obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope f g hr.1
    (fun x hx => (h.diff x ⟨hx.1,hx.2.trans_lt hr.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => h.diff x ⟨hx.1.le,hx.2.trans hr.2⟩)
  rw [h.start,he,sub_self,zero_div] at heq
  have hu' : u ∈ Ico 0 b := ⟨hu.1.le,hu.2.trans hr.2⟩
  refine ⟨(h.inc ⟨le_rfl,hr.1.trans hr.2⟩ hu' hu.1).trans_eq heq, ?_⟩
  intro y hy hcy
  have hct : ContinuousOn f (Icc r y) := by
    intro x hx
    rcases hx.2.lt_or_eq with hxy|hxy
    · exact (h.diff x ⟨hr.1.le.trans hx.1,hxy.trans_le hy.2⟩).continuousAt.continuousWithinAt
    · subst x; exact hcy.continuousWithinAt
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f g hy.1 hct
    (fun x hx => h.diff x ⟨(hr.1.trans hx.1).le,hx.2.trans_le hy.2⟩)
  have hvp := h.inc hu' ⟨(hr.1.trans hv.1).le,hv.2.trans_le hy.2⟩ (hu.2.trans hv.1)
  rw [heq,hv',he,sub_zero,lt_div_iff₀ (sub_pos.mpr hy.1),zero_mul] at hvp
  exact hvp

theorem Curve.unique (h : Curve b f g) {x y : ℝ} (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b)
    (ex : f x = 0) (ey : f y = 0) : x = y := by
  rcases lt_trichotomy x y with a|a|a
  · exact ((h.cross hx ex).2 y ⟨a,hy.2.le⟩ (h.diff y ⟨hy.1.le,hy.2⟩).continuousAt).ne' ey |>.elim
  · exact a
  · exact ((h.cross hy ey).2 x ⟨a,hx.2.le⟩ (h.diff x ⟨hx.1.le,hx.2⟩).continuousAt).ne' ex |>.elim

theorem Curve.hit (h : Curve b f g) (hb : 0 < b) (hg : g 0 < 0)
    (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 b)) (he : 0 < q b)
    (hs : ∀ x ∈ Ioo 0 b, f x < 0 → q x < 0) :
    ∃ x ∈ Ioo 0 b, q x = 0 := by
  have ev := ((h.diff 0 ⟨le_rfl,hb⟩).tendsto_slope_zero_right).eventually
    (gt_mem_nhds hg)
  have ev' : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 b := Ioo_mem_nhdsGT hb
  obtain ⟨x,hx,hxp⟩ := (ev'.and ev).exists
  simp only [smul_eq_mul,zero_add,h.start,sub_zero] at hxp
  have hn : f x < 0 := by
    by_contra! e
    exact (not_lt.mpr (mul_nonneg (inv_nonneg.mpr hx.1.le) e)) hxp
  have hl := hs x hx hn
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx.2.le
    (hq.mono (Icc_subset_Icc_left hx.1.le))
    (show (0:ℝ) ∈ Icc (q x) (q b) from ⟨hl.le,he.le⟩)
  refine ⟨z,⟨hx.1.trans_le hz.1,lt_of_le_of_ne hz.2 ?_⟩,hz'⟩
  rintro rfl
  exact he.ne' hz'

theorem curve_of_second {u : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x ∈ Ico 0 b, HasDerivAt f (g x) x)
    (hd' : ∀ x ∈ Ico 0 b, HasDerivAt g (u x) x)
    (hp : ∀ x ∈ Ioo 0 b, 0 < u x) : Curve b f g := by
  refine ⟨h0,hd,strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun x hx => (hd' x hx).continuousAt.continuousWithinAt) ?_⟩
  intro x hx
  rw [interior_Ico] at hx
  rw [(hd' x ⟨hx.1.le,hx.2⟩).deriv]
  exact hp x hx
end Polygon
end

noncomputable section
namespace Polygon
open Real Set
set_option maxHeartbeats 800000

def hyp (a x : ℝ) := √(x^2+a^2)

theorem hyp_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < hyp a x :=
  sqrt_pos.mpr (by positivity)

theorem hyp_sq {a : ℝ} (ha : 0 < a) (x : ℝ) : hyp a x ^ 2 = x^2+a^2 :=
  sq_sqrt (by positivity)

theorem hyp_der {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (hyp a) (x / hyp a x) x := by
  have h : HasDerivAt (fun u : ℝ => u^2+a^2) (2*x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (a^2)
  convert h.sqrt (by positivity) using 1
  unfold hyp
  ring

theorem hyp_der2 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun u => u / hyp a u) (a^2 / hyp a x ^ 3) x := by
  have hp := hyp_pos ha x
  convert (hasDerivAt_id' x).div (hyp_der ha x) hp.ne' using 1
  field_simp
  linear_combination -(hyp a x ^ 3) * (hyp_sq ha x)

def vf (k x : ℝ) := hyp 1 x * exp (k * (hyp 1 x - 1)) * sinh (k*x) - x

theorem vf_curve {k : ℝ} (hk : 0 < k) :
    ∃ g, Curve 1 (vf k) g ∧ g 0 = k-1 := by
  let d := hyp 1
  let d1 (x : ℝ) := x / d x
  let d2 (x : ℝ) := (1:ℝ)^2 / d x ^ 3
  let e (x : ℝ) := exp (k * (d x - 1))
  let e1 (x : ℝ) := e x * (k * d1 x)
  let e2 (x : ℝ) := e1 x * (k * d1 x) + e x * (k * d2 x)
  let s (x : ℝ) := sinh (k*x)
  let s1 (x : ℝ) := cosh (k*x) * (k * 1)
  let s2 (x : ℝ) := sinh (k*x) * (k * 1) * (k * 1)
  have dd (x : ℝ) : HasDerivAt d (d1 x) x := hyp_der one_pos x
  have dd' (x : ℝ) : HasDerivAt d1 (d2 x) x := hyp_der2 one_pos x
  have de (x : ℝ) : HasDerivAt e (e1 x) x := (((dd x).sub_const 1).const_mul k).exp
  have de' (x : ℝ) : HasDerivAt e1 (e2 x) x := (de x).mul ((dd' x).const_mul k)
  have ds (x : ℝ) : HasDerivAt s (s1 x) x := ((hasDerivAt_id' x).const_mul k).sinh
  have ds' (x : ℝ) : HasDerivAt s1 (s2 x) x :=
    (((hasDerivAt_id' x).const_mul k).cosh).mul_const _
  let p (x : ℝ) := d x * e x
  let p1 (x : ℝ) := d1 x * e x + d x * e1 x
  let p2 (x : ℝ) := (d2 x * e x + d1 x * e1 x) + (d1 x * e1 x + d x * e2 x)
  have dp (x : ℝ) : HasDerivAt p (p1 x) x := (dd x).mul (de x)
  have dp' (x : ℝ) : HasDerivAt p1 (p2 x) x :=
    ((dd' x).mul (de x)).add ((dd x).mul (de' x))
  let g (x : ℝ) := p1 x * s x + p x * s1 x - 1
  let u (x : ℝ) := (p2 x * s x + p1 x * s1 x) + (p1 x * s1 x + p x * s2 x)
  refine ⟨g, curve_of_second (u := u) (by simp [vf]) ?_ ?_ ?_, ?_⟩
  · exact fun x _ => ((dp x).mul (ds x)).sub (hasDerivAt_id' x)
  · exact fun x _ => (((dp' x).mul (ds x)).add ((dp x).mul (ds' x))).sub_const 1
  · intro x hx
    have hx0 := hx.1
    have hd : 0 < d x := hyp_pos one_pos _
    have he : 0 < e x := exp_pos _
    have h1 : 0 < d1 x := div_pos hx0 hd
    have h2 : 0 < d2 x := div_pos (by norm_num) (pow_pos hd _)
    have hs : 0 < s x := sinh_pos_iff.mpr (mul_pos hk hx0)
    have hc := cosh_pos (k*x)
    dsimp only [u,p2,p1,p,e1,e2,s1,s2]
    have hss := sinh_pos_iff.mpr (mul_pos hk hx0)
    positivity
  · simp [g,p,s,s1,e,d,hyp]

theorem vf_cont (k : ℝ) : Continuous (vf k) := by
  unfold vf hyp
  fun_prop

theorem vf_exact {k : ℝ} (hk : 0 < k) :
    (∃ x ∈ Ioo (0:ℝ) 1, vf k x = 0) ↔ k < 1 ∧ 0 < vf k 1 := by
  obtain ⟨g,h,hg⟩ := vf_curve hk
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨ha,hb⟩ := h.cross hx he
    exact ⟨by linarith,hb 1 ⟨hx.2,le_rfl⟩ (vf_cont k).continuousAt⟩
  · rintro ⟨hk',hp⟩
    exact h.hit one_pos (by linarith) (vf k) (vf_cont k).continuousOn hp
      (fun _ _ h' => h')

theorem square_vertex_reduction {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    force 4 k x 0 = 0 ↔ vf k x = 0 := by
  have a0 : angle 4 0 0 = 0 := by simp [angle]
  have a1 : angle 4 0 1 = π/2 := by norm_num [angle,step]; ring
  have a2 : angle 4 0 2 = π := by norm_num [angle,step]; ring
  have a3 : angle 4 0 3 = π+π/2 := by norm_num [angle,step]; ring
  have d1 : D x 1 = 1-x := by
    unfold D gap
    rw [show 1+x^2-2*x*1=(1-x)^2 by ring, sqrt_sq (sub_nonneg.mpr hx.2.le)]
  have d2 : D x (-1) = 1+x := by
    unfold D gap
    rw [show 1+x^2-2*x*(-1)=(1+x)^2 by ring,sqrt_sq (by linarith [hx.1])]
  have d0 : D x 0 = hyp 1 x := by
    unfold D gap hyp
    congr 1
    ring
  have h0 := hyp_pos one_pos x
  have h1 := sub_pos.mpr hx.2
  have h2 : 0 < 1+x := by linarith [hx.1]
  have hp : 0 < hyp 1 x * exp (k*hyp 1 x) / 2 := by positivity
  have eq : (hyp 1 x * exp (k*hyp 1 x) / 2) * force 4 k x 0 = vf k x := by
    unfold force W vf
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,a0,a1,a2,a3,cos_zero,cos_pi_div_two,
      cos_pi,cos_add,cos_pi,cos_pi_div_two,sin_pi]
    simp only [mul_zero,zero_mul,sub_zero,zero_sub,d0,d1,d2]
    rw [sinh_eq,show -k*(1-x) = k*x-k by ring,show -k*(1+x) = -(k*x)-k by ring,
      show k*(hyp 1 x-1) = k*hyp 1 x-k by ring,neg_mul,exp_sub,exp_sub,exp_sub]
    simp only [neg_mul, exp_neg]
    field_simp
    ring
  rw [← eq,mul_eq_zero,or_iff_right hp.ne']

theorem square_vertex {k : ℝ} (hk : 0 < k) :
    (∃! x, x ∈ Ioo (0:ℝ) 1 ∧ force 4 k x 0 = 0) ↔ k < 1 ∧ 0 < vf k 1 := by
  rw [← vf_exact hk]
  constructor
  · rintro ⟨x,⟨hx,he⟩,_⟩
    exact ⟨x,hx,(square_vertex_reduction hx k).mp he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨_,h,_⟩ := vf_curve hk
    exact ⟨x,⟨hx,(square_vertex_reduction hx k).mpr he⟩,
      fun y hy => h.unique hy.1 hx ((square_vertex_reduction hy.1 k).mp hy.2) he⟩
end Polygon
end

noncomputable section
namespace Polygon
open Real Set
set_option maxHeartbeats 800000

def el (a k x : ℝ) := log x - log (hyp a x) - k * hyp a x
def el1 (a k x : ℝ) := 1/x - (x/hyp a x) / hyp a x - k * (x/hyp a x)
def el2 (a k x : ℝ) := -(a^2 * (3+a^2/x^2) / (hyp a x)^4 +
  k * (a^2 / (hyp a x)^3))
def ef (a k r : ℝ) := el a k (a+r) - el a k (a-r)
def ef1 (a k r : ℝ) := el1 a k (a+r) + el1 a k (a-r)
def ew (a k x : ℝ) := x * (exp (-k * hyp a x) / hyp a x)
def eqf (a k r : ℝ) := ew a k (a+r) - ew a k (a-r)

variable {a k x : ℝ}
theorem el_der (ha : 0 < a) (hx : 0 < x) (k : ℝ) :
    HasDerivAt (el a k) (el1 a k x) x :=
  (((hasDerivAt_id' x).log hx.ne').sub
    ((hyp_der ha x).log (hyp_pos ha x).ne')).sub ((hyp_der ha x).const_mul k)

theorem el_der2 (ha : 0 < a) (hx : 0 < x) (k : ℝ) :
    HasDerivAt (el1 a k) (el2 a k x) x := by
  have hd := hyp_pos ha x
  have hs := hyp_sq ha x
  convert (((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne').sub
    ((hyp_der2 ha x).div (hyp_der ha x) hd.ne')).sub
    ((hyp_der2 ha x).const_mul k) using 1
  unfold el2
  field_simp
  ring_nf
  linear_combination (x^2*hyp a x^13*(hyp a x^2+x^2+a^2)) * hs

theorem el_incr (ha : 0 < a) (hk : 0 < k) : StrictMonoOn (el2 a k) (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  have hd := hyp_pos ha x
  have he := hyp_pos ha y
  have heq : hyp a x < hyp a y := sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hs : a^2/y^2 < a^2/x^2 :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  unfold el2
  apply neg_lt_neg
  apply add_lt_add
  · exact lt_trans (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (add_lt_add_left hs _) (by positivity))
      (pow_pos he 4))
      (div_lt_div_of_pos_left (by positivity) (pow_pos hd _) (pow_lt_pow_left₀ heq hd.le (by decide)))
  · exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_left (by positivity) (pow_pos hd _) (pow_lt_pow_left₀ heq hd.le (by decide))) hk

theorem ef_curve (ha : 0 < a) (hk : 0 < k) : Curve a (ef a k) (ef1 a k) := by
  refine curve_of_second (u := fun r => el2 a k (a+r) - el2 a k (a-r))
    (by simp [ef]) ?_ ?_ ?_
  · intro r hr
    have h1 := el_der ha (add_pos_of_pos_of_nonneg ha hr.1) k
    have h2 := el_der ha (sub_pos.mpr hr.2) k
    convert (h1.comp r ((hasDerivAt_id' r).const_add a)).sub
      (h2.comp r ((hasDerivAt_id' r).const_sub a)) using 1
    unfold ef1
    ring
  · intro r hr
    have h1 := el_der2 ha (add_pos_of_pos_of_nonneg ha hr.1) k
    have h2 := el_der2 ha (sub_pos.mpr hr.2) k
    convert (h1.comp r ((hasDerivAt_id' r).const_add a)).add
      (h2.comp r ((hasDerivAt_id' r).const_sub a)) using 1
    ring
  · intro r hr
    exact sub_pos.mpr (el_incr ha hk (sub_pos.mpr hr.2)
      (add_pos ha hr.1) (by linarith [hr.1]))

theorem el_exp (ha : 0 < a) (hx : 0 < x) (k : ℝ) :
    exp (el a k x) = ew a k x := by
  unfold el ew
  rw [exp_sub,exp_sub,exp_log hx,exp_log (hyp_pos ha _),neg_mul,exp_neg]
  ring

theorem ef_eq (ha : 0 < a) (hx : x ∈ Ioo 0 a) (k : ℝ) :
    (ef a k x = 0 ↔ eqf a k x = 0) ∧ (ef a k x < 0 ↔ eqf a k x < 0) := by
  unfold ef eqf
  rw [sub_eq_zero,sub_eq_zero,sub_neg,sub_neg,← exp_eq_exp,← exp_lt_exp,
    el_exp ha (add_pos ha hx.1),el_exp ha (sub_pos.mpr hx.2)]
  simp

theorem eqf_cont (ha : 0 < a) (k : ℝ) : Continuous (eqf a k) := by
  have hc : Continuous (hyp a) := by unfold hyp; fun_prop
  have hw : Continuous (ew a k) :=
    continuous_id.mul (((continuous_const.mul hc).rexp).div hc (fun x => (hyp_pos ha x).ne'))
  exact (hw.comp (continuous_const.add continuous_id)).sub
    (hw.comp (continuous_const.sub continuous_id))

theorem ef_exact (ha : 0 < a) (ha2 : a^2+a^2 = 1) (hk : 0 < k) :
    (∃ x ∈ Ioo 0 a, eqf a k x = 0) ↔ 1 < k := by
  have hd : hyp a a = 1 := by rw [hyp,ha2,sqrt_one]
  have he : ef1 a k 0 = 2*a*(1-k) := by
    unfold ef1 el1
    rw [add_zero,sub_zero,hd,show 1/a = 2*a from (div_eq_iff ha.ne').mpr (by nlinarith)]
    ring
  have h := ef_curve ha hk
  constructor
  · rintro ⟨x,hx,hq⟩
    have hneg := (h.cross hx ((ef_eq ha hx k).1.mpr hq)).1
    rw [he] at hneg
    by_contra! hbad
    exact (not_lt.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hbad))) hneg
  · intro hgt
    have he' : 0 < eqf a k a := by
      unfold eqf ew
      rw [sub_self,zero_mul,sub_zero]
      exact mul_pos (add_pos ha ha) (div_pos (exp_pos _) (hyp_pos ha _))
    have hneg : ef1 a k 0 < 0 := by rw [he]; exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)
    exact h.hit ha hneg _ (eqf_cont ha k).continuousOn he' (fun _ hx => (ef_eq ha hx k).2.mp)
end Polygon

namespace Polygon
open Real Set
theorem sq_edge_spec : 0 < cos (step 4) ∧ cos (step 4)^2 + cos (step 4)^2 = 1 := by
  rw [show step 4 = π/4 by norm_num [step],cos_pi_div_four]
  exact ⟨by positivity,by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]⟩

theorem square_edge_reduction (r k : ℝ) :
    force 4 k r (step 4) = 0 ↔ eqf (cos (step 4)) k r = 0 := by
  let a := cos (step 4)
  have hs : a^2+a^2=1 := sq_edge_spec.2
  have a0 : angle 4 (step 4) 0 = step 4 := by simp [angle]
  have a1 : angle 4 (step 4) 1 = π-step 4 := by norm_num [angle,step]; ring
  have a2 : angle 4 (step 4) 2 = step 4 + π := by norm_num [angle,step]; ring
  have a3 : angle 4 (step 4) 3 = 2*π-step 4 := by norm_num [angle,step]; ring
  have d1 : D r a = hyp a (a-r) := by
    unfold D hyp gap
    congr 1
    nlinarith
  have d2 : D r (-a) = hyp a (a+r) := by
    unfold D hyp gap
    congr 1
    nlinarith
  have he : force 4 k r (step 4) = (-2) * eqf a k r := by
    unfold force W eqf ew
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,a0,a1,a2,a3,cos_pi_sub,cos_add_pi,cos_two_pi_sub]
    dsimp only [a] at d1 d2 ⊢
    rw [d1,d2]
    ring
  rw [he,mul_eq_zero,or_iff_right (by norm_num : (-2:ℝ) ≠ 0)]

theorem square_edge {k : ℝ} (hk : 0 < k) :
    (∃! x, x ∈ Ioo 0 (cos (step 4)) ∧ force 4 k x (step 4) = 0) ↔ 1 < k := by
  obtain ⟨ha,ha2⟩ := sq_edge_spec
  rw [← ef_exact ha ha2 hk]
  constructor
  · rintro ⟨x,⟨hx,he⟩,_⟩
    exact ⟨x,hx,(square_edge_reduction x k).mp he⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,⟨hx,(square_edge_reduction x k).mpr he⟩,fun y hy =>
      (ef_curve ha hk).unique hy.1 hx
        ((ef_eq ha hy.1 k).1.mpr ((square_edge_reduction y k).mp hy.2))
        ((ef_eq ha hx k).1.mpr he)⟩
end Polygon

end

noncomputable section
namespace Polygon
open Real Finset
open Set (Icc Ioo)
set_option maxHeartbeats 700000

/-! Both polar derivatives of the potential, away from the sources. -/

def potential (n : ℕ) (k r t : ℝ) :=
  ∑ i ∈ range n, exp (-k * D r (cos (angle n t i)))
def regular (n : ℕ) (r t : ℝ) :=
  ∀ i ∈ range n, 0 < gap r (cos (angle n t i))
def stationary (n : ℕ) (k r t : ℝ) :=
  regular n r t ∧ deriv (fun u => potential n k u t) r = 0 ∧
    deriv (potential n k r) t = 0

theorem deriv_force {n : ℕ} {r t : ℝ} (k : ℝ) (h : regular n r t) :
    deriv (fun u => potential n k u t) r = k * force n k r t := by
  unfold potential force
  rw [Finset.mul_sum]
  apply HasDerivAt.deriv
  apply HasDerivAt.sum
  intro i hi
  let c := cos (angle n t i)
  have hp : 0 < gap r c := h i hi
  have hd : 0 < D r c := sqrt_pos.mpr hp
  have hg : HasDerivAt (fun u => gap u c) (2*r-2*c) r := by
    have ih := hasDerivAt_id' r
    convert (((ih.pow 2).const_add 1).sub ((ih.const_mul 2).mul_const c)) using 1
    norm_num
  change HasDerivAt (fun u => exp (-k * D u c)) (k*((c-r)*W k r c)) r
  convert ((hg.sqrt hp.ne').const_mul (-k)).exp using 1
  unfold W D
  unfold D at hd
  field_simp
  ring

theorem deriv_torque {n : ℕ} {r t : ℝ} (k : ℝ) (h : regular n r t) :
    deriv (potential n k r) t = (-k*r) * torque n k r t := by
  unfold potential torque
  rw [Finset.mul_sum]
  apply HasDerivAt.deriv
  apply HasDerivAt.sum
  intro i hi
  have hp := h i hi
  have hd : 0 < D r (cos (angle n t i)) := sqrt_pos.mpr hp
  have ha : HasDerivAt (fun u => angle n u i) 1 t :=
    (hasDerivAt_id' t).add_const _
  have hg : HasDerivAt (fun u => gap r (cos (angle n u i))) (2*r*sin (angle n t i)) t := by
    convert (ha.cos.const_mul (2*r)).const_sub (1+r^2) using 1
    ring
  convert ((hg.sqrt hp.ne').const_mul (-k)).exp using 1
  unfold W D
  unfold D at hd
  field_simp
  ring

theorem max_proj {n i : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (step n)) (hi : i < n) :
    cos (angle n t i) ≤ cos t := by
  have hp := (step_spec hn).1
  have he := (step_spec hn).2
  have hl : t ≤ angle n t i := by unfold angle; exact le_add_of_nonneg_right (by positivity)
  by_cases h : angle n t i ≤ π
  · exact cos_le_cos_of_nonneg_of_le_pi ht.1 h hl
  · have hn' : ((i:ℝ)+1)*step n ≤ (n:ℝ)*step n :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i+1 ≤ n by omega)) hp.le
    rw [← cos_two_pi_sub (angle n t i)]
    exact cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith) (by unfold angle; linarith [ht.2])

theorem radial_interior {n : ℕ} (hn : 3 ≤ n) {k r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Icc 0 (step n)) (h : regular n r t) (hf : force n k r t = 0) :
    r < cos t := by
  by_contra! he
  have hb (i : ℕ) (hi : i ∈ range n) : cos (angle n t i) ≤ r :=
    (max_proj hn ht (mem_range.mp hi)).trans he
  have hw (i : ℕ) (hi : i ∈ range n) : 0 < W k r (cos (angle n t i)) :=
    div_pos (exp_pos _) (sqrt_pos.mpr (h i hi))
  obtain ⟨j,hj,hs⟩ : ∃ j ∈ range n, cos (angle n t j) < r := by
    by_contra! bad
    have hu := sum_le_sum bad
    rw [cos_sum hn t,sum_const,card_range,nsmul_eq_mul] at hu
    exact (not_lt.mpr hu) (mul_pos (by exact_mod_cast (by omega : 0 < n)) hr)
  have hh : force n k r t < 0 := Finset.sum_neg'
    (fun i hi => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb i hi)) (hw i hi).le)
    ⟨j,hj,mul_neg_of_neg_of_pos (sub_neg.mpr hs) (hw j hj)⟩
  exact hh.ne hf

theorem orbit_rule {n : ℕ} (hn : 3 ≤ n) {k r t : ℝ} (hk : 0 < k) (hr : 0 < r)
    (ht : t ∈ Icc 0 (step n)) :
    stationary n k r t ↔ (t = 0 ∨ t = step n) ∧ r < cos t ∧ K n t r = k := by
  constructor
  · rintro ⟨h,hf,hg⟩
    rw [deriv_force k h] at hf
    rw [deriv_torque k h] at hg
    have hf' := (mul_eq_zero.mp hf).resolve_left hk.ne'
    have hg' := (mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr hk.ne') hr.ne')
    have hb := radial_interior hn hr ht h hf'
    exact ⟨(localization hn hk hr (hb.trans_le (cos_le_one _)) ht.1 ht.2).mp hg',
      hb,(compare_force hn hr hb k).1.mp hf'⟩
  · rintro ⟨ha,hb,he⟩
    have hu := hb.trans_le (cos_le_one _)
    have h : regular n r t := fun i _ => gap_pos hr hu (cos_le_one _)
    refine ⟨h,?_,?_⟩
    · rw [deriv_force k h,(compare_force hn hr hb k).1.mpr he,mul_zero]
    · rw [deriv_torque k h,(localization hn hk hr hu ht.1 ht.2).mpr ha,mul_zero]
end Polygon
end

noncomputable section
namespace Polygon
open Real Filter
open Set (Icc Ioo)
open scoped Topology
set_option maxHeartbeats 700000

/-! Analytic continuation in the radial variable using signed distances
for projections equal to either endpoint. -/

def rt (k c r : ℝ) := if c = 1 then exp (-k*(1-r))
  else if c = -1 then -exp (-k*(1+r))
  else (c-r) * W k r c
def extForce (n : ℕ) (k t r : ℝ) :=
  ∑ i ∈ Finset.range n, rt k (cos (angle n t i)) r

theorem ext_val (n : ℕ) (k t : ℝ) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    extForce n k t r = force n k r t := by
  apply Finset.sum_congr rfl
  intro i _
  generalize cos (angle n t i) = c
  unfold rt W
  split_ifs with h h
  · subst c
    have hd : D r 1 = 1-r := by
      unfold D gap
      rw [show 1+r^2-2*r*1=(1-r)^2 by ring,sqrt_sq (sub_nonneg.mpr hr.2.le)]
    rw [hd]
    have hp := sub_pos.mpr hr.2
    field_simp
  · subst c
    have hd : D r (-1) = 1+r := by
      unfold D gap
      rw [show 1+r^2-2*r*(-1)=(1+r)^2 by ring,sqrt_sq (by linarith [hr.1])]
    rw [hd]
    have hp : 0 < 1+r := by linarith [hr.1]
    field_simp
    ring
  · rfl

theorem ext_analytic (n : ℕ) (k t : ℝ) : AnalyticOnNhd ℝ (extForce n k t) Set.univ := by
  intro r _
  apply Finset.analyticAt_sum
  intro i _
  have h1 := neg_one_le_cos (angle n t i)
  have h2 := cos_le_one (angle n t i)
  generalize cos (angle n t i) = c at *
  unfold rt
  split_ifs with u v
  · exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).rexp'
  · exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).rexp'.neg
  have hp : 0 < gap r c := by
    have hu : c < 1 := lt_of_le_of_ne h2 u
    have hv : -1 < c := lt_of_le_of_ne h1 (Ne.symm v)
    unfold gap
    nlinarith [sq_nonneg (r-c)]
  have hg : AnalyticAt ℝ (fun x => gap x c) r := by
    unfold gap
    exact (analyticAt_const.add (analyticAt_id.pow 2)).sub
      ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
  have hd : AnalyticAt ℝ (fun x => D x c) r :=
    (Real.contDiffAt_sqrt hp.ne').analyticAt.comp_of_eq' hg rfl
  exact (analyticAt_const.sub analyticAt_id).mul
    ((analyticAt_const.mul hd).rexp'.fun_div hd (sqrt_pos.mpr hp).ne')

theorem ext_large_bound {k c r : ℝ} (hk : 0 < k) (hr : 1 < r)
    (hc : -1 ≤ c) (hu : c ≤ 1) (he : c ≠ 1) : -1 ≤ rt k c r ∧ rt k c r < 0 := by
  rw [rt, if_neg he]
  split_ifs with h
  · have hp : -k*(1+r) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (by linarith)
    exact ⟨neg_le_neg (exp_le_one_iff.mpr hp.le),neg_neg_of_pos (exp_pos _)⟩
  have hd : 0 < gap r c := by
    unfold gap
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  have hp : 0 < D r c := sqrt_pos.mpr hd
  have hsq : (D r c)^2 = 1+r^2-2*r*c := sq_sqrt hd.le
  have hle : r-c ≤ D r c := by nlinarith
  have e : exp (-k*D r c) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hp.le)
  unfold W
  refine ⟨?_,mul_neg_of_neg_of_pos (by linarith) (div_pos (exp_pos _) hp)⟩
  rw [← mul_div_assoc, le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonpos_left e (show c-r ≤ 0 by linarith)]

theorem ext_nonzero {n : ℕ} (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    ∃ r, extForce n k t r ≠ 0 := by
  classical
  by_cases h : ∃ i ∈ Finset.range n, cos (angle n t i) = 1
  · obtain ⟨i,hi,hi'⟩ := h
    let r := 1+((n:ℝ)+1)/k
    have hr : 1 < r := by unfold r; exact lt_add_of_pos_right _ (by positivity)
    have hb (j : ℕ) : -1 ≤ rt k (cos (angle n t j)) r := by
      by_cases he : cos (angle n t j) = 1
      · rw [rt,if_pos he]
        linarith [exp_pos (-k*(1-r))]
      exact (ext_large_bound hk hr (neg_one_le_cos _) (cos_le_one _) he).1
    have hh := Finset.sum_le_sum (s := (Finset.range n).erase i) (fun j _ => hb j)
    rw [Finset.sum_const,Finset.card_erase_of_mem hi,Finset.card_range,nsmul_eq_mul] at hh
    have he : -k*(1-r) = (n:ℝ)+1 := by unfold r; field_simp; ring
    have hc : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    refine ⟨r,ne_of_gt ?_⟩
    unfold extForce
    rw [← Finset.sum_erase_add _ _ hi,hi',rt,if_pos rfl,he]
    linarith [add_one_le_exp ((n:ℝ)+1)]
  · push_neg at h
    refine ⟨2,ne_of_lt (Finset.sum_neg ?_ ⟨0,Finset.mem_range.mpr (by omega)⟩)⟩
    exact fun i hi => (ext_large_bound hk (by norm_num : (1:ℝ) < 2)
      (neg_one_le_cos _) (cos_le_one _) (h i hi)).2

theorem finite_analytic {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ r, f r ≠ 0) :
    {x ∈ Icc (0:ℝ) 1 | f x = 0}.Finite := by
  let U (x : ℝ) := {y | y ≠ x → f y ≠ 0}
  have hu (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) : U x ∈ 𝓝 x := by
    have hz : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
      by_contra hc
      have hfreq : ∃ᶠ y in 𝓝[≠] x, f y = 0 := hc
      have he := h.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ x) hfreq
      obtain ⟨r,hr⟩ := hne
      exact hr (he (Set.mem_univ r))
    exact eventually_nhdsWithin_iff.mp hz
  obtain ⟨s,_,hs⟩ := isCompact_Icc.elim_nhds_subcover U hu
  apply (Finset.finite_toSet s).subset
  intro x hx
  obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hs hx.1)
  have hxy : x = y := Classical.byContradiction fun hne' => he hne' hx.2
  exact hxy.symm ▸ hy

theorem finite_radii {n : ℕ} (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    {r ∈ Ioo 0 (cos t) | force n k r t = 0}.Finite := by
  apply (finite_analytic (ext_analytic n k t) (ext_nonzero hn hk t)).subset
  rintro r ⟨hr,h⟩
  have hu := hr.2.trans_le (cos_le_one _)
  exact ⟨⟨hr.1.le,hu.le⟩,(ext_val n k t ⟨hr.1,hu⟩).trans h⟩
end Polygon
end

noncomputable section
namespace Polygon
open Real Set
set_option maxHeartbeats 1400000

/-! A rational bound at the edge threshold and the discrete Poisson sum. -/

def rat (t : ℝ) := (1+6*t^2+t^4)/(2*(1+t^2)^2)
def aux (t : ℝ) := log t + 2*t*(1-t)/(1+t^2) - log (rat t)

theorem aux_mono : MonotoneOn aux (Ioi 0) := by
  have hd (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ aux t ∧ 0 ≤ deriv aux t := by
    have a := hasDerivAt_id' t
    have b := (a.pow 2).const_add 1
    have c := (((a.pow 2).const_mul 6).const_add 1).add (a.pow 4)
    have d := (b.pow 2).const_mul 2
    have e := c.div d (by dsimp; positivity)
    have h := ((a.log ht.ne').add
      (((a.const_mul 2).mul (a.const_sub 1)).div b (by dsimp; positivity))).sub
      (e.log (by dsimp; positivity))
    have he : HasDerivAt aux
        ((t-1)^2*(t+1)*(t^3*((t-1)^2+t+11)+3*t+1) /
        (t*(1+t^2)^2*(1+6*t^2+t^4))) t := by
      convert h using 1
      norm_num
      field_simp
      ring
    exact ⟨he.differentiableAt,by rw [he.deriv]; positivity⟩
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).1.differentiableWithinAt)
  exact fun x hx => (hd x (interior_subset hx)).2

theorem rat_sign {t s : ℝ} (ht : 0 < t) (hs : s ≤ 2*t/(1+t^2)) :
    (t ≤ 1 → t*exp (s*(1-t)) ≤ rat t) ∧
    (1 ≤ t → rat t ≤ t*exp (s*(1-t))) := by
  have h0 : aux 1 = 0 := by norm_num [aux,rat]
  have h1 : 0 < rat t := by unfold rat; positivity
  have h2 : exp (log t + s*(1-t)) = t*exp (s*(1-t)) := by rw [exp_add,exp_log ht]
  have h3 : 2*t*(1-t)/(1+t^2) = 2*t/(1+t^2)*(1-t) := by ring
  constructor
  · intro hx
    have e := aux_mono (show t ∈ Ioi (0:ℝ) from ht) (show (1:ℝ) ∈ Ioi 0 by norm_num) hx
    rw [h0,aux,h3] at e
    rw [← h2,← exp_log h1,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)]
  · intro hx
    have e := aux_mono (show (1:ℝ) ∈ Ioi 0 by norm_num) (show t ∈ Ioi (0:ℝ) from ht) hx
    rw [h0,aux,h3] at e
    rw [← h2,← exp_log h1,exp_le_exp]
    linarith [mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hx)]

theorem rat_repr {s d z : ℝ} (hs : 0 < s) (_hd : 0 < d) (hz : 0 < z)
    (he : s^2+d^2 = 2*z) :
    rat (d/s) = (1+s^2*d^2/z^2)/2 := by
  have e : 1+(d/s)^2 = 2*z/s^2 := by field_simp; linarith
  have alg (t : ℝ) : rat t = (1 + (2*t/(1+t^2))^2)/2 := by
    unfold rat
    field_simp
    ring
  have hf : 2*(d/s)/(1+(d/s)^2) = s*d/z := by
    rw [e]
    field_simp
    ring
  rw [alg,hf,div_pow,mul_pow]

theorem majorant {r c : ℝ} (hr : 0 < r) (hu : r < 1) (hl : -1 ≤ c) (hc : c ≤ 1) :
    (c-r)*W 1 r c ≤ scale r * exp (-scale r)/2 *
      ((c-r)/gap r c + scale r^2*((c-r)/(1-r*c)^2)) := by
  let s := scale r
  let d := D r c
  let z := 1-r*c
  have hs : 0 < s := sqrt_pos.mpr (by nlinarith)
  have hd : 0 < d := sqrt_pos.mpr (gap_pos hr hu hc)
  have hz : 0 < z := by unfold z; nlinarith
  have ds : d^2 = 1+r^2-2*r*c := sq_sqrt (gap_pos hr hu hc).le
  have ss : s^2 = 1-r^2 := sq_sqrt (by nlinarith)
  have e : s^2+d^2=2*z := by unfold z; linarith
  have hdz : z ≤ d := by
    have h : 0 ≤ r^2*(1-c^2) := mul_nonneg (sq_nonneg _) (by nlinarith)
    unfold z at *
    nlinarith
  have ht : 0 < d/s := div_pos hd hs
  have hbound : s ≤ 2*(d/s)/(1+(d/s)^2) := by
    have eq : 1+(d/s)^2 = 2*z/s^2 := by field_simp; linarith
    rw [eq,show 2*(d/s)/(2*z/s^2) = s*(d/z) by field_simp; ring]
    exact le_mul_of_one_le_right hs.le ((one_le_div hz).mpr hdz)
  have h := rat_sign ht hbound
  have hq : (c-r) * (d/s * exp (s*(1-d/s))) ≤ (c-r)*rat (d/s) := by
    rcases le_total r c with hr'|hr'
    · exact mul_le_mul_of_nonneg_left (h.1 (by rw [div_le_iff₀ hs]; nlinarith)) (sub_nonneg.mpr hr')
    · exact mul_le_mul_of_nonpos_left (h.2 (by rw [le_div_iff₀ hs]; nlinarith)) (sub_nonpos.mpr hr')
  rw [rat_repr hs hd hz e, show s*(1-d/s)=s-d by field_simp, exp_sub] at hq
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ s / (d^2*exp s) by positivity)
  change (c-r)*(exp (-1*d)/d) ≤ s * exp (-s)/2 *
    ((c-r)/(1+r^2-2*r*c) + s^2*((c-r)/z^2))
  rw [← ds, neg_one_mul, exp_neg, exp_neg]
  convert hm using 1 <;> field_simp <;> ring
end Polygon
end

noncomputable section
namespace Polygon
open Real Finset
open Set (Ioo)
open scoped Topology
set_option maxHeartbeats 800000

def auxP (x t : ℝ) (m : ℕ) :=
  x^m * (cos (m*t) - x*cos (m*t-t)) / gap x (cos t)

theorem auxP_diff {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (t : ℝ) (m : ℕ) :
    auxP x t m - auxP x t (m+1) = x^m*cos (m*t) := by
  have hp := gap_pos hx.1 hx.2 (cos_le_one t)
  unfold auxP
  rw [pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_right,cos_add,cos_sub]
  field_simp
  unfold gap
  ring

theorem harmonic_cos {n m : ℕ} (hn : 3 ≤ n) (hm : m < n) (hp : 0 < m) (t : ℝ) :
    ∑ i ∈ range n, cos (m * angle n t i) = 0 := by
  have he : (m:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h := harmonic hn hm (t+π/2/m)
  have e (i : ℕ) : m*angle n (t+π/2/m) i = m*angle n t i + π/2 := by
    unfold angle
    field_simp
    ring
  simpa only [e,sin_add_pi_div_two] using h

theorem auxP_end {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (i : ℕ) :
    auxP x (angle n (step n) i) n =
      -(x^n) * auxP x (angle n (step n) i) 0 := by
  let t := angle n (step n) i
  have he : n*t = π+i*(2*π) := by
    unfold t angle
    rw [← (step_spec hn).2]
    ring
  have e1 : cos (n*t) = -1 := by rw [he,cos_add_nat_mul_two_pi,cos_pi]
  have e2 : cos (n*t-t) = -cos t := by
    rw [he,show π+i*(2*π)-t = π-t+i*(2*π) by ring,cos_add_nat_mul_two_pi,cos_pi_sub]
  change auxP x t n = -(x^n)*auxP x t 0
  unfold auxP
  rw [e1,e2,Nat.cast_zero,zero_mul,cos_zero,zero_sub,cos_neg,pow_zero]
  ring

def poisson (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, (1-x^2)/gap x (cos (angle n (step n) i))

theorem poisson_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    poisson n x = n * ((1-x^n)/(1+x^n)) := by
  let t (i : ℕ) := angle n (step n) i
  let f (m : ℕ) := ∑ i ∈ range n, auxP x (t i) m
  have hd (m : ℕ) (hm : m < n) : f m - f (m+1) = if m = 0 then (n:ℝ) else 0 := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    simp_rw [auxP_diff hx]
    by_cases h : m = 0
    · simp [h]
    rw [if_neg h, ← Finset.mul_sum,harmonic_cos hn hm (Nat.pos_of_ne_zero h),mul_zero]
  have e : f 0 - f n = (n:ℝ) := by
    calc
      _ = ∑ m ∈ range n, (f m-f (m+1)) := (sum_range_sub' f n).symm
      _ = ∑ m ∈ range n, (if m = 0 then (n:ℝ) else 0) :=
        sum_congr rfl (fun m h => hd m (mem_range.mp h))
      _ = _ := by rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))]
  have ef : f n = -(x^n)*f 0 := by
    unfold f
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => auxP_end hn x i
  have h0 : 2*f 0 - n = poisson n x := by
    have hc : ∑ _i ∈ range n, (1:ℝ) = n := by simp
    unfold f poisson
    rw [Finset.mul_sum,← hc,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    change 2*auxP x (t i) 0 - 1 = (1-x^2)/gap x (cos (t i))
    unfold auxP
    rw [Nat.cast_zero,zero_mul,cos_zero,zero_sub,cos_neg,pow_zero]
    have hp := gap_pos hx.1 hx.2 (cos_le_one (t i))
    field_simp
    unfold gap
    ring
  have hpx := hx.1
  rw [ef] at e
  rw [← h0]
  field_simp
  nlinarith

theorem poisson_der {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    (∑ i ∈ range n, 2*((1+x^2)*cos (angle n (step n) i)-2*x) /
      gap x (cos (angle n (step n) i))^2) < 0 := by
  have hd : HasDerivAt (poisson n)
      (∑ i ∈ range n, 2*((1+x^2)*cos (angle n (step n) i)-2*x) /
        gap x (cos (angle n (step n) i))^2) x := by
    apply HasDerivAt.sum
    intro i hi
    let c := cos (angle n (step n) i)
    have hp : 0 < gap x c := gap_pos hx.1 hx.2 (cos_le_one _)
    have hg : HasDerivAt (fun y => gap y c) (2*x-2*c) x := by
      have a := hasDerivAt_id' x
      convert (((a.pow 2).const_add 1).sub ((a.const_mul 2).mul_const c)) using 1
      norm_num
    have ha : HasDerivAt (fun y : ℝ => 1-y^2) (-(2*x)) x := by
      simpa using ((hasDerivAt_id' x).pow 2).const_sub 1
    convert ha.div hg hp.ne' using 1
    dsimp only [c,gap]
    ring
  have hx0 := hx.1
  have h := ((hasDerivAt_id' x).pow n)
  have h' := (((h.const_sub 1).div (h.const_add 1) (by dsimp; positivity)).const_mul (n:ℝ))
  have he : poisson n =ᶠ[𝓝 x] (fun y => n*((1-y^n)/(1+y^n))) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) (fun _ hy => poisson_eq hn hy)
  rw [hd.unique (h'.congr_of_eventuallyEq he)]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply mul_neg_of_pos_of_neg hn0
  apply div_neg_of_neg_of_pos _ (by positivity)
  nlinarith [show 0 < (n:ℝ)*x^(n-1) by positivity]
end Polygon

namespace Polygon
open Real Finset
open Set (Ioo)
set_option maxHeartbeats 700000

theorem first_sum {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    (∑ i ∈ range n, (cos (angle n (step n) i)-r)/gap r (cos (angle n (step n) i))) < 0 := by
  have hx := hr.1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : poisson n r < n := by
    rw [poisson_eq hn hr]
    exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr
      (by linarith [pow_pos hx n])) hn0).trans_eq (mul_one _)
  apply neg_of_mul_neg_right _ (show 0 ≤ 2*r by positivity)
  apply lt_of_eq_of_lt _ (sub_neg.mpr h)
  have hc : ∑ _i ∈ range n, (1:ℝ) = n := by simp
  unfold poisson
  rw [Finset.mul_sum,← hc,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hp := gap_pos hx hr.2 (cos_le_one (angle n (step n) i))
  field_simp
  unfold gap
  ring

theorem second_sum {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    (∑ i ∈ range n, (cos (angle n (step n) i)-r)/(1-r*cos (angle n (step n) i))^2) < 0 := by
  have hx0 := hr.1
  have hs : 0 < scale r := sqrt_pos.mpr (by nlinarith [hr.2])
  have he : scale r ^ 2 = 1-r^2 := sq_sqrt (by nlinarith [hr.2])
  let x := r/(1+scale r)
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨by unfold x; positivity,
    (div_lt_one (by positivity)).mpr (by linarith [hr.2])⟩
  have hxr : (1+x^2)*r = 2*x := by
    unfold x
    field_simp
    linear_combination (r*(1+scale r)) * he
  have aux (c : ℝ) (hc : c ≤ 1) :
      (c-r)/(1-r*c)^2 = (1+x^2)/2 * (2*((1+x^2)*c-2*x)/gap x c^2) := by
    have hgap : gap x c = (1+x^2)*(1-r*c) := by
      unfold gap
      linear_combination c*hxr
    rw [hgap,← hxr]
    have hp : 0 < 1-r*c := by nlinarith [hr.2]
    field_simp
    ring
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg
    (show 0 < (1+x^2)/2 by positivity) (poisson_der hn hx))
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => aux _ (cos_le_one _)

theorem edge_one {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    force n 1 r (step n) < 0 := by
  have hs : 0 < scale r := sqrt_pos.mpr (by nlinarith [hr.1,hr.2])
  apply lt_of_le_of_lt (Finset.sum_le_sum (s := range n) (fun i _ =>
    majorant hr.1 hr.2 (neg_one_le_cos (angle n (step n) i)) (cos_le_one _)))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (by positivity) (add_neg (first_sum hn hr)
    (mul_neg_of_pos_of_neg (by positivity) (second_sum hn hr)))
end Polygon
end


noncomputable section
namespace Polygon
open Real Finset Filter
open Set (Ioo Icc)
open scoped Topology
set_option maxHeartbeats 700000

theorem center_slope {n : ℕ} (hn : 3 ≤ n) (t k : ℝ) :
    force n k 0 t = 0 ∧ HasDerivAt (fun x => force n k x t)
      (exp (-k) * ((n:ℝ)/2) * (k-1)) 0 := by
  constructor
  · unfold force W D gap
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), add_zero,mul_zero,zero_mul,
      sub_zero,sqrt_one,mul_one,div_one,← Finset.sum_mul,cos_sum hn, zero_mul]
  have h (c : ℝ) : HasDerivAt (fun x => (c-x)*W k x c)
      (exp (-k) * ((k+1)*c^2-1)) 0 := by
    have id' := hasDerivAt_id' (0:ℝ)
    have hd : D 0 c = 1 := by norm_num [D,gap]
    have dg : HasDerivAt (fun x => gap x c) (-2*c) 0 := by
      convert (((id'.pow 2).const_add 1).sub ((id'.const_mul 2).mul_const c)) using 1
      norm_num
    have dd : HasDerivAt (fun x => D x c) (-c) 0 := by
      convert dg.sqrt (by norm_num [gap]) using 1
      change -c = -2*c/(2*D 0 c)
      rw [hd]
      ring
    convert (id'.const_sub c).mul (((dd.const_mul (-k)).exp).div dd (by simp [hd])) using 1
    rw [hd]
    ring
  have e : (∑ i ∈ range n, exp (-k) * ((k+1)*cos (angle n t i)^2-1)) =
      exp (-k) * ((n:ℝ)/2) * (k-1) := by
    rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,cos_sq_sum hn,
      sum_const,card_range,nsmul_eq_mul]
    ring
  rw [← e]
  exact HasDerivAt.sum (fun i _ => h (cos (angle n t i)))

theorem step_cos {n : ℕ} (hn : 3 ≤ n) : cos (step n) ∈ Ioo (0:ℝ) 1 := by
  have hp := (step_spec hn).1
  have hu := step_lt hn (by omega : 2 < n)
  norm_num at hu
  have hb : step n < π/2 := by linarith
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith,hb⟩,?_⟩
  exact (strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hp.le,by linarith⟩ hp).trans_eq cos_zero

theorem edge_end {n : ℕ} (hn : 3 ≤ n) (k : ℝ) :
    force n k (cos (step n)) (step n) < 0 := by
  let t := step n
  have hb := step_cos hn
  have hp : regular n (cos t) t := fun i _ => gap_pos hb.1 hb.2 (cos_le_one _)
  have ht : t ∈ Icc 0 (step n) := ⟨(step_spec hn).1.le,le_rfl⟩
  have nonpos : force n k (cos t) t ≤ 0 :=
    Finset.sum_nonpos fun i hi => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (max_proj hn ht (mem_range.mp hi)))
      (div_pos (exp_pos _) (sqrt_pos.mpr (hp i hi))).le
  exact lt_of_le_of_ne nonpos (fun h => (lt_irrefl _ (radial_interior hn hb.1 ht hp h)))

theorem edge_exists {n : ℕ} (hn : 3 ≤ n) {k : ℝ} :
    (∃ r ∈ Ioo 0 (cos (step n)), force n k r (step n) = 0) ↔ 1 < k := by
  have hb := step_cos hn
  constructor
  · rintro ⟨r,hr,he⟩
    have hlt := edge_one hn (show r ∈ Ioo (0:ℝ) 1 from ⟨hr.1,hr.2.trans hb.2⟩)
    by_contra! h
    exact (not_le.mpr hlt) ((compare_force hn hr.1 hr.2 1).2.1.mpr
      (((compare_force hn hr.1 hr.2 k).1.mp he).trans_le h))
  intro hk
  obtain ⟨h0,hd⟩ := center_slope hn (step n) k
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < exp (-k) * ((n:ℝ)/2) * (k-1) :=
    mul_pos (by positivity) (sub_pos.mpr hk)
  have ev := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  have ev' : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (cos (step n)) := Ioo_mem_nhdsGT hb.1
  obtain ⟨x,hx,hxp⟩ := (ev'.and ev).exists
  simp only [smul_eq_mul,zero_add,h0,sub_zero] at hxp
  have hx' : 0 < force n k x (step n) := by
    by_contra! bad
    exact (not_le.mpr hxp) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx.1.le) bad)
  have hu := edge_end hn k
  have hc : ContinuousOn (fun r => force n k r (step n)) (Icc x (cos (step n))) := by
    intro r hr
    have hr' : r ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_le hr.1,hr.2.trans_lt hb.2⟩
    exact ((ext_analytic n k (step n) r (Set.mem_univ _)).continuousAt.congr
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr') (fun _ h => ext_val _ _ _ h))).continuousWithinAt
  obtain ⟨r,hr,he⟩ := isPreconnected_Icc.intermediate_value
    (Set.right_mem_Icc.mpr hx.2.le) (Set.left_mem_Icc.mpr hx.2.le) hc
    (show (0:ℝ) ∈ Icc (force n k (cos (step n)) (step n)) (force n k x (step n)) from
      ⟨hu.le,hx'.le⟩)
  refine ⟨r,⟨hx.1.trans_le hr.1,lt_of_le_of_ne hr.2 ?_⟩,he⟩
  intro e
  rw [e] at he
  exact hu.ne he
end Polygon
end



noncomputable section
namespace Polygon
open Real Filter Set
open scoped Topology
set_option maxHeartbeats 600000

/-! Finite closed blocks and the recursive test between derivative zeros. -/

theorem not_flat {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ) (hne : ∃ r, f r ≠ 0)
    (x : ℝ) : ∃ m : ℕ, iteratedDeriv m f x ≠ 0 := by
  by_contra! e
  have ev : ∀ᶠ y in 𝓝 x, f y = 0 := by
    filter_upwards [(h x (mem_univ _)).hasFPowerSeriesAt.eventually_hasSum_sub] with y hy
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars,e,zero_div,smul_zero] at hy
    exact hy.unique hasSum_zero
  have he := h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ x) ((ev.filter_mono nhdsWithin_le_nhds).frequently)
  obtain ⟨r,hr⟩ := hne
  exact hr (he (mem_univ r))

def Block (f : ℝ → ℝ) (z : ℝ × ℝ × ℕ) : Prop :=
  z.1 < z.2.1 ∧ ∀ y ∈ Icc z.1 z.2.1, iteratedDeriv z.2.2 f y ≠ 0

theorem finite_blocks {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ) (hne : ∃ r, f r ≠ 0) :
    ∃ B : Finset (ℝ × ℝ × ℕ), (∀ z ∈ B, Block f z) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∃ z ∈ B, x ∈ Ioo z.1 z.2.1 := by
  classical
  have ex (x : ℝ) : ∃ z : ℝ × ℝ × ℕ, Block f z ∧ x ∈ Ioo z.1 z.2.1 := by
    obtain ⟨m,hm⟩ := not_flat h hne x
    have hc : ContinuousAt (iteratedDeriv m f) x := by
      rw [iteratedDeriv_eq_iterate]
      exact ((h x (mem_univ _)).iterated_deriv m).continuousAt
    obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc.eventually_ne hm : {y | iteratedDeriv m f y ≠ 0} ∈ 𝓝 x)
    obtain ⟨u,hu,hux⟩ := exists_between hab.1
    obtain ⟨v,hxv,hv⟩ := exists_between hab.2
    exact ⟨(u,v,m),⟨hux.trans hxv,fun y hy => hs ⟨hu.trans_le hy.1,hy.2.trans_lt hv⟩⟩,hux,hxv⟩
  choose z hz using ex
  obtain ⟨s,_,hs⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun x => Ioo (z x).1 (z x).2.1) (fun x _ => isOpen_Ioo.mem_nhds (hz x).2)
  refine ⟨s.image z,?_,?_⟩
  · intro w hw
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
    exact (hz x).1
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨z y,Finset.mem_image_of_mem _ hy,hy'⟩

theorem gap_test {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f univ) {a b : ℝ} (hab : a < b)
    (hne : ∀ x ∈ Ioo a b, deriv f x ≠ 0) :
    (∃ x ∈ Ioo a b, f x = 0) ↔ f a*f b < 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (h x (mem_univ _)).continuousAt)
  have inj : InjOn f (Icc a b) := by
    intro x hx y hy e
    have aux (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u < v)
        (he : f u = f v) : False := by
      obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero huv hc.continuousOn he
      exact hne z ⟨hu.1.trans_lt hz.1,hz.2.trans_le hv.2⟩ hz'
    rcases lt_trichotomy x y with l|l|l
    · exact (aux x y hx hy l e).elim
    · exact l
    exact (aux y x hy hx l e.symm).elim
  constructor
  · rintro ⟨x,hx,he⟩
    have ha : f a ≠ 0 := fun e => hx.1.ne (inj (left_mem_Icc.mpr hab.le)
      (Ioo_subset_Icc_self hx) (e.trans he.symm))
    have hb : f b ≠ 0 := fun e => hx.2.ne (inj (Ioo_subset_Icc_self hx)
      (right_mem_Icc.mpr hab.le) (he.trans e.symm))
    have nb : f b ∉ Icc (f a) 0 ∧ f b ∉ Icc 0 (f a) := by
      rw [← he]
      constructor
      · intro hh
        obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hx.1.le hc.continuousOn hh
        exact (hr.2.trans_lt hx.2).ne (inj ⟨hr.1,hr.2.trans hx.2.le⟩
          (right_mem_Icc.mpr hab.le) hr')
      · intro hh
        obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hx.1.le hc.continuousOn hh
        exact (hr.2.trans_lt hx.2).ne (inj ⟨hr.1,hr.2.trans hx.2.le⟩
          (right_mem_Icc.mpr hab.le) hr')
    have na : f a ∉ Icc 0 (f b) ∧ f a ∉ Icc (f b) 0 := by
      rw [← he]
      constructor
      · intro hh
        obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hx.2.le hc.continuousOn hh
        exact (hx.1.trans_le hr.1).ne (inj (left_mem_Icc.mpr hab.le)
          ⟨hx.1.le.trans hr.1,hr.2⟩ hr'.symm)
      · intro hh
        obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hx.2.le hc.continuousOn hh
        exact (hx.1.trans_le hr.1).ne (inj (left_mem_Icc.mpr hab.le)
          ⟨hx.1.le.trans hr.1,hr.2⟩ hr'.symm)
    rcases ha.lt_or_lt with a'|a' <;> rcases hb.lt_or_lt with b'|b'
    · exact (le_total (f a) (f b)).elim (fun e => (nb.1 ⟨e,b'.le⟩).elim)
        (fun e => (na.2 ⟨e,a'.le⟩).elim)
    · exact mul_neg_of_neg_of_pos a' b'
    · exact mul_neg_of_pos_of_neg a' b'
    · exact (le_total (f a) (f b)).elim (fun e => (na.1 ⟨a'.le,e⟩).elim)
        (fun e => (nb.2 ⟨b'.le,e⟩).elim)
  · intro he
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Icc a b, f x = 0 := by
      rcases mul_neg_iff.mp he with ⟨a',b'⟩|⟨a',b'⟩
      · exact intermediate_value_Icc' hab.le hc.continuousOn ⟨b'.le,a'.le⟩
      · exact intermediate_value_Icc hab.le hc.continuousOn ⟨a'.le,b'.le⟩
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,hx'⟩
    · rintro rfl; rw [hx',zero_mul] at he; exact (lt_irrefl _ he)
    · rintro rfl; rw [hx',mul_zero] at he; exact (lt_irrefl _ he)
end Polygon
end

noncomputable section
namespace Polygon
open Real Finset Filter
open Set (Ioo Icc)
open scoped Topology

theorem end_lower {k c : ℝ} (hk : 0 < k) (hc : c ≤ 1) : -1/k ≤ rt k c 1 := by
  have helper (d : ℝ) (hd : 0 < d) : -1/k ≤ -(d/2)*exp (-k*d) := by
    rw [neg_mul k d,exp_neg,neg_div,neg_mul,neg_le_neg_iff,← div_eq_mul_inv,
        div_le_div_iff₀ (exp_pos _) hk]
    nlinarith [add_one_le_exp (k*d)]
  rw [rt]
  split_ifs with h h'
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hk.le) (exp_pos _).le
  · simpa only [show (1:ℝ)+1=2 by norm_num,div_self (by norm_num : (2:ℝ) ≠ 0),neg_mul,
      one_mul] using helper 2 (by norm_num)
  · have hp : 0 < gap 1 c := by unfold gap; linarith [lt_of_le_of_ne hc h]
    have hd : 0 < D 1 c := sqrt_pos.mpr hp
    have he : (D 1 c)^2 = 1+1^2-2*1*c := sq_sqrt hp.le
    apply (helper (D 1 c) hd).trans_eq
    unfold W
    field_simp
    linear_combination -exp (-(k*D 1 c)) * he

theorem vertex_end_pos {n : ℕ} (hn : 3 ≤ n) : 0 < extForce n ((n:ℝ)+1) 0 1 := by
  let k := (n:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have hz : 0 ∈ range n := mem_range.mpr (by omega)
  have h := sum_le_sum (s := (range n).erase 0)
    (fun i _ => end_lower hk (cos_le_one (angle n 0 i)))
  rw [sum_const,card_erase_of_mem hz,card_range,nsmul_eq_mul] at h
  have h0 : rt k (cos (angle n 0 0)) 1 = 1 := by simp [rt,angle]
  change 0 < ∑ i ∈ range n, rt k (cos (angle n 0 i)) 1
  rw [← sum_erase_add _ _ hz,h0]
  have hu : ((n-1:ℕ):ℝ) < k := by
    have hc : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    unfold k; linarith
  have he : -1 < ((n-1:ℕ):ℝ)*(-1/k) := by
    rw [← mul_div_assoc,lt_div_iff₀ hk]
    linarith
  linarith

theorem vertex_bdd {n : ℕ} (hn : 3 ≤ n) : BddAbove (spectrum n 0) := by
  classical
  have local_b (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ∃ M : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Ioo (0:ℝ) 1 → K n 0 y ≤ M := by
    by_cases h : x = 0
    · subst x
      obtain ⟨h0,hd⟩ := center_slope hn 0 2
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hp : 0 < exp (-(2:ℝ)) * ((n:ℝ)/2) * (2-1) := by norm_num; positivity
      have ev := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
      refine ⟨2,?_⟩
      filter_upwards [eventually_nhdsWithin_iff.mp ev] with y hy
      intro hyy
      have hh := hy hyy.1
      simp only [smul_eq_mul,zero_add,h0,sub_zero] at hh
      apply (compare_force hn hyy.1 (by simpa using hyy.2 : y < cos 0) 2).2.1.mp
      by_contra! e
      exact (not_le.mpr hh) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hyy.1.le) e.le)
    obtain ⟨M,hM⟩ : ∃ M, 0 < extForce n M 0 x := by
      rcases hx.2.lt_or_eq with hl|hl
      · have hx0 := lt_of_le_of_ne hx.1 (Ne.symm h)
        obtain ⟨M,_,hm⟩ := tilt_large hn hx0 (by simpa using hl : x < cos 0)
        rw [tilt_eq,mul_pos_iff_of_pos_left (exp_pos _)] at hm
        exact ⟨M,by rw [ext_val _ _ _ ⟨hx0,hl⟩]; exact hm⟩
      · subst x; exact ⟨_,vertex_end_pos hn⟩
    refine ⟨M,?_⟩
    filter_upwards [((ext_analytic n M 0 x (Set.mem_univ _)).continuousAt.eventually
      (lt_mem_nhds hM))] with y hy
    intro hyr
    exact (compare_force hn hyr.1 (by simpa using hyr.2 : y < cos 0) M).2.1.mp
      (le_of_lt (by rw [← ext_val _ _ _ hyr]; exact hy))
  choose! M hM using local_b
  let U (x : ℝ) := {y : ℝ | y ∈ Ioo (0:ℝ) 1 → K n 0 y ≤ M x}
  obtain ⟨s,_,hs⟩ := isCompact_Icc.elim_nhds_subcover U hM
  obtain ⟨a,ha⟩ := (s.finite_toSet.image M).bddAbove
  refine ⟨a,?_⟩
  rintro z ⟨y,hy,rfl⟩
  rw [cos_zero] at hy
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hs (Set.Ioo_subset_Icc_self hy))
  exact (h hy).trans (ha ⟨x,hx,rfl⟩)
end Polygon
end

noncomputable section
namespace Polygon
open Real Set
set_option maxHeartbeats 600000

/-! Main results. Each solution in the fundamental chamber represents one
dihedral orbit. All radii and scales are expressed in circumradius units. -/

def orbits (n : ℕ) (k t : ℝ) := {r | 0 < r ∧ stationary n k r t}
def low (n : ℕ) := sInf (spectrum n 0)
def high (n : ℕ) := sSup (spectrum n 0)

theorem axial {n : ℕ} (hn : 3 ≤ n) {k t : ℝ} (hk : 0 < k) (ht : t = 0 ∨ t = step n) :
    orbits n k t = {r ∈ Ioo 0 (cos t) | force n k r t = 0} := by
  have hs : t ∈ Icc 0 (step n) := by
    rcases ht with rfl|rfl
    · exact ⟨le_rfl,(step_spec hn).1.le⟩
    · exact ⟨(step_spec hn).1.le,le_rfl⟩
  ext r
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨_,hb,h⟩ := (orbit_rule hn hk hr hs).mp he
    exact ⟨⟨hr,hb⟩,(compare_force hn hr hb k).1.mpr h⟩
  · rintro ⟨⟨hr,hb⟩,he⟩
    exact ⟨hr,(orbit_rule hn hk hr hs).mpr ⟨ht,hb,(compare_force hn hr hb k).1.mp he⟩⟩

theorem classification {n : ℕ} (hn : 3 ≤ n) {k : ℝ} (hk : 0 < k) :
    (∀ t ∈ Icc 0 (step n), ∀ r : ℝ, 0 < r →
      (stationary n k r t ↔ (t = 0 ∨ t = step n) ∧ r < cos t ∧ K n t r = k)) ∧
    (orbits n k 0).Finite ∧ (orbits n k (step n)).Finite ∧
    ((orbits n k (step n)).Nonempty ↔ 1 < k) ∧
    ((orbits n k 0).Nonempty ↔
      (low n < k ∨ (k = low n ∧ IsLeast (spectrum n 0) k)) ∧
      (k < high n ∨ (k = high n ∧ IsGreatest (spectrum n 0) k))) := by
  refine ⟨fun _ ht _ hr => orbit_rule hn hk hr ht,?_⟩
  rw [axial hn hk (Or.inl rfl : (0:ℝ) = 0 ∨ 0 = step n),
      axial hn hk (Or.inr rfl : step n = 0 ∨ step n = step n)]
  refine ⟨finite_radii hn hk _,finite_radii hn hk _,edge_exists hn,?_⟩
  have h := threshold_test hn 0 k (by simp)
  rw [or_iff_right (not_not.mpr (vertex_bdd hn))] at h
  exact h

theorem square_classification {k : ℝ} (hk : 0 < k) :
    ((orbits 4 k 0).Nonempty ↔ k < 1 ∧ 0 < vf k 1) ∧
    ((orbits 4 k (step 4)).Nonempty ↔ 1 < k) ∧
    (orbits 4 k 0).Subsingleton ∧ (orbits 4 k (step 4)).Subsingleton := by
  have hn : 3 ≤ 4 := by decide
  rw [axial hn hk (Or.inl rfl : (0:ℝ) = 0 ∨ 0 = step 4),
      axial hn hk (Or.inr rfl : step 4 = 0 ∨ step 4 = step 4),cos_zero]
  refine ⟨?_,edge_exists hn,?_,?_⟩
  · rw [← vf_exact hk]
    exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,(square_vertex_reduction hx k).mp he⟩,
      fun ⟨x,hx,he⟩ => ⟨x,hx,(square_vertex_reduction hx k).mpr he⟩⟩
  · intro x hx y hy
    obtain ⟨_,h,_⟩ := vf_curve hk
    exact h.unique hx.1 hy.1 ((square_vertex_reduction hx.1 k).mp hx.2)
      ((square_vertex_reduction hy.1 k).mp hy.2)
  · intro x hx y hy
    exact (ef_curve sq_edge_spec.1 hk).unique hx.1 hy.1
      ((ef_eq sq_edge_spec.1 hx.1 k).1.mpr ((square_edge_reduction x k).mp hx.2))
      ((ef_eq sq_edge_spec.1 hy.1 k).1.mpr ((square_edge_reduction y k).mp hy.2))

#print axioms classification
#print axioms square_classification
#print axioms finite_blocks
#print axioms gap_test
end Polygon

namespace Polygon
open Set

theorem count_rule {n : ℕ} (hn : 3 ≤ n) {k t : ℝ} (hk : 0 < k) (ht : t = 0 ∨ t = step n) :
    let f := extForce n k t
    orbits n k t = {r ∈ Ioo 0 (Real.cos t) | f r = 0} ∧
    (∃ B : Finset (ℝ × ℝ × ℕ), (∀ z ∈ B, Block f z) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∃ z ∈ B, x ∈ Ioo z.1 z.2.1) ∧
    ∀ (j : ℕ) (a b : ℝ), a < b →
      (∀ x ∈ Ioo a b, iteratedDeriv (j+1) f x ≠ 0) →
      ((∃! x, x ∈ Ioo a b ∧ iteratedDeriv j f x = 0) ↔
        iteratedDeriv j f a * iteratedDeriv j f b < 0) ∧
      {x ∈ Ioo a b | iteratedDeriv j f x = 0}.Subsingleton := by
  dsimp only
  have h := ext_analytic n k t
  refine ⟨?_,finite_blocks h (ext_nonzero hn hk t),?_⟩
  · rw [axial hn hk ht]
    ext x
    exact and_congr_right fun hx => by
      rw [ext_val _ _ _ ⟨hx.1,hx.2.trans_le (Real.cos_le_one _)⟩]
  intro j a b hab he
  rw [iteratedDeriv_succ] at he
  let g := iteratedDeriv j (extForce n k t)
  have hg : AnalyticOnNhd ℝ g univ := by
    unfold g
    rw [iteratedDeriv_eq_iterate]
    exact fun x hx => (h x hx).iterated_deriv j
  have hc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x (mem_univ _)).continuousAt)
  have aux (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
      (e : g x = g y) : False := by
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hxy hc.continuousOn e
    exact he z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩ hz'
  have hs : {x ∈ Ioo a b | g x = 0}.Subsingleton := by
    rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    rcases lt_trichotomy x y with l|l|l
    · exact (aux x y hx hy l (ex.trans ey.symm)).elim
    · exact l
    exact (aux y x hy hx l (ey.trans ex.symm)).elim
  refine ⟨?_,hs⟩
  rw [← gap_test hg hab he]
  exact ⟨fun e => e.exists,fun ⟨x,hx,ex⟩ => ⟨x,⟨hx,ex⟩,fun _ hy => hs hy ⟨hx,ex⟩⟩⟩

#print axioms count_rule
end Polygon
end

namespace Polygon
open Real Set

theorem square_cut :
    ∃ q ∈ Ioo (0:ℝ) 1, √2 * exp (q*(√2-1)) * sinh q = 1 ∧
      ∀ k > 0, ((orbits 4 k 0).Nonempty ↔ q < k ∧ k < 1) := by
  let v : ℝ → ℝ := fun k => vf k 1
  have hc : Continuous v := by unfold v vf; fun_prop
  have hx : hyp 1 1 = √2 := by norm_num [hyp]
  have hs : 1 < hyp 1 1 := by nlinarith [hyp_sq one_pos (1:ℝ),hyp_pos one_pos (1:ℝ)]
  have hp : 0 < hyp 1 1 := one_pos.trans hs
  have h0 : v 0 < 0 := by norm_num [v,vf]
  have h1 : 0 < v 1 := by
    unfold v vf
    have he : 1 < exp (1*(hyp 1 1-1)) := one_lt_exp_iff.mpr (by linarith)
    have hu : (1:ℝ) < sinh (1*1) := by rw [one_mul]; exact self_lt_sinh_iff.mpr one_pos
    have h2 : 1 < hyp 1 1 * exp (1*(hyp 1 1-1)) :=
      by nlinarith
    exact sub_pos.mpr (by nlinarith [mul_lt_mul_of_pos_left hu (one_pos.trans h2)])
  have hm : StrictMonoOn v (Ioi 0) := by
    intro a ha b hb hab
    have e : exp (a*(hyp 1 1-1)) < exp (b*(hyp 1 1-1)) :=
      exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab (sub_pos.mpr hs))
    unfold v vf
    rw [mul_one,mul_one]
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    have hmul := mul_lt_mul_of_pos_left e hp
    have hs' := sinh_lt_sinh.mpr hab
    have he' := mul_lt_mul_of_pos_right hmul (sinh_pos_iff.mpr ha')
    have he'' := mul_lt_mul_of_pos_left hs' (mul_pos hp (exp_pos (b*(hyp 1 1-1))))
    linarith
  obtain ⟨q,hq,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (v 0) (v 1) from ⟨h0.le,h1.le⟩)
  have hq0 : 0 < q := lt_of_le_of_ne hq.1 (by rintro rfl; exact h0.ne eq)
  have hq1 : q < 1 := lt_of_le_of_ne hq.2 (by rintro rfl; exact h1.ne' eq)
  refine ⟨q,⟨hq0,hq1⟩,?_,?_⟩
  · simpa only [v,vf,hx,mul_one,sub_eq_zero] using eq
  · intro k hk
    rw [(square_classification hk).1,and_comm]
    have ht : v q < v k ↔ q < k := hm.lt_iff_lt hq0 hk
    rw [eq] at ht
    exact and_congr ht Iff.rfl
#print axioms square_cut
end Polygon





