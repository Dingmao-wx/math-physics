import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Real Set
namespace Cactus

def d (q : ℝ) := 1 - q ^ 2

lemma dpos {q : ℝ} (h : 0 ≤ q) (g : q < 1) : 0 < d q := by
  unfold d
  nlinarith

def U (q : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, t => 2 * cos t * U q (n+1) t - d q * U q n t

lemma step (q : ℝ) (n : ℕ) (t : ℝ) :
    U q (n+2) t = 2 * cos t * U q (n+1) t - d q * U q n t := by rw [U]

lemma contU (q : ℝ) (n : ℕ) : Continuous (U q n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [show U q 0 = fun _ => 0 from funext fun _ => by rw [U]]
            exact continuous_const
  | one => simp only [show U q 1 = fun _ => 1 from funext fun _ => by rw [U]]
           exact continuous_const
  | more n ih ih' =>
    rw [show U q (n+2) = _ from funext (step q n)]
    exact ((continuous_const.mul continuous_cos).mul ih').sub (continuous_const.mul ih)

lemma atZero (q : ℝ) (n : ℕ) : 0 ≤ U q n 0 ∧ U q n 0 < U q (n+1) 0 := by
  induction n with
  | zero => norm_num [U]
  | succ n ih =>
    refine ⟨le_trans ih.1 ih.2.le, ?_⟩
    rw [step, cos_zero, d]
    linarith [mul_nonneg (sq_nonneg q) ih.1]

/-- A first zero with the sign on the whole interval to its left. -/
def First (f : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ f r = 0 ∧ ∀ t : ℝ, 0 ≤ t → t < r → 0 < f t

lemma cross {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (hz : 0 < f 0)
    (hb : 0 ≤ b) (he : f b ≤ 0) : ∃ r, First f r ∧ r ≤ b := by
  have iv : ∀ t, 0 ≤ t → f t ≤ 0 → ∃ x ∈ Icc 0 t, f x = 0 :=
    fun _ ht h => intermediate_value_Icc' ht hf.continuousOn ⟨h,hz.le⟩
  obtain ⟨x,hx,ex⟩ := iv b hb he
  have hc : IsCompact (Icc 0 b ∩ {y | f y = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨r,⟨hr,er⟩,hl⟩ := hc.exists_isLeast ⟨x,hx,ex⟩
  change f r = 0 at er
  refine ⟨r,⟨lt_of_le_of_ne hr.1 (fun e => ?_),er,?_⟩,hr.2⟩
  · subst r; exact hz.ne er.symm
  · intro t ht htr
    by_contra! h
    obtain ⟨y,hy,ey⟩ := iv t ht h
    exact not_le_of_gt htr ((hl (show y ∈ Icc 0 b ∩ {z | f z = 0} from
      ⟨⟨hy.1,hy.2.trans (htr.le.trans hr.2)⟩,ey⟩)).trans hy.2)

/-- On the closed interval ending at the first root of U_N,
all lower positive indices have strictly positive values. -/
structure Window (q : ℝ) (N : ℕ) (s : ℝ) : Prop where
  first : First (U q N) s
  bound : s ≤ π / 2
  lower : ∀ j, 0 < j → j < N → ∀ t, 0 ≤ t → t ≤ s → 0 < U q j t

lemma window {q : ℝ} (hd : 0 < d q) (N : ℕ) (hN : 2 ≤ N) :
    ∃ s, Window q N s := by
  induction N, hN using Nat.le_induction with
  | base =>
    refine ⟨π/2, ⟨⟨Real.pi_div_two_pos, ?_, ?_⟩, le_rfl, ?_⟩⟩
    · norm_num [U, Real.cos_pi_div_two]
    · intro t ht ht'
      have hp := Real.cos_pos_of_mem_Ioo
        (show t ∈ Ioo (-(π / 2)) (π / 2) from
          ⟨lt_of_lt_of_le (neg_neg_of_pos Real.pi_div_two_pos) ht,ht'⟩)
      simpa [U] using mul_pos (by norm_num : (0:ℝ) < 2) hp
    · intro j hj hj' t _ _
      have : j = 1 := by omega
      norm_num [this, U]
  | succ n hn ih =>
    obtain ⟨s,hs⟩ := ih
    have hn' : n - 1 + 1 = n := by omega
    have neg : U q (n+1) s < 0 := by
      have h := step q (n-1) s
      rw [show n-1+2 = n+1 by omega, hn', hs.first.2.1, mul_zero, zero_sub] at h
      rw [h]
      exact neg_neg_of_pos (mul_pos hd (hs.lower (n-1) (by omega) (by omega)
        s hs.first.1.le le_rfl))
    obtain ⟨r,hr,hrs⟩ := cross (contU q (n+1))
      (lt_of_le_of_lt (atZero q n).1 (atZero q n).2) hs.first.1.le neg.le
    have hlt : r < s := lt_of_le_of_ne hrs (by
      intro e
      subst r; exact neg.ne hr.2.1)
    refine ⟨r,⟨hr,hrs.trans hs.bound,?_⟩⟩
    intro j hj hj' t ht htr
    by_cases e : j = n
    · subst j
      exact hs.first.2.2 t ht (lt_of_le_of_lt htr hlt)
    exact hs.lower j hj (by omega) t ht (htr.trans hrs)

lemma det (q t : ℝ) (a k : ℕ) :
    U q (a+1) t * U q (a+k) t - U q a t * U q (a+k+1) t =
    d q ^ a * U q k t := by
  induction a with
  | zero => simp [U]
  | succ a ih =>
    rw [show a.succ+k = a+k+1 by omega, step q a, step q (a+k), pow_succ]
    calc
      _ = d q * (U q (a+1) t * U q (a+k) t - U q a t * U q (a+k+1) t) := by ring
      _ = _ := by rw [ih]; ring

end Cactus

end


noncomputable section
namespace Cactus
open Real

/-- Field weight for a spin, true standing for +1. -/
def z (t : ℝ) (s : Bool) : ℂ := ⟨cos t, if s then sin t else -sin t⟩

lemma zsum (t : ℝ) : z t true + z t false = 2 * (cos t : ℂ) := by
  rw [two_mul]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im] <;> simp [z]

lemma zprod (t : ℝ) : z t true * z t false = 1 := by
  apply Complex.ext <;> simp [z] <;> nlinarith [Real.sin_sq_add_cos_sq t]

/-- One edge with the field on its destination. -/
def T (q t : ℝ) (i j : Bool) : ℂ := (if i = j then 1 else (q : ℂ)) * z t j

def delta (i j : Bool) : ℂ := if i = j then 1 else 0

/-- Sum over the two choices at each new vertex, with fixed endpoints. -/
def walk (q t : ℝ) : ℕ → Bool → Bool → ℂ
  | 0, i, j => delta i j
  | n+1, i, j => T q t i true * walk q t n true j + T q t i false * walk q t n false j

/-- Each circuit counts the field at the common spin on return.
The opposite phase cancels one of those factors. -/
def Z (q : ℝ) (a b : ℕ) (t : ℝ) : ℂ :=
  z t false * (walk q t a true true * walk q t b true true) +
  z t true * (walk q t a false false * walk q t b false false)

lemma join (q t : ℝ) (a b : ℕ) (i j : Bool) :
    walk q t (a+b) i j = walk q t a i true * walk q t b true j +
    walk q t a i false * walk q t b false j := by
  induction a generalizing i with
  | zero => cases i <;> simp [walk,delta]
  | succ a ih =>
    rw [Nat.succ_add, walk, ih true, ih false, walk, walk]
    ring

lemma squareT (q t : ℝ) (i j : Bool) :
    T q t i true * T q t true j + T q t i false * T q t false j =
    (2 * (cos t : ℂ)) * T q t i j - (d q : ℂ) * delta i j := by
  rw [← zsum, d]
  push_cast
  cases i <;> cases j <;> simp [T,delta]
  all_goals
    first | ring1 | (rw [show (1:ℂ) - (q:ℂ)^2 = (1 - (q:ℂ)^2) * (z t true * z t false)
                           by rw [zprod,mul_one]]; ring)

lemma walk_eq (q t : ℝ) (n : ℕ) (i j : Bool) :
    walk q t (n+1) i j =
    (U q (n+1) t : ℂ) * T q t i j - (d q : ℂ) * U q n t * delta i j := by
  induction n generalizing i with
  | zero => cases j <;> simp [walk,delta,U]
  | succ n ih =>
    have h : T q t i true * delta true j + T q t i false * delta false j = T q t i j := by
      cases j <;> simp [delta]
    rw [walk, ih true, ih false, step q n]
    push_cast
    calc
      _ = (U q (n+1) t : ℂ) * (T q t i true * T q t true j + T q t i false * T q t false j)
          - (d q : ℂ) * U q n t * (T q t i true * delta true j + T q t i false * delta false j) := by ring
      _ = _ := by rw [squareT, h,Complex.ofReal_cos]; ring

lemma closed_walk (q t : ℝ) (n : ℕ) (hn : 0 < n) (i j : Bool) :
    walk q t n i j = (U q n t : ℂ) * T q t i j -
      (d q : ℂ) * U q (n-1) t * delta i j := by
  cases n with
  | zero => omega
  | succ n => exact walk_eq q t n i j

lemma split (q t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i : Bool) :
    walk q t a i i * walk q t b i i =
    walk q t (a+b) i i - (q : ℂ)^2 * U q a t * U q b t := by
  rw [join]
  have h : (q : ℂ)^2 * U q a t * U q b t =
      (q : ℂ)^2 * U q a t * U q b t * (z t true * z t false) := by rw [zprod,mul_one]
  rw [h]
  cases i <;> simp only [closed_walk q t a ha,closed_walk q t b hb] <;>
    simp [T,delta] <;> ring

def F (q : ℝ) (a b : ℕ) (t : ℝ) : ℝ :=
  U q (a+b) t - d q * cos t * U q (a+b-1) t - q^2 * cos t * (U q a t * U q b t)

lemma formula (q t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Z q a b t = 2 * (F q a b t : ℂ) := by
  rw [Z,split q t ha hb,split q t ha hb,closed_walk q t (a+b) (by omega),
    closed_walk q t (a+b) (by omega), F]
  simp [T,delta]
  calc
    _ = 2 * (z t true * z t false) * U q (a+b) t - (z t true + z t false) *
          ((d q : ℂ) * U q (a+b-1) t + (q : ℂ)^2 * U q a t * U q b t) := by ring
    _ = _ := by rw [zprod,zsum,Complex.ofReal_cos]; ring

lemma origin (q : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < F q a b 0 := by
  have pos (n : ℕ) (hn : 0 < n) : 0 < U q n 0 - d q * U q (n-1) 0 := by
    have h := atZero q (n-1)
    rw [show n-1+1 = n by omega] at h
    unfold d
    linarith [mul_nonneg (sq_nonneg q) h.1]
  have hz (s : Bool) : z 0 s = 1 := by apply Complex.ext <;> simp [z]
  have h := formula q 0 ha hb
  simp only [Z, closed_walk q 0 a ha, closed_walk q 0 b hb, T, delta, hz,
    if_true, mul_one, one_mul, ← two_mul] at h
  have eq : (U q a 0 - d q * U q (a-1) 0) * (U q b 0 - d q * U q (b-1) 0) =
      F q a b 0 := by
    have h' := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h
    exact_mod_cast h'
  rw [← eq]
  exact mul_pos (pos a ha) (pos b hb)

lemma F_cont (q : ℝ) (a b : ℕ) : Continuous (F q a b) :=
  ((contU q (a+b)).sub ((continuous_const.mul continuous_cos).mul (contU q (a+b-1)))).sub
    ((continuous_const.mul continuous_cos).mul ((contU q a).mul (contU q b)))

/-- The physical definition uses the complex partition sum and no sign convention. -/
def IsFirst (q : ℝ) (a b : ℕ) (r : ℝ) :=
  IsLeast {t : ℝ | 0 < t ∧ Z q a b t = 0} r

lemma fromF {q r : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hr : First (F q a b) r) : IsFirst q a b r := by
  refine ⟨⟨hr.1,?_⟩,?_⟩
  · rw [formula q r ha hb,hr.2.1]; simp
  · rintro t ⟨ht,he⟩
    by_contra! h
    have hp := (hr.2.2 t ht.le h).ne'
    rw [formula q t ha hb] at he
    exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (Complex.ofReal_ne_zero.mpr hp)) he

end Cactus

end


noncomputable section
namespace Cactus
open Real

lemma first_in {q s : ℝ} {a b : ℕ} (hd : 0 < d q) (ha : 0 < a) (hb : 0 < b)
    (w : Window q (a+b) s) : ∃ r, First (F q a b) r ∧ r ≤ s := by
  have hs := w.first.1.le
  have hc := Real.cos_nonneg_of_mem_Icc
    (show s ∈ Set.Icc (-(π/2)) (π/2) from ⟨(neg_neg_of_pos pi_div_two_pos).le.trans hs,w.bound⟩)
  have hp (j : ℕ) (hj : 0 < j) (hj' : j < a+b) := w.lower j hj hj' s hs le_rfl
  apply cross (F_cont q a b) (origin q ha hb) hs
  rw [F,w.first.2.1]
  exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr
    (mul_nonneg (mul_nonneg hd.le hc) (hp (a+b-1) (by omega) (by omega)).le))
    (mul_nonneg (mul_nonneg (sq_nonneg q) hc)
      (mul_pos (hp a ha (by omega)) (hp b hb (by omega))).le))

theorem exists_first {q : ℝ} {a b : ℕ} (hq : 0 ≤ q) (gq : q < 1)
    (ha : 0 < a) (hb : 0 < b) : ∃ r, IsFirst q a b r := by
  have hd := dpos hq gq
  obtain ⟨s,w⟩ := window hd (a+b) (by omega)
  obtain ⟨r,h,_⟩ := first_in hd ha hb w
  exact ⟨r,fromF ha hb h⟩

lemma products {q t s : ℝ} {N : ℕ} (hd : 0 < d q)
    (w : Window q N s) (ht : 0 ≤ t) (hts : t ≤ s)
    (a c : ℕ) (hac : a < c) (hc : c+c ≤ N) :
    U q a t * U q (N-a) t < U q c t * U q (N-c) t := by
  have move (i : ℕ) (hi : i+i+2 ≤ N) :
      U q i t * U q (N-i) t < U q (i+1) t * U q (N-(i+1)) t := by
    let k := N-(i+i+1)
    have hk : 0 < k := by unfold k; omega
    have hl : k < N := by unfold k; omega
    have h := det q t i k
    rw [show i+k+1 = N-i by unfold k; omega, show i+k = N-(i+1) by unfold k; omega] at h
    exact sub_pos.mp (h.symm ▸ mul_pos (pow_pos hd i) (w.lower k hk hl t ht hts))
  induction c, hac using Nat.le_induction with
  | base => exact move a (by omega)
  | succ i _ ih => exact lt_trans (ih (by omega)) (move i (by omega))


/-- Increasing the smaller length strictly advances the first positive zero. -/
theorem ordering {q r u : ℝ} {a b c e : ℕ} (hq : 0 < q) (gq : q < 1)
    (ha : 0 < a) (hac : a < c) (hce : c ≤ e) (hN : a+b = c+e)
    (hr : IsFirst q a b r) (hu : IsFirst q c e u) : u < r := by
  have hd := dpos hq.le gq
  obtain ⟨s,w⟩ := window hd (a+b) (by omega)
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have he : 0 < e := by omega
  obtain ⟨v,hv,hvs⟩ := first_in hd ha hb w
  obtain ⟨y,hy,_⟩ := first_in hd hc he (hN ▸ w)
  have er : r = v := IsLeast.unique hr (fromF ha hb hv)
  have eu : u = y := IsLeast.unique hu (fromF hc he hy)
  rw [er,eu]
  have hcos : 0 < cos v := by
    have h := w.lower 2 (by omega) (by omega) v hv.1.le hvs
    norm_num [U] at h
    linarith
  have h := products hd w hv.1.le hvs a c hac (by omega)
  rw [show a+b-a = b by omega,show a+b-c = e by omega] at h
  have hneg : F q c e v < 0 := by
    have hlt : F q c e v < F q a b v := by
      unfold F
      rw [hN]
      exact sub_lt_sub_left (mul_lt_mul_of_pos_left h (mul_pos (pow_pos hq 2) hcos)) _
    exact hlt.trans_eq hv.2.1
  rcases lt_trichotomy y v with h'|h'|h'
  · exact h'
  · rw [h'] at hy; exact False.elim (hneg.ne hy.2.1)
  · exact False.elim (not_le_of_gt hneg (hy.2.2 v hv.1.le h').le)

/-- Existence, attainment and uniqueness of the balanced minimizer
among ordered pairs representing unordered simple cycles. -/
theorem balanced {q : ℝ} (hq : 0 < q) (gq : q < 1) (N : ℕ) (hN : 6 ≤ N) :
    ∃ u, IsFirst q (N/2) (N-N/2) u ∧
      ∀ a b : ℕ, 3 ≤ a → a ≤ b → a+b = N →
        ∃ r, IsFirst q a b r ∧ u ≤ r ∧ (u = r ↔ a = N/2) := by
  obtain ⟨u,hu⟩ := exists_first hq.le gq (show 0 < N/2 by omega) (show 0 < N-N/2 by omega)
  refine ⟨u,hu,?_⟩
  intro a b ha hab he
  by_cases h : a = N/2
  · have hb : b = N-N/2 := by omega
    rw [h,hb]
    exact ⟨u,hu,le_rfl,iff_of_true rfl rfl⟩
  obtain ⟨r,hr⟩ := exists_first hq.le gq (show 0 < a by omega) (show 0 < b by omega)
  have lt := ordering hq gq (by omega) (by omega) (by omega) (by omega) hr hu
  exact ⟨r,hr,lt.le,iff_of_false lt.ne h⟩

theorem thermal {K : ℝ} (hK : 0 < K) (N : ℕ) (hN : 6 ≤ N) :
    ∃ u, IsFirst (exp (-2*K)) (N/2) (N-N/2) u ∧
      ∀ a b : ℕ, 3 ≤ a → a ≤ b → a+b = N →
        ∃ r, IsFirst (exp (-2*K)) a b r ∧ u ≤ r ∧ (u = r ↔ a = N/2) :=
  balanced (exp_pos _) (exp_lt_one_iff.mpr (by linarith)) N hN

end Cactus

#print axioms Cactus.formula
#print axioms Cactus.exists_first
#print axioms Cactus.ordering
#print axioms Cactus.balanced
#print axioms Cactus.thermal

namespace Cactus
open Real

lemma freeU (n : ℕ) (t : ℝ) : U 1 (n+1) t = (2*cos t)^n := by
  induction n with
  | zero => simp [U]
  | succ n ih => rw [step,ih,pow_succ]; simp [d,mul_comm]

lemma independent (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    F 1 a b t = (2*cos t)^(a+b-1) / 2 := by
  have aux (n : ℕ) (hn : 0 < n) : U 1 n t = (2*cos t)^(n-1) := by
    simpa only [Nat.sub_add_cancel hn] using freeU (n-1) t
  rw [F,aux (a+b) (by omega),aux a ha,aux b hb,← pow_add,
    show a+b-1 = (a-1+(b-1))+1 by omega, pow_succ,d]
  ring

theorem free_first {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsFirst 1 a b (π/2) := by
  apply fromF ha hb
  refine ⟨pi_div_two_pos,?_,?_⟩
  · rw [independent _ ha hb,cos_pi_div_two,mul_zero,zero_pow (by omega : a+b-1 ≠ 0),zero_div]
  · intro t ht ht'
    rw [independent _ ha hb]
    have h := Real.cos_pos_of_mem_Ioo
      (show t ∈ Set.Ioo (-(π/2)) (π/2) from ⟨(neg_neg_of_pos pi_div_two_pos).trans_le ht,ht'⟩)
    exact div_pos (pow_pos (mul_pos (by norm_num) h) _) (by norm_num)

theorem frozen_tie {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (hN : a+b = c+e) (r : ℝ) : IsFirst 0 a b r ↔ IsFirst 0 c e r := by
  have eq : Z 0 a b = Z 0 c e := by
    funext t
    rw [formula 0 t ha hb,formula 0 t hc he]
    simp [F,hN]
  unfold IsFirst
  rw [eq]

end Cactus

#print axioms Cactus.free_first
#print axioms Cactus.frozen_tie

