import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Two light masses in the infinite harmonic chain

The main results are PairChain.count and PairChain.frequency.
Throughout, n is the distance in lattice spacings. The scalar spectral
coordinate q is the absolute ratio of successive tail amplitudes.
-/
noncomputable section
open Set
namespace PairChain

/-- The regularized lower branch polynomial. -/
def P : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, q => P n q + (q^n + q^(n+1))

def X (c q : ℝ) := 1+q-c*(1-q)
def R (n : ℕ) (q : ℝ) := (1+q)*q^n
def G (n : ℕ) (c q : ℝ) := X c q + R n q
def F (n : ℕ) (c d q : ℝ) := (P n q-c)*G n c q - d^2*(1-q)
def Root (n : ℕ) (c d q : ℝ) :=
  q ∈ Ioo (0:ℝ) 1 ∧ X c q ^ 2 = R n q ^ 2 + d^2*(1-q)^2
def High (n : ℕ) (c d q : ℝ) := Root n c d q ∧ X c q < 0
def Low (n : ℕ) (c d q : ℝ) := Root n c d q ∧ 0 < X c q

variable {n : ℕ} {c d q p : ℝ}

lemma P_cont (n : ℕ) : Continuous (P n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.add ((continuous_id.pow n).add (continuous_id.pow (n+1)))

lemma P_one (n : ℕ) : P n 1 = 2*n := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, ih]; push_cast; simp; ring

lemma P_id (n : ℕ) (q : ℝ) : (1-q)*P n q = 1+q-R n q := by
  unfold R
  induction n with
  | zero => simp [P]
  | succ n ih => rw [P, mul_add, ih, pow_succ]; ring

lemma P_lt (hn : 0 < n) (hq : 0 ≤ q) (h : q < p) : P n q < P n p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [P, P]
    apply add_lt_add_of_le_of_lt
    · cases n with
      | zero => simp [P]
      | succ k => exact (ih (by omega)).le
    · exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ hq h.le _)
        (pow_lt_pow_left₀ h hq (by omega))

lemma X_lt (hc : 1 < c) (h : q < p) : X c q < X c p := by
  unfold X
  nlinarith

lemma R_pos (n : ℕ) (hq : 0 < q) : 0 < R n q := by unfold R; positivity

lemma R_le (n : ℕ) (hq : 0 ≤ q) (h : q ≤ p) : R n q ≤ R n p := by
  unfold R
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ hq h n) (by positivity) (by linarith)

lemma factor (n : ℕ) (c d q : ℝ) :
    (1-q)*F n c d q = X c q ^ 2 - R n q ^ 2 - d^2*(1-q)^2 := by
  have k := P_id n q
  unfold F G X
  linear_combination (1+q-c*(1-q)+R n q)*k

lemma low_iff (h : q ∈ Ioo (0:ℝ) 1) :
    Low n c d q ↔ c ≤ P n q ∧ F n c d q = 0 := by
  have a := R_pos n h.1
  have b : 0 < 1-q := sub_pos.mpr h.2
  have k : (1-q)*(P n q-c) = X c q - R n q := by
    rw [mul_sub, P_id]; unfold X; ring
  constructor
  · rintro ⟨⟨_, e⟩, u⟩
    refine ⟨?_, (mul_eq_zero.mp (show (1-q)*F n c d q = 0 by rw [factor,e]; ring)).resolve_left b.ne'⟩
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ b
    rw [k]
    nlinarith [show 0 ≤ d^2*(1-q)^2 by positivity]
  · rintro ⟨u,e⟩
    refine ⟨⟨h, ?_⟩, ?_⟩
    · have z := factor n c d q
      rw [e] at z
      linarith
    · linarith [mul_nonneg b.le (sub_nonneg.mpr u)]

lemma low_unique (hc : 1 < c) (hn : 0 < n) (a : Low n c d q) (b : Low n c d p) : q = p := by
  suffices ∀ {u v}, Low n c d u → Low n c d v → ¬ u < v from
    le_antisymm (le_of_not_gt (this b a)) (le_of_not_gt (this a b))
  intro u v i j h
  obtain ⟨hi, ei⟩ := (low_iff i.1.1).mp i
  obtain ⟨_, ej⟩ := (low_iff j.1.1).mp j
  have g : 0 < G n c u := add_pos i.2 (R_pos _ i.1.1.1)
  have gg : G n c u ≤ G n c v := add_le_add (X_lt hc h).le (R_le _ i.1.1.1.le h.le)
  have w := mul_lt_mul_of_pos_right (sub_lt_sub_right (P_lt hn i.1.1.1.le h) c) g
  have w' := mul_le_mul_of_nonneg_left gg (sub_nonneg.mpr (hi.trans (P_lt hn i.1.1.1.le h).le))
  unfold F at ei ej
  linarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h.le)]

theorem low_exists (hc : 1 < c) (hn : 0 < n) : (∃ q, Low n c d q) ↔ c < 2*n := by
  constructor
  · rintro ⟨q,h⟩
    have k := P_lt hn h.1.1.1.le h.1.1.2
    rw [P_one] at k
    exact lt_of_le_of_lt ((low_iff h.1.1).mp h).1 k
  intro ht
  have p0 : P n 0 = 1 := by simpa [R, zero_pow hn.ne'] using P_id n 0
  obtain ⟨u, hu, eu⟩ := intermediate_value_Icc zero_le_one (P_cont n).continuousOn
    (show c ∈ Icc (P n 0) (P n 1) by rw [p0,P_one]; exact ⟨hc.le,ht.le⟩)
  have up : 0 < u := hu.1.lt_of_ne (by intro e; rw [← e,p0] at eu; linarith)
  have cf : Continuous (F n c d) := by
    unfold F G X R
    have := P_cont n
    fun_prop
  have f0 : F n c d u ≤ 0 := by
    unfold F; rw [eu, sub_self,zero_mul]; exact sub_nonpos.mpr (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2))
  have f1 : 0 < F n c d 1 := by
    simp only [F,P_one,G,X,R,one_pow,sub_self,mul_zero,sub_zero,mul_one]
    exact mul_pos (sub_pos.mpr ht) (by norm_num)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hu.2 cf.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨f0,f1.le⟩)
  have v1 := hv.2.lt_of_ne (by intro e; rw [e] at ev; linarith)
  refine ⟨v, (low_iff ⟨up.trans_le hv.1, v1⟩).mpr ⟨?_,ev⟩⟩
  rw [← eu]
  rcases hv.1.eq_or_lt with e|e
  · rw [e]
  exact (P_lt hn up.le e).le

def J (n : ℕ) (c d q : ℝ) := X c q ^ 2 - R n q ^ 2 - d^2*(1-q)^2

lemma high_sign (h : High n c d q) : X (c+d) q < 0 ∧ X (c-d) q < 0 := by
  have z : X (c+d) q * X (c-d) q = R n q ^ 2 := by
    have w := h.1.2
    unfold X at *
    linear_combination w
  have w : 0 < X (c+d) q * X (c-d) q := z.symm ▸ sq_pos_of_pos (R_pos _ h.1.1.1)
  have t := h.2
  rcases (mul_pos_iff.mp w) with i|i
  · unfold X at *
    linarith [i.1,i.2]
  exact i

lemma high_unique (ha : 1 < c+d) (hb : 1 < c-d)
    (a : High n c d q) (b : High n c d p) : q = p := by
  have eq : ∀ {v}, High n c d v → (-X (c+d) v)*(-X (c-d) v) = R n v ^ 2 := by
    intro v h
    have w := h.1.2
    unfold X at *
    linear_combination w
  suffices ∀ {u v}, High n c d u → High n c d v → ¬ u < v from
    le_antisymm (le_of_not_gt (this b a)) (le_of_not_gt (this a b))
  intro u v i j h
  have s := high_sign j
  have k := mul_lt_mul_of_pos_right (neg_lt_neg (X_lt ha h)) (neg_pos.mpr s.2)
  have t := mul_lt_mul_of_pos_left (neg_lt_neg (X_lt hb h)) (neg_pos.mpr (high_sign i).1)
  have y := k.trans t
  rw [eq j,eq i] at y
  exact (not_lt.mpr (pow_le_pow_left₀ (R_pos _ i.1.1.1).le (R_le n i.1.1.1.le h.le) 2)) y

theorem high_exists (hn : 0 < n) (ha : 1 < c+d) (hb : 1 < c-d) :
    ∃ q, High n c d q := by
  have hc : 1 < c := by linarith
  have cx : Continuous (X c) := by unfold X; fun_prop
  have x0 : X c 0 < 0 := by unfold X; linarith
  have x1 : 0 < X c 1 := by unfold X; linarith
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc zero_le_one cx.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨x0.le,x1.le⟩)
  have vp := hv.1.lt_of_ne (by intro e; rw [← e] at ev; linarith)
  have cj : Continuous (J n c d) := by unfold J R; fun_prop
  have j0 : 0 < J n c d 0 := by
    simp only [J,X,R,zero_pow hn.ne']
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  have jv : J n c d v < 0 := by
    unfold J; rw [ev]
    nlinarith [sq_pos_of_pos (R_pos n vp), show 0 ≤ d^2*(1-v)^2 by positivity]
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc' hv.1 cj.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨jv.le,j0.le⟩)
  have up := hu.1.lt_of_ne (by intro e; rw [← e] at eu; linarith)
  have uv := hu.2.lt_of_ne (by intro e; rw [e] at eu; linarith)
  refine ⟨u, ⟨⟨up,uv.trans_le hv.2⟩, ?_⟩, (X_lt hc uv).trans_eq ev⟩
  unfold J at eu
  linarith

lemma branches : Root n c d q ↔ High n c d q ∨ Low n c d q := by
  refine ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
  rcases lt_trichotomy (X c q) 0 with e|e|e
  · exact .inl ⟨h,e⟩
  · have k := h.2
    rw [e] at k
    nlinarith [sq_pos_of_pos (R_pos n h.1.1), show 0 ≤ d^2*(1-q)^2 by positivity]
  exact .inr ⟨h,e⟩

end PairChain

open Set
namespace PairChain
variable {n : ℕ} {c d q : ℝ}

lemma powers (h : q ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    (k:ℝ)*(1-q)*q^k ≤ 1-q^k ∧ 1-q^k ≤ k*(1-q) := by
  have hq := h.1
  have hx := sub_pos.mpr h.2
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have w := mul_le_mul_of_nonneg_right ih.1 hq.le
    have z := pow_le_one₀ hq.le h.2.le (n := k+1)
    rw [pow_succ] at z
    constructor
    · linarith [mul_le_mul_of_nonneg_left z hx.le]
    · linarith [ih.2, mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le h.2.le (n := k)) hx.le]

lemma deficit (h : q ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    (n:ℝ)^2*(1-q) ≤ (1+n*(1-q))*(2*n-P n q) ∧ 2*n-P n q ≤ n^2*(1-q) := by
  have hx := sub_pos.mpr h.2
  have hq := h.1
  have b (k : ℕ) : (k:ℝ)*(1-q) ≤ (1+k*(1-q))*(1-q^k) := by
    linarith [(powers h k).1]
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P]
    push_cast
    have a := b (n+1)
    have a' := (powers h (n+1)).2
    push_cast at a a'
    have r : 0 ≤ 2*(n:ℝ)-P n q := by
      rw [← P_one]
      cases n with
      | zero => simp [P]
      | succ k => exact sub_nonneg.mpr (P_lt (by omega) hq.le h.2).le
    constructor
    · linarith [ih.1,a,b n,mul_nonneg hx.le r,
        mul_nonneg hx.le (sub_nonneg.mpr (pow_le_one₀ hq.le h.2.le (n := n)))]
    · linarith [ih.2,a',(powers h n).2]

def D (n : ℕ) (c : ℝ) := 2*n-c
def K (n : ℕ) (d : ℝ) := (n:ℝ)^2+d^2/4

/-- Scalar estimate with L the distance, z the polynomial deficit and g the second factor. -/
lemma control {L x D z g d : ℝ} (hl : 1 ≤ L) (hx : 0 < x) (hd : 0 < D)
    (ht : D ≤ L/4) (hz : z ≤ D)
    (a : L^2*x ≤ (1+L*x)*z) (b : z ≤ L^2*x)
    (e : (D-z)*g = d^2*x) (g1 : g ≤ 4) (g2 : 4-g ≤ 6*L*x) (db : d^2 ≤ 4*L^2) :
    L*|(L^2+d^2/4)*x-D| ≤ 8*D^2 ∧ L*x ≤ 1/3 := by
  have lp : 0 < L := by linarith
  have t : 3*L^2*x ≤ 4*D := by
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+L*x by positivity),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ L*x by positivity)]
  have s : L*x ≤ 1/3 := by
    apply le_of_mul_le_mul_left _ lp
    linarith
  have gm : 2 ≤ g := by linarith
  have u : L^2*x-z ≤ L^3*x^2 := by
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ L*x by positivity)]
  have i : d^2*x/4 ≤ D-z := by
    linarith [mul_le_mul_of_nonneg_left g1 (sub_nonneg.mpr hz)]
  have j : D-z-d^2*x/4 ≤ 3*L^3*x^2 := by
    have w := mul_le_mul_of_nonneg_left g2 (show 0 ≤ d^2*x by positivity)
    have v := mul_le_mul_of_nonneg_right db (show 0 ≤ L*x^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left gm (sub_nonneg.mpr i)]
  have ub : |(L^2+d^2/4)*x-D| ≤ 4*L^3*x^2 := by
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ L^3*x^2 by positivity]
  refine ⟨?_,s⟩
  have w := pow_le_pow_left₀ (by positivity) t 2
  linarith [mul_le_mul_of_nonneg_left ub lp.le, sq_nonneg D]

theorem edge (hn : 0 < n) (ha : 1 < c+d) (hb : 1 < c-d) (h : Low n c d q)
    (ht : D n c ≤ (n:ℝ)/4) :
    (n:ℝ)*|K n d*(1-q)-D n c| ≤ 8*(D n c)^2 ∧ (n:ℝ)*(1-q) ≤ 1/3 := by
  have hc : 1 < c := by linarith
  have hu : c < 2*n := (low_exists hc hn).mp ⟨q,h⟩
  obtain ⟨a,b⟩ := (low_iff h.1.1).mp h
  obtain ⟨e,f⟩ := deficit h.1.1 n
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx := sub_pos.mpr h.1.1.2
  have hq := h.1.1.1
  have h1 := h.1.1.2
  unfold K D at *
  refine control (g := G n c q) hl hx (sub_pos.mpr hu) ht (sub_le_sub_left a _) e f ?_ ?_ ?_ ?_
  · unfold F at b
    linarith
  · unfold G X R
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le h1.le (n := n))
      (show 0 ≤ 1+q by linarith), mul_pos (show 0 < c by linarith) hx]
  · unfold G X R
    linarith [mul_le_mul_of_nonneg_left (powers h.1.1 n).2 (show 0 ≤ 1+q by linarith),
      mul_le_mul_of_nonneg_right hu.le hx.le,
      mul_le_mul_of_nonneg_right hl hx.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-q))]
  · nlinarith [mul_pos (show 0 < 2*(n:ℝ)+d by linarith) (show 0 < 2*(n:ℝ)-d by linarith)]

def freqSq (q : ℝ) := 2+q+1/q

lemma gap (hq : 0 < q) : freqSq q - 4 = (1-q)^2/q := by
  unfold freqSq
  field_simp
  ring

lemma convert_gap {x L y z : ℝ} (hl : 1 ≤ L) (hz : 0 < z) (ht : z ≤ L/4)
    (hx : 0 < x) (hy : 0 ≤ y) (he : L*|y-z| ≤ 8*z^2) (hs : L*x ≤ 1/3) (hsmall : L*x ≤ 2*z) :
    L*|y^2-z^2*(1-x)| ≤ 51*z^3*(1-x) := by
  have lp : 0 < L := by linarith
  have h : L*x ≤ 2*z := by
    exact hsmall
  have h1 : x ≤ 1/3 := by nlinarith
  have w : y+z ≤ 4*z := by
    apply le_of_mul_le_mul_left _ lp
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (y-z)) lp.le,
      mul_le_mul_of_nonneg_left ht hz.le]
  have j := mul_le_mul he w (by positivity) (by positivity)
  have k := mul_le_mul_of_nonneg_right h (sq_nonneg z)
  have t := mul_le_mul_of_nonneg_left h1 (show 0 ≤ z^3 by positivity)
  rcases le_total 0 (y^2-z^2*(1-x)) with a|a
  · rw [abs_of_nonneg a]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (y-z)) (show 0 ≤ L*(y+z) by positivity)]
  · rw [abs_of_nonpos a]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs (y-z)) (show 0 ≤ L*(y+z) by positivity),
      show 0 ≤ L*z^2*x by positivity, show 0 ≤ z^3 by positivity]

theorem uniform_gap (hn : 0 < n) (ha : 1 < c+d) (hb : 1 < c-d) (h : Low n c d q)
    (ht : D n c ≤ (n:ℝ)/4) :
    (n:ℝ)*|(K n d)^2*(freqSq q-4)-(D n c)^2| ≤ 51*(D n c)^3 := by
  have hc : 1 < c := by linarith
  have hd : 0 < D n c := sub_pos.mpr ((low_exists hc hn).mp ⟨q,h⟩)
  obtain ⟨he,hs⟩ := edge hn ha hb h ht
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx := sub_pos.mpr h.1.1.2
  have hq := h.1.1.1
  have hy : 0 ≤ K n d*(1-q) := by unfold K; positivity
  have hsmall : (n:ℝ)*(1-q) ≤ 2*D n c := by
    have a := (deficit h.1.1 n).1
    have b := ((low_iff h.1.1).mp h).1
    have k : 2*(n:ℝ)-P n q ≤ D n c := sub_le_sub_left b _
    linarith [mul_le_mul_of_nonneg_left k (show 0 ≤ 1+(n:ℝ)*(1-q) by positivity),
      mul_le_mul_of_nonneg_right hs hd.le,
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)*(1-q) by positivity)]
  have m := convert_gap hl hd ht hx hy he hs hsmall
  rw [sub_sub_cancel] at m
  rw [gap hq]
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc, show ∀ a : ℝ, |a| * q = |a*q| from fun a => by rw [abs_mul, abs_of_pos hq]]
  rw [show (K n d ^ 2 * ((1 - q) ^ 2 / q) - D n c ^ 2) * q =
    (K n d * (1-q))^2-D n c^2*q by field_simp; ring]
  exact m

end PairChain

open Set
namespace PairChain

/-- Square summability on the entire integer lattice. -/
def Local (u : ℤ → ℝ) := Summable (fun j => (u j)^2)
def g (q : ℝ) (i j : ℤ) := (-q)^(j-i).natAbs
def op (q : ℝ) (u : ℤ → ℝ) (j : ℤ) :=
  (1+q^2)*u j + q*(u (j-1)+u (j+1))
def mix (n : ℕ) (q U V : ℝ) (j : ℤ) := U*g q 0 j + V*g q n j

variable {q : ℝ} {u v : ℤ → ℝ}

lemma Local.scale (h : Local u) (a : ℝ) : Local (fun j => a*u j) := by
  unfold Local at *
  simp_rw [mul_pow]
  exact h.mul_left _

lemma Local.plus (h : Local u) (k : Local v) : Local (fun j => u j+v j) := by
  unfold Local at *
  apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ ((h.add k).mul_left 2)
  intro j
  dsimp
  nlinarith [sq_nonneg (u j-v j)]

lemma local_g (hq : q ∈ Ioo (0:ℝ) 1) (i : ℤ) : Local (g q i) := by
  have s := summable_geometric_of_lt_one (sq_nonneg (-q)) (by nlinarith [hq.1,hq.2])
  have ss : Summable (fun j : ℤ => ((-q)^2)^j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using s
  unfold Local g
  simp_rw [← pow_mul, mul_comm _ (2:ℕ), pow_mul]
  exact ss.comp_injective (show Function.Injective (fun j : ℤ => j-i) from fun a b h => by dsimp at h; omega)

lemma local_mix (hq : q ∈ Ioo (0:ℝ) 1) (n : ℕ) (U V : ℝ) : Local (mix n q U V) :=
  ((local_g hq 0).scale U).plus ((local_g hq n).scale V)

lemma op_g (q : ℝ) (i j : ℤ) :
    op q (g q i) j = if j=i then 1-q^2 else 0 := by
  unfold op g
  split_ifs with h
  · subst j
    rw [show (i-1-i).natAbs = 1 by omega, show (i+1-i).natAbs = 1 by omega]
    simp
    ring
  rcases lt_or_gt_of_ne h with e|e
  · rw [show (j-1-i).natAbs = (j-i).natAbs+1 by omega,
        show (j-i).natAbs = (j+1-i).natAbs+1 by omega, pow_succ,pow_succ]
    ring
  · rw [show (j+1-i).natAbs = (j-i).natAbs+1 by omega,
        show (j-i).natAbs = (j-1-i).natAbs+1 by omega, pow_succ,pow_succ]
    ring

lemma op_mix (n : ℕ) (q U V : ℝ) (j : ℤ) :
    op q (mix n q U V) j =
    U*(if j=0 then 1-q^2 else 0) + V*(if j=(n:ℤ) then 1-q^2 else 0) := by
  rw [← op_g, ← op_g]
  unfold op mix
  ring

/-- The supremum estimate excludes a free square-summable solution. -/
lemma null (hq : q ∈ Ioo (0:ℝ) 1) (h : Local u) (e : ∀ j, op q u j = 0) :
    ∀ j, u j = 0 := by
  let M := sSup (Set.range (fun j => |u j|))
  have hb : BddAbove (Set.range (fun j => |u j|)) := by
    refine ⟨(∑' j, (u j)^2)+1, ?_⟩
    rintro _ ⟨j,rfl⟩
    have k := Summable.le_tsum (f := fun i => (u i)^2) h j (fun _ _ => sq_nonneg _)
    change |u j| ≤ _
    apply le_trans _ (add_le_add k (le_refl (1:ℝ)))
    change |u j| ≤ (u j)^2 + 1
    rw [← sq_abs (u j)]
    linarith only [sq_nonneg (|u j|-(1:ℝ)/2)]
  have b (j : ℤ) : |u j| ≤ M := le_csSup hb (Set.mem_range_self j)
  have a : 0 < 1+q^2 := by positivity
  have w : M ≤ 2*q*M/(1+q^2) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    apply (le_div_iff₀ a).mpr
    have t := e j
    unfold op at t
    have eq := congrArg abs (eq_neg_of_add_eq_zero_left t)
    rw [abs_mul, abs_of_pos a, abs_neg, abs_mul, abs_of_pos hq.1] at eq
    have p := (abs_add_le (u (j-1)) (u (j+1))).trans (add_le_add (b _) (b _))
    change |u j| * _ ≤ _
    linarith [mul_le_mul_of_nonneg_left p hq.1.le]
  have k := (le_div_iff₀ a).mp w
  have m : M ≤ 0 := by
    apply le_of_not_gt
    intro hm
    linarith [mul_pos hm (sq_pos_of_pos (sub_pos.mpr hq.2))]
  exact fun j => abs_nonpos_iff.mp ((b j).trans m)

lemma unique (hq : q ∈ Ioo (0:ℝ) 1) (h : Local u) (k : Local v)
    (e : ∀ j, op q u j = op q v j) : u = v := by
  have z := null hq (h.plus (k.scale (-1))) (by
    intro j
    have t := e j
    unfold op at *
    dsimp
    linarith)
  funext j
  have w := z j
  linarith

end PairChain

open Set
namespace PairChain

def mass (n : ℕ) (a b : ℝ) (j : ℤ) :=
  if j=0 then a else if j=(n:ℤ) then b else 1

/-- The physical recurrence, with E the squared angular frequency. -/
def Wave (n : ℕ) (a b E : ℝ) (u : ℤ → ℝ) :=
  ∀ j, 2*u j - u (j-1) - u (j+1) = E*mass n a b j*u j

def Mode (n : ℕ) (a b E : ℝ) :=
  4 < E ∧ ∃ u, Local u ∧ Wave n a b E u ∧ u ≠ 0

def H (n : ℕ) (q : ℝ) := (1+q)*(-q)^n

variable {n : ℕ} {q a b A B c d U V : ℝ} {u : ℤ → ℝ}

lemma wave_op (hq : 0 < q) : Wave n a b (freqSq q) u ↔
    ∀ j, op q u j = (1+q)^2*(1-mass n a b j)*u j := by
  unfold Wave op freqSq
  apply forall_congr'
  intro j
  field_simp
  constructor <;> intro e <;> linarith

lemma balance (hq : q ∈ Ioo (0:ℝ) 1) (ha : 1 < A) (m : A*(1-a)=1) (w : ℝ) :
    U*(1-q^2) = (1+q)^2*(1-a)*w ↔ A*(1-q)*U = (1+q)*w := by
  have z : A*(U*(1-q^2)-(1+q)^2*(1-a)*w) =
      (1+q)*(A*(1-q)*U-(1+q)*w) := by
    linear_combination -(1+q)^2*w*m
  have ap : A ≠ 0 := by linarith
  have sp : 1+q ≠ 0 := by linarith [hq.1]
  rw [← sub_eq_zero, ← sub_eq_zero (a := A*(1-q)*U), ← mul_eq_zero_iff_left ap, z,
    mul_eq_zero_iff_left sp]

lemma forced (hn : 0 < n) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 1 < A) (hb : 1 < B) (ma : A*(1-a)=1) (mb : B*(1-b)=1)
    (e : A*(1-q)*U = (1+q)*u 0) (f : B*(1-q)*V = (1+q)*u n) (j : ℤ) :
    op q (mix n q U V) j = (1+q)^2*(1-mass n a b j)*u j := by
  have ne : (n:ℤ) ≠ 0 := by omega
  rw [op_mix]
  by_cases i : j = 0
  · subst j
    simpa [mass,Ne.symm ne] using (balance hq ha ma _).mpr e
  by_cases k : j = (n:ℤ)
  · subst j
    simpa [mass,ne,hn.ne'] using (balance hq hb mb _).mpr f
  simp [mass,i,k]

lemma endpoints (n : ℕ) (A B q U V : ℝ) :
    (A*(1-q)*U = (1+q)*mix n q U V 0 ∧ B*(1-q)*V = (1+q)*mix n q U V n) ↔
    (X A q*U+H n q*V=0 ∧ H n q*U+X B q*V=0) := by
  simp [mix,g,X,H]
  constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith

lemma rep (hn : 0 < n) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 1 < A) (hb : 1 < B) (ma : A*(1-a)=1) (mb : B*(1-b)=1)
    (hl : Local u) (hw : Wave n a b (freqSq q) u) :
    ∃ U V, u = mix n q U V ∧ X A q*U+H n q*V=0 ∧ H n q*U+X B q*V=0 := by
  have hx := sub_pos.mpr hq.2
  have ap : 0 < A := by linarith
  have bp : 0 < B := by linarith
  let U := (1+q)*u 0/(A*(1-q))
  let V := (1+q)*u n/(B*(1-q))
  have e : A*(1-q)*U = (1+q)*u 0 := mul_div_cancel₀ _ (by positivity)
  have f : B*(1-q)*V = (1+q)*u n := mul_div_cancel₀ _ (by positivity)
  have r : u = mix n q U V := unique hq hl (local_mix hq n U V)
    (fun j => ((wave_op hq.1).mp hw j).trans (forced hn hq ha hb ma mb e f j).symm)
  refine ⟨U,V,r,(endpoints ..).mp ?_⟩
  rw [← r]
  exact ⟨e,f⟩

lemma H_ne (n : ℕ) (hq : 0 < q) : H n q ≠ 0 :=
  mul_ne_zero (by linarith) (pow_ne_zero _ (neg_ne_zero.mpr hq.ne'))

lemma det (n : ℕ) (c d q : ℝ) :
    X (c+d) q * X (c-d) q = H n q ^ 2 ↔
    X c q ^ 2 = R n q ^ 2 + d^2*(1-q)^2 := by
  have w : H n q ^ 2 = R n q ^ 2 := by
    unfold H R
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul, Nat.mul_comm n 2,pow_mul,pow_mul,neg_sq]
  rw [w]
  unfold X
  constructor <;> intro h <;> linarith

lemma above (hq : q ∈ Ioo (0:ℝ) 1) : 4 < freqSq q :=
  sub_pos.mp (by rw [gap hq.1]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hq.2)) hq.1)

lemma spectral_iff (hn : 0 < n) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 1 < c+d) (hb : 1 < c-d) (ma : (c+d)*(1-a)=1) (mb : (c-d)*(1-b)=1) :
    Mode n a b (freqSq q) ↔ Root n c d q := by
  have hnz := H_ne n hq.1
  constructor
  · rintro ⟨_,u,hl,hw,hu⟩
    obtain ⟨U,V,r,i,j⟩ := rep hn hq ha hb ma mb hl hw
    have nz : U ≠ 0 := by
      intro t
      rw [t,mul_zero,zero_add] at i
      have z := (mul_eq_zero.mp i).resolve_left hnz
      apply hu
      rw [r,t,z]
      funext k
      simp [mix]
    refine ⟨hq,(det n c d q).mp (mul_right_cancel₀ nz ?_)⟩
    linear_combination X (c-d) q*i - H n q*j
  · rintro ⟨_,eq⟩
    have ij := (endpoints n (c+d) (c-d) q (H n q) (-X (c+d) q)).mpr
      (by constructor
          · ring
          · linarith [(det n c d q).mpr eq])
    refine ⟨above hq,_,local_mix hq n (H n q) (-X (c+d) q),
      (wave_op hq.1).mpr (forced hn hq ha hb ma mb ij.1 ij.2),?_⟩
    intro z
    have h := ij.1
    rw [z,Pi.zero_apply,mul_zero] at h
    exact mul_ne_zero (mul_ne_zero (by linarith) (sub_pos.mpr hq.2).ne') hnz h

theorem simple (hn : 0 < n) (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : 1 < A) (hb : 1 < B) (ma : A*(1-a)=1) (mb : B*(1-b)=1)
    (hl : Local u) (hw : Wave n a b (freqSq q) u) :
    ∃ t : ℝ, ∀ j, u j = t * mix n q (H n q) (-X A q) j := by
  obtain ⟨U,V,r,i,_⟩ := rep hn hq ha hb ma mb hl hw
  refine ⟨U/H n q,fun j => ?_⟩
  rw [r]
  unfold mix
  have h := H_ne n hq.1
  field_simp
  linear_combination g q n j*i

end PairChain

open Set
namespace PairChain
variable {n : ℕ} {a b c d q p E : ℝ}

lemma decreasing (hq : q ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) (e : q < p) :
    freqSq p < freqSq q := by
  have h := hq.1
  have k := hp.1
  have m : q*p < 1 := by nlinarith [mul_lt_mul_of_pos_right hq.2 k, hp.2]
  unfold freqSq
  field_simp
  rw [div_lt_div_iff₀ k h]
  linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr m)]

lemma param (h : 4 < E) : ∃ q ∈ Ioo (0:ℝ) 1, E = freqSq q := by
  let f : ℝ → ℝ := fun t => (E-2)*t-t^2
  have cf : Continuous f := by unfold f; fun_prop
  have a : f 0 < 1 := by unfold f; norm_num
  have b : 1 < f 1 := by unfold f; linarith
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
    (show (1:ℝ) ∈ Icc _ _ from ⟨a.le,b.le⟩)
  have k := ht.1.lt_of_ne (by intro e; rw [← e] at et; linarith)
  have l := ht.2.lt_of_ne (by intro e; rw [e] at et; linarith)
  refine ⟨t,⟨k,l⟩,?_⟩
  unfold f at et
  unfold freqSq
  field_simp
  linarith

def mean (a b : ℝ) := (1/(1-a)+1/(1-b))/2
def skew (a b : ℝ) := (1/(1-a)-1/(1-b))/2
def Second (n : ℕ) (a b E : ℝ) :=
  Mode n a b E ∧ ∃ E', Mode n a b E' ∧ E < E'

lemma params (a0 : a ∈ Ioo (0:ℝ) 1) (b0 : b ∈ Ioo (0:ℝ) 1) :
    1 < mean a b + skew a b ∧ 1 < mean a b - skew a b ∧
    (mean a b + skew a b)*(1-a)=1 ∧ (mean a b-skew a b)*(1-b)=1 := by
  have ha := sub_pos.mpr a0.2
  have hb := sub_pos.mpr b0.2
  rw [show mean a b + skew a b = 1/(1-a) by unfold mean skew; ring,
      show mean a b - skew a b = 1/(1-b) by unfold mean skew; ring]
  exact ⟨(lt_div_iff₀ ha).mpr (by linarith [a0.1]),(lt_div_iff₀ hb).mpr (by linarith [b0.1]),
    div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne'⟩

lemma separate (hc : 1 < c) (u : High n c d q) (v : Low n c d p) :
    freqSq p < freqSq q := by
  apply decreasing u.1.1 v.1.1
  apply lt_of_not_ge
  intro h
  rcases h.eq_or_lt with e|e
  · subst p; linarith [u.2,v.2]
  linarith [u.2,v.2,X_lt hc e]

/-- A greatest mode, with at most one distinct lower mode and its exact threshold. -/
theorem count (hn : 0 < n) (a0 : a ∈ Ioo (0:ℝ) 1) (b0 : b ∈ Ioo (0:ℝ) 1) :
    ∃ T, Mode n a b T ∧ (∀ E, Mode n a b E → E ≤ T) ∧
      (∀ E, Mode n a b E ↔ E = T ∨ Second n a b E) ∧
      ((∃ E, Second n a b E) ↔ 1/(1-a)+1/(1-b) < 4*n) ∧
      (∀ E E', Second n a b E → Second n a b E' → E = E') ∧
      (∀ E, Second n a b E → ∃ q, Low n (mean a b) (skew a b) q ∧ E = freqSq q) := by
  obtain ⟨ha,hb,ma,mb⟩ := params a0 b0
  have hc : 1 < mean a b := by linarith
  obtain ⟨r,hr⟩ := high_exists hn ha hb
  have top : Mode n a b (freqSq r) := (spectral_iff hn hr.1.1 ha hb ma mb).mpr hr.1
  have classify : ∀ E, Mode n a b E → E = freqSq r ∨
      ∃ q, Low n (mean a b) (skew a b) q ∧ E = freqSq q := by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := param hy.1
    rcases branches.mp ((spectral_iff hn hq ha hb ma mb).mp hy) with i|i
    · exact .inl (congrArg freqSq (high_unique ha hb i hr))
    exact .inr ⟨q,i,rfl⟩
  have upper (y) (hy : Mode n a b y) : y ≤ freqSq r := by
    rcases classify y hy with i|⟨q,hq,rfl⟩
    · exact i.le
    exact (separate hc hr hq).le
  have lower (y) (hy : Second n a b y) :
      ∃ q, Low n (mean a b) (skew a b) q ∧ y = freqSq q := by
    obtain ⟨h,z,hz,yz⟩ := hy
    exact (classify y h).resolve_left (by linarith [upper z hz])
  refine ⟨freqSq r,top,upper,?_,?_,?_,lower⟩
  · intro y
    constructor
    · intro hy
      rcases (upper y hy).eq_or_lt with i|i
      · exact .inl i
      exact .inr ⟨hy,_,top,i⟩
    rintro (rfl|h)
    · exact top
    exact h.1
  · have w := low_exists (d := skew a b) hc hn
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨q,k,_⟩ := lower y hy
      have t := w.mp ⟨q,k⟩
      unfold mean at t
      linarith
    intro h
    obtain ⟨q,k⟩ := w.mpr (by unfold mean; linarith)
    exact ⟨_,(spectral_iff hn k.1.1 ha hb ma mb).mpr k.1,_,top,separate hc hr k⟩
  · intro y z hy hz
    obtain ⟨q,k,rfl⟩ := lower y hy
    obtain ⟨p,l,rfl⟩ := lower z hz
    exact congrArg freqSq (low_unique hc hn k l)

theorem sharp (hn : 0 < n) (a0 : a ∈ Ioo (0:ℝ) 1) (b0 : b ∈ Ioo (0:ℝ) 1)
    (h : Second n a b E) (ht : D n (mean a b) ≤ (n:ℝ)/4) :
    0 < D n (mean a b) ∧
    (n:ℝ)*|(K n (skew a b))^2*(E-4)-(D n (mean a b))^2| ≤ 51*(D n (mean a b))^3 := by
  obtain ⟨ha,hb,_,_⟩ := params a0 b0
  obtain ⟨_,_,_,_,_,_,lo⟩ := count hn a0 b0
  obtain ⟨q,k,rfl⟩ := lo E h
  exact ⟨sub_pos.mpr ((low_exists (d := skew a b) (by linarith : 1 < mean a b) hn).mp ⟨q,k⟩),
    uniform_gap hn ha hb k ht⟩

lemma shift_bound {L z k w : ℝ} (hl : 1 ≤ L) (hz : 0 < z) (ht : z ≤ L/4)
    (hk : L^2 ≤ k) (hw : 2 < w)
    (he : L*|k^2*(w^2-4)-z^2| ≤ 51*z^3) :
    L*|4*k^2*(w-2)-z^2| ≤ 52*z^3 := by
  have lp : 0 < L := by linarith
  have eb := mul_le_mul_of_nonneg_left (le_abs_self (k^2*(w^2-4)-z^2)) lp.le
  have b : k^2*(w^2-4) ≤ 14*z^2 := by
    apply le_of_mul_le_mul_left _ lp
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg z),show 0 ≤ L*z^2 by positivity]
  have kk : L^2 ≤ k^2 := pow_le_pow_left₀ lp.le (show L ≤ k by nlinarith [mul_le_mul_of_nonneg_left hl lp.le]) 2
  have v : 4*L^2*(w-2) ≤ 14*z^2 := by
    linarith [mul_le_mul_of_nonneg_right kk (show 0 ≤ w^2-4 by nlinarith),
      mul_nonneg (sq_nonneg L) (sq_nonneg (w-2))]
  have small : L*(w-2) ≤ z := by
    apply le_of_mul_le_mul_left _ lp
    linarith [mul_le_mul_of_nonneg_right ht hz.le,mul_pos lp hz]
  have err := mul_le_mul_of_nonneg_right small (sq_nonneg z)
  have low := mul_le_mul_of_nonneg_left (neg_le_abs (k^2*(w^2-4)-z^2)) lp.le
  have t := mul_pos (sub_pos.mpr hw) (show 0 < z^3 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < w+2 by linarith)
  rcases le_total 0 (4*k^2*(w-2)-z^2) with e|e
  · rw [abs_of_nonneg e]
    linarith [show 0 ≤ z^3 by positivity, mul_nonneg (show 0 ≤ L*z^2 by positivity) (sub_nonneg.mpr hw.le)]
  · rw [abs_of_nonpos e]
    linarith [show 0 ≤ z^3 by positivity]

/-- Absolute error bound after multiplying the frequency gap by four times K squared. -/
theorem frequency {w : ℝ} (hn : 0 < n) (a0 : a ∈ Ioo (0:ℝ) 1) (b0 : b ∈ Ioo (0:ℝ) 1)
    (hw : 0 < w) (h : Second n a b (w^2)) (ht : D n (mean a b) ≤ (n:ℝ)/4) :
    (n:ℝ)*|4*(K n (skew a b))^2*(w-2)-(D n (mean a b))^2| ≤ 52*(D n (mean a b))^3 := by
  obtain ⟨hz,e⟩ := sharp hn a0 b0 h ht
  exact shift_bound (by exact_mod_cast hn) hz ht
    (by unfold K; linarith [sq_nonneg (skew a b)]) (by nlinarith [h.1.1]) e

end PairChain
#print axioms PairChain.frequency
#print axioms PairChain.count
#print axioms PairChain.sharp
#print axioms PairChain.simple
#print axioms PairChain.edge

