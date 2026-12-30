import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Local stability of the centered pentagon for the Mie (2p,p) family
The main results are Box.radial_min, Grid.covers_plane and Grid.physical_threshold. -/

/-! ## Model -/

noncomputable section
namespace Wheel

def pair (p r : ℝ) := r ^ (-2 * p) - 2 * r ^ (-p)
def radial (p a b r : ℝ) := 5 * (pair p r + pair p (r*a) + pair p (r*b))
def S (u v : ℝ) := 1 + u + v
def T (u v : ℝ) := 1 + u^2 + v^2
def Z (u v : ℝ) := S u v / T u v
def radius (p u v : ℝ) := (Z u v) ^ ((-p)⁻¹)

lemma tpos (u v : ℝ) : 0 < T u v := by unfold T; positivity
lemma spos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < S u v := by
  unfold S; positivity
lemma scale_eq (u v : ℝ) : Z u v * T u v = S u v :=
  div_mul_cancel₀ _ (tpos u v).ne'
lemma above {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (lu : u < 1) (lv : v < 1) :
    1 < Z u v := by
  apply (lt_div_iff₀ (tpos u v)).mpr
  unfold S T
  nlinarith [mul_pos hu (sub_pos.mpr lu), mul_pos hv (sub_pos.mpr lv)]

lemma pair_eq (p : ℝ) {r : ℝ} (hr : 0 < r) :
    pair p r = (r ^ (-p))^2 - 2 * r ^ (-p) := by
  unfold pair
  rw [show -2*p = -p + -p by ring, Real.rpow_add hr, sq]

lemma radial_eq {p r a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    radial p a b r =
      5 * (T (a ^ (-p)) (b ^ (-p)) * (r ^ (-p))^2 -
        2 * S (a ^ (-p)) (b ^ (-p)) * r ^ (-p)) := by
  unfold radial
  rw [pair_eq p hr, pair_eq p (mul_pos hr ha), pair_eq p (mul_pos hr hb),
    Real.mul_rpow hr.le ha.le, Real.mul_rpow hr.le hb.le]
  unfold T S
  ring

lemma unpow {x p : ℝ} (hx : 0 < x) (hp : p ≠ 0) :
    (x ^ p) ^ (p⁻¹) = x := by
  rw [← Real.rpow_mul hx.le, mul_inv_cancel₀ hp, Real.rpow_one]

theorem optimum {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    let u := a ^ (-p)
    let v := b ^ (-p)
    let R := radius p u v
    0 < R ∧ R ^ (-p) = Z u v ∧
    ∀ r : ℝ, 0 < r → r ≠ R → radial p a b R < radial p a b r := by
  intro u v R
  have hu : 0 < u := Real.rpow_pos_of_pos ha _
  have hv : 0 < v := Real.rpow_pos_of_pos hb _
  have hz : 0 < Z u v := div_pos (spos hu hv) (tpos u v)
  have hR : 0 < R := Real.rpow_pos_of_pos hz _
  have hn : -p ≠ 0 := neg_ne_zero.mpr hp.ne'
  have he : R ^ (-p) = Z u v := by
    unfold R radius
    rw [← Real.rpow_mul hz.le, inv_mul_cancel₀ hn, Real.rpow_one]
  refine ⟨hR, he, ?_⟩
  intro r hr hne
  have hd : r ^ (-p) ≠ Z u v := by
    intro h
    exact hne ((unpow hr hn).symm.trans (congrArg (fun y : ℝ => y ^ ((-p)⁻¹)) h))
  rw [radial_eq ha hb hR, radial_eq ha hb hr, he]
  change 5 * (T u v * Z u v ^ 2 - 2 * S u v * Z u v) <
    5 * (T u v * (r ^ (-p)) ^ 2 - 2 * S u v * r ^ (-p))
  rw [← scale_eq u v]
  apply sub_pos.mp
  convert mul_pos (show (0:ℝ) < 5 by norm_num)
    (mul_pos (tpos u v) (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))) using 1
  ring

#print axioms optimum
end Wheel

end


noncomputable section
namespace Wheel

def det (h k c : ℝ) := h*c - k^2
def form (h k c a b : ℝ) := h*a^2 + 2*k*a*b + c*b^2
def radical (h k c a b : ℝ) :=
  ∀ r s : ℝ, form h k c (a+r) (b+s) = form h k c a b + form h k c r s

lemma form_diag (h k c a b : ℝ) :
    c * form h k c a b = (c*b+k*a)^2 + det h k c * a^2 := by
  unfold form det
  ring

theorem radical_iff {h k c a b : ℝ} (hc : 0 < c) :
    radical h k c a b ↔ det h k c * a = 0 ∧ b = -(k*a)/c := by
  constructor
  · intro hr
    have e1 := hr 1 0
    have e2 := hr 0 1
    unfold form at e1 e2
    have l1 : h*a+k*b = 0 := by linarith
    have l2 : k*a+c*b = 0 := by linarith
    constructor
    · unfold det
      linear_combination c * l1 - k * l2
    · apply (eq_div_iff hc.ne').mpr
      linarith
  · rintro ⟨e, e'⟩ r s
    have l2 : k*a+c*b = 0 := by
      have := (eq_div_iff hc.ne').mp e'
      linarith
    have l1 : h*a+k*b = 0 := by
      apply mul_left_cancel₀ hc.ne'
      unfold det at e
      linear_combination e + k*l2
    unfold form
    linear_combination 2*r*l1 + 2*s*l2
lemma form_pos {h k c a b : ℝ} (hc : 0 < c) (hd : 0 < det h k c)
    (hne : a ≠ 0 ∨ b ≠ 0) : 0 < form h k c a b := by
  apply pos_of_mul_pos_right _ hc.le
  rw [form_diag]
  by_cases ha : a = 0
  · rw [ha, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hc.ne' (hne.resolve_left (not_not.mpr ha)))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero ha))

theorem form_psd {h k c : ℝ} (hc : 0 < c) :
    (∀ a b, 0 ≤ form h k c a b) ↔ 0 ≤ det h k c := by
  constructor
  · intro H
    have e := mul_nonneg hc.le (H 1 (-k/c))
    rwa [form_diag, mul_div_cancel₀ _ hc.ne', mul_one, neg_add_cancel, zero_pow
      (by decide : 2 ≠ 0), zero_add, one_pow, mul_one] at e
  · intro hD a b
    apply nonneg_of_mul_nonneg_right _ hc
    rw [form_diag]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hD (sq_nonneg _))

def coeff (z t : ℝ) := t * (2*z*t-1)
def stress (p z t : ℝ) := 2*t*(z*t-1)/p

lemma stressSum (p u v : ℝ) :
    stress p (Z u v) 1 + stress p (Z u v) u + stress p (Z u v) v = 0 := by
  unfold stress
  rw [← add_div, ← add_div]
  have he := scale_eq u v
  unfold T S at he
  have e : 2 * 1 * (Z u v * 1 - 1) + 2 * u * (Z u v * u - 1) +
      2 * v * (Z u v * v - 1) = 0 := by linear_combination 2 * he
  rw [e, zero_div]

lemma coeffSum (u v : ℝ) :
    coeff (Z u v) 1 + coeff (Z u v) u + coeff (Z u v) v = S u v := by
  have he := scale_eq u v
  unfold T S at he
  unfold coeff S
  linear_combination 2 * he

def row (x f l a b r s : ℝ) :=
  x*(l^2+a^2+b^2+r^2+s^2) + (x+f)*(l^2+2*a*b+2*r*s)

def axial (g i c x y : ℝ) := c+g^2*x+i^2*y
def cross (g i c x y d e f : ℝ) := c+d-g*(x-e)+i*(y-f)

theorem split (g i c x y d e f l a b r s : ℝ) (he : d=e+f) :
    row c d l a b r s + row x (-e) l (g*a) 0 (g*r) (-s) +
      row y (-f) l (i*a) 0 (-i*r) (-s) =
    2*(c+x+y)*l^2 + form (axial g i c x y) (c+d) c a b +
      form (axial g i c x y) (cross g i c x y d e f) (c+x+y) r s := by
  rw [he]
  unfold row form axial cross
  ring

#print axioms radical_iff
#print axioms split
end Wheel


end

/-! ## Bounds -/

namespace Box

def scale : ℤ := 1000000000000000
noncomputable def read (x : ℤ) : ℝ := x / (scale : ℝ)
lemma scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
lemma mono {a b : ℤ} (h : a ≤ b) : read a ≤ read b := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le
lemma down (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'
lemma read_neg (a : ℤ) : read (-a) = -read a := by simp [read,neg_div]
lemma read_add (a b : ℤ) : read (a+b) = read a + read b := by simp [read, add_div]
lemma down_mul (a b : ℤ) : read ((a*b)/scale) ≤ read a * read b := by
  unfold read
  apply le_trans (div_le_div_of_nonneg_right (down (a*b) scale (by decide)) scale_pos.le)
  rw [Int.cast_mul]
  exact le_of_eq (by ring)
lemma read_pos {a : ℤ} (h : 0 < a) : 0 < read a :=
  div_pos (by exact_mod_cast h) scale_pos

structure I where
  l : ℤ
  h : ℤ
  ok : Bool

def unit : I := ⟨scale,scale,true⟩
def point (a : ℤ) : I := ⟨a,a,true⟩
def span (a b : ℤ) : I := ⟨a,b,true⟩
def neg (a : I) : I := ⟨-a.h,-a.l,a.ok⟩
def add (a b : I) : I := ⟨a.l+b.l,a.h+b.h,a.ok && b.ok⟩
def bot (a b : I) : ℤ := min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h))
def mul (a b : I) : I := ⟨bot a b / scale, -(bot (neg a) b / scale),a.ok && b.ok⟩
def inv (a : I) : I :=
  ⟨scale*scale/a.h, -((-scale*scale)/a.l),a.ok && decide (0 < a.l)⟩
def has (a : I) (x : ℝ) := a.ok = true → read a.l ≤ x ∧ x ≤ read a.h

variable {a b : I} {x y : ℝ}

lemma has.neg (ha : has a x) : has (neg a) (-x) := by
  intro h
  change read (-a.h) ≤ -x ∧ -x ≤ read (-a.l)
  rw [read_neg,read_neg]
  exact ⟨neg_le_neg (ha h).2, neg_le_neg (ha h).1⟩

lemma has.add (ha : has a x) (hb : has b y) : has (add a b) (x+y) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  change read (a.l+b.l) ≤ x+y ∧ x+y ≤ read (a.h+b.h)
  rw [read_add,read_add]
  exact ⟨add_le_add (ha h₁).1 (hb h₂).1, add_le_add (ha h₁).2 (hb h₂).2⟩

lemma bound {x l h y t : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (h₁ : t ≤ l*y) (h₂ : t ≤ h*y) : t ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · exact h₁.trans (mul_le_mul_of_nonneg_right hl hy)
  · exact h₂.trans (mul_le_mul_of_nonpos_right hh hy)

lemma bot_le (ha : read a.l ≤ x ∧ x ≤ read a.h) (hb : read b.l ≤ y ∧ y ≤ read b.h) :
    read (bot a b / scale) ≤ x*y := by
  have aux (m n : ℤ) (he : bot a b ≤ m*n) :
      read (bot a b / scale) ≤ read m * read n :=
    (mono (Int.ediv_le_ediv (by decide : 0 < scale) he)).trans (down_mul m n)
  apply bound ha.1 ha.2
  · rw [mul_comm (read a.l)]
    apply bound hb.1 hb.2
    · rw [mul_comm (read b.l)]
      exact aux _ _ ((min_le_left _ _).trans (min_le_left _ _))
    · rw [mul_comm (read b.h)]
      exact aux _ _ ((min_le_left _ _).trans (min_le_right _ _))
  · rw [mul_comm (read a.h)]
    apply bound hb.1 hb.2
    · rw [mul_comm (read b.l)]
      exact aux _ _ ((min_le_right _ _).trans (min_le_left _ _))
    · rw [mul_comm (read b.h)]
      exact aux _ _ ((min_le_right _ _).trans (min_le_right _ _))

lemma has.mul (ha : has a x) (hb : has b y) : has (mul a b) (x*y) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨bot_le (ha h₁) (hb h₂), ?_⟩
  change x*y ≤ read (-(bot (Box.neg a) b / scale))
  rw [read_neg, le_neg]
  simpa only [neg_mul] using bot_le (ha.neg h₁) (hb h₂)

lemma has.inv (ha : has a x) : has (inv a) (x⁻¹) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have hl : 0 < a.l := of_decide_eq_true h₂
  have hxl := (ha h₁).1
  have hxh := (ha h₁).2
  have hp := read_pos hl
  have hx := hp.trans_le hxl
  have hh : 0 < a.h := lt_of_not_ge fun e => by
    have h0 := hxh.trans (mono e)
    simp only [read, Int.cast_zero, zero_div] at h0
    exact (not_le.mpr hx) h0
  have hsc := scale_pos
  constructor
  · apply le_trans _ (one_div_le_one_div_of_le hx hxh |>.trans_eq (one_div x))
    change read (scale*scale/a.h) ≤ 1 / read a.h
    unfold read
    apply le_trans (div_le_div_of_nonneg_right (down _ _ hh) hsc.le)
    rw [Int.cast_mul]
    have hhl : (0:ℝ) < a.l := by exact_mod_cast hl
    have hhh : (0:ℝ) < a.h := by exact_mod_cast hh
    apply le_of_eq
    field_simp [hsc.ne']
    ring
  · rw [← one_div]
    apply le_trans (one_div_le_one_div_of_le hp hxl)
    change 1 / read a.l ≤ read (-((-scale*scale)/a.l))
    rw [read_neg, le_neg]
    unfold read
    apply le_trans (div_le_div_of_nonneg_right (down _ _ hl) hsc.le)
    rw [Int.cast_mul, Int.cast_neg]
    have hhl : (0:ℝ) < a.l := by exact_mod_cast hl
    have hhh : (0:ℝ) < a.h := by exact_mod_cast hh
    apply le_of_eq
    field_simp [hsc.ne']
    ring
end Box


namespace Box
def sub (a b : I) := add a (neg b)
def quo (a b : I) := mul a (inv b)
def times (n : ℕ) : I := point (n*scale)
def boost : ℕ → I → I
  | 0,a => a
  | n+1,a => let b := boost n a; mul b b

def start (a : I) : I :=
  let b := quo a (times (2^20))
  let c := sub unit b
  let d := inv (add unit b)
  ⟨c.l, d.h, c.ok && d.ok⟩
def decay (a : I) := boost 20 (start a)
def positive (a : I) := a.ok && decide (0 < a.l)
def negative (a : I) := a.ok && decide (a.h < 0)
variable {a b : I} {x y : ℝ}

lemma has.pos (h : has a x) (e : positive a = true) : 0 < x := by
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp e
  exact (read_pos (of_decide_eq_true hl)).trans_le (h hu).1

lemma has.ltzero (h : has a x) (e : negative a = true) : x < 0 := by
  obtain ⟨hu,hl⟩ := Bool.and_eq_true_iff.mp e
  have hn : a.h < 0 := of_decide_eq_true hl
  exact (h hu).2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hn) scale_pos)

lemma has_unit : has unit 1 := by
  intro _
  have e : read scale = 1 := div_self scale_pos.ne'
  exact ⟨e.le,e.ge⟩
lemma has_times (n : ℕ) : has (times n) n := by
  intro _
  have e : read (n*scale) = n := by
    unfold read
    rw [Int.cast_mul,Int.cast_natCast,mul_div_cancel_right₀ _ scale_pos.ne']
  exact ⟨e.le,e.ge⟩

lemma has.sub (h : has a x) (k : has b y) : has (sub a b) (x-y) :=
  by simpa only [sub_eq_add_neg] using h.add k.neg
lemma has.quo (h : has a x) (k : has b y) : has (quo a b) (x/y) :=
  by simpa only [div_eq_mul_inv] using h.mul k.inv

lemma has.boost (h : has a x) (n : ℕ) : has (boost n a) (x^(2^n : ℕ)) := by
  induction n with
  | zero => simpa [Box.boost] using h
  | succ n ih =>
    rw [pow_succ, pow_mul, sq]
    exact ih.mul ih

lemma has.decay (h : has a x) (hx : 0 ≤ x) : has (decay a) (Real.exp (-x)) := by
  let n : ℕ := 2^20
  have hn : (0:ℝ) < n := by unfold n; positivity
  let y := x / (n : ℝ)
  have hy : 0 ≤ y := div_nonneg hx hn.le
  have hb := h.quo (has_times n)
  have hs : has (start a) (Real.exp (-y)) := by
    intro he
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp he
    refine ⟨((has_unit.sub hb) hc).1.trans ?_, le_trans ?_ (((has_unit.add hb).inv) hd).2⟩
    · change 1-y ≤ _
      linarith [Real.add_one_le_exp (-y)]
    · rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < 1+y)
        (by linarith [Real.add_one_le_exp y] : 1+y ≤ Real.exp y) |>.trans_eq (one_div _)
  have hh := hs.boost 20
  change has (Box.decay a) ((Real.exp (-y))^n) at hh
  rw [← Real.exp_nat_mul, show (n:ℝ)*(-y) = -x by unfold y; field_simp; ring] at hh
  exact hh

end Box



namespace Box
set_option maxRecDepth 8192
set_option maxHeartbeats 600000


noncomputable section

structure B where
  val : ℝ
  box : I
  valid : has box val

def B.nat (n : ℕ) : B := ⟨n, times n, has_times n⟩
instance (n : ℕ) : OfNat B n := ⟨B.nat n⟩
instance : Mul B := ⟨fun a b => ⟨a.val*b.val, mul a.box b.box, a.valid.mul b.valid⟩⟩
instance : Add B := ⟨fun a b => ⟨a.val+b.val, add a.box b.box, a.valid.add b.valid⟩⟩
instance : Sub B := ⟨fun a b => ⟨a.val-b.val, sub a.box b.box, a.valid.sub b.valid⟩⟩
instance : Neg B := ⟨fun a => ⟨-a.val, neg a.box, a.valid.neg⟩⟩
instance : Div B := ⟨fun a b => ⟨a.val/b.val, quo a.box b.box, a.valid.quo b.valid⟩⟩
def B.expNeg (a : B) (h : 0 ≤ a.val) : B :=
  ⟨Real.exp (-a.val),decay a.box,a.valid.decay h⟩
def B.pt (n : ℤ) : B := ⟨read n, point n, fun _ => ⟨le_rfl,le_rfl⟩⟩
def B.span (l h : ℤ) (x : ℝ) (hx : read l ≤ x ∧ x ≤ read h) : B :=
  ⟨x, Box.span l h, fun _ => hx⟩
theorem B.pos (a : B) (h : positive a.box = true) : 0 < a.val := a.valid.pos h
theorem B.neg (a : B) (h : negative a.box = true) : a.val < 0 := a.valid.ltzero h

def sqB (b : B) := b*b
def cA := span 161753000000000 161754000000000
def cB := span 642964000000000 642967000000000
def cG := span 1618033980000000 1618034000000000

def verifyLog (a l : I) :=
  positive (sub (mul a (decay (mul (times 2) (point l.l)))) unit) &&
  negative (sub (mul a (decay (mul (times 2) (point l.h)))) unit)

theorem logChecks :
    verifyLog (sub (times 3) cG) cA && verifyLog (add (times 2) cG) cB = true := by
  decide +kernel

#print axioms has.decay
#print axioms logChecks
end
end Box

/-! ## Checks -/

namespace Box

instance : Add I := ⟨add⟩
instance : Mul I := ⟨mul⟩
instance : Sub I := ⟨sub⟩
instance : Neg I := ⟨neg⟩
instance : Div I := ⟨quo⟩
instance (n : ℕ) : OfNat I n := ⟨times n⟩

structure Result (R : Type) where
  D : R
  E : R
  D' : R
  E' : R
  ratio : R
  z : R

section
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [Div R]
  [OfNat R 1] [OfNat R 2] [OfNat R 4] [OfNat R 5]

def calcDE (small : Bool) (p g A B u v U V : R) : Result R :=
  let i := g-1
  let T := 1+u*u+v*v
  let w := (u*(1-u)+v*(1-v))/T
  let z := 1+w
  let c := 1+2*w
  let x := u*(2*z*u-1)
  let y := v*(2*z*v-1)
  let d := if small then 2*(u*U+v*V)/T else 2*w/p
  let e := if small then u*(2*U-u*d) else 2*u*(1-z*u)/p
  let f := if small then v*(2*V-v*d) else 2*v*(1-z*v)/p
  let J := g*g*x+i*i*y-2*d
  let H := g*g*e+i*i*f
  let L := g*g*g*g*x+i*i*i*i*y-2*H
  let M := g*x-i*y
  let D := c*J-d*d
  let E := c*L+5*x*y+H*(2*M-H)
  let du := -A*u
  let dv := -B*v
  let dw := ((1-2*z*u)*du+(1-2*z*v)*dv)/T
  let dx := (4*z*u-1)*du+2*u*u*dw
  let dy := (4*z*v-1)*dv+2*v*v*dw
  let dd := (2*dw-d)/p
  let de := (2*((1-2*z*u)*du-u*u*dw)-e)/p
  let df := (2*((1-2*z*v)*dv-v*v*dw)-f)/p
  let dH := g*g*de+i*i*df
  let dD := 2*dw*J+c*(g*g*dx+i*i*dy-2*dd)-2*d*dd
  let dE := 2*dw*L+c*(g*g*g*g*dx+i*i*i*i*dy-2*dH)+5*(dx*y+x*dy)+
    2*(dH*(M-H)+H*(g*dx-i*dy))
  ⟨D,E,dD,dE,1+d/c,z⟩

def fourth (q l k X Y : R) :=
  let j := l*l+k*k
  let h := l*k+X+Y
  let s := l+k;
  -q*(X*X+Y*Y)+q*(q+1)/2*(j*j+2*h*h+4*s*(l*X+k*Y))-
    q*(q+1)*(q+2)*s*s*(j+h)+q*(q+1)*(q+2)*(q+(1+2))/4*s*s*s*s

def path4 (p g z u v r : R) [OfNat R 0] :=
  let i := g-1
  let value := fun (t l k X Y : R) =>
    t*(z*t*fourth p l k X Y-2*fourth (p/2) l k X Y)
  value 1 1 (-r) 5 (-5) + value u g 0 (5*g) 5 + value v i 0 (-5*i) 5
end

def interpolate (a u : I) : I := ⟨(a*u).l, a.h, (a*u).ok && a.ok⟩
def data (p : I) (small : Bool := false) :=
  let u := decay (cA*p)
  let v := decay (cB*p)
  calcDE small p cG cA cB u v (interpolate cA u) (interpolate cB v)
def milli (i : ℤ) := i * 1000000000000
def band (a b : ℤ) := span (milli a) (milli b)
def single (a : ℤ) := data (band a a) false
def alphaBox := band 4552 4553
def pathData :=
  path4 alphaBox cG (data alphaBox false).z (decay (cA*alphaBox))
    (decay (cB*alphaBox)) (data alphaBox false).ratio
def stable (n : ℕ) :=
  let w := data (band (n*250) ((n+1)*250)) (decide (n < 2))
  positive w.D && positive w.E

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem slopes :
    (negative (data (band 4000 5000) false).D' &&
      negative (data (band 4000 5000) false).E') = true := by decide +kernel
theorem firstPair :
    (positive (single 4552).D && negative (single 4553).D) = true := by decide +kernel
theorem lastPair :
    (positive (single 4788).E && negative (single 4789).E) = true := by decide +kernel
theorem descending : negative pathData = true := by decide +kernel

theorem initial : ∀ n : Fin 16, stable n.val = true := by
  decide +kernel

#print axioms initial
#print axioms descending
end Box


/-! ## Transfer -/

noncomputable section
namespace Box
open Real
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

lemma verified {s l : I} {x a : ℝ} (hs : has s x) (hl : 0 < l.l) (hh : 0 < l.h)
    (e : exp (2*a) = x) (h : verifyLog s l = true) : has l a := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  have step (n : ℤ) (hn : 0 < n) :
      has (sub (mul s (decay (mul (times 2) (point n)))) unit)
        (x*exp (-(2*read n))-1) := by
    have h2 : has (times 2) 2 := by simpa using has_times 2
    have h0 : has (point n) (read n) := fun _ => ⟨le_rfl,le_rfl⟩
    exact (hs.mul ((h2.mul h0).decay (mul_nonneg (by norm_num) (read_pos hn).le))).sub has_unit
  intro _
  have u := (step _ hl).pos h₁
  have v := (step _ hh).ltzero h₂
  rw [← e, ← exp_add] at u v
  have r := Real.one_lt_exp_iff.mp (sub_pos.mp u)
  have t := Real.exp_lt_one_iff.mp (sub_neg.mp v)
  constructor <;> linarith

structure Params where
  g : ℝ
  A : ℝ
  B : ℝ
  gold : g*g=g+1
  gp : 1 < g
  ea : exp (2*A)=3-g
  eb : exp (2*B)=2+g

namespace Params
variable (q : Params)
lemma hg : has cG q.g := by
  have h := q.gold
  have t := q.gp
  intro _
  norm_num [cG,span,read,scale]
  constructor
  · by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr t)]
  · by_contra! e
    nlinarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr t)]
lemma ha : has cA q.A := by
  apply verified (s := sub (times 3) cG) _ (by decide) (by decide) q.ea
    (Bool.and_eq_true_iff.mp logChecks).1
  have h3 : has (times 3) 3 := by simpa using has_times 3
  exact h3.sub q.hg
lemma hb : has cB q.B := by
  apply verified (s := add (times 2) cG) _ (by decide) (by decide) q.eb
    (of_decide_eq_true (Bool.and_eq_true_iff.mp logChecks).2)
  have h2 : has (times 2) 2 := by simpa using has_times 2
  exact h2.add q.hg
lemma ap : 0 < q.A := q.ha.pos (by decide)
lemma bp : 0 < q.B := q.hb.pos (by decide)
def u (p : ℝ) := exp (-(q.A*p))
def v (p : ℝ) := exp (-(q.B*p))
def out (p : ℝ) := calcDE false p q.g q.A q.B (q.u p) (q.v p) 0 0
def C4 (p : ℝ) :=
  path4 p q.g (q.out p).z (q.u p) (q.v p) (q.out p).ratio
end Params

lemma secant {a p : ℝ} {l t : I} (ha : has l a) (hp : 0 < p)
    (ht : has t (exp (-(a*p)))) :
    has (interpolate l t) ((1-exp (-(a*p)))/p) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(ha.mul ht h₁).1.trans ?_, le_trans ?_ (ha h₂).2⟩
  · apply (le_div_iff₀ hp).mpr
    have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a*p))
      (exp_pos (-(a*p))).le
    rw [add_mul, ← exp_add, add_neg_cancel, exp_zero] at he
    linarith
  · apply (div_le_iff₀ hp).mpr
    linarith [Real.add_one_le_exp (-(a*p))]

local instance : OfNat B 0 := ⟨⟨0,times 0,by simpa using has_times 0⟩⟩
local instance : OfNat B 1 := ⟨⟨1,times 1,by simpa using has_times 1⟩⟩
local instance : OfNat B 2 := ⟨⟨2,times 2,by simpa using has_times 2⟩⟩
local instance : OfNat B 4 := ⟨⟨4,times 4,by simpa using has_times 4⟩⟩
local instance : OfNat B 5 := ⟨⟨5,times 5,by simpa using has_times 5⟩⟩

lemma enclose (q : Params) (p : ℝ) (a : I) (hp : 0 < p) (h : has a p) (b : Bool) :
    let r := calcDE b p q.g q.A q.B (q.u p) (q.v p) ((1-q.u p)/p) ((1-q.v p)/p)
    has (data a b).D r.D ∧ has (data a b).E r.E ∧
    has (data a b).D' r.D' ∧ has (data a b).E' r.E' ∧
    has (data a b).ratio r.ratio ∧ has (data a b).z r.z := by
  have hu : has (decay (cA*a)) (q.u p) := (q.ha.mul h).decay (mul_pos q.ap hp).le
  have hv : has (decay (cB*a)) (q.v p) := (q.hb.mul h).decay (mul_pos q.bp hp).le
  let r := calcDE b (⟨p,a,h⟩ : B) ⟨q.g,cG,q.hg⟩ ⟨q.A,cA,q.ha⟩ ⟨q.B,cB,q.hb⟩
    ⟨q.u p,_,hu⟩ ⟨q.v p,_,hv⟩ ⟨_,_,secant q.ha hp hu⟩ ⟨_,_,secant q.hb hp hv⟩
  cases b <;> exact ⟨r.D.valid, r.E.valid, r.D'.valid, r.E'.valid, r.ratio.valid, r.z.valid⟩

lemma quartic_enclose (q : Params) (p : ℝ) (hp : 0 < p) (h : has alphaBox p) :
    q.C4 p < 0 := by
  have hu : has (decay (cA*alphaBox)) (q.u p) := (q.ha.mul h).decay (mul_pos q.ap hp).le
  have hv : has (decay (cB*alphaBox)) (q.v p) := (q.hb.mul h).decay (mul_pos q.bp hp).le
  obtain ⟨_,_,_,_,hr,hz⟩ := enclose q p alphaBox hp h false
  let t := path4 (⟨p,alphaBox,h⟩ : B) ⟨q.g,cG,q.hg⟩ ⟨_,_,hz⟩
    ⟨q.u p,_,hu⟩ ⟨q.v p,_,hv⟩ ⟨_,_,hr⟩
  exact t.neg descending
end Box

end

/-! ## Range -/

noncomputable section
namespace Box
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

lemma equivalent (b : Bool) (p g A B u v : ℝ) (hp : 0 < p) :
    calcDE b p g A B u v ((1-u)/p) ((1-v)/p) =
    calcDE false p g A B u v 0 0 := by
  cases b
  · rfl
  let T := 1+u*u+v*v
  let w := (u*(1-u)+v*(1-v))/T
  have ht : 0 < T := by unfold T; nlinarith [sq_nonneg u, sq_nonneg v]
  have d : 2*(u*((1-u)/p)+v*((1-v)/p))/T = 2*w/p := by
    unfold w
    field_simp
    ring_nf
    simp
  have e (a : ℝ) : a*(2*((1-a)/p)-a*(2*w/p)) = 2*a*(1-(1+w)*a)/p := by
    field_simp
    ring
  unfold calcDE
  simp only [if_true, Bool.false_eq_true, if_false, d, e u, e v, T, w]

namespace Params
variable (q : Params)

lemma covers {p : ℝ} {a : I} (hp : 0 < p) (h : has a p) (b : Bool) :
    has (data a b).D (q.out p).D ∧ has (data a b).E (q.out p).E ∧
    has (data a b).D' (q.out p).D' ∧ has (data a b).E' (q.out p).E' ∧
    has (data a b).ratio (q.out p).ratio ∧ has (data a b).z (q.out p).z := by
  have hh := enclose q p a hp h b
  dsimp only at hh
  rw [equivalent b p q.g q.A q.B (q.u p) (q.v p) hp] at hh
  exact hh

lemma low {p : ℝ} (hp : 0 < p) (hl : p ≤ 4) : 0 < (q.out p).D ∧ 0 < (q.out p).E := by
  have step : ∀ n : ℕ, p ≤ n/4 → ∃ k : ℕ, k < n ∧ k/4 ≤ p ∧ p ≤ ((k:ℝ)+1)/4 := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      intro hh
      rw [Nat.cast_succ] at hh
      rcases le_total (n/4 : ℝ) p with hn|hn
      · exact ⟨n,Nat.lt_succ_self _,hn,hh⟩
      obtain ⟨k,hk,h₁,h₂⟩ := ih hn
      exact ⟨k,Nat.lt_succ_of_lt hk,h₁,h₂⟩
  obtain ⟨k,hk,h₁,h₂⟩ := step 16 (by norm_num; linarith)
  have h : has (band (k*250) ((k+1)*250)) p := by
    intro _
    norm_num [band,milli,span,read,scale]
    constructor <;> linarith
  obtain ⟨ha,hb,_,_,_,_⟩ := q.covers hp h (decide (k < 2))
  obtain ⟨e₁,e₂⟩ := Bool.and_eq_true_iff.mp (initial ⟨k,hk⟩)
  exact ⟨ha.pos e₁, hb.pos e₂⟩

lemma slopeSigns {p : ℝ} (hl : 4 ≤ p) (hr : p ≤ 5) :
    (q.out p).D' < 0 ∧ (q.out p).E' < 0 := by
  have h : has (band 4000 5000) p := by
    intro _
    norm_num [band,milli,span,read,scale]
    constructor <;> linarith
  obtain ⟨_,_,ha,hb,_,_⟩ := q.covers (by linarith : 0 < p) h false
  exact ⟨ha.ltzero (Bool.and_eq_true_iff.mp slopes).1,hb.ltzero (Bool.and_eq_true_iff.mp slopes).2⟩

lemma ends :
    0 < (q.out 4.552).D ∧ (q.out 4.553).D < 0 ∧
    0 < (q.out 4.788).E ∧ (q.out 4.789).E < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (q.covers (by norm_num : (0:ℝ) < 4.552) (a := band 4552 4552)
      (by intro _; norm_num [band,milli,span,read,scale]) false).1.pos
        (Bool.and_eq_true_iff.mp firstPair).1
  · exact (q.covers (by norm_num : (0:ℝ) < 4.553) (a := band 4553 4553)
      (by intro _; norm_num [band,milli,span,read,scale]) false).1.ltzero
        (Bool.and_eq_true_iff.mp firstPair).2
  · exact (q.covers (by norm_num : (0:ℝ) < 4.788) (a := band 4788 4788)
      (by intro _; norm_num [band,milli,span,read,scale]) false).2.1.pos
        (Bool.and_eq_true_iff.mp lastPair).1
  · exact (q.covers (by norm_num : (0:ℝ) < 4.789) (a := band 4789 4789)
      (by intro _; norm_num [band,milli,span,read,scale]) false).2.1.ltzero
        (Bool.and_eq_true_iff.mp lastPair).2

lemma quartic {p : ℝ} (hl : 4.552 ≤ p) (hr : p ≤ 4.553) : q.C4 p < 0 := by
  apply quartic_enclose q p (by linarith)
  intro _
  norm_num [alphaBox,band,milli,span,read,scale]
  constructor <;> linarith

#print axioms low
#print axioms ends
#print axioms quartic
end Params
end Box

end

/-! ## Threshold -/

noncomputable section
namespace Box.Params
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {u v z x t c j L H M d : ℝ → ℝ}
variable {p U V Z X T C J N F G D : ℝ}

lemma dw (hu : HasDerivAt u U p) (hv : HasDerivAt v V p) :
    let w := fun s => (u s*(1-u s)+v s*(1-v s))/(1+u s*u s+v s*v s)
    let a := 1 + w p
    HasDerivAt w (((1-2*a*u p)*U+(1-2*a*v p)*V)/(1+u p*u p+v p*v p)) p := by
  have ht : 0 < 1+u p*u p+v p*v p := by nlinarith [sq_nonneg (u p),sq_nonneg (v p)]
  have ha := (hu.mul (hu.const_sub 1)).add (hv.mul (hv.const_sub 1))
  have hb := ((hu.mul hu).const_add 1).add (hv.mul hv)
  dsimp only
  convert ha.div hb ht.ne' using 1
  field_simp
  ring_nf

lemma dx (hu : HasDerivAt u U p) (hz : HasDerivAt z Z p) :
    HasDerivAt (fun s => u s*(2*z s*u s-1)) ((4*z p*u p-1)*U+2*u p*u p*Z) p := by
  convert hu.mul ((((hz.const_mul 2).mul hu).sub_const 1)) using 1
  ring

lemma dd (hp : 0 < p) (ht : HasDerivAt t T p) :
    HasDerivAt (fun s => 2*t s/s) ((2*T-2*t p/p)/p) p := by
  convert (ht.const_mul 2).div (hasDerivAt_id' p) hp.ne' using 1
  field_simp
  ring_nf
  simp

lemma de (hp : 0 < p) (hu : HasDerivAt u U p) (hz : HasDerivAt z Z p) :
    HasDerivAt (fun s => 2*u s*(1-z s*u s)/s)
      ((2*((1-2*z p*u p)*U-u p*u p*Z)-2*u p*(1-z p*u p)/p)/p) p := by
  convert ((hu.const_mul 2).mul ((hz.mul hu).const_sub 1)).div (hasDerivAt_id' p) hp.ne' using 1
  field_simp
  ring_nf

lemma dD (hc : HasDerivAt c C p) (hj : HasDerivAt j J p) (hd : HasDerivAt d D p) :
    HasDerivAt (fun s => c s*j s-d s*d s) (C*j p+c p*J-2*d p*D) p := by
  convert (hc.mul hj).sub (hd.mul hd) using 1
  ring

lemma dE (hc : HasDerivAt c C p) (hn : HasDerivAt L N p)
    (hx : HasDerivAt x X p) (ht : HasDerivAt t T p) (hf : HasDerivAt H F p)
    (hm : HasDerivAt M G p) :
    HasDerivAt (fun s => c s*L s+5*x s*t s+H s*(2*M s-H s))
      (C*L p+c p*N+5*(X*t p+x p*T)+2*(F*(M p-H p)+H p*G)) p := by
  convert ((hc.mul hn).add ((hx.const_mul 5).mul ht)).add
    (hf.mul ((hm.const_mul 2).sub hf)) using 1
  ring

lemma dExp (a p : ℝ) : HasDerivAt (fun s => Real.exp (-(a*s))) (-a*Real.exp (-(a*p))) p := by
  convert ((hasDerivAt_id' p).const_mul a).neg.exp using 1
  ring

theorem derivs (q : Params) (hp : 0 < p) :
    HasDerivAt (fun s => (q.out s).D) (q.out p).D' p ∧
    HasDerivAt (fun s => (q.out s).E) (q.out p).E' p := by
  let g := q.g
  let i := g-1
  have hu := dExp q.A p
  have hv := dExp q.B p
  have hw := dw hu hv
  have hz := hw.const_add 1
  have hc := (hw.const_mul 2).const_add 1
  have hx := dx hu hz
  have hy := dx hv hz
  have hd := dd hp hw
  have he := de hp hu hz
  have hf := de hp hv hz
  have hH := (he.const_mul (g*g)).add (hf.const_mul (i*i))
  have hM := (hx.const_mul g).sub (hy.const_mul i)
  have hJ := ((hx.const_mul (g*g)).add (hy.const_mul (i*i))).sub (hd.const_mul 2)
  have hL := ((hx.const_mul (g*g*g*g)).add (hy.const_mul (i*i*i*i))).sub (hH.const_mul 2)
  exact ⟨dD hc hJ hd, dE hc hL hx hy hH hM⟩

#print axioms derivs
end Box.Params

end


noncomputable section
namespace Box
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def later (n : ℕ) :=
  let w := data (band (5000+n*125) (5000+(n+1)*125)) false
  negative w.D && negative w.E

theorem later_ok : ∀ n : Fin 8, later n.val = true := by decide +kernel

lemma upperA : negative (decay (cA*times 6) - point (milli 380)) = true := by decide +kernel
lemma upperB : negative (decay (cB*times 6) - point (milli 22)) = true := by decide +kernel

lemma upper {a p r : ℝ} {l : I} {n : ℤ} (ha : has l a) (hp : 6 ≤ p) (ap : 0 < a)
    (hc : negative (decay (l*times 6) - point (milli n)) = true)
    (he : read (milli n) = r) : Real.exp (-(a*p)) < r := by
  have h6 : has (times 6) 6 := by simpa using has_times 6
  have hpt : has (point (milli n)) r := fun _ => ⟨he.le,he.ge⟩
  have h := (((ha.mul h6).decay (by positivity)).sub hpt).ltzero hc
  apply lt_of_le_of_lt _ (sub_neg.mp h)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp ap.le))

lemma large_aux (g i c x y d H : ℝ) (hg : 1 < g) (hi : 0 < i) (hi' : i < 1)
    (hc : 1 < c) (hx : x < 0) (hy : y < 0) (hy' : -0.022 < y)
    (hd : 0 < d) (hH : 0 < H) :
    c*(g*g*x+i*i*y-2*d)-d*d < 0 ∧
    c*(g*g*g*g*x+i*i*i*i*y-2*H)+5*x*y+H*(2*(g*x-i*y)-H) < 0 := by
  have gp : 0 < g := by linarith
  have cp : 0 < c := by linarith
  constructor
  · have h₁ := mul_neg_of_pos_of_neg (mul_pos gp gp) hx
    have h₂ := mul_neg_of_pos_of_neg (mul_pos hi hi) hy
    exact sub_neg.mpr (lt_trans (mul_neg_of_pos_of_neg cp (by linarith)) (mul_pos hd hd))
  · have gg : 1 < g*g*g*g := by
      have h₁ : 1 < g*g := one_lt_mul_of_lt_of_le hg hg.le
      have h₂ : 1 < g*g*g := one_lt_mul_of_lt_of_le h₁ hg.le
      exact one_lt_mul_of_lt_of_le h₂ hg.le
    have h₁ : 0 < c*(g*g*g*g)+5*y := by
      linarith [one_lt_mul_of_lt_of_le hc gg.le]
    have h₂ : 2*(g*x-i*y)-H-2*c < 0 := by
      nlinarith [mul_neg_of_pos_of_neg gp hx, mul_neg_of_pos_of_neg (sub_pos.mpr hi') hy]
    have h₃ := mul_neg_of_pos_of_neg (show 0 < c*(i*i*i*i) by positivity) hy
    linarith only [mul_neg_of_pos_of_neg h₁ hx, mul_neg_of_pos_of_neg hH h₂, h₃]

namespace Params
variable (q : Params)
lemma pairBounds {z u : ℝ} (hz : 0 < z) (hu : 0 < u) (h : z*u < 1/2) :
    0 < 1-z*u ∧ u*(2*z*u-1) < 0 ∧ -u < u*(2*z*u-1) := by
  refine ⟨sub_pos.mpr (h.trans (by norm_num)), mul_neg_of_pos_of_neg hu ?_, ?_⟩
  · rw [mul_assoc]
    exact sub_neg.mpr (by linarith)
  · rw [mul_sub,mul_one]
    have ht : 0 < u*(2*z*u) := by positivity
    linarith only [ht]

theorem large {p : ℝ} (hp : 6 ≤ p) : (q.out p).D < 0 ∧ (q.out p).E < 0 := by
  let u := q.u p
  let v := q.v p
  let t := 1+u*u+v*v
  let w := (u*(1-u)+v*(1-v))/t
  let z := 1+w
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have au : u < 0.38 := upper q.ha hp q.ap upperA (by norm_num [read,milli,scale])
  have av : v < 0.022 := upper q.hb hp q.bp upperB (by norm_num [read,milli,scale])
  have ht : 0 < t := by unfold t; positivity
  have hw : 0 < w := div_pos (add_pos (mul_pos hu (by linarith)) (mul_pos hv (by linarith))) ht
  have aw : w < 0.25 := by
    apply (div_lt_iff₀ ht).mpr
    unfold t
    nlinarith [sq_nonneg (u-0.4),sq_nonneg v]
  have hz : 0 < z := by unfold z; positivity
  have az : z < 1.25 := by unfold z; linarith
  have h₁ : z*u < 0.5 := by nlinarith [mul_lt_mul_of_pos_right az hu]
  have h₂ : z*v < 0.5 := by nlinarith [mul_lt_mul_of_pos_right az hv]
  have hg := q.gp
  have ag : q.g < 2 := by nlinarith [q.gold]
  have hpp : 0 < p := by linarith
  norm_num at h₁ h₂ av
  obtain ⟨eu,hx,_⟩ := pairBounds hz hu h₁
  obtain ⟨ev,hy,y0⟩ := pairBounds hz hv h₂
  have he : 0 < 2*u*(1-z*u)/p := div_pos (mul_pos (by positivity) eu) hpp
  have hf : 0 < 2*v*(1-z*v)/p := div_pos (mul_pos (by positivity) ev) hpp
  have ay : -0.022 < v*(2*z*v-1) := lt_trans (neg_lt_neg (by norm_num; exact av : v < 0.022)) y0
  have gi : 0 < q.g - 1 := by linarith
  have gp : 0 < q.g := by linarith
  have hh : 0 < q.g*q.g*(2*u*(1-z*u)/p)+(q.g-1)*(q.g-1)*(2*v*(1-z*v)/p) :=
    add_pos (mul_pos (mul_pos gp gp) he) (mul_pos (mul_pos gi gi) hf)
  exact large_aux q.g (q.g-1) (1+2*w) _ _ (2*w/p) _ hg gi (by linarith)
    (by linarith) hx hy ay (by positivity) hh

theorem tail {p : ℝ} (hp : 5 ≤ p) : (q.out p).D < 0 ∧ (q.out p).E < 0 := by
  rcases le_total 6 p with h|h
  · exact q.large h
  have step : ∀ n : ℕ, p ≤ 5+((n:ℝ)+1)/8 →
      ∃ k : ℕ, k ≤ n ∧ 5+k/8 ≤ p ∧ p ≤ 5+((k:ℝ)+1)/8 := by
    intro n
    induction n with
    | zero => intro h₀; exact ⟨0,le_rfl,by simpa using hp,h₀⟩
    | succ n ih =>
      intro hh
      rcases le_total (5+((n:ℝ)+1)/8) p with hn|hn
      · exact ⟨n+1,le_rfl,by simpa using hn,hh⟩
      obtain ⟨k,hk,h₁,h₂⟩ := ih hn
      exact ⟨k,Nat.le_succ_of_le hk,h₁,h₂⟩
  obtain ⟨k,hk,h₁,h₂⟩ := step 7 (by norm_num; linarith)
  have a : has (band (5000+k*125) (5000+(k+1)*125)) p := by
    intro _
    norm_num [band,milli,span,read,scale]
    constructor <;> linarith
  obtain ⟨ha,hb,_,_,_,_⟩ := q.covers (by linarith : 0 < p) a false
  obtain ⟨e₁,e₂⟩ := Bool.and_eq_true_iff.mp (later_ok ⟨k, Nat.lt_succ_of_le hk⟩)
  exact ⟨ha.ltzero e₁,hb.ltzero e₂⟩

#print axioms tail
end Params
end Box

end






noncomputable section
namespace Box
open Set
set_option maxHeartbeats 800000

def Crossing (f : ℝ → ℝ) (a : ℝ) : Prop :=
  f a = 0 ∧ (∀ p, 0 < p → p < a → 0 < f p) ∧ (∀ p, a < p → f p < 0)

theorem crossing_of_deriv {f d : ℝ → ℝ} {l r : ℝ}
    (h1 : 4 < l) (h2 : l < r) (h3 : r < 5)
    (hl : 0 < f l) (hr : f r < 0)
    (had : ∀ p, 0 < p → HasDerivAt f (d p) p)
    (hd : ∀ p, 4 ≤ p → p ≤ 5 → d p < 0)
    (hlo : ∀ p, 0 < p → p ≤ 4 → 0 < f p)
    (hhi : ∀ p, 5 ≤ p → f p < 0) :
    ∃ a ∈ Ioo l r, Crossing f a ∧ deriv f a < 0 := by
  have cont : ContinuousOn f (Icc 4 5) := by
    intro p hp
    exact (had p (lt_of_lt_of_le (by norm_num) hp.1)).continuousAt.continuousWithinAt
  have dr : ∀ p ∈ Icc (4:ℝ) 5, deriv f p < 0 := by
    intro p hp
    rw [(had p (lt_of_lt_of_le (by norm_num) hp.1)).deriv]
    exact hd p hp.1 hp.2
  have anti : StrictAntiOn f (Icc 4 5) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) cont (fun p hp => dr p (interior_subset hp))
  have sub : Icc l r ⊆ Icc (4:ℝ) 5 := Icc_subset_Icc h1.le h3.le
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' h2.le (cont.mono sub)
    (show 0 ∈ Icc (f r) (f l) from ⟨hr.le,hl.le⟩)
  have hm := sub ha
  have al : l < a := ha.1.lt_of_ne (by intro eq; rw [eq,e] at hl; exact lt_irrefl _ hl)
  have ar : a < r := ha.2.lt_of_ne (by intro eq; rw [← eq,e] at hr; exact lt_irrefl _ hr)
  refine ⟨a,⟨al,ar⟩,⟨e,?_,?_⟩,dr a hm⟩
  · intro p hp h
    rcases le_total p 4 with h'|h'
    · exact hlo p hp h'
    · rw [← e]
      exact anti ⟨h',h.le.trans hm.2⟩ hm h
  · intro p h
    rcases le_total 5 p with h'|h'
    · exact hhi p h'
    · rw [← e]
      exact anti hm ⟨hm.1.trans h.le,h'⟩ h

namespace Params
theorem roots (q : Params) :
    ∃ a ∈ Ioo (4.552:ℝ) 4.553, ∃ b ∈ Ioo (4.788:ℝ) 4.789,
      Crossing (fun p => (q.out p).D) a ∧
      Crossing (fun p => (q.out p).E) b ∧
      deriv (fun p => (q.out p).D) a < 0 ∧ deriv (fun p => (q.out p).E) b < 0 ∧
      q.C4 a < 0 := by
  obtain ⟨d1,d2,e1,e2⟩ := q.ends
  obtain ⟨a,ha,ca,da⟩ := crossing_of_deriv (f := fun p => (q.out p).D)
    (d := fun p => (q.out p).D') (l := 4.552) (r := 4.553)
    (by norm_num) (by norm_num) (by norm_num) d1 d2
    (fun _ hp => (q.derivs hp).1) (fun _ h k => (q.slopeSigns h k).1)
    (fun _ h k => (q.low h k).1) (fun _ h => (q.tail h).1)
  obtain ⟨b,hb,cb,db⟩ := crossing_of_deriv (f := fun p => (q.out p).E)
    (d := fun p => (q.out p).E') (l := 4.788) (r := 4.789)
    (by norm_num) (by norm_num) (by norm_num) e1 e2
    (fun _ hp => (q.derivs hp).2) (fun _ h k => (q.slopeSigns h k).2)
    (fun _ h k => (q.low h k).2) (fun _ h => (q.tail h).2)
  exact ⟨a,ha,b,hb,ca,cb,da,db,q.quartic ha.1.le ha.2.le⟩

#print axioms roots
end Params
end Box

noncomputable section
namespace Box
open Real

def golden := (1+Real.sqrt 5)/2
lemma golden_relation : golden * golden = golden+1 := by
  unfold golden
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
lemma golden_pos : 1 < golden := by
  unfold golden
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num),
    Real.sqrt_nonneg 5]
lemma golden_lt : golden < 2 := by
  nlinarith [golden_relation]
def pentagon : Params where
  g := golden
  A := Real.log (3-golden)/2
  B := Real.log (2+golden)/2
  gold := golden_relation
  gp := golden_pos
  ea := by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (by linarith [golden_lt])]
  eb := by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.exp_log (by linarith [golden_pos])]

theorem length_ratios (q : Params) :
    (exp q.A)^2 = 3-q.g ∧ (exp q.B)^2 = 2+q.g := by
  rw [← q.ea, ← q.eb, two_mul, two_mul, exp_add, exp_add, sq,sq]
  exact ⟨rfl,rfl⟩

lemma inv_power (x p : ℝ) : (exp x) ^ (-p) = exp (-(x*p)) := by
  rw [Real.rpow_def_of_pos (exp_pos x), Real.log_exp, mul_neg]

theorem radial_min {p : ℝ} (hp : 0 < p) :
    let a := exp pentagon.A
    let b := exp pentagon.B
    let R := Wheel.radius p (pentagon.u p) (pentagon.v p)
    0 < R ∧ R ^ (-p) = Wheel.Z (pentagon.u p) (pentagon.v p) ∧
    ∀ r : ℝ, 0 < r → r ≠ R → Wheel.radial p a b R < Wheel.radial p a b r := by
  have H := Wheel.optimum hp (exp_pos pentagon.A) (exp_pos pentagon.B)
  dsimp only at H
  rw [inv_power, inv_power] at H
  exact H

#print axioms radial_min
end Box
end



noncomputable section
open Wheel
namespace Box
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

lemma det_one (g i c x y d : ℝ) :
    det (axial g i c x y) (c+d) c = c*(g*g*x+i*i*y-2*d)-d*d := by
  unfold det axial
  ring

lemma det_two (g i c x y H : ℝ) (hg : g*g=g+1) (hi : i=g-1) :
    det (axial g i c x y) (c-(g*x-i*y)+H) (c+x+y) =
    c*(g*g*g*g*x+i*i*i*i*y-2*H)+5*x*y+H*(2*(g*x-i*y)-H) := by
  have hi2 : i*i=1-i := by rw [hi]; linarith
  have hg4 : g*g*g*g=g^2+2*g+1 := by
    rw [mul_assoc (g*g) g g,hg]
    ring
  have hi4 : i*i*i*i=i^2-2*i+1 := by
    rw [mul_assoc (i*i) i i,hi2]
    ring
  have hxy : g^2+i^2+2*g*i=5 := by rw [hi]; linarith
  unfold det axial
  rw [hg4,hi4]
  linear_combination x*y*hxy

lemma cross_eq (g c x y d e f : ℝ) (hg : g*g=g+1) (hd : d=e+f) :
    cross g (g-1) c x y d e f =
    c-(g*x-(g-1)*y)+(g*g*e+(g-1)*(g-1)*f) := by
  unfold cross
  rw [hd]
  linear_combination -(e+f)*hg

lemma wz (u v : ℝ) :
    1+(u*(1-u)+v*(1-v))/(1+u*u+v*v) = Z u v := by
  have ht := (tpos u v).ne'
  rw [← sq u, ← sq v]
  change 1+_ / T u v = S u v / T u v
  field_simp
  unfold S T
  ring

structure BlockData where
  g : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace BlockData
variable (b : BlockData)
def h := axial b.g (b.g-1) b.c b.x b.y
def k := cross b.g (b.g-1) b.c b.x b.y b.d b.e b.f
def s := b.c+b.x+b.y
def det1 := det b.h (b.c+b.d) b.c
def det2 := det b.h b.k b.s
def energy (l a t r j : ℝ) :=
  row b.c b.d l a t r j + row b.x (-b.e) l (b.g*a) 0 (b.g*r) (-j) +
    row b.y (-b.f) l ((b.g-1)*a) 0 (-(b.g-1)*r) (-j)

lemma components (hb : b.d = b.e+b.f) (l a t r j : ℝ) :
    b.energy l a t r j = 2*b.s*l^2 + form b.h (b.c+b.d) b.c a t + form b.h b.k b.s r j :=
  Wheel.split _ _ _ _ _ _ _ _ _ _ _ _ _ hb
end BlockData

namespace Params
variable (q : Params)
def blocks (p : ℝ) : BlockData :=
  let u := q.u p
  let v := q.v p
  let w := (u*(1-u)+v*(1-v))/(1+u*u+v*v)
  let z := 1+w
  ⟨q.g,1+2*w,u*(2*z*u-1),v*(2*z*v-1),2*w/p,2*u*(1-z*u)/p,2*v*(1-z*v)/p⟩

lemma balanced (p : ℝ) : (q.blocks p).d = (q.blocks p).e+(q.blocks p).f := by
  have h := stressSum p (q.u p) (q.v p)
  rw [← wz] at h
  unfold stress at h
  dsimp only [blocks]
  rw [← add_div]
  rw [← add_div, ← add_div] at h
  by_cases hp : p = 0
  · simp [hp]
  apply congrArg (fun a : ℝ => a/p)
  have h0 := (div_eq_zero_iff.mp h).resolve_right hp
  linarith only [h0]

lemma match1 (p : ℝ) : (q.blocks p).det1 = (q.out p).D :=
  det_one _ _ _ _ _ _

lemma match2 (p : ℝ) : (q.blocks p).det2 = (q.out p).E := by
  unfold BlockData.det2 BlockData.k
  have hg : (q.blocks p).g*(q.blocks p).g = (q.blocks p).g+1 := q.gold
  rw [cross_eq _ _ _ _ _ _ _ hg (q.balanced p)]
  exact det_two _ _ _ _ _ _ hg rfl
end Params
end Box



namespace Box.Params
variable (q : Params)
lemma weights {p : ℝ} (hp : 0 < p) :
    0 < (q.blocks p).c ∧ 0 < (q.blocks p).s := by
  have hu : 0 < q.u p := Real.exp_pos _
  have hv : 0 < q.v p := Real.exp_pos _
  have lu : q.u p < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos q.ap hp))
  have lv : q.v p < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos q.bp hp))
  have h := coeffSum (q.u p) (q.v p)
  have h1 := above hu hv lu lv
  rw [← wz] at h h1
  unfold coeff at h
  dsimp only [BlockData.s,blocks]
  constructor
  · linarith only [h1]
  · linarith only [h,spos hu hv]

theorem modal_threshold (q : Params) :
    ∃ a ∈ Set.Ioo (4.552:ℝ) 4.553, ∃ b ∈ Set.Ioo (4.788:ℝ) 4.789,
      Crossing (fun p => (q.blocks p).det1) a ∧
      Crossing (fun p => (q.blocks p).det2) b ∧ q.C4 a < 0 ∧
      ∀ p : ℝ, 0 < p →
        let t := q.blocks p
        ((∀ l x y r s, 0 ≤ t.energy l x y r s) ↔ p ≤ a) ∧
        (∀ x y, radical t.h (t.c+t.d) t.c x y ↔
          (p = a ∨ x = 0) ∧ y = -((t.c+t.d)*x)/t.c) ∧
        (∀ x y, radical t.h t.k t.s x y ↔
          (p = b ∨ x = 0) ∧ y = -(t.k*x)/t.s) := by
  obtain ⟨a,ha,b,hb,ca,cb,_,_,h4⟩ := q.roots
  have ab : a < b := lt_trans ha.2 (lt_trans (by norm_num : (4.553:ℝ) < 4.788) hb.1)
  have ia : Crossing (fun p => (q.blocks p).det1) a := by simpa only [q.match1] using ca
  have ib : Crossing (fun p => (q.blocks p).det2) b := by simpa only [q.match2] using cb
  refine ⟨a,ha,b,hb,ia,ib,h4,?_⟩
  intro p hp t
  have hc : 0 < t.c := (q.weights hp).1
  have hs : 0 < t.s := (q.weights hp).2
  have hbal : t.d = t.e + t.f := q.balanced p
  have zeros {f : ℝ → ℝ} {u : ℝ} (hf : Crossing f u) : f p = 0 ↔ p = u := by
    constructor
    · intro he
      rcases lt_trichotomy p u with h|h|h
      · exact ((hf.2.1 p hp h).ne' he).elim
      · exact h
      · exact ((hf.2.2 p h).ne he).elim
    · intro he
      rw [he,hf.1]
  have h1 : det t.h (t.c+t.d) t.c = 0 ↔ p = a := zeros ia
  have h2 : det t.h t.k t.s = 0 ↔ p = b := zeros ib
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro H
    have nn : 0 ≤ t.det1 := by
      apply (form_psd hc).mp
      intro x y
      have hh := H 0 x y 0 0
      rw [t.components hbal] at hh
      simpa [form] using hh
    by_contra! h
    exact (not_le.mpr (ia.2.2 p h)) nn
  · intro h l x y r s
    have hd : 0 ≤ t.det1 := by
      rcases h.eq_or_lt with e|e
      · exact (h1.mpr e).ge
      · exact (ia.2.1 p hp e).le
    have he : 0 ≤ t.det2 := (ib.2.1 p hp (lt_of_le_of_lt h ab)).le
    rw [t.components hbal]
    exact add_nonneg (add_nonneg (by positivity) ((form_psd hc).mpr hd x y))
      ((form_psd hs).mpr he r s)
  · intro x y
    rw [radical_iff hc,mul_eq_zero,h1]
  · intro x y
    rw [radical_iff hs,mul_eq_zero,h2]

#print axioms modal_threshold
end Box.Params
end
end

/-! ## Power -/

noncomputable section
open Filter Set Topology
namespace Peano

def fall (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => fall q n * (q-n)

lemma derivatives (q : ℝ) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDerivWithin n (fun y : ℝ => y ^ q) (Ioi 0) x = fall q n * x ^ (q-n) := by
  induction n generalizing x with
  | zero => simp [fall]
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    have h : EqOn (iteratedDerivWithin n (fun y : ℝ => y ^ q) (Ioi 0))
        (fun y => fall q n * y ^ (q-(n:ℝ))) (Ioi 0) := fun y hy => ih y hy
    rw [derivWithin_congr h (ih x hx), derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
    have e := (Real.hasDerivAt_rpow_const (p := q-(n:ℝ)) (Or.inl hx.ne')).const_mul (fall q n)
    rw [e.deriv,fall,Nat.cast_succ,← sub_sub,mul_assoc]

def pol (q d : ℝ) :=
  1-q*d+q*(q+1)/2*d^2-q*(q+1)*(q+2)/6*d^3+q*(q+1)*(q+2)*(q+3)/24*d^4
def rem (q d : ℝ) := ((1+d)^(-q)-pol q d)/d^4

lemma expansion (q d : ℝ) :
    (1+d)^(-q) = pol q d + rem q d*d^4 := by
  by_cases h : d = 0
  · simp [h,pol,rem]
  unfold rem
  rw [div_mul_cancel₀ _ (pow_ne_zero _ h)]
  ring

set_option maxHeartbeats 600000
lemma poly_eq (q d : ℝ) :
    taylorWithinEval (fun y : ℝ => y ^ (-q)) 4 (Ioi 0) 1 (1+d) = pol q d := by
  rw [show 4 = (3:ℕ)+1 by rfl,taylorWithinEval_succ,
    show 3 = (2:ℕ)+1 by rfl,taylorWithinEval_succ,
    show 2 = (1:ℕ)+1 by rfl,taylorWithinEval_succ,
    show 1 = (0:ℕ)+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval]
  simp only [derivatives _ _ 1 zero_lt_one, Real.one_rpow, smul_eq_mul]
  norm_num [Nat.factorial,fall,pol]
  ring

theorem small (q : ℝ) : Tendsto (rem q) (𝓝 0) (𝓝 0) := by
  have hs : ContDiffOn ℝ 4 (fun y : ℝ => y ^ (-q)) (Ioi 0) :=
    fun y hy => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (show 0 < y from hy))).contDiffWithinAt
  have h := Real.taylor_tendsto (n := 4) (convex_Ioi (0:ℝ))
    (show (1:ℝ) ∈ Ioi (0:ℝ) from (zero_lt_one : (0:ℝ)<1)) hs
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))] at h
  have h1 : Tendsto (fun x : ℝ => 1+x) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)
  apply (h.comp h1).congr'
  filter_upwards with d
  simp only [Function.comp_apply, poly_eq,add_sub_cancel_left,rem]

#print axioms small
end Peano


namespace Peano
open Filter Topology
def b2 (q : ℝ) := q*(q+1)/2
def b3 (q : ℝ) := -(q*(q+1)*(q+2)/6)
def b4 (q : ℝ) := q*(q+1)*(q+2)*(q+3)/24
def f2 (q a b : ℝ) := -q*b + b2 q*a^2
def f3 (q a b c : ℝ) := -q*c+2*b2 q*a*b+b3 q*a^3
def f4 (q a b c d : ℝ) := -q*d+b2 q*(b^2+2*a*c)+3*b3 q*b*a^2+b4 q*a^4

def r2 (q t a b : ℝ) :=
  let A := a+t*b;
  -q*b + b2 q*A^2+t*b3 q*A^3+t^2*(b4 q + rem q (t*A))*A^4

def r4 (q t a b c d : ℝ) :=
  let C := c+t*d
  let B := b+t*C
  let A := a+t*B;
  -q*d+b2 q*(B^2+2*a*C)+b3 q*B*(A^2+A*a+a^2)+(b4 q+rem q (t*A))*A^4

lemma eq2 (q t a b : ℝ) :
    (1+t*(a+t*b))^(-q) = 1-t*q*a+t^2*r2 q t a b := by
  rw [expansion]
  unfold pol r2 b2 b3 b4
  ring

lemma eq4 (q t a b c d : ℝ) :
    r2 q t a (b+t*(c+t*d)) = f2 q a b + t*f3 q a b c+t^2*r4 q t a b c d := by
  unfold r2 r4 f2 f3
  ring

lemma lim2 {X : Type} {l : Filter X} (q : ℝ) {t a b : X → ℝ} {x y : ℝ}
    (ht : Tendsto t l (𝓝 0)) (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) :
    Tendsto (fun i => r2 q (t i) (a i) (b i)) l (𝓝 (f2 q x y)) := by
  have hu : Tendsto (fun i => a i+t i*b i) l (𝓝 x) := by simpa using ha.add (ht.mul hb)
  have hr := (small q).comp (show Tendsto (fun i => t i*(a i+t i*b i)) l (𝓝 0)
    from by simpa using ht.mul hu)
  have h := ((hb.const_mul (-q)).add ((hu.pow 2).const_mul (b2 q))).add
    ((ht.mul_const (b3 q)).mul (hu.pow 3))
  simpa [Function.comp_def,r2,f2] using
    h.add (((ht.pow 2).mul (hr.const_add (b4 q))).mul (hu.pow 4))

lemma lim4 (q a b c d : ℝ) :
    Tendsto (fun t => r4 q t a b c d) (𝓝 0) (𝓝 (f4 q a b c d)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hc : Tendsto (fun t => c+t*d) (𝓝 0) (𝓝 c) := by
    simpa using (ht.mul_const d).const_add c
  have hb : Tendsto (fun t => b+t*(c+t*d)) (𝓝 0) (𝓝 b) := by
    simpa using (ht.mul hc).const_add b
  have ha : Tendsto (fun t => a+t*(b+t*(c+t*d))) (𝓝 0) (𝓝 a) := by
    simpa using (ht.mul hb).const_add a
  have hr := (small q).comp (show Tendsto (fun t => t*(a+t*(b+t*(c+t*d)))) (𝓝 0) (𝓝 0)
    from by simpa using ht.mul ha)
  have h := ((((hb.pow 2).add (hc.const_mul (2*a))).const_mul (b2 q)).const_add (-q*d)).add
    ((hb.const_mul (b3 q)).mul (((ha.pow 2).add (ha.mul_const a)).add_const (a^2)))
  convert h.add ((hr.const_add (b4 q)).mul (ha.pow 4)) using 2
  unfold f4
  ring
end Peano


end

/-! ## Grid -/

noncomputable section
open Real Filter Topology Peano Wheel
namespace Grid
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

abbrev Quad := ℝ × ℝ × ℝ × ℝ
abbrev Vect := ℝ × Quad × Quad
abbrev Test := ℝ → ℝ → ℝ → ℝ → ℝ

def g := Box.golden
def i := g-1
def s := exp Box.pentagon.B
def t := exp Box.pentagon.A

lemma hg : g*g = g+1 := Box.golden_relation
lemma hs : s^2 = 2+g := (Box.length_ratios Box.pentagon).2
lemma ht : t^2 = 3-g := (Box.length_ratios Box.pentagon).1

def avg (F : Test) :=
  (F 2 0 2 0 + F i s (-g) t + F i (-s) (-g) (-t) +
    F (-g) t i (-s) + F (-g) (-t) i s)/5

def lin (l a b d e : ℝ) : Test :=
  fun x y z w => l+a*x+b*y+d*z+e*w

lemma mean (l a b d e : ℝ) : avg (lin l a b d e) = l := by
  unfold avg lin i
  ring

lemma meanSq (l a b d e : ℝ) :
    avg (fun x y z w => (lin l a b d e x y z w)^2) =
      l^2+2*(a^2+b^2+d^2+e^2) := by
  unfold avg lin i
  linear_combination 4/5*(a-d)^2*hg+2/5*(b^2+e^2)*hs+2/5*(b^2+e^2)*ht

def re (v : Vect) := lin v.1 ((v.2.1.1+v.2.1.2.1)/2) (-(v.2.2.1+v.2.2.2.1)/2)
  ((v.2.1.2.2.1+v.2.1.2.2.2)/2) (-(v.2.2.2.2.1+v.2.2.2.2.2)/2)
def im (v : Vect) := lin 0 ((v.2.2.1-v.2.2.2.1)/2) ((v.2.1.1-v.2.1.2.1)/2)
  ((v.2.2.2.2.1-v.2.2.2.2.2)/2) ((v.2.1.2.2.1-v.2.1.2.2.2)/2)

def a (v : Vect) : Test := fun x y z w => 2*re v x y z w
def b (v : Vect) : Test := fun x y z w => (re v x y z w)^2+(im v x y z w)^2

def unitEnergy (q h : ℝ) (v : Vect) :=
  avg (fun x y z w => (1+h*(a v x y z w+h*b v x y z w))^(-q))
def second (q : ℝ) (v : Vect) :=
  avg (fun x y z w => f2 q (a v x y z w) (b v x y z w))
def res (q h : ℝ) (v : Vect) :=
  avg (fun x y z w => r2 q h (a v x y z w) (b v x y z w))

lemma energy_eq (q h : ℝ) (v : Vect) :
    unitEnergy q h v = 1-h*q*(2*v.1)+h^2*res q h v := by
  have hm : avg (re v) = v.1 := mean _ _ _ _ _
  unfold avg at hm
  unfold unitEnergy res avg
  simp only [eq2]
  unfold a
  linear_combination -2*h*q*hm

lemma quadratic (q : ℝ) (v : Vect) :
    second q v =
      (4*b2 q-q)*avg (fun x y z w => (re v x y z w)^2) -
      q*avg (fun x y z w => (im v x y z w)^2) := by
  unfold second f2 a b avg
  ring

def slice (x f : ℝ) (v : Vect) :=
  row x f v.1 v.2.1.1 v.2.1.2.1 v.2.1.2.2.1 v.2.1.2.2.2 +
  row x f 0 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2

lemma matchSq (x f : ℝ) (v : Vect) :
    slice x f v = (2*x+f)*avg (fun k l m n => (re v k l m n)^2) -
      f*avg (fun k l m n => (im v k l m n)^2) := by
  unfold re im
  rw [meanSq,meanSq]
  unfold slice row
  ring

lemma second_eq {p : ℝ} (hp : 0 < p) (z u : ℝ) (v : Vect) :
    u*(z*u*second p v-2*second (p/2) v) =
      p^2/2*slice (coeff z u) (stress p z u) v := by
  rw [matchSq,quadratic,quadratic]
  unfold coeff stress b2
  field_simp
  ring

lemma res_lim {X : Type} {l : Filter X} {h : X → ℝ} {v : X → Vect}
    {u : Vect} (q : ℝ) (hh : Tendsto h l (𝓝 0)) (hv : Tendsto v l (𝓝 u)) :
    Tendsto (fun j => res q (h j) (v j)) l (𝓝 (second q u)) := by
  have H (x y z w : ℝ) : Tendsto
      (fun j => r2 q (h j) (a (v j) x y z w) (b (v j) x y z w)) l
      (𝓝 (f2 q (a u x y z w) (b u x y z w))) := by
    apply lim2 q hh
    · have hc : Continuous (fun m => a m x y z w) := by unfold a re lin; fun_prop
      exact (hc.tendsto _).comp hv
    · have hc : Continuous (fun m => b m x y z w) := by unfold b re im lin; fun_prop
      exact (hc.tendsto _).comp hv
  exact (((((H 2 0 2 0).add (H i s (-g) t)).add (H i (-s) (-g) (-t))).add
    (H (-g) t i (-s))).add (H (-g) (-t) i s)).div_const 5
#print axioms second_eq
#print axioms res_lim
end Grid
end

/-! ## Basis -/

noncomputable section
namespace Grid
abbrev Samples := ℝ × ℝ × ℝ × ℝ × ℝ
def sample (f : Test) : Samples :=
  (f 2 0 2 0, f i s (-g) t, f i (-s) (-g) (-t), f (-g) t i (-s), f (-g) (-t) i s)
def waves : Samples →ₗ[ℝ] Samples where
  toFun x := sample (lin x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
  map_add' := by
    intro x y
    ext <;> simp [sample,lin] <;> ring
  map_smul' := by
    intro a x
    ext <;> simp [sample,lin] <;> ring

lemma basis_injective : Function.Injective waves := by
  apply (injective_iff_map_eq_zero waves).mpr
  rintro ⟨l,a,b,d,e⟩ h
  change sample (lin l a b d e) = (0:Samples) at h
  have he := meanSq l a b d e
  change sample (lin l a b d e) = ((0,0,0,0,0) : Samples) at h
  simp only [sample,Prod.mk.injEq] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  dsimp only [avg] at he
  rw [h1,h2,h3,h4,h5] at he
  have aux : l=0 ∧ a=0 ∧ b=0 ∧ d=0 ∧ e=0 := by
    have hl := sq_nonneg l
    have ha := sq_nonneg a
    have hb := sq_nonneg b
    have hd := sq_nonneg d
    have hf := sq_nonneg e
    repeat' apply And.intro
    all_goals apply sq_eq_zero_iff.mp; linarith
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := aux
  rfl

def tangent (kv : ℝ × Vect) :=
  (sample (re kv.2),sample (fun x y z w => kv.1 + im kv.2 x y z w))

theorem covers_plane : Function.Bijective tangent := by
  have sur := LinearMap.injective_iff_surjective.mp basis_injective
  let unpack := fun (p : ℝ × Vect) =>
    let w := p.2
    ((w.1,(w.2.1.1+w.2.1.2.1)/2,-(w.2.2.1+w.2.2.2.1)/2,
      (w.2.1.2.2.1+w.2.1.2.2.2)/2,-(w.2.2.2.2.1+w.2.2.2.2.2)/2),
     (p.1,(w.2.2.1-w.2.2.2.1)/2,(w.2.1.1-w.2.1.2.1)/2,
      (w.2.2.2.2.1-w.2.2.2.2.2)/2,(w.2.1.2.2.1-w.2.1.2.2.2)/2))
  let pack := fun (x y : Samples) =>
    (y.1,(x.1,(x.2.1+y.2.2.1,x.2.1-y.2.2.1,x.2.2.2.1+y.2.2.2.2,x.2.2.2.1-y.2.2.2.2),
      (y.2.1-x.2.2.1,-y.2.1-x.2.2.1,y.2.2.2.1-x.2.2.2.2,-y.2.2.2.1-x.2.2.2.2)))
  have he (kv : ℝ × Vect) :
      tangent kv = (waves (unpack kv).1,waves (unpack kv).2) := by
    apply Prod.ext
    · rfl
    · ext <;> simp [tangent,waves,unpack,sample,im,lin] <;> ring




  have hl (p : ℝ × Vect) : pack (unpack p).1 (unpack p).2 = p := by
    ext <;> dsimp [pack,unpack] <;> ring
  constructor
  · intro a b hab
    rw [he,he,Prod.mk.injEq] at hab
    exact (hl a).symm.trans (by rw [basis_injective hab.1,basis_injective hab.2,hl])
  · rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨b,rfl⟩ := sur y
    have hr : unpack (pack a b) = (a,b) := by
      ext <;> dsimp [pack,unpack] <;> ring
    exact ⟨pack a b, by rw [he,hr]⟩

#print axioms covers_plane
end Grid
end

/-! ## Assemble -/

noncomputable section
namespace Grid
open Filter Topology Peano Wheel Box
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def shift (j k : ℝ) (w : Quad) : Quad := (j*w.1,0,k*w.2.2.1,-w.2.2.2)
def move (j k : ℝ) (v : Vect) : Vect := (v.1,shift j k v.2.1,shift j k v.2.2)
def edge := move (-g) g
def diag := move i (-i)

def u (p : ℝ) := pentagon.u p
def v (p : ℝ) := pentagon.v p
def z (p : ℝ) := Z (u p) (v p)
def blk (p : ℝ) := pentagon.blocks p

def combine (p : ℝ) (F : ℝ → Vect → ℝ) (w : Vect) :=
  z p*F p w - 2*F (p/2) w +
  u p*(z p*u p*F p (edge w) - 2*F (p/2) (edge w))+
  v p*(z p*v p*F p (diag w) - 2*F (p/2) (diag w))

def full (p h : ℝ) := combine p (fun q => unitEnergy q h)
def tail (p h : ℝ) := combine p (fun q => res q h)
def Q (p : ℝ) := combine p second
def base (p : ℝ) := -(S (u p) (v p))

lemma balance (p : ℝ) : z p*(1+(u p)^2+(v p)^2) = 1+u p+v p := scale_eq _ _

lemma full_eq (p h : ℝ) (w : Vect) :
    full p h w = base p + h^2*tail p h w := by
  unfold full tail combine base S
  simp only [energy_eq,show (edge w).1 = w.1 by rfl,show (diag w).1 = w.1 by rfl]
  linear_combination (1-2*h*p*w.1)*balance p

lemma tail_limit {X : Type} {l : Filter X} {h : X → ℝ} {w : X → Vect}
    {m : Vect} (p : ℝ) (hh : Tendsto h l (𝓝 0)) (hw : Tendsto w l (𝓝 m)) :
    Tendsto (fun j => tail p (h j) (w j)) l (𝓝 (Q p m)) := by
  have he : Continuous edge := by unfold edge move shift; fun_prop
  have hd : Continuous diag := by unfold diag move shift; fun_prop
  have e := (he.tendsto m).comp hw
  have d := (hd.tendsto m).comp hw
  exact ((((res_lim p hh hw).const_mul (z p)).sub
    ((res_lim (p/2) hh hw).const_mul 2)).add
    ((((res_lim p hh e).const_mul (z p*u p)).sub
    ((res_lim (p/2) hh e).const_mul 2)).const_mul (u p))).add
    ((((res_lim p hh d).const_mul (z p*v p)).sub
    ((res_lim (p/2) hh d).const_mul 2)).const_mul (v p))

def component (p l : ℝ) (x : Quad) := (blk p).energy l x.1 x.2.1 x.2.2.1 x.2.2.2

lemma sliceSum (p : ℝ) (w : Vect) :
    slice (blk p).c (blk p).d w +
      slice (blk p).x (-(blk p).e) (edge w) +
      slice (blk p).y (-(blk p).f) (diag w) =
    component p w.1 w.2.1 + component p 0 w.2.2 := by
  have h : (blk p).g = g := rfl
  unfold slice component BlockData.energy
  rw [h]
  simp only [edge,diag,move,shift,i,row]
  ring

lemma weights_eq (p : ℝ) :
    coeff (z p) 1 = (blk p).c ∧ stress p (z p) 1 = (blk p).d ∧
    coeff (z p) (u p) = (blk p).x ∧ stress p (z p) (u p) = -(blk p).e ∧
    coeff (z p) (v p) = (blk p).y ∧ stress p (z p) (v p) = -(blk p).f := by
  have hz : z p = 1+(u p*(1-u p)+v p*(1-v p))/(1+u p*u p+v p*v p) := (wz _ _).symm
  rw [hz]
  unfold coeff stress blk Params.blocks u v
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem Q_eq {p : ℝ} (hp : 0 < p) (w : Vect) :
    Q p w = p^2/2*(component p w.1 w.2.1 + component p 0 w.2.2) := by
  obtain ⟨hc,hd,hx,he,hy,hf⟩ := weights_eq p
  have h₀ := second_eq hp (z p) 1 w
  rw [hc,hd,one_mul,mul_one] at h₀
  unfold Q combine
  rw [h₀, second_eq hp (z p) (u p), second_eq hp (z p) (v p), hx,he,hy,hf,
    ← mul_add, ← mul_add, sliceSum]

#print axioms Q_eq
#print axioms full_eq
end Grid
end

/-! ## Moments -/

noncomputable section
namespace Grid
open Filter Topology Peano
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def five (f : ℝ → ℝ) := (f 2+2*f i+2*f (-g))/5
def cheb (x : ℝ) := x^2-2
def cheb3 (x : ℝ) := x^3-3*x
def cheb4 (x : ℝ) := x^4-4*x^2+2

lemma m1 : five (fun x => x) = 0 := by unfold five i; ring
lemma m2 : five (fun x => x^2) = 2 := by
  unfold five i
  linear_combination 4/5*hg
lemma m3 : five (fun x => x^3) = 0 := by
  unfold five i
  linear_combination -6/5*hg
lemma m4 : five (fun x => x^4) = 6 := by
  unfold five i
  linear_combination (4*g^2-4*g+12)/5*hg

def A1 (l k x : ℝ) := (l+k)*x
def A2 (l k X Y x : ℝ) := l*l+k*k+(l*k+X+Y)*cheb x
def A3 (l k X Y x : ℝ) := (l*X+k*Y)*x+(l*Y+k*X)*cheb3 x
def A4 (X Y x : ℝ) := X^2+Y^2+X*Y*cheb4 x

lemma odd_zero (a b c d e r j : ℝ) :
    five (fun x => r*(d*x+e*cheb3 x)+j*a*x*(b+c*cheb x)) = 0 := by
  have h := m1
  have k := m3
  unfold five at *
  unfold cheb3 cheb
  linear_combination (r*(d-3*e)+j*a*(b-2*c))*h+(r*e+j*a*c)*k

lemma third_zero (q l k X Y : ℝ) :
    five (fun x => f3 q (A1 l k x) (A2 l k X Y x) (A3 l k X Y x)) = 0 := by
  have h := odd_zero (l+k) (l*l+k*k) (l*k+X+Y) (l*X+k*Y) (l*Y+k*X) (-q) (2*b2 q)
  have e := m3
  unfold five at *
  unfold f3 A1 A2 A3
  linear_combination h + b3 q*(l+k)^3*e

lemma fourth_aux (a b c d e r j u v w z : ℝ) :
    five (fun x => u*(r+j*cheb4 x)+v*((b+c*cheb x)^2+2*a*x*(d*x+e*cheb3 x))+
        w*(b+c*cheb x)*(a*x)^2+z*(a*x)^4) =
      u*r+v*(b^2+2*c^2+4*a*d)+2*w*(b+c)*a^2+6*z*a^4 := by
  have h := m2
  have k := m4
  unfold five at *
  unfold cheb cheb3 cheb4
  linear_combination
    (-4*u*j+v*(2*c*(b-2*c)+2*a*(d-3*e))+w*(b-2*c)*a^2)*h +
      (u*j+v*(c^2+2*a*e)+w*c*a^2+z*a^4)*k

lemma fourth_eq (q l k X Y : ℝ) :
    five (fun x => f4 q (A1 l k x) (A2 l k X Y x) (A3 l k X Y x) (A4 X Y x)) =
    Box.fourth q l k X Y := by
  have h := fourth_aux (l+k) (l*l+k*k) (l*k+X+Y) (l*X+k*Y) (l*Y+k*X)
    (X^2+Y^2) (X*Y) (-q) (b2 q) (3*b3 q) (b4 q)
  convert h using 1
  · unfold five f4 A1 A2 A3 A4
    ring
  · unfold Box.fourth b2 b3 b4
    ring

#print axioms fourth_eq
end Grid
end

/-! ## Arc -/

noncomputable section
namespace Grid
open Filter Topology Peano
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def arc (l k X Y h : ℝ) : Vect := (0,(l,k,h*X,h*Y),0)

lemma st : s = g*t := by
  have h : s^2=(g*t)^2 := by
    rw [hs,mul_pow,ht]
    linear_combination (g-2)*hg
  have ps : 0 < s := Real.exp_pos _
  have pg : 1 < g := Box.golden_pos
  have pt : 0 < t := Real.exp_pos _
  nlinarith [mul_pos (show 0 < g by linarith) pt]

lemma quadrature (F : Test) (f : ℝ → ℝ)
    (h : ∀ x y, y^2 = 4-x^2 → F x y (cheb x) (x*y) = f x) :
    avg F = five f := by
  have e₀ := h 2 0 (by norm_num)
  norm_num [cheb] at e₀
  have e₁ : s^2 = 4-i^2 := by rw [hs]; unfold i; linarith [hg]
  have e₂ : t^2 = 4-(-g)^2 := by rw [ht]; linarith [hg]
  have z₁ : cheb i = -g := by unfold cheb i; linarith [hg]
  have z₂ : cheb (-g) = i := by unfold cheb i; linarith [hg]
  have w₁ : i*s = t := by rw [st]; unfold i; linear_combination t*hg
  have w₂ : -g*t = -s := by rw [neg_mul,st]
  have a₁ := h i s e₁
  have a₂ := h i (-s) (by rw [neg_sq,e₁])
  have b₁ := h (-g) t e₂
  have b₂ := h (-g) (-t) (by rw [neg_sq,e₂])
  rw [z₁,w₁] at a₁
  rw [z₁,mul_neg,w₁] at a₂
  rw [z₂,w₂] at b₁
  rw [z₂,mul_neg,w₂,neg_neg] at b₂
  unfold avg five
  rw [e₀,a₁,a₂,b₁,b₂]
  ring

lemma arc_a (l k X Y h x y : ℝ) :
    a (arc l k X Y h) x y (cheb x) (x*y) =
      A1 l k x+h*(X+Y)*cheb x := by
  simp [arc,a,re,lin,A1]
  ring

lemma arc_b (l k X Y h x y : ℝ) (hy : y^2=4-x^2) :
    b (arc l k X Y h) x y (cheb x) (x*y) =
      l*l+k*k+l*k*cheb x+h*(A3 l k X Y x+h*A4 X Y x) := by
  simp only [arc,b,re,im,lin,Prod.fst_zero,Prod.snd_zero,cheb,cheb3,cheb4,A3,A4]
  linear_combination ((l-k+h*(X-Y)*x)/2)^2*hy

def remArc (q l k X Y h : ℝ) := five (fun x =>
    r4 q h (A1 l k x) (A2 l k X Y x) (A3 l k X Y x) (A4 X Y x))

lemma arcLimit (q l k X Y : ℝ) :
    Tendsto (remArc q l k X Y) (𝓝 0) (𝓝 (Box.fourth q l k X Y)) := by
  rw [← fourth_eq]
  have H (x : ℝ) := lim4 q (A1 l k x) (A2 l k X Y x) (A3 l k X Y x) (A4 X Y x)
  exact (((H 2).add ((H i).const_mul 2)).add ((H (-g)).const_mul 2)).div_const 5

lemma arcSecond (q l k X Y : ℝ) :
    second q (arc l k X Y 0) = five (fun x => f2 q (A1 l k x) (A2 l k X Y x)) := by
  have eq : second q (arc l k X Y 0) =
      five (fun x => f2 q (A1 l k x) (l*l+k*k+l*k*cheb x)) := by
    unfold second
    apply quadrature
    intro x y hy
    rw [arc_a,arc_b _ _ _ _ _ _ _ hy]
    ring_nf
  rw [eq]
  have h := m2
  unfold five at *
  unfold A2 f2 cheb
  linear_combination q*(X+Y)*h

lemma arcEnergy (q l k X Y h : ℝ) :
    unitEnergy q h (arc l k X Y h) = 1+h^2*second q (arc l k X Y 0)+h^4*remArc q l k X Y h := by
  let P : ℝ → ℝ := fun x =>
    1-h*q*A1 l k x+h^2*(f2 q (A1 l k x) (A2 l k X Y x) +
      h*f3 q (A1 l k x) (A2 l k X Y x) (A3 l k X Y x) +
      h^2*r4 q h (A1 l k x) (A2 l k X Y x) (A3 l k X Y x) (A4 X Y x))
  have he : unitEnergy q h (arc l k X Y h) = five P := by
    unfold unitEnergy
    apply quadrature
    intro x y hy
    rw [arc_a,arc_b _ _ _ _ _ _ _ hy]
    rw [show A1 l k x+h*(X+Y)*cheb x+h*(l*l+k*k+l*k*cheb x+h*(A3 l k X Y x+h*A4 X Y x)) =
      A1 l k x+h*(A2 l k X Y x+h*(A3 l k X Y x+h*A4 X Y x)) by unfold A2; ring]
    rw [eq2,eq4]

  rw [he,arcSecond]
  have h₁ := m1
  have h₃ := third_zero q l k X Y
  unfold remArc P
  unfold five at *
  simp only [A1] at *
  linear_combination -h*q*(l+k)*h₁ + h^3*h₃

#print axioms arcEnergy
end Grid
end

/-! ## Stability -/

noncomputable section
namespace Grid
open Filter Topology Peano Wheel Box
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def ratio (p : ℝ) := (pentagon.out p).ratio
def curve (p h : ℝ) := arc 1 (-(ratio p)) 5 (-5) h

lemma edgeCurve (p h : ℝ) : edge (curve p h) = arc (-g) 0 (5*g) 5 h := by
  simp [edge,move,shift,arc,curve]
  ring
lemma diagCurve (p h : ℝ) : diag (curve p h) = arc i 0 (-5*i) 5 h := by
  simp [diag,move,shift,arc,curve]
  ring

def remGroup (p y l k X Y h : ℝ) :=
  y*(z p*y*remArc p l k X Y h-2*remArc (p/2) l k X Y h)
def remAll (p h : ℝ) :=
  remGroup p 1 1 (-(ratio p)) 5 (-5) h +
  remGroup p (u p) (-g) 0 (5*g) 5 h +
  remGroup p (v p) i 0 (-5*i) 5 h
def value (p y l k X Y : ℝ) :=
  y*(z p*y*Box.fourth p l k X Y-2*Box.fourth (p/2) l k X Y)

lemma groupLim (p y l k X Y : ℝ) :
    Tendsto (remGroup p y l k X Y) (𝓝 0) (𝓝 (value p y l k X Y)) :=
  (((arcLimit p l k X Y).const_mul (z p*y)).sub
    ((arcLimit (p/2) l k X Y).const_mul 2)).const_mul y

lemma z_out (p : ℝ) : (pentagon.out p).z = z p := wz (u p) (v p)

lemma allLim (p : ℝ) : Tendsto (remAll p) (𝓝 0) (𝓝 (pentagon.C4 p)) := by
  have hm (q : ℝ) : Box.fourth q (-g) 0 (5*g) 5 = Box.fourth q g 0 (5*g) 5 := by
    unfold Box.fourth
    ring
  have h : pentagon.C4 p =
      value p 1 1 (-(ratio p)) 5 (-5)+value p (u p) (-g) 0 (5*g) 5+
        value p (v p) i 0 (-5*i) 5 := by
    unfold Params.C4 path4 value
    rw [hm,hm,z_out]
    rfl
  rw [h]
  exact ((groupLim p 1 1 (-(ratio p)) 5 (-5)).add
    (groupLim p (u p) (-g) 0 (5*g) 5)).add (groupLim p (v p) i 0 (-5*i) 5)

lemma expandCurve (p h : ℝ) :
    full p h (curve p h) = base p + h^2*Q p (curve p 0)+h^4*remAll p h := by
  unfold full Q combine remAll remGroup base S
  simp only [edgeCurve,diagCurve]
  simp only [curve,arcEnergy]
  linear_combination balance p

lemma ratio_eq {p : ℝ} (hp : 0 < p) : ratio p = ((blk p).c+(blk p).d)/(blk p).c := by
  change 1+(blk p).d/(blk p).c = _
  rw [add_div, div_self (show 0 < (blk p).c from (pentagon.weights hp).1).ne']

lemma curveQ {p : ℝ} (hp : 0 < p) :
    Q p (curve p 0) = p^2/2*((blk p).det1/(blk p).c) := by
  have hc : 0 < (blk p).c := (pentagon.weights hp).1
  have hb : (blk p).d = (blk p).e+(blk p).f := pentagon.balanced p
  rw [Q_eq hp]
  congr 1
  simp only [component,curve,arc,Prod.fst_zero,Prod.snd_zero,zero_mul,
    BlockData.components _ hb, ratio_eq hp]
  have hd := form_diag (blk p).h ((blk p).c+(blk p).d) (blk p).c 1
    (-(((blk p).c+(blk p).d)/(blk p).c))
  rw [mul_neg,mul_div_cancel₀ _ hc.ne',mul_one,neg_add_cancel,zero_pow
      (by decide : 2 ≠ 0),zero_add,one_pow,mul_one] at hd
  apply (eq_div_iff hc.ne').mpr
  unfold BlockData.det1
  simp only [form, zero_pow (by decide : 2 ≠ 0),mul_zero, add_zero,zero_add] at *
  linarith only [hd]

lemma critical_descent {p : ℝ} (hp : 0 < p) (hd : (blk p).det1 = 0)
    (h4 : pentagon.C4 p < 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), full p h (curve p h) < base p := by
  have H := (allLim p).eventually (gt_mem_nhds h4)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h hh he
  have hpos : 0 < h := he
  have hneg : remAll p h < 0 := hh
  rw [expandCurve,curveQ hp,hd,zero_div,mul_zero,mul_zero,add_zero]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hneg)

#print axioms critical_descent
end Grid

end


noncomputable section
namespace Grid
open Filter Topology Peano Wheel Box Set
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

lemma scale_re (h : ℝ) (w : Vect) (x y z r : ℝ) :
    re (h • w) x y z r = h*re w x y z r := by
  simp [re,lin]
  ring
lemma scale_im (h : ℝ) (w : Vect) (x y z r : ℝ) :
    im (h • w) x y z r = h*im w x y z r := by
  simp [im,lin]
  ring
lemma scale_unit (p h : ℝ) (w : Vect) :
    unitEnergy p 1 (h • w) = unitEnergy p h w := by
  unfold unitEnergy
  congr 1
  funext x y z r
  simp only [a,b,scale_re,scale_im]
  congr 1
  ring
lemma scale_move (j k h : ℝ) (w : Vect) :
    move j k (h • w) = h • move j k w := by
  ext <;> simp [move,shift] <;> ring
lemma scale_full (p h : ℝ) (w : Vect) :
    full p 1 (h • w) = full p h w := by
  simp only [full,combine,edge,diag,scale_move,scale_unit]

def energy (p : ℝ) := full p 1
lemma atZero (p : ℝ) : energy p 0 = base p := by
  have h := scale_full p 0 0
  rw [zero_smul,full_eq p 0,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at h
  exact h

lemma block_strict {c h k : ℝ} (hc : 0 < c) (hd : 0 < det h k c) (x y : ℝ) :
    0 ≤ form h k c x y ∧ (form h k c x y = 0 → x = 0 ∧ y = 0) := by
  refine ⟨(form_psd hc).mpr hd.le x y, ?_⟩
  intro e
  by_contra! h
  have d : x ≠ 0 ∨ y ≠ 0 := by
    by_cases hx : x = 0
    · exact Or.inr (h hx)
    · exact Or.inl hx
  exact (form_pos hc hd d).ne' e

lemma component_pos {p : ℝ} (hp : 0 < p) (d : 0 < (blk p).det1)
    (e : 0 < (blk p).det2) (l : ℝ) (x : Quad) :
    0 ≤ component p l x ∧ (component p l x = 0 → l = 0 ∧ x = 0) := by
  have hc : 0 < (blk p).c := (pentagon.weights hp).1
  have hs : 0 < (blk p).s := (pentagon.weights hp).2
  have hb : (blk p).d = (blk p).e+(blk p).f := pentagon.balanced p
  rcases x with ⟨x,y,r,j⟩
  unfold component
  rw [BlockData.components _ hb]
  dsimp only
  obtain ⟨h₁,k₁⟩ := block_strict hc (show 0 < det (blk p).h ((blk p).c+(blk p).d) (blk p).c from d) x y
  obtain ⟨h₂,k₂⟩ := block_strict hs (show 0 < det (blk p).h (blk p).k (blk p).s from e) r j
  have h₀ : 0 ≤ 2*(blk p).s*l^2 := by positivity
  refine ⟨add_nonneg (add_nonneg h₀ h₁) h₂, ?_⟩
  intro hz
  obtain ⟨hx,hy⟩ := k₁ (by linarith only [h₀,h₁,h₂,hz])
  obtain ⟨hr,hj⟩ := k₂ (by linarith only [h₀,h₁,h₂,hz])
  constructor
  · by_contra hn
    have ht := mul_pos (show 0 < 2*(blk p).s by positivity) (sq_pos_of_ne_zero hn)
    linarith only [ht,h₁,h₂,hz]
  · rw [hx,hy,hr,hj]
    rfl

lemma positive_Q {p : ℝ} (hp : 0 < p) (d : 0 < (blk p).det1)
    (e : 0 < (blk p).det2) {w : Vect} (hw : w ≠ 0) : 0 < Q p w := by
  rw [Q_eq hp]
  apply mul_pos (by positivity)
  rcases w with ⟨l,x,y⟩
  dsimp only
  obtain ⟨a,ha⟩ := component_pos hp d e l x
  obtain ⟨b,hb⟩ := component_pos hp d e 0 y
  by_contra! h
  obtain ⟨hl,hx⟩ := ha (by linarith)
  obtain ⟨_,hy⟩ := hb (by linarith)
  apply hw
  rw [hl,hx,hy]
  rfl

def Strict (p : ℝ) := ∀ᶠ w in 𝓝 (0 : Vect), w ≠ 0 → energy p 0 < energy p w
def Local (p : ℝ) := ∀ᶠ w in 𝓝 (0 : Vect), energy p 0 ≤ energy p w

lemma strict_of_pos {p : ℝ} (hp : 0 < p) (d : 0 < (blk p).det1)
    (e : 0 < (blk p).det2) : Strict p := by
  have h : ∀ᶠ h in 𝓝 (0:ℝ), ∀ w ∈ Metric.sphere (0:Vect) 1, 0 < tail p h w := by
    apply (isCompact_sphere (0:Vect) 1).eventually_forall_of_forall_eventually
    intro w hw
    have hn : w ≠ 0 := by
      intro he
      simp [he] at hw
    have H := tail_limit p (continuous_fst.tendsto ((0:ℝ),w))
      (continuous_snd.tendsto ((0:ℝ),w))
    exact H.eventually (lt_mem_nhds (positive_Q hp d e hn))
  have ht : Tendsto (fun w : Vect => ‖w‖) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : Vect))
  filter_upwards [ht.eventually h] with w hw hn
  have hn' := norm_pos_iff.mpr hn
  have he : ‖w‖⁻¹ • w ∈ Metric.sphere (0:Vect) 1 := by
    rw [Metric.mem_sphere, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn',
      inv_mul_cancel₀ hn'.ne']
  have hpos := hw _ he
  have eq := scale_full p ‖w‖ (‖w‖⁻¹ • w)
  rw [smul_inv_smul₀ hn'.ne',full_eq p ‖w‖] at eq
  rw [atZero,energy,eq]
  exact lt_add_of_pos_right _ (mul_pos (sq_pos_of_ne_zero hn'.ne') hpos)
end Grid


end


noncomputable section
namespace Grid
open Filter Topology Set Wheel Box
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

lemma Strict.localMin {p : ℝ} (h : Strict p) : Local p := by
  filter_upwards [h] with w hw
  rcases eq_or_ne w 0 with he|he
  · rw [he]
  · exact (hw he).le

lemma bad_arc {p : ℝ} (w : ℝ → Vect) (hw : Continuous w)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), full p r (w r) < base p) : ¬ Local p := by
  intro H
  have t : Tendsto (fun r => r • w r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r => r • w r) := continuous_id.smul hw
    simpa using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  obtain ⟨r,hr,he⟩ := (h.and (t.eventually H)).exists
  rw [atZero,energy,scale_full] at he
  exact (not_le.mpr hr) he

lemma unstable {p : ℝ} (hp : 0 < p) (hd : (blk p).det1 < 0) : ¬ Local p := by
  apply bad_arc (fun _ => curve p 0) continuous_const
  have hq : Q p (curve p 0) < 0 := by
    rw [curveQ hp]
    exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos hd (pentagon.weights hp).1)
  have ht : Tendsto (fun r => tail p r (curve p 0)) (𝓝 (0:ℝ)) (𝓝 (Q p (curve p 0))) :=
    tail_limit p tendsto_id tendsto_const_nhds
  filter_upwards [(ht.eventually (gt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r h h'
  have hr : 0 < r := h'
  have he : tail p r (curve p 0) < 0 := h
  rw [full_eq]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) he)

theorem classification :
    ∃ α ∈ Ioo (4.552:ℝ) 4.553, ∃ β ∈ Ioo (4.788:ℝ) 4.789,
      Crossing (fun p => (blk p).det1) α ∧ Crossing (fun p => (blk p).det2) β ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), full α h (curve α h) < base α) ∧
      ∀ p : ℝ, 0 < p →
        (Local p ↔ p < α) ∧ (Strict p ↔ p < α) ∧
        (∀ w : Vect, Q p w = p^2/2*(component p w.1 w.2.1 + component p 0 w.2.2)) ∧
        ((∀ l x y r s, 0 ≤ (blk p).energy l x y r s) ↔ p ≤ α) ∧
        (∀ x y, radical (blk p).h ((blk p).c+(blk p).d) (blk p).c x y ↔
          (p = α ∨ x = 0) ∧ y = -(((blk p).c+(blk p).d)*x)/(blk p).c) ∧
        (∀ x y, radical (blk p).h (blk p).k (blk p).s x y ↔
          (p = β ∨ x = 0) ∧ y = -((blk p).k*x)/(blk p).s) := by
  obtain ⟨α,ha,β,hb,da,db,h4,H⟩ := pentagon.modal_threshold
  have ha0 : 0 < α := lt_trans (by norm_num : (0:ℝ)<4.552) ha.1
  have ab : α < β := lt_trans ha.2 (lt_trans (by norm_num : (4.553:ℝ) < 4.788) hb.1)
  have desc := critical_descent ha0 da.1 h4
  refine ⟨α,ha,β,hb,da,db,desc,?_⟩
  intro p hp
  have s : p < α → Strict p :=
    fun h => strict_of_pos hp (da.2.1 p hp h) (db.2.1 p hp (h.trans ab))
  have n : Local p → p < α := by
    intro h
    rcases lt_trichotomy p α with e|e|e
    · exact e
    · subst p
      have hc : Continuous (curve α) := by unfold curve arc; fun_prop
      exact (bad_arc _ hc desc h).elim
    · exact (unstable hp (da.2.2 p e) h).elim
  exact ⟨⟨n,fun h => (s h).localMin⟩,⟨fun h => n h.localMin,s⟩,Q_eq hp,H p hp⟩

#print axioms classification
end Grid

end

/-! ## Physical -/

noncomputable section
open scoped ComplexConjugate
namespace Grid
open Complex Wheel Box
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

def dir (x y : ℝ) : ℂ := ⟨x/2,y/2⟩
def root := dir i s
def star := dir (-g) t

lemma circ {x y : ℝ} (hy : y^2 = 4-x^2) : normSq (dir x y) = 1 := by
  rw [dir,normSq_mk]
  linarith
lemma dir_sq {x y : ℝ} (hy : y^2 = 4-x^2) :
    (dir x y)^2 = dir (cheb x) (x*y) := by
  apply Complex.ext <;> simp [sq,dir,cheb] <;> linarith
lemma root_sq : root^2 = star := by
  have he : s^2 = 4-i^2 := by rw [hs]; unfold i; linarith [hg]
  have hz : cheb i = -g := by unfold cheb i; linarith [hg]
  have hw : i*s = t := by rw [st]; unfold i; linear_combination t*hg
  unfold root star
  rw [dir_sq he,hz,hw]
lemma star_sq : star^2 = conj root := by
  have he : t^2 = 4-(-g)^2 := by rw [ht]; linarith [hg]
  have hz : cheb (-g) = i := by unfold cheb i; linarith [hg]
  have hw : -g*t = -s := by rw [neg_mul,st]
  unfold root star
  rw [dir_sq he,hz,hw]
  apply Complex.ext <;> simp [dir,neg_div]

lemma root_unit : normSq root = 1 := by
  apply circ
  rw [hs]; unfold i; linarith [hg]
lemma star_unit : normSq star = 1 := by rw [← root_sq,map_pow,root_unit,one_pow]
lemma root_fifth : root^5 = 1 := by
  rw [show root^5 = root*(root^2)^2 by ring, root_sq,star_sq,mul_conj,root_unit,ofReal_one]

def pp (w : Vect) : ℂ := ⟨w.2.1.1,w.2.2.1⟩
def qq (w : Vect) : ℂ := ⟨w.2.1.2.1,-w.2.2.2.1⟩
def uu (w : Vect) : ℂ := ⟨w.2.1.2.2.1,w.2.2.2.2.1⟩
def vv (w : Vect) : ℂ := ⟨w.2.1.2.2.2,-w.2.2.2.2.2⟩

def node (w : Vect) (r : ℂ) :=
  (1+(w.1:ℂ))*r+pp w*r^2+qq w+uu w*r^3+vv w*conj r
def rel (w : Vect) (r : ℂ) :=
  1+(w.1:ℂ)+pp w*r+qq w*conj r+uu w*r^2+vv w*conj (r^2)

lemma radial_node (w : Vect) (r : ℂ) (hr : normSq r = 1) :
    node w r = r*rel w r := by
  have e : r*conj r = 1 := by rw [mul_conj,hr,ofReal_one]
  unfold node rel
  rw [map_pow]
  linear_combination -(qq w+vv w*conj r)*e

lemma move_rel (w : Vect) (r : ℂ) (j k : ℝ) :
    rel (move j k w) r =
      1+(w.1:ℂ)+j*pp w*r+k*uu w*r^2-vv w*conj (r^2) := by
  unfold rel
  have hp : pp (move j k w) = (j:ℂ)*pp w := by apply Complex.ext <;> simp [pp,move,shift]
  have hq : qq (move j k w) = 0 := by apply Complex.ext <;> simp [qq,move,shift]
  have hu : uu (move j k w) = (k:ℂ)*uu w := by apply Complex.ext <;> simp [uu,move,shift]
  have hv : vv (move j k w) = -vv w := by apply Complex.ext <;> simp [vv,move,shift]
  rw [hp,hq,hu,hv,show (move j k w).1 = w.1 by rfl]
  ring

lemma chord (w : Vect) (r d : ℂ) (j k : ℝ) (hr : normSq r = 1)
    (hd : normSq d = 1) (hj : (j:ℂ) = d+conj d) (hk : k = j^2-1) :
    node w (r*d) - node w (r*conj d) = r*(d-conj d)*rel (move j k w) r := by
  have e : r*conj r = 1 := by rw [mul_conj,hr,ofReal_one]
  have f : d*conj d = 1 := by rw [mul_conj,hd,ofReal_one]
  rw [move_rel,hk,ofReal_sub,ofReal_pow,ofReal_one,hj,map_pow]
  unfold node
  rw [map_mul,map_mul,starRingEnd_self_apply]
  linear_combination vv w*conj r*(d-conj d)*e - uu w*r^3*(d-conj d)*f

lemma sq_rel (w : Vect) {x y : ℝ} (hy : y^2 = 4-x^2) :
    normSq (rel w (dir x y)) =
      1+1*(a w x y (cheb x) (x*y)+1*b w x y (cheb x) (x*y)) := by
  have he : rel w (dir x y) =
      (⟨1+Grid.re w x y (cheb x) (x*y),Grid.im w x y (cheb x) (x*y)⟩ : ℂ) := by
    unfold rel
    rw [dir_sq hy]
    apply Complex.ext <;> simp [dir,pp,qq,uu,vv,Grid.re,Grid.im,lin] <;> ring
  rw [he,normSq_mk]
  unfold a b
  ring

lemma edge_sq (w : Vect) (r : ℂ) (hr : normSq r = 1) :
    normSq (node w (r*star)-node w (r*conj star)) = t^2*normSq (rel (edge w) r) := by
  have h : ((-g:ℝ):ℂ) = star+conj star := by apply Complex.ext <;> simp [star,dir]
  have hn : normSq (star-conj star) = t^2 := by
    simp [normSq_apply,star,dir]; ring
  rw [chord w r star (-g) g hr star_unit h (by linarith [hg]),map_mul,map_mul,hr,hn,one_mul]
  rfl

lemma diag_sq (w : Vect) (r : ℂ) (hr : normSq r = 1) :
    normSq (node w (r*root)-node w (r*conj root)) = s^2*normSq (rel (diag w) r) := by
  have h : (i:ℂ) = root+conj root := by apply Complex.ext <;> simp [root,dir]
  have hn : normSq (root-conj root) = s^2 := by
    simp [normSq_apply,root,dir]; ring
  rw [chord w r root i (-i) hr root_unit h (by unfold i; linarith [hg]),map_mul,map_mul,hr,hn,one_mul]
  rfl
end Grid
namespace Grid
open Wheel Box Filter Topology
set_option maxHeartbeats 1200000

def R (p : ℝ) := radius p (u p) (v p)
def interaction (p : ℝ) (x : ℂ) := pair p (R p*‖x‖)
def total (p : ℝ) (w : Vect) :=
  let term := fun (r : ℂ) => interaction p (node w r) +
    interaction p (node w (r*star)-node w (r*conj star))+
    interaction p (node w (r*root)-node w (r*conj root))
  term 1 + term root + term (conj root) + term star + term (conj star)

lemma pow_sq (x p : ℝ) (hx : 0 ≤ x) : (x^2)^(-p/2) = x^(-p) := by
  rw [← Real.rpow_natCast_mul hx]
  congr 1
  norm_num
  ring

lemma onePair {p d : ℝ} (hp : 0 < p) (hd : 0 < d) (x : ℂ) (y : ℝ)
    (h : Complex.normSq x = d^2*y) (hy : 0 ≤ y) :
    interaction p x = z p*(d^(-p)*(z p*d^(-p)*y^(-p)-2*y^(-(p/2)))) := by
  have hR : 0 < R p := (radial_min hp).1
  have hZ : (R p)^(-p) = z p := (radial_min hp).2.1
  have ht (a : ℝ) : ‖x‖^(-a) = d^(-a)*y^(-a/2) := by
    rw [← pow_sq _ _ (norm_nonneg x),← Complex.normSq_eq_norm_sq,h,
      Real.mul_rpow (sq_nonneg d) hy,pow_sq d a hd.le]
  have h2 (b : ℝ) (hb : 0 ≤ b) : b^(-(2*p)) = (b^(-p))^2 := by
    rw [← Real.rpow_mul_natCast hb]
    congr 1
    norm_num
    ring
  unfold interaction pair
  rw [neg_mul,Real.mul_rpow hR.le (norm_nonneg x),Real.mul_rpow hR.le (norm_nonneg x),
    ht (2*p),ht p,h2 _ hR.le,hZ,h2 _ hd.le,show -(2*p)/2 = -p by ring,neg_div]
  ring

lemma circle_sum (f : ℂ → ℝ) :
    f 1+f root+f (conj root)+f star+f (conj star) =
    5*avg (fun x y _ _ => f (dir x y)) := by
  have e : dir 2 0 = 1 := by apply Complex.ext <;> norm_num [dir]
  have a : dir i (-s) = conj root := by apply Complex.ext <;> simp [root,dir,neg_div]
  have b : dir (-g) (-t) = conj star := by apply Complex.ext <;> simp [star,dir,neg_div]
  dsimp only [avg]
  rw [e,a,b]
  unfold root star
  ring

lemma avgRel (p : ℝ) (w : Vect) :
    avg (fun x y _ _ => (Complex.normSq (rel w (dir x y)))^(-p)) =
    unitEnergy p 1 w := by
  unfold unitEnergy
  have e1 : s^2 = 4-i^2 := by rw [hs]; unfold i; linarith [hg]
  have e2 : t^2 = 4-(-g)^2 := by rw [ht]; linarith [hg]
  have h1 : cheb i = -g := by unfold cheb i; linarith [hg]
  have h2 : cheb (-g) = i := by unfold cheb i; linarith [hg]
  have w1 : i*s = t := by rw [st]; unfold i; linear_combination t*hg
  have w2 : -g*t = -s := by rw [neg_mul,st]
  dsimp only [avg]
  rw [sq_rel _ (by norm_num : (0:ℝ)^2=4-2^2),sq_rel _ e1,sq_rel _ (by rw [neg_sq,e1] : (-s)^2=4-i^2),
    sq_rel _ e2, sq_rel _ (by rw [neg_sq,e2] : (-t)^2=4-(-g)^2),h1,h2,w1,w2,
    mul_neg i s,w1,mul_neg (-g) t,w2,neg_neg,show cheb 2 = 2 by norm_num [cheb],mul_zero]

end Grid


end

/-! ## Bridge -/

noncomputable section
open scoped ComplexConjugate
namespace Grid
open Filter Topology Box Wheel
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def orbit (f : ℂ → ℝ) := f 1 + f root + f (conj root) + f star + f (conj star)
def powAt (p : ℝ) (w : Vect) (r : ℂ) := (Complex.normSq (rel w r))^(-p)

lemma orbit_power (p : ℝ) (w : Vect) : unitEnergy p 1 w = orbit (powAt p w)/5 := by
  unfold orbit
  rw [circle_sum,← avgRel]
  unfold powAt
  ring

def oneRay (p : ℝ) (w : Vect) (r : ℂ) :=
  interaction p (node w r) +
  interaction p (node w (r*star)-node w (r*conj star))+
  interaction p (node w (r*root)-node w (r*conj root))

lemma ray {p : ℝ} (hp : 0 < p) (w : Vect) {r : ℂ} (hr : Complex.normSq r = 1) :
    oneRay p w r = z p * (z p*powAt p w r-2*powAt (p/2) w r +
      u p*(z p*u p*powAt p (edge w) r - 2*powAt (p/2) (edge w) r)+
      v p*(z p*v p*powAt p (diag w) r - 2*powAt (p/2) (diag w) r)) := by
  have hn : Complex.normSq (node w r) = 1^2*Complex.normSq (rel w r) := by
    rw [radial_node w r hr,map_mul,hr,one_pow]
  have ht : 0 < t := Real.exp_pos _
  have hs : 0 < s := Real.exp_pos _
  have ut : t^(-p) = u p := inv_power _ _
  have vs : s^(-p) = v p := inv_power _ _
  unfold oneRay powAt
  rw [onePair hp zero_lt_one _ _ hn (Complex.normSq_nonneg _),
    onePair hp ht _ _ (edge_sq w r hr) (Complex.normSq_nonneg _),
    onePair hp hs _ _ (diag_sq w r hr) (Complex.normSq_nonneg _),
    Real.one_rpow,ut,vs]
  ring

theorem total_eq {p : ℝ} (hp : 0 < p) (w : Vect) :
    total p w = 5*z p*energy p w := by
  change orbit (oneRay p w) = _
  have hc : Complex.normSq (conj root) = 1 := by rw [Complex.normSq_conj,root_unit]
  have hd : Complex.normSq (conj star) = 1 := by rw [Complex.normSq_conj,star_unit]
  unfold energy full combine
  simp only [orbit_power,orbit]
  rw [ray hp w (map_one _),ray hp w root_unit,ray hp w hc,ray hp w star_unit,ray hp w hd]
  ring

def minimum (p : ℝ) := ∀ᶠ w in 𝓝 (0:Vect), total p 0 ≤ total p w
def strictMinimum (p : ℝ) := ∀ᶠ w in 𝓝 (0:Vect), w ≠ 0 → total p 0 < total p w

theorem physical_threshold :
    ∃ α ∈ Set.Ioo (4.552:ℝ) 4.553, ∃ β ∈ Set.Ioo (4.788:ℝ) 4.789,
      Crossing (fun p => (blk p).det1) α ∧ Crossing (fun p => (blk p).det2) β ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), total α (h • curve α h) < total α 0) ∧
      ∀ p : ℝ, 0 < p →
        (minimum p ↔ p < α) ∧ (strictMinimum p ↔ p < α) ∧
        (∀ w : Vect, Q p w = p^2/2*(component p w.1 w.2.1 + component p 0 w.2.2)) ∧
        ((∀ l x y r j, 0 ≤ (blk p).energy l x y r j) ↔ p ≤ α) ∧
        (∀ x y, radical (blk p).h ((blk p).c+(blk p).d) (blk p).c x y ↔
          (p = α ∨ x = 0) ∧ y = -(((blk p).c+(blk p).d)*x)/(blk p).c) ∧
        (∀ x y, radical (blk p).h (blk p).k (blk p).s x y ↔
          (p = β ∨ x = 0) ∧ y = -((blk p).k*x)/(blk p).s) := by
  obtain ⟨α,ha,β,hb,da,db,des,H⟩ := classification
  have hz (p : ℝ) : 0 < 5*z p :=
    mul_pos (by norm_num) (div_pos (spos (Real.exp_pos _) (Real.exp_pos _)) (tpos _ _))
  refine ⟨α,ha,β,hb,da,db,?_,?_⟩
  · have hp : 0 < α := lt_trans (by norm_num : (0:ℝ)<4.552) ha.1
    filter_upwards [des] with h hh
    rw [total_eq hp,total_eq hp,atZero,energy,scale_full]
    exact mul_lt_mul_of_pos_left hh (hz _)
  · intro p hp
    obtain ⟨hm,hs,rest⟩ := H p hp
    refine ⟨?_,?_,rest⟩
    · have eq (a b : ℝ) : 5*z p*a ≤ 5*z p*b ↔ a ≤ b :=
        ⟨fun h => le_of_mul_le_mul_left h (hz p),fun h => mul_le_mul_of_nonneg_left h (hz p).le⟩
      simpa only [Local,minimum,total_eq hp,eq] using hm
    · have eq (a b : ℝ) : 5*z p*a < 5*z p*b ↔ a < b :=
        ⟨fun h => lt_of_mul_lt_mul_left h (hz p).le,fun h => mul_lt_mul_of_pos_left h (hz p)⟩
      simpa only [Strict,strictMinimum,total_eq hp,eq] using hs

#print axioms physical_threshold
end Grid

namespace Grid
open Filter Topology
theorem second_variation {p : ℝ} (hp : 0 < p) (w : Vect) :
    Tendsto (fun h : ℝ => (total p (h • w) - total p 0) / h^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (5*z p*Q p w)) := by
  have H : Tendsto (fun h => tail p h w) (𝓝 (0:ℝ)) (𝓝 (Q p w)) :=
    tail_limit p tendsto_id tendsto_const_nhds
  apply ((H.const_mul (5*z p)).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : h ≠ 0 := hh
  rw [total_eq hp,total_eq hp,atZero,energy,scale_full,full_eq]
  field_simp
  ring
#print axioms second_variation
end Grid
end
