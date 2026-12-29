import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Crowns

def D (x : ℝ) := 1 + x^3
def P (x : ℝ) := D x - 3*x
def N (x : ℝ) := D x - 3*x^2
def A (x : ℝ) := 3*x*(x^3-2)/D x^2
def B (x : ℝ) := 3*(1-2*x^3)/D x^2
def C (x : ℝ) := 9*x^2/D x^2
def rate (x q : ℝ) := q + 3/D x
def radial (x q : ℝ) := rate x q - C x * (q/x + x)
def gap (x q : ℝ) := rate x q ^ 2 - (q+1)*(q*A x^2 + B x^2)
def G (x : ℝ) := x^7+4*x^6-15*x^5+11*x^4-4*x^3+12*x^2-8*x+1
def J (x : ℝ) := x^7-8*x^6+12*x^5-4*x^4+11*x^3-15*x^2+4*x+1
def H (x : ℝ) := 2*x^6-9*x^5+13*x^3-9*x+2

theorem dpos {x : ℝ} (hx : 0 < x) : 0 < D x := by unfold D; positivity

theorem compat {x q : ℝ} (hx : 0 < x) :
    1/x^2 + 3*q*x/D x = rate x q ↔ q*x^2*P x = N x := by
  have hd := dpos hx
  unfold rate P N
  field_simp
  constructor
  · intro e
    apply mul_right_cancel₀ hd.ne'
    linear_combination -e
  · intro e
    linear_combination -(D x)*e

set_option maxHeartbeats 800000 in
theorem gap_formula {x : ℝ} (hx : 0 < x) (hp : P x ≠ 0) :
    gap x (N x/(x^2*P x)) =
      (1+x)^4*G x*J x / (x^4*P x^2*D x^4) := by
  have hd := dpos hx
  unfold gap rate A B
  field_simp
  unfold N P D G J
  ring

theorem rad_formula {x : ℝ} (hx : 0 < x) (hp : P x ≠ 0) :
    rate x (N x/(x^2*P x)) + radial x (N x/(x^2*P x)) =
      H x / (x^2*P x*D x) := by
  have hd := dpos hx
  unfold radial rate C
  field_simp
  unfold N P D H
  ring

theorem regions {x q : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q)
    (e : q*x^2*P x = N x) :
    (0 < P x ∧ x < 2/5) ∨ (P x < 0 ∧ 3/5 < x) := by
  have h₁ : 2/5 ≤ x → P x < 0 := by
    intro h
    unfold P D
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 3 - (x^2 + 2/5*x + 4/25) by nlinarith)]
  have h₂ : x ≤ 3/5 → 0 < N x := by
    intro h
    unfold N D
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 3*(x + 3/5) - (x^2 + 3/5*x + 9/25) by nlinarith)]
  by_cases h : x ≤ 3/5
  · have hm : 0 < q*x^2*P x := by rw [e]; exact h₂ h
    have hp : 0 < P x := pos_of_mul_pos_right hm (by positivity)
    exact Or.inl ⟨hp, lt_of_not_ge fun k => (not_le.mpr (h₁ k)) hp.le⟩
  · exact Or.inr ⟨h₁ (by linarith), lt_of_not_ge h⟩

private theorem signJ0 {x : ℝ} (hl : 0/5 < x) (hr : x ≤ 1/5) :
    0 < J x := by
  let u := 5*x-0
  let v := 1-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : J x = (
    78125*u^0*v^7 +
    609375*u^1*v^6 +
    1968750*u^2*v^5 +
    3444375*u^3*v^4 +
    3542625*u^4*v^3 +
    2149425*u^5*v^2 +
    714060*u^6*v^1 +
    100386*u^7*v^0) / (5*1)^7 := by
    unfold J u v
    ring
  rw [id]
  positivity

private theorem signH0 {x : ℝ} (hl : 0/5 < x) (hr : x ≤ 1/5) :
    0 < H x := by
  let u := 5*x-0
  let v := 1-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : H x = (
    31250*u^0*v^6 +
    159375*u^1*v^5 +
    328125*u^2*v^4 +
    345375*u^3*v^3 +
    192375*u^4*v^2 +
    51705*u^5*v^1 +
    4707*u^6*v^0) / (5*1)^6 := by
    unfold H u v
    ring
  rw [id]
  positivity

private theorem signG1 {x : ℝ} (hl : 1/5 < x) (hr : x ≤ 2/5) :
    0 < -G x := by
  let u := 5*x-1
  let v := 2-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : -G x = (
    10854*u^0*v^7 +
    129726*u^1*v^6 +
    515601*u^2*v^5 +
    1012320*u^3*v^4 +
    1108065*u^4*v^3 +
    688563*u^5*v^2 +
    226557*u^6*v^1 +
    30467*u^7*v^0) / (5*1)^7 := by
    unfold G u v
    ring
  rw [id]
  positivity

private theorem signJ1 {x : ℝ} (hl : 1/5 < x) (hr : x ≤ 2/5) :
    0 < J x := by
  let u := 5*x-1
  let v := 2-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : J x = (
    100386*u^0*v^7 +
    691344*u^1*v^6 +
    2013129*u^2*v^5 +
    3216105*u^3*v^4 +
    3046935*u^4*v^3 +
    1713492*u^5*v^2 +
    530283*u^6*v^1 +
    69793*u^7*v^0) / (5*1)^7 := by
    unfold J u v
    ring
  rw [id]
  positivity

private theorem signG3 {x : ℝ} (hl : 3/5 < x) (hr : x ≤ 5/5) :
    0 < G x := by
  let u := 5*x-3
  let v := 5-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : G x = (
    10142*u^0*v^7 +
    197770*u^1*v^6 +
    1043250*u^2*v^5 +
    2555750*u^3*v^4 +
    3381250*u^4*v^3 +
    2493750*u^5*v^2 +
    968750*u^6*v^1 +
    156250*u^7*v^0) / (5*2)^7 := by
    unfold G u v
    ring
  rw [id]
  positivity

private theorem signJ3 {x : ℝ} (hl : 3/5 < x) (hr : x ≤ 5/5) :
    0 < J x := by
  let u := 5*x-3
  let v := 5-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : J x = (
    34802*u^0*v^7 +
    205930*u^1*v^6 +
    606750*u^2*v^5 +
    1235750*u^3*v^4 +
    1768750*u^4*v^3 +
    1593750*u^5*v^2 +
    781250*u^6*v^1 +
    156250*u^7*v^0) / (5*2)^7 := by
    unfold J u v
    ring
  rw [id]
  positivity

private theorem signH3 {x : ℝ} (hl : 3/5 < x) (hr : x ≤ 5/5) :
    0 < -H x := by
  let u := 5*x-3
  let v := 5-5*x
  have hu : 0 < u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have id : -H x = (
    18727*u^0*v^6 +
    111480*u^1*v^5 +
    256875*u^2*v^4 +
    298000*u^3*v^3 +
    193125*u^4*v^2 +
    75000*u^5*v^1 +
    15625*u^6*v^0) / (5*2)^6 := by
    unfold H u v
    ring
  rw [id]
  positivity


theorem signs {x q : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q)
    (e : q*x^2*P x = N x) :
    (0 ≤ gap x q ↔ 0 ≤ G x) ∧
    (0 ≤ G x → 0 ≤ rate x q ^ 2 - radial x q ^ 2) := by
  have hd := dpos hx
  have hr := regions hx hu hq e
  have hp : P x ≠ 0 := hr.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have eq : q = N x/(x^2 * P x) := by
    apply (eq_div_iff (by exact mul_ne_zero (pow_ne_zero 2 hx.ne') hp)).2
    rw [← mul_assoc, e]
  have hj : 0 < J x := by
    rcases hr with h|h
    · by_cases h' : x ≤ 1/5
      · exact signJ0 (by simpa using hx) h'
      · exact signJ1 (lt_of_not_ge h') h.2.le
    · exact signJ3 h.2 (by linarith)
  constructor
  · rw [eq, gap_formula hx hp, div_eq_mul_inv, mul_nonneg_iff_of_pos_right (by positivity),
        mul_nonneg_iff_of_pos_right hj, mul_nonneg_iff_of_pos_left (by positivity)]
  · intro hg
    have hs : 0 < rate x q + radial x q := by
      rw [eq, rad_formula hx hp]
      rcases hr with h|h
      · have h' : x ≤ 1/5 := by
          by_contra h'
          linarith [signG1 (lt_of_not_ge h') h.2.le]
        have hP := h.1
        exact div_pos (signH0 (by simpa using hx) h') (by positivity)
      · exact div_pos_of_neg_of_neg (by linarith [signH3 h.2 (by linarith)])
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) h.1) hd)
    rw [sq_sub_sq]
    have ht : 0 < rate x q - radial x q := by
      unfold radial C
      rw [sub_sub_cancel]
      positivity
    exact (mul_pos hs ht).le

end Crowns

namespace Crowns

/-- The two nonidentity cube roots, in either order. -/
structure Roots (r s : ℂ) : Prop where
  add : r+s = -1
  rs : r*s = 1
  rr : r^2 = s
  ss : s^2 = r

variable {r s : ℂ}
theorem Roots.flip (h : Roots r s) : Roots s r :=
  ⟨by rw [add_comm, h.add], by rw [mul_comm, h.rs], h.ss, h.rr⟩

theorem Roots.cube (h : Roots r s) : r^3 = 1 := by
  rw [pow_succ, h.rr, mul_comm, h.rs]

theorem Roots.self (h : Roots r s) : 1/(1-r)^2 = -s/3 := by
  have e : (1-r)^2 * (-s/3) = 1 := by
    rw [show (1-r)^2 = -3*r by linear_combination h.rr + h.add]
    linear_combination h.rs
  exact (div_eq_iff (left_ne_zero_of_mul_eq_one e)).2 (by rw [mul_comm, e])

def invPoly (a b z : ℂ) := a^2-a*b*z+b^2*z^2
def sqPoly (a b z : ℂ) :=
  (a^4-2*a*b^3) + (b^4-2*a^3*b)*z + 3*a^2*b^2*z^2

theorem inverse_eq {a b z : ℂ} (hz : z^3 = 1) (hd : a^3+b^3 ≠ 0) :
    1/(a+b*z) = invPoly a b z / (a^3+b^3) := by
  have e : (a+b*z)*invPoly a b z = a^3+b^3 := by
    unfold invPoly
    linear_combination b^3 * hz
  have h : a+b*z ≠ 0 := left_ne_zero_of_mul (e.trans_ne hd)
  apply (div_eq_div_iff h hd).2
  rw [one_mul, mul_comm (invPoly a b z), e]

theorem inverse_sq {a b z : ℂ} (hz : z^3 = 1) (hd : a^3+b^3 ≠ 0) :
    1/(a+b*z)^2 = sqPoly a b z / (a^3+b^3)^2 := by
  rw [show 1/(a+b*z)^2 = (1/(a+b*z))^2 by rw [div_pow, one_pow],
    inverse_eq hz hd, div_pow]
  congr 1
  unfold invPoly sqPoly
  linear_combination (b^4*z - 2*a*b^3)*hz

theorem sumInv (h : Roots r s) {a b : ℂ} (hd : a^3+b^3 ≠ 0) :
    1/(a+b*1) + 1/(a+b*r) + 1/(a+b*s) = 3*a^2/(a^3+b^3) := by
  rw [inverse_eq (one_pow 3) hd, inverse_eq h.cube hd, inverse_eq h.flip.cube hd,
    ← add_div, ← add_div]
  congr 1
  unfold invPoly
  rw [h.rr, h.ss]
  linear_combination (b^2-a*b)*h.add

end Crowns

namespace Crowns
variable {r s : ℂ}

structure Triple where
  a : ℂ
  b : ℂ
  c : ℂ

def ev (u : Triple) (t : ℂ) := u.a + u.b*t + u.c*t^2
def rev (u : Triple) : Triple := ⟨u.c,u.b,u.a⟩

/-- The interaction with the other triangle at the three relative phases. -/
def cross (r s a b : ℂ) (u v : Triple) (t : ℂ) :=
  (ev u t - ev v t)*(1/(a+b*1)^2) +
  (ev u t - ev v (t*r))*(1/(a+b*r)^2) +
  (ev u t - ev v (t*s))*(1/(a+b*s)^2)

def internal (r s : ℂ) (u : Triple) (t : ℂ) :=
  (ev u t - ev u (t*r))*(1/(1-r)^2) +
  (ev u t - ev u (t*s))*(1/(1-s)^2)

theorem internal_eq (h : Roots r s) (u : Triple) (t : ℂ) :
    internal r s u t = u.b*t := by
  unfold internal ev
  rw [h.self, h.flip.self, mul_pow, mul_pow, h.rr, h.ss]
  linear_combination (-u.b*t/3)*h.add + (2*u.b*t/3)*h.rs +
    (u.c*t^2/3)*h.rr + (u.c*t^2/3)*h.ss

def weights (r s X Y Z : ℂ) : Triple :=
  ⟨X+Y+Z, X+r*Y+s*Z, X+s*Y+r*Z⟩

theorem moments (h : Roots r s) (a b : ℂ) :
    weights r s (sqPoly a b 1) (sqPoly a b r) (sqPoly a b s) =
    ⟨3*(a^4-2*a*b^3),9*a^2*b^2,3*(b^4-2*a^3*b)⟩ := by
  let U := a^4-2*a*b^3
  let V := b^4-2*a^3*b
  let W := 3*a^2*b^2
  have aux : weights r s (U+V*1+W*1^2) (U+V*r+W*r^2) (U+V*s+W*s^2) =
      ⟨3*U,3*W,3*V⟩ := by
    rw [h.rr,h.ss]
    unfold weights
    congr 1
    · linear_combination (V+W)*h.add
    · linear_combination (U+V)*h.add + V*h.rr + V*h.ss + 2*W*h.rs
    · linear_combination (U+W)*h.add + W*h.rr + W*h.ss + 2*V*h.rs
  unfold sqPoly
  rw [aux]
  unfold U V W
  congr 1; ring

theorem cross_eq (h : Roots r s) {a b : ℂ} (hd : a^3+b^3 ≠ 0)
    (u v : Triple) (t : ℂ) :
    cross r s a b u v t =
    let X := 3*(a^4-2*a*b^3)/(a^3+b^3)^2
    let Y := 9*a^2*b^2/(a^3+b^3)^2
    let Z := 3*(b^4-2*a^3*b)/(a^3+b^3)^2
    X*(u.a-v.a) + (X*u.b-Y*v.b)*t + (X*u.c-Z*v.c)*t^2 := by
  unfold cross
  rw [inverse_sq (one_pow 3) hd, inverse_sq h.cube hd, inverse_sq h.flip.cube hd]
  let m := weights r s (sqPoly a b 1) (sqPoly a b r) (sqPoly a b s)
  let d := (a^3+b^3)^2
  calc
    _ = m.a/d*(u.a-v.a) + (m.a/d*u.b-m.b/d*v.b)*t +
        (m.a/d*u.c-m.c/d*v.c)*t^2 := by
      unfold ev m weights d
      rw [mul_pow, mul_pow, h.rr, h.ss]
      dsimp only
      ring
    _ = _ := by unfold m; rw [moments h]

def interpolate (r s x y z : ℂ) : Triple :=
  ⟨(x+y+z)/3, (x+s*y+r*z)/3, (x+r*y+s*z)/3⟩

theorem interpolate_values (h : Roots r s) (x y z : ℂ) :
    let v := interpolate r s x y z
    ev v 1 = x ∧ ev v r = y ∧ ev v s = z := by
  simp only [interpolate, ev, h.rr, h.ss]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((y+z)/3)*h.add
  · linear_combination ((x+z)/3)*h.add + (z/3)*h.rr + (z/3)*h.ss + (2*y/3)*h.rs
  · linear_combination ((x+y)/3)*h.add + (y/3)*h.rr + (y/3)*h.ss + (2*z/3)*h.rs

theorem reconstruct (h : Roots r s) (v : Triple) :
    interpolate r s (ev v 1) (ev v r) (ev v s) = v := by
  obtain ⟨x,y,z⟩ := v
  simp only [interpolate, ev, h.rr, h.ss]
  congr 1
  · linear_combination ((y+z)/3)*h.add
  · linear_combination ((x+z)/3)*h.add + (z/3)*h.rr + (z/3)*h.ss + (2*y/3)*h.rs
  · linear_combination ((x+y)/3)*h.add + (y/3)*h.rr + (y/3)*h.ss + (2*z/3)*h.rs

theorem coefficients (h : Roots r s) (a b c : ℂ) :
    (∀ t : ℂ, t^3 = 1 → a + b*t + c*t^2 = 0) ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro e
    have f := reconstruct h ⟨a,b,c⟩
    simp only [ev, e 1 (one_pow 3), e r h.cube, e s h.flip.cube] at f
    simpa [interpolate] using f.symm
  · rintro ⟨rfl,rfl,rfl⟩ t _
    ring

end Crowns

namespace Crowns
variable {r s : ℂ}

/-- Site equations in the complexification. Multiply the equation at phase 1/t
by t^2. Then t^2 u(1/t) = ev (rev u) t. -/
def Row (r s a b L M d : ℂ) (u v z : Triple) : Prop :=
  ∀ t : ℂ, t^3 = 1 →
    d * ev (rev u) t = L * internal r s v t + M * cross r s a b v z t

def Modal (L M d X Y Z : ℂ) (u v z : Triple) : Prop :=
  d*u.c = M*X*(v.a-z.a) ∧
  d*u.b = (L+M*X)*v.b-M*Y*z.b ∧
  d*u.a = M*(X*v.c-Z*z.c)

theorem row_iff (h : Roots r s) {a b : ℂ} (hd : a^3+b^3 ≠ 0)
    (L M d : ℂ) (u v z : Triple) :
    Row r s a b L M d u v z ↔
    Modal L M d (3*(a^4-2*a*b^3)/(a^3+b^3)^2)
      (9*a^2*b^2/(a^3+b^3)^2) (3*(b^4-2*a^3*b)/(a^3+b^3)^2) u v z := by
  unfold Row Modal
  simp only [internal_eq h, cross_eq h hd, rev, ev]
  rw [← sub_eq_zero (a := d*u.c), ← sub_eq_zero (a := d*u.b),
    ← sub_eq_zero (a := d*u.a), ← coefficients h]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  rw [← sub_eq_zero]
  exact iff_of_eq (congrArg (fun y : ℂ => y = 0) (by ring))

structure Six where
  i : Triple
  o : Triple

def Slice (x q : ℂ) (u : Six) : Prop :=
  u.i.a + q*u.o.a = 0 ∧ x*u.i.b = q*u.o.b

def Vanish (u : Six) : Prop :=
  u.i.a = 0 ∧ u.i.b = 0 ∧ u.i.c = 0 ∧ u.o.a = 0 ∧ u.o.b = 0 ∧ u.o.c = 0

def Sites (r s x q d : ℂ) (u v : Six) : Prop :=
  Row r s x 1 (1/x^2) q d u.i v.i v.o ∧
  Row r s 1 x q 1 d u.o v.o v.i

def Stable (r s : ℂ) (x q w : ℝ) : Prop :=
  ∀ (t : ℂ) (u v : Six), Slice x q u → Slice x q v →
    Sites r s x q (t-w) u v → Sites r s x q (-t-w) v u →
    ¬ (Vanish u ∧ Vanish v) → t.im = 0

def Modes (x q d a b c : ℂ) (u v : Six) : Prop :=
  Modal (1/x^2) q d a c b u.i v.i v.o ∧
  Modal q 1 d b c a u.o v.o v.i

theorem site_iff (h : Roots r s) {x : ℝ} (hx : 0 < x)
    (q d : ℂ) (u v : Six) :
    Sites r s x q d u v ↔ Modes x q d (A x) (B x) (C x) u v := by
  have hd : (1:ℂ)^3+(x:ℂ)^3 ≠ 0 := by
    norm_cast
    positivity
  unfold Sites Modes
  rw [row_iff h (by rw [add_comm]; exact hd), row_iff h hd]
  unfold A B C D
  push_cast
  ring_nf

theorem real_of_square {y : ℝ} (hy : 0 ≤ y) {t : ℂ} (e : t^2 = (y:ℂ)) :
    t.im = 0 := by
  rw [sq] at e
  have h := congrArg Complex.im e
  have k := congrArg Complex.re e
  simp only [Complex.mul_im, Complex.ofReal_im] at h
  simp only [Complex.mul_re, Complex.ofReal_re] at k
  by_contra hn
  have hr : t.re = 0 := (mul_eq_zero.mp (show t.re*t.im = 0 by linarith)).resolve_right hn
  rw [hr] at k
  nlinarith [sq_pos_of_ne_zero hn]

theorem no_mode {t : ℂ} {w m : ℝ} (ht : t.im ≠ 0) (hm : 0 ≤ w^2-m)
    {a : ℂ} (e : (t-w)*(-t-w)*a = (m:ℂ)*a) : a = 0 := by
  by_contra h
  apply ht
  apply real_of_square hm
  push_cast
  linear_combination -(mul_right_cancel₀ h e)

theorem asym {x q d e a b c : ℂ} {u v : Six}
    (p : Modes x q d a b c u v) (l : Modes x q e a b c v u) :
    d*e*(u.i.a-u.o.a) = (q+1)*(q*a^2+b^2)*(u.i.a-u.o.a) := by
  linear_combination e*p.1.2.2 - e*p.2.2.2 + (q+1)*a*l.1.1 - (q+1)*b*l.2.1

theorem radial_eq {x q : ℝ} (hx : 0 < x) {d : ℂ} {u v : Six}
    (sl : Slice x q v) (p : Modes x q d (A x) (B x) (C x) u v) :
    d*u.o.b = (radial x q : ℂ)*v.o.b := by
  have hd := dpos hx
  have id : radial x q = q+B x-C x*q/x := by
    unfold radial rate B C
    field_simp
    unfold D
    ring
  have xx : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [id]
  push_cast
  rw [p.2.2.1, show v.i.b = q * v.o.b / (x:ℂ) from
    (eq_div_iff xx).2 (by rw [mul_comm]; exact sl.2)]
  ring

theorem disappear {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hg : 0 ≤ gap x q) (hr : 0 ≤ rate x q ^ 2 - radial x q ^ 2)
    {t : ℂ} (ht : t.im ≠ 0) {u v : Six} (su : Slice x q u) (sv : Slice x q v)
    (p : Modes x q (t-rate x q) (A x) (B x) (C x) u v)
    (l : Modes x q (-t-rate x q) (A x) (B x) (C x) v u) : Vanish u := by
  have dt : t-(rate x q:ℂ) ≠ 0 := by
    intro e
    exact ht (by rw [sub_eq_zero.mp e]; rfl)
  have hu : u.i.a-u.o.a = 0 := by
    apply no_mode ht hg
    push_cast
    exact asym p l
  have hv : v.i.a-v.o.a = 0 := by
    apply no_mode (t := -t) (by simpa using ht) hg
    push_cast
    rw [neg_neg]
    exact asym l p
  have hv' := sub_eq_zero.mp hv
  have hb : u.o.b = 0 := by
    apply no_mode ht hr
    push_cast
    linear_combination (-t-(rate x q:ℂ))*(radial_eq hx sv p) +
      (radial x q:ℂ)*(radial_eq hx su l)
  have ha : u.o.a = 0 := by
    have hn : (1:ℂ)+q ≠ 0 := by norm_cast; positivity
    apply (mul_eq_zero.mp (show (1+(q:ℂ))*u.o.a = 0 by
      linear_combination su.1 - hu)).resolve_left hn
  refine ⟨by rw [sub_eq_zero.mp hu, ha], ?_, ?_, ha, hb, ?_⟩
  · exact (mul_eq_zero.mp (su.2.trans (by rw [hb,mul_zero]))).resolve_left
      (by exact_mod_cast hx.ne')
  · exact (mul_eq_zero.mp (p.1.1.trans (by rw [hv,mul_zero]))).resolve_left dt
  · exact (mul_eq_zero.mp (p.2.1.trans (by rw [hv',sub_self,mul_zero]))).resolve_left dt

def leftWave (q e : ℂ) : Six := ⟨⟨q*e,0,0⟩,⟨-e,0,0⟩⟩
def rightWave (q a b : ℂ) : Six := ⟨⟨0,0,q*a*(q+1)⟩,⟨0,0,-b*(q+1)⟩⟩

theorem waves (x q a b c d e : ℂ) (he : d*e = (q+1)*(q*a^2+b^2)) :
    Modes x q d a b c (leftWave q e) (rightWave q a b) ∧
    Modes x q e a b c (rightWave q a b) (leftWave q e) := by
  simp only [Modes, Modal, leftWave, rightWave]
  refine ⟨⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩,⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩⟩
  all_goals first | ring1 | linear_combination q*he | linear_combination -he

theorem needed (h : Roots r s) {x q : ℝ} (hx : 0 < x)
    (st : Stable r s x q (rate x q)) : 0 ≤ gap x q := by
  by_contra! hneg
  let y := Real.sqrt (-gap x q)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  let t := (y:ℂ)*Complex.I
  have ht : t.im ≠ 0 := by simpa [t] using hy.ne'
  have ht2 : t^2 = (gap x q:ℂ) := by
    have h2 : y^2 = -gap x q := Real.sq_sqrt (by linarith)
    unfold t
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h2, Complex.ofReal_neg]
    ring
  let d := t - (rate x q:ℂ)
  let e := -t - (rate x q:ℂ)
  have he : d*e = ((q:ℂ)+1)*((q:ℂ)*(A x:ℂ)^2+(B x:ℂ)^2) := by
    unfold d e
    unfold gap at ht2
    push_cast at ht2
    linear_combination -ht2
  obtain ⟨p,l⟩ := waves x q (A x) (B x) (C x) d e he
  apply ht
  apply st t (leftWave q e) (rightWave q (A x) (B x))
  · simp [Slice,leftWave]
  · simp [Slice,rightWave]
  · exact (site_iff h hx _ _ _ _).2 p
  · exact (site_iff h hx _ _ _ _).2 l
  · intro hh
    have hn : -e = 0 := hh.1.2.2.2.1
    have hi := congrArg Complex.im (neg_eq_zero.mp hn)
    simp [e] at hi
    exact ht hi

theorem criterion (h : Roots r s) {x q : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q)
    (e : q*x^2*P x = N x) : Stable r s x q (rate x q) ↔ 0 ≤ G x := by
  obtain ⟨hg,hr⟩ := signs hx hu hq e
  refine ⟨fun st => hg.mp (needed h hx st), ?_⟩
  intro ok t u v su sv f g hn
  have p := (site_iff h hx _ _ _ _).mp f
  have l := (site_iff h hx _ _ _ _).mp g
  by_contra ht
  apply hn
  exact ⟨disappear hx hq (hg.mpr ok) (hr ok) ht su sv p l,
    disappear hx hq (hg.mpr ok) (hr ok) (t := -t) (by simpa using ht)
      sv su l (by rw [neg_neg]; exact p)⟩

def Rotates (r s : ℂ) (x q w : ℝ) : Prop :=
  let selfSum := 1/(1-r) + 1/(1-s)
  selfSum/(x:ℂ)^2 + (q:ℂ)/(x:ℂ) *
    (1/((x:ℂ)+1*1) + 1/((x:ℂ)+1*r) + 1/((x:ℂ)+1*s)) = (w:ℂ) ∧
  (q:ℂ)*selfSum + (1/(1+(x:ℂ)*1) + 1/(1+(x:ℂ)*r) + 1/(1+(x:ℂ)*s)) = (w:ℂ)

theorem self_inv (h : Roots r s) : 1/(1-r) = (1-s)/3 := by
  have e : (1-r)*((1-s)/3) = 1 := by linear_combination (h.rs - h.add)/3
  exact (div_eq_iff (left_ne_zero_of_mul_eq_one e)).2 (by rw [mul_comm,e])

theorem rotation (h : Roots r s) {x q w : ℝ} (hx : 0 < x) :
    Rotates r s x q w ↔ q*x^2*P x = N x ∧ w = rate x q := by
  have hd : (1:ℂ)^3+(x:ℂ)^3 ≠ 0 := by norm_cast; positivity
  have hs : 1/(1-r) + 1/(1-s) = 1 := by
    rw [self_inv h, self_inv h.flip]
    linear_combination -h.add/3
  unfold Rotates
  dsimp only
  rw [hs, sumInv h (by rw [add_comm]; exact hd), sumInv h hd]
  simp only [one_pow, mul_one]
  norm_cast
  have hd' := dpos hx
  have e : q/x * (3*x^2/(x^3+1)) = 3*q*x/D x := by
    rw [add_comm (x^3)]
    change q/x * (3*x^2/D x) = _
    field_simp
    ring
  rw [e]
  rw [← compat hx]
  change (1/x^2+3*q*x/D x = w ∧ rate x q = w) ↔ _
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a.trans b.symm,b.symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,rfl⟩

theorem classification (h : Roots r s) {x q w : ℝ} (hx : 0 < x) (hu : x ≤ 1) (hq : 0 < q) :
    Rotates r s x q w ∧ Stable r s x q w ↔
      q*x^2*P x = N x ∧ w = rate x q ∧ 0 ≤ G x := by
  rw [rotation h hx]
  constructor
  · rintro ⟨⟨e,rfl⟩,st⟩
    exact ⟨e,rfl,(criterion h hx hu hq e).mp st⟩
  · rintro ⟨e,rfl,hg⟩
    exact ⟨⟨e,rfl⟩,(criterion h hx hu hq e).mpr hg⟩


theorem small_drop {x y : ℝ} (hx : 0 < x) (h : x < y) (hy : y ≤ 1/5) :
    G y < G x := by
  have hs : 0 < y := hx.trans h
  have small (n : ℕ) : y^(n+1)-x^(n+1) ≤ ((n:ℝ)+1)*(1/5)^n*(y-x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have b := pow_le_pow_left₀ hs.le hy (n+1)
      have h₁ := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h.le)
      have h₂ := mul_le_mul_of_nonneg_left ih hx.le
      have h₃ := mul_le_mul_of_nonneg_right (h.le.trans hy)
        (show 0 ≤ ((n:ℝ)+1)*(1/5)^n*(y-x) from
          mul_nonneg (by positivity) (sub_nonneg.mpr h.le))
      push_cast
      rw [pow_succ y (n+1), pow_succ x (n+1), pow_succ (1/5 : ℝ) n]
      rw [pow_succ (1/5 : ℝ) n] at h₁
      linear_combination h₁ + h₂ + h₃
  have u := small 6
  have v := small 5
  have w := small 3
  have z := small 1
  norm_num at u v w z
  unfold G
  linarith only [h,u,v,w,z,pow_le_pow_left₀ hx.le h.le 5,pow_le_pow_left₀ hx.le h.le 3]

theorem cutoff :
    ∃ a : ℝ, 16385/100000 < a ∧ a < 16386/100000 ∧ G a = 0 ∧
      ∀ x : ℝ, 0 < x → x ≤ 1/5 → (0 ≤ G x ↔ x ≤ a) := by
  have lo : 0 < G (16385/100000) := by norm_num [G]
  have hi : G (16386/100000) < 0 := by norm_num [G]
  have hc : Continuous G := by unfold G; fun_prop
  obtain ⟨a,⟨ha,hb⟩,he⟩ := intermediate_value_Icc' (by norm_num :
    (16385:ℝ)/100000 ≤ 16386/100000) hc.continuousOn ⟨hi.le,lo.le⟩
  refine ⟨a,lt_of_le_of_ne ha ?_,lt_of_le_of_ne hb ?_,he,?_⟩
  · intro eq
    rw [eq, he] at lo
    exact lt_irrefl _ lo
  · intro eq
    rw [← eq, he] at hi
    exact lt_irrefl _ hi
  · intro x hx hu
    rcases lt_trichotomy x a with h|h|h
    · have l := small_drop hx h (by linarith)
      exact iff_of_true (by linarith) h.le
    · simp [h,he]
    · have l := small_drop (by linarith : 0 < a) h hu
      exact iff_of_false (by linarith) (not_le.mpr h)

theorem interval_classification (h : Roots r s) :
    ∃ a : ℝ, 16385/100000 < a ∧ a < 16386/100000 ∧ G a = 0 ∧
      ∀ x q w : ℝ, 0 < x → x ≤ 1 → 0 < q →
      (Rotates r s x q w ∧ Stable r s x q w ↔
       q*x^2*P x = N x ∧ w = rate x q ∧ (x ≤ a ∨ N x < 0)) := by
  obtain ⟨a,ha,hb,he,cut⟩ := cutoff
  refine ⟨a,ha,hb,he,?_⟩
  intro x q w hx hu hq
  rw [classification h hx hu hq]
  by_cases e : q*x^2*P x = N x
  · have iff' : 0 ≤ G x ↔ (x ≤ a ∨ N x < 0) := by
      rcases regions hx hu hq e with ⟨hp,hl⟩ | ⟨hp,hl⟩
      · have hn : 0 < N x := by rw [← e]; positivity
        rw [or_iff_left (not_lt.mpr hn.le)]
        by_cases hs : x ≤ 1/5
        · exact cut x hx hs
        · have hg := signG1 (lt_of_not_ge hs) hl.le
          exact iff_of_false (by linarith) (by linarith)
      · have hn : N x < 0 := by rw [← e]; exact mul_neg_of_pos_of_neg (by positivity) hp
        exact iff_of_true (signG3 hl (by linarith)).le (Or.inr hn)
    rw [iff']
  · simp [e]

#print axioms interval_classification

theorem has_phases : ∃ r s : ℂ, Roots r s := by
  let z := (Real.sqrt 3 : ℂ) * Complex.I
  have e : z^2 = -3 := by
    unfold z
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨(-1+z)/2, (-1-z)/2, ?_,?_,?_,?_⟩
  · ring
  · linear_combination -e/4
  · linear_combination e/4
  · linear_combination e/4

theorem reversal (u : Triple) (t : ℂ) (ht : t ≠ 0) : ev (rev u) t = t^2 * ev u (1/t) := by
  simp only [ev,rev]
  field_simp
  ring

#print axioms has_phases
#print axioms reversal
#print axioms rotation
#print axioms classification
#print axioms interpolate_values
#print axioms reconstruct

end Crowns
