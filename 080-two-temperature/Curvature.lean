import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rational three-zero bound, independent of the hyperbolic substitution. -/
noncomputable section
open Set
namespace TwoTemp

def profile (a u v x : ℝ) :=
  u / (x+1) + v * ((1+2*a)*x^2-a) / (x^2+a)^2 - 1

def H (a x : ℝ) := (x^2+a)^3 / (x*(x+1)^2)

def J (a x : ℝ) := (x^2+a)^2 * (6*x^2*(x+1)-(3*x+1)*(x^2+a)) /
  (x^3*(x+1)^3)

def K (a x : ℝ) := 3*(x^2+a) / (2*x^5*(x+1)^4) *
  ((4*x^2*(x+1)-(3*x+1)*(x^2+a))^2 + (x+1)^2*(x^2+a)^2)

def B (a u v x : ℝ) := 2*v*(a*(3+2*a)-(1+2*a)*x^2) - u*H a x

def C (a u v x : ℝ) := -4*v*(1+2*a) - u*J a x

variable {a u v x : ℝ}

theorem derivH (a : ℝ) (hx : 0 < x) : HasDerivAt (H a) (x * J a x) x := by
  have t := hasDerivAt_id' x
  have d := (t.pow 2).add_const a
  have h := (d.pow 3).div (t.mul ((t.add_const 1).pow 2))
    (show x*(x+1)^2 ≠ 0 by positivity)
  convert h using 1
  unfold J
  dsimp
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem derivJ (a : ℝ) (hx : 0 < x) : HasDerivAt (J a) (x * K a x) x := by
  have t := hasDerivAt_id' x
  have d := (t.pow 2).add_const a
  have r := (((t.pow 2).const_mul 6).mul (t.add_const 1)).sub
    (((t.const_mul 3).add_const 1).mul d)
  have h := ((d.pow 2).mul r).div ((t.pow 3).mul ((t.add_const 1).pow 3))
    (show x^3*(x+1)^3 ≠ 0 by positivity)
  convert h using 1
  unfold K
  dsimp
  generalize x^2+a = w
  field_simp
  ring

theorem derivB (a u v : ℝ) (hx : 0 < x) : HasDerivAt (B a u v) (x * C a u v x) x := by
  have t := hasDerivAt_id' x
  have h := ((((t.pow 2).const_mul (1+2*a)).const_sub (a*(3+2*a))).const_mul
    (2*v)).sub ((derivH a hx).const_mul u)
  convert h using 1
  unfold C
  dsimp
  ring

theorem derivC (a u v : ℝ) (hx : 0 < x) :
    HasDerivAt (C a u v) (-(u*(x*K a x))) x := by
  convert ((derivJ a hx).const_mul u).const_sub (-4*v*(1+2*a)) using 1

set_option maxHeartbeats 600000 in
theorem derivProfile (ha : 0 ≤ a) (u v : ℝ) (hx : 0 < x) :
    HasDerivAt (profile a u v) (x/(x^2+a)^3 * B a u v x) x := by
  have t := hasDerivAt_id' x
  have d := (t.pow 2).add_const a
  have n := (((t.pow 2).const_mul (1+2*a)).sub_const a).const_mul v
  have h := (((hasDerivAt_const x u).div (t.add_const 1)
    (show x+1 ≠ 0 by positivity)).add (n.div (d.pow 2)
      (show (x^2+a)^2 ≠ 0 by positivity))).sub_const 1
  convert h using 1
  unfold B H
  dsimp
  have hd : 0 < x^2+a := by positivity
  field_simp
  ring

lemma between {f g : ℝ → ℝ} (hg : ∀ z, 0 < z → HasDerivAt f (g z) z)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (fs : f s = 0) (ft : f t = 0) :
    ∃ z ∈ Ioo s t, g z = 0 :=
  exists_hasDerivAt_eq_zero hst
    (fun z hz => (hg z (hs.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fs.trans ft.symm) (fun z hz => hg z (hs.trans hz.1))

lemma profileGap (ha : 0 ≤ a) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (fs : profile a u v s = 0) (ft : profile a u v t = 0) :
    ∃ z ∈ Ioo s t, B a u v z = 0 := by
  obtain ⟨z,hz,he⟩ := between (g := fun y => y/(y^2+a)^3 * B a u v y)
    (fun _ => derivProfile ha u v) hs hst fs ft
  have hp := hs.trans hz.1
  exact ⟨z,hz,(mul_eq_zero.mp he).resolve_left (by positivity)⟩

lemma bGap {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (fs : B a u v s = 0) (ft : B a u v t = 0) :
    ∃ z ∈ Ioo s t, C a u v z = 0 := by
  obtain ⟨z,hz,he⟩ := between (g := fun y => y * C a u v y)
    (fun _ => derivB a u v) hs hst fs ft
  exact ⟨z,hz,(mul_eq_zero.mp he).resolve_left (hs.trans hz.1).ne'⟩

theorem noFourProfile (ha : 0 ≤ a) (huv : u+v ≠ 0) {p q r s : ℝ}
    (hp : 0 < p) (pq : p < q) (qr : q < r) (rs : r < s)
    (fp : profile a u v p = 0) (fq : profile a u v q = 0)
    (fr : profile a u v r = 0) (fs : profile a u v s = 0) : False := by
  obtain ⟨i,hi,fi⟩ := profileGap ha hp pq fp fq
  obtain ⟨j,hj,fj⟩ := profileGap ha (hp.trans pq) qr fq fr
  obtain ⟨k,hk,fk⟩ := profileGap ha ((hp.trans pq).trans qr) rs fr fs
  have ip := hp.trans hi.1
  have ij := hi.2.trans hj.1
  obtain ⟨l,hl,fl⟩ := bGap ip ij fi fj
  by_cases hu : u = 0
  · subst u
    rw [zero_add] at huv
    simp only [C, zero_mul, sub_zero] at fl
    exact mul_ne_zero (mul_ne_zero (by norm_num) huv) (by positivity) fl
  obtain ⟨m,hm,fm⟩ := bGap (ip.trans ij) (hj.2.trans hk.1) fj fk
  obtain ⟨n,hn,fn⟩ := between (g := fun y => -(u*(y*K a y)))
    (fun _ => derivC a u v) (ip.trans hl.1) (hl.2.trans hm.1) fl fm
  have np := (ip.trans hl.1).trans hn.1
  have kp : 0 < K a n := by unfold K; positivity
  exact (neg_ne_zero.mpr (mul_ne_zero hu (mul_pos np kp).ne')) fn

end TwoTemp
