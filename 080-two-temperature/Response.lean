import Curvature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! Reduction of the original response to a rational function of a cosh. -/
noncomputable section
open Real Set
namespace TwoTemp

def F (q b h m : ℝ) := q * tanh (b*m) +
  (1-q)*(tanh (2*b*(m+h)) + tanh (2*b*(m-h)))/2 - m

theorem negF (q b h m : ℝ) : F q b h (-m) = -F q b h m := by
  unfold F
  rw [show -m+h = -(m-h) by ring, show -m-h = -(m+h) by ring]
  simp only [mul_neg, tanh_neg]
  ring

theorem zeroF (q b h : ℝ) : F q b h 0 = 0 := by
  have H := negF q b h 0
  rw [neg_zero] at H
  linarith

lemma dtanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  rw [show tanh = fun y => sinh y / cosh y from funext tanh_eq_sinh_div_cosh]
  convert (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne' using 1
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq]

lemma paired (t s : ℝ) :
    (1 / cosh (t+s)^2 + 1 / cosh (t-s)^2) / 2 =
      ((1+2*sinh s^2)*cosh t^2-sinh s^2) / (cosh t^2+sinh s^2)^2 := by
  have hp : cosh (t+s)*cosh (t-s) = cosh t^2+sinh s^2 := by
    rw [cosh_add, cosh_sub, ← sq_sub_sq, mul_pow, mul_pow, cosh_sq s, sinh_sq t]
    ring
  have hn : cosh (t+s)^2 + cosh (t-s)^2 =
      2*((1+2*sinh s^2)*cosh t^2-sinh s^2) := by
    rw [cosh_add, cosh_sub, add_sq, sub_sq, mul_pow, mul_pow, cosh_sq s, sinh_sq t]
    ring
  rw [← hp, one_div_add_one_div (pow_ne_zero 2 (cosh_pos (t+s)).ne')
    (pow_ne_zero 2 (cosh_pos (t-s)).ne'), hn, mul_pow]
  ring

lemma central (t : ℝ) : 1 / cosh t^2 = 2 / (cosh (2*t)+1) := by
  rw [cosh_two_mul, sinh_sq, show cosh t^2 + (cosh t^2 - 1) + 1 = 2*cosh t^2 by ring]
  rw [← mul_div_mul_left (1 : ℝ) (cosh t^2) (by norm_num : (2:ℝ) ≠ 0), mul_one]

def slope (q b h m : ℝ) :=
  profile (sinh (2*b*h)^2) (2*b*q) (2*b*(1-q)) (cosh (2*b*m))

theorem derivF (q b h m : ℝ) : HasDerivAt (F q b h) (slope q b h m) m := by
  have d := hasDerivAt_id' m
  have e := (dtanh (b*m)).comp m (d.const_mul b)
  have p := (dtanh (2*b*(m+h))).comp m ((d.add_const h).const_mul (2*b))
  have n := (dtanh (2*b*(m-h))).comp m ((d.sub_const h).const_mul (2*b))
  convert ((e.const_mul q).add (((p.add n).const_mul (1-q)).div_const 2)).sub d using 1
  unfold slope profile
  rw [mul_add (2*b), mul_sub (2*b) m h, central, ← mul_assoc 2 b m,
      mul_div_assoc (2*b*(1-q)), ← paired (2*b*m) (2*b*h)]
  ring

lemma gap {q b h s t : ℝ} (hst : s < t) (hs : F q b h s = 0) (ht : F q b h t = 0) :
    ∃ x ∈ Ioo s t, slope q b h x = 0 :=
  exists_hasDerivAt_eq_zero hst
    (fun z _ => (derivF q b h z).continuousAt.continuousWithinAt)
    (hs.trans ht.symm) (fun z _ => derivF q b h z)

theorem noFour {q b h i j k l : ℝ} (hi : 0 < i) (ij : i < j) (jk : j < k) (kl : k < l)
    (fi : F q b h i = 0) (fj : F q b h j = 0)
    (fk : F q b h k = 0) (fl : F q b h l = 0) : False := by
  by_cases hb : b = 0
  · subst b
    simp [F] at fi
    exact hi.ne' fi
  obtain ⟨s,hs,fs⟩ := gap hi (zeroF q b h) fi
  obtain ⟨t,ht,ft⟩ := gap ij fi fj
  obtain ⟨u,hu,fu⟩ := gap jk fj fk
  obtain ⟨v,hv,fv⟩ := gap kl fk fl
  have inc : ∀ {x y : ℝ}, 0 < x → x < y → cosh (2*b*x) < cosh (2*b*y) := by
    intro x y hx hy
    rw [cosh_lt_cosh, abs_mul (2*b) x, abs_mul (2*b) y, abs_of_pos hx, abs_of_pos (hx.trans hy)]
    exact mul_lt_mul_of_pos_left hy (abs_pos.mpr (mul_ne_zero (by norm_num) hb))
  have nz : 2*b*q + 2*b*(1-q) ≠ 0 := by
    rw [show 2*b*q + 2*b*(1-q) = 2*b by ring]
    exact mul_ne_zero (by norm_num) hb
  exact noFourProfile (sq_nonneg (sinh (2*b*h))) nz (cosh_pos (2*b*s))
    (inc hs.1 (hs.2.trans ht.1)) (inc (hi.trans ht.1) (ht.2.trans hu.1))
    (inc ((hi.trans ij).trans hu.1) (hu.2.trans hv.1)) fs ft fu fv

end TwoTemp
