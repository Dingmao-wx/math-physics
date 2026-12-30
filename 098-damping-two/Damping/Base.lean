import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

noncomputable section
namespace Damping
open Complex

def P (t d : ℝ) (x : ℂ) :=
  (x^2 + ↑(2*t-d)*x + 2)*(x^2 + ↑(2*t+d)*x + 3) - 1

def slope (t d : ℝ) (x : ℂ) :=
  (2*x + ↑(2*t-d))*(x^2 + ↑(2*t+d)*x + 3) +
  (x^2 + ↑(2*t-d)*x + 2)*(2*x + ↑(2*t+d))

def Feas (t d : ℝ) := 0 ≤ 2*t-d ∧ 0 ≤ 2*t+d

def Q (m l n : ℝ) (z : ℂ) := z^4 + m*z^2 + l*z + n
def Q' (m l : ℝ) (z : ℂ) := 4*z^3 + 2*m*z + l
def Right (f : ℂ → ℂ) := ∃ z, f z = 0 ∧ 0 < z.re
def Twin (f g : ℂ → ℂ) := ∃ z, f z = 0 ∧ g z = 0
def Axis (f : ℂ → ℂ) := (∃ z, f z = 0) ∧ ∀ z, f z = 0 → z.re = 0

lemma sqrtC (u : ℝ) : ∃ z : ℂ, z^2 = ↑u ∧ 0 ≤ z.re := by
  rcases le_total 0 u with h|h
  · exact ⟨↑(Real.sqrt u), by exact_mod_cast Real.sq_sqrt h, Real.sqrt_nonneg _⟩
  refine ⟨↑(Real.sqrt (-u))*I, ?_, by simp⟩
  rw [mul_pow, sq I, I_mul_I, ← ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr h)]
  simp

lemma resolvent {m l n x : ℝ} (hx : 0 < x)
    (he : x*((x+m)^2-4*n) = l^2) : Right (Q m l n) := by
  let s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hs2 : s^2 = x := Real.sq_sqrt hx.le
  let a := (x+m+l/s)/2
  let b := (x+m-l/s)/2
  have ab : a*b = n := by
    dsimp [a,b]
    field_simp
    rw [← hs2] at he
    rw [← hs2]
    linarith only [he]
  have sum : a+b-s^2 = m := by dsimp [a,b]; rw [hs2]; ring
  have dif : s*(a-b) = l := by dsimp [a,b]; field_simp; ring
  obtain ⟨w,hw,hw'⟩ := sqrtC (s^2-4*a)
  let z : ℂ := ((s : ℂ)+w)/2
  have hz : z^2 - s*z + a = 0 := by
    push_cast at hw
    dsimp [z]
    linear_combination hw / 4
  refine ⟨z, ?_, ?_⟩
  · unfold Q
    rw [← sum, ← dif, ← ab]
    push_cast
    linear_combination (z^2 + s*z + b)*hz
  · have hh : 2*z = (s : ℂ)+w := by dsimp [z]; ring
    have h := congrArg Complex.re hh
    rw [two_mul, add_re, add_re, ofReal_re] at h
    linarith

lemma odd_right {m l n : ℝ} (hl : l ≠ 0) : Right (Q m l n) := by
  let f (x : ℝ) := x*((x+m)^2-4*n)-l^2
  let b := |m|+4*|n|+l^2+2
  have hb : 1 ≤ b := by dsimp [b]; linarith [abs_nonneg m, abs_nonneg n, sq_nonneg l]
  have hu : 1+4*|n|+l^2 ≤ b+m := by dsimp [b]; linarith [neg_abs_le m]
  have hv : b+m ≥ 1 := by linarith [abs_nonneg n, sq_nonneg l]
  have hw : l^2+1 ≤ (b+m)^2-4*n := by
    nlinarith [le_abs_self n, mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ b+m by linarith)]
  have hn : f 0 < 0 := by simp only [f,zero_mul,zero_sub]; exact neg_neg_of_pos (sq_pos_of_ne_zero hl)
  have hp : 0 < f b := by
    dsimp [f]
    have ht : 0 < (b+m)^2-4*n := by linarith [sq_nonneg l]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht.le]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo (show 0 ≤ b by linarith) hc.continuousOn ⟨hn,hp⟩
  exact resolvent hx.1 (sub_eq_zero.mp he)

lemma complex_axis {u : ℝ} {z : ℂ} (hu : 0 ≤ u) (h : z^2 + u = 0) : z.re = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq] at hr hi
  by_contra hn
  have hi' : z.im = 0 := (mul_eq_zero.mp (show z.re*z.im = 0 by linarith)).resolve_left hn
  rw [hi'] at hr
  nlinarith [sq_pos_of_ne_zero hn]



lemma even_bad {m n : ℝ} (hm : 0 < m) (h : ¬ (0 ≤ n ∧ 0 ≤ m^2-4*n)) :
    Right (Q m 0 n) := by
  by_cases hn : n < 0
  · let u := Real.sqrt (m^2-4*n)
    have hu : u^2 = m^2-4*n := Real.sq_sqrt (by nlinarith)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have hx : 0 < (u-m)/2 := by nlinarith
    let x := Real.sqrt ((u-m)/2)
    have he : x^2 = (u-m)/2 := Real.sq_sqrt hx.le
    refine ⟨↑x, ?_, Real.sqrt_pos.mpr hx⟩
    have eq : x^4 + m*x^2 + n = 0 := by rw [show x^4 = (x^2)^2 by ring, he]; linarith
    simpa [Q] using congrArg (fun r : ℝ => (r : ℂ)) eq
  have hd : m^2-4*n < 0 := lt_of_not_ge fun hh => h ⟨le_of_not_gt hn,hh⟩
  have hs := Real.sq_sqrt (le_of_not_gt hn)
  apply resolvent (x := 2*Real.sqrt n-m)
  · nlinarith [Real.sqrt_nonneg n]
  · rw [sub_add_cancel, mul_pow, hs]; ring

lemma even_good {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hd : 0 ≤ m^2-4*n) :
    Axis (Q m 0 n) ∧ (Twin (Q m 0 n) (Q' m 0) ↔ n = 0 ∨ m^2-4*n = 0) := by
  let u := Real.sqrt (m^2-4*n)
  have hu : u^2 = m^2-4*n := Real.sq_sqrt hd
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  let a := (m-u)/2
  let b := (m+u)/2
  have ha : 0 ≤ a := by dsimp [a]; nlinarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a+b = m := by dsimp [a,b]; ring
  have hp : a*b = n := by dsimp [a,b]; linarith
  have fac (z : ℂ) : Q m 0 n z = (z^2+a)*(z^2+b) := by
    unfold Q
    rw [← hab, ← hp]
    push_cast
    ring
  obtain ⟨z,hz,_⟩ := sqrtC (-a)
  rw [ofReal_neg] at hz
  have hz' : Q m 0 n z = 0 := by rw [fac,hz]; ring
  refine ⟨⟨⟨z,hz'⟩,?_⟩, ?_⟩
  · intro w hw
    rw [fac, mul_eq_zero] at hw
    exact hw.elim (complex_axis ha) (complex_axis hb)
  constructor
  · rintro ⟨w,hw,hs⟩
    have he : w*(2*w^2+m) = 0 := by unfold Q' at hs; rw [ofReal_zero] at hs; linear_combination hs / 2
    rcases mul_eq_zero.mp he with h|h
    · left; simpa [Q,h] using hw
    · right
      apply Complex.ofReal_eq_zero.mp
      unfold Q at hw
      rw [ofReal_zero] at hw
      push_cast
      linear_combination (2*w^2+m)*h - 4*hw
  · rintro (h|h)
    · exact ⟨0,by simp [Q,h],by simp [Q']⟩
    refine ⟨z,hz',?_⟩
    have he : 2*a = m := by dsimp [a,u]; rw [h,Real.sqrt_zero]; ring
    unfold Q'
    rw [← he, ofReal_zero]
    push_cast
    linear_combination 4*z*hz

def A : ℝ := (5+2*Real.sqrt 5)/20
def B : ℝ := (5-Real.sqrt 5)/2
def H : ℝ := 3/2
def Low (t d : ℝ) := (d = 0 ∧ t^2 ≤ B) ∨ (d*t = 1/2 ∧ A ≤ t^2)
def Hit (t d : ℝ) := (d = 0 ∧ t^2 = B) ∨ (d*t = 1/2 ∧ (t^2 = A ∨ t^2 = H))
def M (t d : ℝ) := 5-2*t^2-d^2
def L (t d : ℝ) := d*(2*d*t-1)
def N (t d : ℝ) := (5/2-t^2)^2-1-(1/2-d*t)^2

lemma bounds : 1/4 < A ∧ A < 1 ∧ 1 < B ∧ B < H := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg (5:ℝ)
  unfold A B H
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

lemma centered (t d : ℝ) :
    (fun z => P t d (z-t)) = Q (M t d) (L t d) (N t d) ∧
    (fun z => slope t d (z-t)) = Q' (M t d) (L t d) := by
  constructor <;> funext z <;> simp only [P,slope,Q,Q',M,L,N] <;> push_cast <;> ring

lemma low_params {t d : ℝ} (ht : 0 ≤ t) (hf : Feas t d) (hu : t^2 ≤ H) (hl : L t d = 0) :
    0 < M t d ∧
    ((0 ≤ N t d ∧ 0 ≤ M t d ^ 2 - 4*N t d) ↔ Low t d) ∧
    ((N t d = 0 ∨ M t d ^ 2 - 4*N t d = 0) ↔ Hit t d) := by
  unfold H at hu
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hsp := Real.sqrt_nonneg (5:ℝ)
  unfold L at hl
  rcases mul_eq_zero.mp hl with h|h
  · subst d
    have hn : N t 0 = (B-t^2)*((5+Real.sqrt 5)/2-t^2) := by
      unfold N B
      linarith only [hs]
    have hd : M t 0 ^ 2 - 4*N t 0 = 5 := by unfold M N; ring
    have hp : 0 < (5+Real.sqrt 5)/2-t^2 := by linarith
    have hi : (0:ℝ)*t ≠ 1/2 := by norm_num
    rw [hd,hn,mul_nonneg_iff_of_pos_right hp, mul_eq_zero]
    refine ⟨by unfold M; linarith, ?_, ?_⟩
    · simp [Low,hi,sub_nonneg]
    · simp [Hit,hi,hp.ne',sub_eq_zero,eq_comm]
  have he : d*t = 1/2 := by linarith
  have hd0 : d ≠ 0 := by intro hz; rw [hz] at he; norm_num at he
  have ht0 : 0 < t := lt_of_le_of_ne ht (by intro hz; rw [← hz] at he; norm_num at he)
  have hq : 1/4 ≤ t^2 := by nlinarith [mul_nonneg hf.1 ht]
  have hd : d ≤ 1 := le_of_mul_le_mul_right (by nlinarith : d*t ≤ 1*t) ht0
  have hd' : 0 ≤ d := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ d*t) ht0
  have hn : N t d = (H-t^2)*(7/2-t^2) := by unfold N H; rw [he]; ring
  have hp : 0 < 7/2-t^2 := by linarith
  have hnn : 0 ≤ N t d := by rw [hn]; exact mul_nonneg (sub_nonneg.mpr hu) hp.le
  have hzero : N t d = 0 ↔ t^2 = H := by rw [hn,mul_eq_zero,sub_eq_zero]; simp [hp.ne',eq_comm]
  have hscl : 16*t^4*(M t d ^ 2 - 4*N t d) =
      (t^2-A)*(80*t^2-20+8*Real.sqrt 5) := by
    unfold M N A
    rw [he]
    linear_combination (16*(d*t+1/2)*(d^2*t^2+1/4) -
      32*t^2*(5-2*t^2)*(d*t+1/2))*he + 4/5*hs
  have hpos : 0 < 16*t^4 := by positivity
  have hpos' : 0 < 80*t^2-20+8*Real.sqrt 5 := by nlinarith
  refine ⟨by unfold M; nlinarith, ?_, ?_⟩
  · rw [and_iff_right hnn, ← mul_nonneg_iff_of_pos_left hpos, hscl,mul_nonneg_iff_of_pos_right hpos']
    simp [Low,hd0,he,hnn,sub_nonneg]
  · rw [hzero, ← mul_eq_zero_iff_left hpos.ne', hscl, mul_eq_zero, sub_eq_zero]
    simp [Hit,hd0,he,hpos'.ne',or_comm]

lemma low_case {t d : ℝ} (ht : 0 ≤ t) (hf : Feas t d) (hu : t^2 ≤ H) :
    (Low t d ∧ Axis (fun z => P t d (z-t)) ∧
      (Twin (fun z => P t d (z-t)) (fun z => slope t d (z-t)) ↔ Hit t d)) ∨
    (¬Low t d ∧ Right (fun z => P t d (z-t))) := by
  rw [(centered t d).1,(centered t d).2]
  by_cases h : L t d = 0
  · rw [h]
    obtain ⟨hm,he,hr⟩ := low_params ht hf hu h
    by_cases ho : Low t d
    · obtain ⟨hn,hd⟩ := he.mpr ho
      obtain ⟨ha,hb⟩ := even_good hm hn hd
      exact Or.inl ⟨ho,ha,hb.trans hr⟩
    exact Or.inr ⟨ho,even_bad hm (mt he.mp ho)⟩
  refine Or.inr ⟨?_,odd_right h⟩
  rintro (⟨hd,_⟩|⟨hd,_⟩) <;> apply h <;> unfold L
  · rw [hd,zero_mul]
  · linear_combination 2*d*hd

end Damping
