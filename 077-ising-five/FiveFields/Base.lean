import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Deriv

-- Batch



noncomputable section
open Real Set
namespace Five

def D (x : ℝ) := 1 - tanh x ^ 2
def phi (x : ℝ) := tanh x * D x
def sum5 (f : ℝ → ℝ) (a x : ℝ) :=
  f (x - 2*a) + f (x - a) + f x + f (x + a) + f (x + 2*a)
def S := sum5 tanh
def G := sum5 D
def J := sum5 phi
def K (a x : ℝ) := x * G a x - S a x
def R (a x : ℝ) := S a x / x
def residual (a c x : ℝ) := S a x - c*x

lemma D_eq (x : ℝ) : D x = 1 / cosh x ^ 2 := by
  have h := (cosh_pos x).ne'
  rw [D, tanh_eq_sinh_div_cosh, div_pow]
  field_simp


lemma D_pos (x : ℝ) : 0 < D x := by
  rw [D_eq]
  positivity

lemma dT (x : ℝ) : HasDerivAt tanh (D x) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [show (cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2 = D x by
    rw [D_eq, ← sq, ← sq, cosh_sq_sub_sinh_sq]] at h
  rw [show tanh = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
  exact h

lemma dD (x : ℝ) : HasDerivAt D (-2 * phi x) x := by
  convert ((dT x).pow 2).const_sub (1 : ℝ) using 1
  simp [phi]; ring

lemma dsum (f g : ℝ → ℝ) (h : ∀ x, HasDerivAt f (g x) x) (a x : ℝ) :
    HasDerivAt (sum5 f a) (sum5 g a x) x := by
  have l (s : ℝ) : HasDerivAt (fun t => f (t-s)) (g (x-s)) x := by
    simpa only [mul_one, Function.comp_def] using
      (h (x-s)).comp x ((hasDerivAt_id' x).sub_const s)
  have r (s : ℝ) : HasDerivAt (fun t => f (t+s)) (g (x+s)) x := by
    simpa only [mul_one, Function.comp_def] using
      (h (x+s)).comp x ((hasDerivAt_id' x).add_const s)
  exact ((((l (2*a)).add (l a)).add (h x)).add (r a)).add (r (2*a))

lemma dS (a x : ℝ) : HasDerivAt (S a) (G a x) x := dsum _ _ dT a x

lemma dG (a x : ℝ) : HasDerivAt (G a) (-2 * J a x) x := by
  convert dsum _ _ dD a x using 1
  unfold J sum5
  ring

lemma dK (a x : ℝ) : HasDerivAt (K a) (-2*x*J a x) x := by
  convert ((hasDerivAt_id' x).mul (dG a x)).sub (dS a x) using 1
  ring

lemma dR (a x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (R a) (K a x / x^2) x := by
  convert (dS a x).div (hasDerivAt_id' x) hx using 1
  unfold K
  ring

lemma dresidual (a c x : ℝ) : HasDerivAt (residual a c) (G a x - c) x := by
  simpa only [mul_one] using (dS a x).sub ((hasDerivAt_id' x).const_mul c)

lemma S_zero (a : ℝ) : S a 0 = 0 := by
  simp [S, sum5, tanh_neg]

lemma K_zero (a : ℝ) : K a 0 = 0 := by simp [K, S_zero]

lemma S_odd (a x : ℝ) : S a (-x) = - S a x := by
  unfold S sum5
  simp only [show -x - 2*a = -(x + 2*a) by ring, show -x - a = -(x + a) by ring,
    show -x + a = -(x - a) by ring, show -x + 2*a = -(x - 2*a) by ring, tanh_neg]
  ring

lemma shift (a x : ℝ) : S a (x+a) = S a x + (tanh (x+3*a) - tanh (x-2*a)) := by
  unfold S sum5
  rw [show x+a-2*a = x-a by ring, add_sub_cancel_right,
    show x+a+a = x+2*a by ring, show x+a+2*a = x+3*a by ring]
  ring

lemma res_iff {a c x : ℝ} (hx : 0 < x) :
    residual a c x = 0 ↔ R a x = c := by
  rw [residual, sub_eq_zero, R, div_eq_iff hx.ne']

lemma g_rolle {a c x y : ℝ} (h : x < y)
    (hx : residual a c x = 0) (hy : residual a c y = 0) :
    ∃ z ∈ Ioo x y, G a z = c := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_zero h
    (show Continuous (residual a c) from continuous_iff_continuousAt.mpr fun t => (dresidual a c t).continuousAt).continuousOn
    (hx.trans hy.symm) (fun t _ => dresidual a c t)
  exact ⟨z,hz,sub_eq_zero.mp he⟩

end Five



end
noncomputable section
open Real Set Polynomial
namespace Five

lemma D_double (x : ℝ) : D x = 2 / (1 + cosh (2*x)) := by
  rw [D_eq, cosh_two_mul,
    show 1 + (cosh x ^ 2 + sinh x ^ 2) = 2 * cosh x ^ 2 by
      linarith [cosh_sq_sub_sinh_sq x]]
  have h := (cosh_pos x).ne'
  field_simp

lemma pair (x y : ℝ) : D (x-y) + D (x+y) =
    4 * (1 + cosh (2*x) * cosh (2*y)) / (cosh (2*x) + cosh (2*y))^2 := by
  rw [D_double, D_double]
  have h : (1 + cosh (2*(x-y))) * (1 + cosh (2*(x+y))) =
      (cosh (2*x) + cosh (2*y))^2 := by
    rw [mul_sub, mul_add 2 x y, cosh_sub, cosh_add]
    have e : (sinh (2*x) * sinh (2*y))^2 =
        (cosh (2*x)^2 - 1) * (cosh (2*y)^2 - 1) := by
      rw [mul_pow, show sinh (2*x)^2 = cosh (2*x)^2 - 1 by
        linarith [cosh_sq_sub_sinh_sq (2*x)],
        show sinh (2*y)^2 = cosh (2*y)^2 - 1 by linarith [cosh_sq_sub_sinh_sq (2*y)]]
    linear_combination -e
  rw [← h, div_add_div _ _ (by positivity) (by positivity)]
  congr 1
  rw [mul_sub, mul_add 2 x y, cosh_sub, cosh_add]
  ring

def P (u v c : ℝ) : ℝ[X] :=
    C c * (X+1) * (X+C u)^2 * (X+C v)^2 -
    (C 2 * (X+C u)^2 * (X+C v)^2 +
      C 4 * (1 + X*C u) * (X+1) * (X+C v)^2 +
      C 4 * (1 + X*C v) * (X+1) * (X+C u)^2)

lemma degree_P (u v c : ℝ) : (P u v c).natDegree ≤ 5 := by
  unfold P
  compute_degree!

lemma P_ne (u v c : ℝ) (hc : c ≠ 0) : P u v c ≠ 0 := by
  have e : (P u v c).coeff 5 = c := by
    unfold P
    compute_degree!
  intro h
  rw [h, coeff_zero] at e
  exact hc e.symm

lemma toRoot {a c x : ℝ} (he : G a x = c) :
    (P (cosh (2*a)) (cosh (2*(2*a))) c).IsRoot (cosh (2*x)) := by
  have eq : D x + (D (x-a) + D (x+a)) + (D (x-2*a) + D (x+2*a)) = c := by
    unfold G sum5 at he
    linarith
  rw [pair, pair, D_double] at eq
  have h1 : 0 < 1 + cosh (2*x) := by positivity
  have h2 : 0 < cosh (2*x) + cosh (2*a) := by positivity
  have h3 : 0 < cosh (2*x) + cosh (2*(2*a)) := by positivity
  rw [IsRoot.def]
  simp only [P, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one]
  rw [← eq]
  field_simp
  ring

lemma noSix {a c x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (hc : c ≠ 0) (h₀ : 0 < x₁)
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) (h₄ : x₄ < x₅) (h₅ : x₅ < x₆)
    (e₁ : G a x₁ = c) (e₂ : G a x₂ = c) (e₃ : G a x₃ = c)
    (e₄ : G a x₄ = c) (e₅ : G a x₅ = c) (e₆ : G a x₆ = c) : False := by
  classical
  let p := P (cosh (2*a)) (cosh (2*(2*a))) c
  let f := fun x : ℝ => cosh (2*x)
  have hm : ∀ {x : ℝ}, G a x = c → f x ∈ p.roots.toFinset := by
    intro x e
    exact Multiset.mem_toFinset.mpr ((mem_roots (P_ne _ _ _ hc)).mpr (toRoot e))
  have fs : StrictMonoOn f (Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    exact cosh_strictMonoOn (show 0 ≤ 2*x by linarith)
      (show 0 ≤ 2*y by linarith) (by linarith)
  have a₁ := fs h₀ (h₀.trans h₁) h₁
  have a₂ := fs (h₀.trans h₁) (by change 0 < x₃; linarith) h₂
  have a₃ := fs (by change 0 < x₃; linarith) (by change 0 < x₄; linarith) h₃
  have a₄ := fs (by change 0 < x₄; linarith) (by change 0 < x₅; linarith) h₄
  have a₅ := fs (by change 0 < x₅; linarith) (by change 0 < x₆; linarith) h₅
  let t : Finset ℝ := {f x₁,f x₂,f x₃,f x₄,f x₅,f x₆}
  have sub : t ⊆ p.roots.toFinset := by
    simp only [t, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hm e₁,hm e₂,hm e₃,hm e₄,hm e₅,hm e₆⟩
  have ht : t.card = 6 := by
    unfold t
    have neq : f x₁ ≠ f x₂ ∧ f x₁ ≠ f x₃ ∧ f x₁ ≠ f x₄ ∧ f x₁ ≠ f x₅ ∧ f x₁ ≠ f x₆ ∧
        f x₂ ≠ f x₃ ∧ f x₂ ≠ f x₄ ∧ f x₂ ≠ f x₅ ∧ f x₂ ≠ f x₆ ∧
        f x₃ ≠ f x₄ ∧ f x₃ ≠ f x₅ ∧ f x₃ ≠ f x₆ ∧ f x₄ ≠ f x₅ ∧ f x₄ ≠ f x₆ ∧ f x₅ ≠ f x₆ := by
      repeat' first | apply And.intro | linarith only [a₁,a₂,a₃,a₄,a₅]
    obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉,b₁₀,b₁₁,b₁₂,b₁₃,b₁₄,b₁₅⟩ := neq
    simp [b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉,b₁₀,b₁₁,b₁₂,b₁₃,b₁₄,b₁₅]
  have hh := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans (degree_P _ _ _)))
  rw [ht] at hh
  exact (by decide : ¬ (6 : ℕ) ≤ 5) hh

end Five



namespace Five
open Real Set
noncomputable section

def hasFive (a c : ℝ) : Prop :=
  ∃ x₁ x₂ x₃ x₄ x₅ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄ ∧ x₄ < x₅ ∧
    residual a c x₁ = 0 ∧ residual a c x₂ = 0 ∧ residual a c x₃ = 0 ∧
    residual a c x₄ = 0 ∧ residual a c x₅ = 0

theorem bound {a c x₁ x₂ x₃ x₄ x₅ x₆ : ℝ} (hc : c ≠ 0) (h₀ : 0 < x₁)
    (h₁ : x₁ < x₂) (h₂ : x₂ < x₃) (h₃ : x₃ < x₄) (h₄ : x₄ < x₅) (h₅ : x₅ < x₆)
    (e₁ : residual a c x₁ = 0) (e₂ : residual a c x₂ = 0) (e₃ : residual a c x₃ = 0)
    (e₄ : residual a c x₄ = 0) (e₅ : residual a c x₅ = 0) (e₆ : residual a c x₆ = 0) :
    False := by
  have z : residual a c 0 = 0 := by simp [residual, S_zero]
  obtain ⟨y₁,⟨p₁,q₁⟩,f₁⟩ := g_rolle h₀ z e₁
  obtain ⟨y₂,⟨p₂,q₂⟩,f₂⟩ := g_rolle h₁ e₁ e₂
  obtain ⟨y₃,⟨p₃,q₃⟩,f₃⟩ := g_rolle h₂ e₂ e₃
  obtain ⟨y₄,⟨p₄,q₄⟩,f₄⟩ := g_rolle h₃ e₃ e₄
  obtain ⟨y₅,⟨p₅,q₅⟩,f₅⟩ := g_rolle h₄ e₄ e₅
  obtain ⟨y₆,⟨p₆,_⟩,f₆⟩ := g_rolle h₅ e₅ e₆
  exact noSix hc p₁ (q₁.trans p₂) (q₂.trans p₃) (q₃.trans p₄)
    (q₄.trans p₅) (q₅.trans p₆) f₁ f₂ f₃ f₄ f₅ f₆

lemma betweenZeros {a c x y : ℝ} (hx : 0 < x) (h : x < y)
    (e : residual a c x = 0) (f : residual a c y = 0) :
    ∃ z ∈ Ioo x y, K a z = 0 := by
  have hh : ContinuousOn (R a) (Icc x y) :=
    fun z hz => (dR a z (hx.trans_le hz.1).ne').continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero (f' := fun z => K a z / z^2)
    h hh (((res_iff hx).mp e).trans ((res_iff (hx.trans h)).mp f).symm)
    (fun t ht => dR a t (hx.trans ht.1).ne')
  exact ⟨z,hz,(div_eq_zero_iff.mp hz').resolve_right (pow_ne_zero _ (hx.trans hz.1).ne')⟩

lemma betweenK {a x y : ℝ} (hx : 0 ≤ x) (h : x < y)
    (e : K a x = 0) (f : K a y = 0) : ∃ z ∈ Ioo x y, J a z = 0 := by
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_zero h
    (show Continuous (K a) from continuous_iff_continuousAt.mpr fun t => (dK a t).continuousAt).continuousOn
    (e.trans f.symm) (fun t _ => dK a t)
  exact ⟨z,hz,(mul_eq_zero.mp hz').resolve_left
    (mul_ne_zero (by norm_num) (hx.trans_lt hz.1).ne')⟩

theorem necessary {a c : ℝ} (h : hasFive a c) :
    ∃ u v w z : ℝ, 0 < u ∧ u < v ∧ v < w ∧ w < z ∧
      J a u = 0 ∧ J a v = 0 ∧ J a w = 0 ∧ J a z = 0 := by
  obtain ⟨x,y,z,t,r,hx,hy,hz,ht,hr,e,f,g,l,m⟩ := h
  obtain ⟨p,⟨p₁,p₂⟩,hp⟩ := betweenZeros hx hy e f
  obtain ⟨q,⟨q₁,q₂⟩,hq⟩ := betweenZeros (hx.trans hy) hz f g
  obtain ⟨s,⟨s₁,s₂⟩,hs⟩ := betweenZeros ((hx.trans hy).trans hz) ht g l
  obtain ⟨v,⟨v₁,_⟩,hv⟩ := betweenZeros (((hx.trans hy).trans hz).trans ht) hr l m
  obtain ⟨i,⟨i₁,i₂⟩,hi⟩ := betweenK (le_refl 0) (hx.trans p₁) (K_zero a) hp
  obtain ⟨j,⟨j₁,j₂⟩,hj⟩ := betweenK (hx.trans p₁).le (p₂.trans q₁) hp hq
  obtain ⟨k,⟨k₁,k₂⟩,hk⟩ := betweenK (by linarith) (q₂.trans s₁) hq hs
  obtain ⟨n,⟨n₁,_⟩,hn⟩ := betweenK (by linarith) (s₂.trans v₁) hs hv
  exact ⟨i,j,k,n,i₁,i₂.trans j₁,j₂.trans k₁,k₂.trans n₁,hi,hj,hk,hn⟩

end
end Five




end

-- Signs

open Real Set
noncomputable section
namespace Five

def turns (a c : ℝ) : Prop :=
  ∃ p q r s t : ℝ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
    0 < residual a c p ∧ residual a c q < 0 ∧ 0 < residual a c r ∧
    residual a c s < 0 ∧ 0 < residual a c t

lemma smallT (x : ℝ) : tanh x < 1 := by
  have e := D_pos x
  unfold D at e
  nlinarith [sq_nonneg (tanh x - 1)]

lemma tail {a c : ℝ} (hc : 0 < c) (x : ℝ) :
    ∃ y, x < y ∧ residual a c y < 0 := by
  let y := max x (5/c) + 1
  have h : 5/c < y := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have e := (div_lt_iff₀ hc).mp h
  refine ⟨y,lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),?_⟩
  unfold residual S sum5
  linarith [smallT (y-2*a), smallT (y-a), smallT y, smallT (y+a), smallT (y+2*a)]

lemma cont (a c : ℝ) : Continuous (residual a c) :=
  continuous_iff_continuousAt.mpr fun x => (dresidual a c x).continuousAt

lemma forward {a c : ℝ} (hc : 0 < c) (h : turns a c) : hasFive a c := by
  obtain ⟨p,q,r,s,t,hp,hq,hr,hs,ht,f,g,j,k,l⟩ := h
  obtain ⟨u,hu,m⟩ := tail (a := a) hc t
  obtain ⟨x,⟨x₁,x₂⟩,e⟩ := intermediate_value_Ioo' hq.le (cont a c).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨g,f⟩)
  obtain ⟨y,⟨y₁,y₂⟩,e'⟩ := intermediate_value_Ioo hr.le (cont a c).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨g,j⟩)
  obtain ⟨z,⟨z₁,z₂⟩,e''⟩ := intermediate_value_Ioo' hs.le (cont a c).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨k,j⟩)
  obtain ⟨v,⟨v₁,v₂⟩,e₄⟩ := intermediate_value_Ioo ht.le (cont a c).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨k,l⟩)
  obtain ⟨w,⟨w₁,_⟩,e₅⟩ := intermediate_value_Ioo' hu.le (cont a c).continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨m,l⟩)
  exact ⟨x,y,z,v,w,hp.trans x₁,x₂.trans y₁,y₂.trans z₁,z₂.trans v₁,v₂.trans w₁,
    e,e',e'',e₄,e₅⟩

lemma nonzeroAt {a c u x v : ℝ} (h : u < x) (g : x < v)
    (z : residual a c x = 0) (_hu : G a u = c) (_hv : G a v = c)
    (hnot : ∀ y ∈ Ioo u v, G a y ≠ c) :
    (residual a c u < 0 ∧ 0 < residual a c v) ∨
    (0 < residual a c u ∧ residual a c v < 0) := by
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (residual a c) (fun t => G a t - c)
    h (cont a c).continuousOn (fun t _ => dresidual a c t)
  obtain ⟨d,hd,ed⟩ := exists_hasDerivAt_eq_slope (residual a c) (fun t => G a t - c)
    g (cont a c).continuousOn (fun t _ => dresidual a c t)
  have ne : ∀ y ∈ Icc b d, G a y ≠ c :=
    fun y hy => hnot y ⟨hb.1.trans_le hy.1,hy.2.trans_lt hd.2⟩
  have bd := hb.2.trans hd.1
  have cc : Continuous (G a) := continuous_iff_continuousAt.mpr fun t => (dG a t).continuousAt
  rw [z,eq_div_iff (sub_pos.mpr h).ne'] at eb
  rw [z,eq_div_iff (sub_pos.mpr g).ne'] at ed
  rcases lt_or_gt_of_ne (ne b (left_mem_Icc.mpr bd.le)) with e|e
  · have e' : G a d < c := by
      by_contra! f
      obtain ⟨y,hy,ey⟩ := intermediate_value_Icc bd.le cc.continuousOn
        (show c ∈ Icc _ _ from ⟨e.le,f⟩)
      exact ne y hy ey
    right
    constructor
    · linarith [mul_neg_of_neg_of_pos (sub_neg.mpr e) (sub_pos.mpr h)]
    · linarith [mul_neg_of_neg_of_pos (sub_neg.mpr e') (sub_pos.mpr g)]
  · have e' : c < G a d := by
      by_contra! f
      obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' bd.le cc.continuousOn
        (show c ∈ Icc _ _ from ⟨f,e.le⟩)
      exact ne y hy ey
    left
    constructor
    · linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr h)]
    · linarith [mul_pos (sub_pos.mpr e') (sub_pos.mpr g)]


def alternating (a c : ℝ) : Prop :=
  ∃ p q r s t : ℝ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
    G a p = c ∧ G a q = c ∧ G a r = c ∧ G a s = c ∧ G a t = c ∧
    0 < residual a c p ∧ residual a c q < 0 ∧ 0 < residual a c r ∧
    residual a c s < 0 ∧ 0 < residual a c t

theorem criterion {a c : ℝ} (hc : 0 < c) : hasFive a c ↔ alternating a c := by
  constructor
  · rintro ⟨x,y,z,v,w,hx,hy,hz,hv,hw,e,f,g,j,k⟩
    have h0 : residual a c 0 = 0 := by simp [residual,S_zero]
    obtain ⟨p,⟨hp,px⟩,ep⟩ := g_rolle hx h0 e
    obtain ⟨q,⟨xq,qy⟩,eq⟩ := g_rolle hy e f
    obtain ⟨r,⟨yr,rz⟩,er⟩ := g_rolle hz f g
    obtain ⟨s,⟨zs,sv⟩,es⟩ := g_rolle hv g j
    obtain ⟨t,⟨vt,tw⟩,et⟩ := g_rolle hw j k
    have pq := px.trans xq
    have qr := qy.trans yr
    have rs := rz.trans zs
    have st := sv.trans vt
    have a₁ := nonzeroAt px xq e ep eq fun _ h m =>
      noSix hc.ne' hp h.1 h.2 qr rs st ep m eq er es et
    have a₂ := nonzeroAt qy yr f eq er fun _ h m =>
      noSix hc.ne' hp pq h.1 h.2 rs st ep eq m er es et
    have a₃ := nonzeroAt rz zs g er es fun _ h m =>
      noSix hc.ne' hp pq qr h.1 h.2 st ep eq er m es et
    have a₄ := nonzeroAt sv vt j es et fun _ h m =>
      noSix hc.ne' hp pq qr rs h.1 h.2 ep eq er es m et
    have tp : 0 < residual a c t := by
      obtain ⟨u,wu,eu⟩ := tail (a := a) hc w
      obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (residual a c) (fun t => G a t - c)
        tw (cont a c).continuousOn (fun t _ => dresidual a c t)
      obtain ⟨d,hd,ed⟩ := exists_hasDerivAt_eq_slope (residual a c) (fun t => G a t - c)
        wu (cont a c).continuousOn (fun t _ => dresidual a c t)
      rw [k,sub_zero] at ed
      rw [k,zero_sub] at eb
      have dd : G a d < c := sub_neg.mp (ed.trans_lt
        (div_neg_of_neg_of_pos eu (sub_pos.mpr wu)))
      by_contra! hn
      have bb : c ≤ G a b := sub_nonneg.mp (eb.symm ▸
        div_nonneg (neg_nonneg.mpr hn) (sub_pos.mpr tw).le : 0 ≤ G a b - c)
      have cc : Continuous (G a) := continuous_iff_continuousAt.mpr fun i => (dG a i).continuousAt
      obtain ⟨l,hl,el⟩ := intermediate_value_Icc' (hb.2.trans hd.1).le cc.continuousOn
        (show c ∈ Icc _ _ from ⟨dd.le,bb⟩)
      exact noSix hc.ne' hp pq qr rs st (hb.1.trans_le hl.1) ep eq er es et el
    have sn := (a₄.resolve_right fun h => not_le_of_gt h.2 tp.le).1
    have rp := (a₃.resolve_left fun h => not_le_of_gt sn h.2.le).1
    have qn := (a₂.resolve_right fun h => not_le_of_gt h.2 rp.le).1
    have pp := (a₁.resolve_left fun h => not_le_of_gt qn h.2.le).1
    exact ⟨p,q,r,s,t,hp,pq,qr,rs,st,ep,eq,er,es,et,pp,qn,rp,sn,tp⟩
  · rintro ⟨p,q,r,s,t,hp,pq,qr,rs,st,_,_,_,_,_,pp,qn,rp,sn,tp⟩
    exact forward hc ⟨p,q,r,s,t,hp,pq,qr,rs,st,pp,qn,rp,sn,tp⟩

end Five


end

-- Original

noncomputable section
open Real Set
namespace Five

def equation (β h m : ℝ) : Prop :=
  m = (tanh (β*(m-2*h)) + tanh (β*(m-h)) + tanh (β*m) +
    tanh (β*(m+h)) + tanh (β*(m+2*h))) / 5

lemma S_reflect (a x : ℝ) : S (-a) x = S a x := by
  unfold S sum5
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

lemma scaled {β : ℝ} (hb : 0 < β) (h m : ℝ) :
    equation β h m ↔ residual (β*|h|) (5/β) (β*m) = 0 := by
  have e : S (β*|h|) (β*m) = S (β*h) (β*m) := by
    rcases le_total 0 h with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh,mul_neg,S_reflect]
  rw [residual, e, sub_eq_zero, show 5/β*(β*m) = m*5 by field_simp; ring, equation,
    eq_div_iff (by norm_num : (5 : ℝ) ≠ 0)]
  unfold S sum5
  rw [show β*(m-2*h) = β*m-2*(β*h) by ring, mul_sub β m h, mul_add β m h,
    show β*(m+2*h) = β*m+2*(β*h) by ring, eq_comm]

lemma symmetric {β : ℝ} (hb : 0 < β) (h m : ℝ) : equation β h (-m) ↔ equation β h m := by
  rw [scaled hb,scaled hb,mul_neg,residual,residual,S_odd,mul_neg]
  constructor <;> intro e <;> linarith

lemma origin {β : ℝ} (hb : 0 < β) (h : ℝ) : equation β h 0 := by
  rw [scaled hb,mul_zero,residual,S_zero,mul_zero,sub_zero]

def Eleven (β h : ℝ) : Prop :=
  ∃ p q r s t : ℝ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
    ∀ m, equation β h m ↔ m = 0 ∨ |m| = p ∨ |m| = q ∨ |m| = r ∨ |m| = s ∨ |m| = t

lemma exhaust {a c p q r s t : ℝ} (hc : c ≠ 0)
    (hp : 0 < p) (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (ep : residual a c p = 0) (eq : residual a c q = 0) (er : residual a c r = 0)
    (es : residual a c s = 0) (et : residual a c t = 0)
    (m : ℝ) (hm : 0 < m) (em : residual a c m = 0) :
    m = p ∨ m = q ∨ m = r ∨ m = s ∨ m = t := by
  rcases lt_trichotomy m p with mp|mp|pm
  · exact (bound hc hm mp pq qr rs st em ep eq er es et).elim
  · exact .inl mp
  right
  rcases lt_trichotomy m q with mq|mq|qm
  · exact (bound hc hp pm mq qr rs st ep em eq er es et).elim
  · exact .inl mq
  right
  rcases lt_trichotomy m r with mr|mr|rm
  · exact (bound hc hp pq qm mr rs st ep eq em er es et).elim
  · exact .inl mr
  right
  rcases lt_trichotomy m s with ms|ms|sm
  · exact (bound hc hp pq qr rm ms st ep eq er em es et).elim
  · exact .inl ms
  right
  rcases lt_trichotomy m t with mt|mt|tm
  · exact (bound hc hp pq qr rs sm mt ep eq er es em et).elim
  · exact mt
  exact (bound hc hp pq qr rs st tm ep eq er es et em).elim

theorem original {β : ℝ} (hb : 0 < β) (h : ℝ) :
    Eleven β h ↔ alternating (β*|h|) (5/β) := by
  have hc : 0 < 5/β := by positivity
  rw [← criterion hc]
  constructor
  · rintro ⟨p,q,r,s,t,hp,pq,qr,rs,st,roots⟩
    refine ⟨β*p,β*q,β*r,β*s,β*t,mul_pos hb hp,mul_lt_mul_of_pos_left pq hb,
      mul_lt_mul_of_pos_left qr hb,mul_lt_mul_of_pos_left rs hb,
      mul_lt_mul_of_pos_left st hb,?_,?_,?_,?_,?_⟩
    all_goals
      rw [← scaled hb, roots, abs_of_pos (by linarith)]
      simp
  · rintro ⟨p,q,r,s,t,hp,pq,qr,rs,st,ep,eq,er,es,et⟩
    refine ⟨p/β,q/β,r/β,s/β,t/β,div_pos hp hb,div_lt_div_of_pos_right pq hb,
      div_lt_div_of_pos_right qr hb,div_lt_div_of_pos_right rs hb,
      div_lt_div_of_pos_right st hb,?_⟩
    intro m
    have ab : equation β h |m| ↔ equation β h m := by
      rcases le_total 0 m with hm|hm
      · rw [abs_of_nonneg hm]
      · rw [abs_of_nonpos hm,symmetric hb]
    rw [← ab,scaled hb]
    simp only [eq_div_iff hb.ne',mul_comm |m| β]
    constructor
    · intro e
      rcases eq_or_ne m 0 with hm|hm
      · exact .inl hm
      exact .inr (exhaust hc.ne' hp pq qr rs st ep eq er es et _
        (mul_pos hb (abs_pos.mpr hm)) e)
    · rintro (e|e|e|e|e|e)
      · simp [e,residual,S_zero]
      · rwa [e]
      · rwa [e]
      · rwa [e]
      · rwa [e]
      · rwa [e]

end Five


end

-- Threshold

noncomputable section
open Real Set
namespace Five

def admissible (β : ℝ) := 0 < β ∧ ∃ h, Eleven β h

def window (a p q r s t : ℝ) :=
  0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧
    max (R a q) (R a s) < min (R a p) (min (R a r) (R a t))

def levels : Set ℝ := {u | 0 < u ∧ ∃ a p q r s t, 0 ≤ a ∧ window a p q r s t ∧
  u = min (R a p) (min (R a r) (R a t))}

def critical := 5 / sSup levels

lemma monoS (a : ℝ) : StrictMono (S a) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(dS a x).deriv]
  unfold G sum5
  have := D_pos
  exact add_pos (add_pos (add_pos (add_pos (D_pos _) (D_pos _)) (D_pos _)) (D_pos _)) (D_pos _)

lemma S_pos {x : ℝ} (a : ℝ) (hx : 0 < x) : 0 < S a x :=
  (S_zero a) ▸ monoS a hx

lemma R_pos {x : ℝ} (a : ℝ) (hx : 0 < x) : 0 < R a x :=
  div_pos (S_pos a hx) hx

lemma R_le {x : ℝ} (a : ℝ) (hx : 0 < x) : R a x ≤ 5 := by
  obtain ⟨y,_,e⟩ := exists_hasDerivAt_eq_slope (S a) (G a) hx
    (continuous_iff_continuousAt.mpr fun t => (dS a t).continuousAt).continuousOn
    (fun t _ => dS a t)
  rw [S_zero,sub_zero,sub_zero] at e
  rw [R,← e]
  unfold G sum5 D
  linarith [sq_nonneg (tanh (y-2*a)),sq_nonneg (tanh (y-a)),sq_nonneg (tanh y),
    sq_nonneg (tanh (y+a)),sq_nonneg (tanh (y+2*a))]

lemma bounded : BddAbove levels := by
  refine ⟨5,?_⟩
  rintro u ⟨_,a,p,q,r,s,t,_,h,rfl⟩
  exact (min_le_left _ _).trans (R_le a h.1)

lemma posTest {a c x : ℝ} (hx : 0 < x) :
    0 < residual a c x ↔ c < R a x := by
  rw [R,lt_div_iff₀ hx,residual,sub_pos]

lemma negTest {a c x : ℝ} (hx : 0 < x) :
    residual a c x < 0 ↔ R a x < c := by
  rw [R,div_lt_iff₀ hx,residual,sub_neg]

lemma allowed {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : turns a c) :
    admissible (5/c) := by
  have hb : 0 < 5/c := by positivity
  refine ⟨hb,a/(5/c),(original hb _).mpr ?_⟩
  rw [abs_of_nonneg (div_nonneg ha hb.le),mul_div_cancel₀ _ hb.ne',
    show 5 / (5/c) = c by field_simp,← criterion hc]
  exact forward hc h

lemma level_of_admissible {β : ℝ} (h : admissible β) :
    ∃ u ∈ levels, 5/β < u := by
  obtain ⟨hb,h,e⟩ := h
  let a := β * |h|
  obtain ⟨p,q,r,s,t,hp,pq,qr,rs,st,_,_,_,_,_,ep,eq,er,es,et⟩ := (original hb h).mp e
  have hq := hp.trans pq
  have hr := hq.trans qr
  have hs := hr.trans rs
  have ht := hs.trans st
  have hi : 5/β < min (R a p) (min (R a r) (R a t)) :=
    lt_min ((posTest hp).mp ep) (lt_min ((posTest hr).mp er) ((posTest ht).mp et))
  have lo : max (R a q) (R a s) < 5/β := max_lt ((negTest hq).mp eq) ((negTest hs).mp es)
  exact ⟨_,⟨(show 0 < 5/β by positivity).trans hi,a,p,q,r,s,t,
    mul_nonneg hb.le (abs_nonneg h),⟨hp,pq,qr,rs,st,lo.trans hi⟩,rfl⟩,hi⟩

theorem strict_threshold {β : ℝ} (h : admissible β) : critical < β := by
  obtain ⟨u,hu,he⟩ := level_of_admissible h
  have hi := he.trans_le (le_csSup bounded hu)
  have hβ := h.1
  exact (div_lt_iff₀ (lt_trans (show 0 < 5/β by positivity) hi)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hβ).mp hi)

lemma approximate {β : ℝ} (hne : levels.Nonempty) (hb : critical < β) :
    ∃ γ, admissible γ ∧ γ < β := by
  obtain ⟨v,hv⟩ := hne
  have hsup := hv.1.trans_le (le_csSup bounded hv)
  have bp : 0 < β := lt_trans (div_pos (by norm_num : (0:ℝ)<5) hsup) hb
  have he : 5/β < sSup levels := by
    rw [div_lt_iff₀ bp,mul_comm]
    exact (div_lt_iff₀ hsup).mp hb
  obtain ⟨u,hu,hi⟩ := exists_lt_of_lt_csSup (show levels.Nonempty from ⟨v,hv⟩) he
  obtain ⟨_,a,p,q,r,s,t,ha,⟨hp,pq,qr,rs,st,lo⟩,rfl⟩ := hu
  obtain ⟨c,lc,cu⟩ := exists_between (max_lt hi lo)
  obtain ⟨bc,lc⟩ := max_lt_iff.mp lc
  have cp := lt_trans (show 0 < 5/β by positivity) bc
  obtain ⟨ep,er,et⟩ := (show c < R a p ∧ c < R a r ∧ c < R a t by
    simpa only [lt_min_iff] using cu)
  obtain ⟨eq,es⟩ := max_lt_iff.mp lc
  have hq := hp.trans pq
  have hr := hq.trans qr
  have hs := hr.trans rs
  have ht := hs.trans st
  refine ⟨5/c,allowed ha cp ⟨p,q,r,s,t,hp,pq,qr,rs,st,
    (posTest hp).mpr ep,(negTest hq).mpr eq,(posTest hr).mpr er,
    (negTest hs).mpr es,(posTest ht).mpr et⟩,?_⟩
  rw [div_lt_iff₀ cp,mul_comm]
  exact (div_lt_iff₀ bp).mp bc

end Five


namespace Five
open Real Set
noncomputable section

lemma bigT {x : ℝ} (hx : 25 ≤ x) : 19/20 < tanh x := by
  rw [tanh_eq_sinh_div_cosh,lt_div_iff₀ (cosh_pos x),sinh_eq,cosh_eq,exp_neg]
  have h := add_one_le_exp x
  have hh : 26 ≤ exp x := by linarith
  have h' : (exp x)⁻¹ ≤ (26 : ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 26) hh
  linarith

theorem example250 : admissible 250 := by
  rw [show (250 : ℝ) = 5 / (1/50) by norm_num]
  apply allowed (a := 100) (by norm_num) (by norm_num)
  refine ⟨25,75,125,175,225,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,?_,?_,?_,?_⟩
  all_goals
    norm_num [residual,S,sum5,tanh_neg]
    <;> linarith [bigT (x := 25) (by norm_num), bigT (x := 75) (by norm_num),
      bigT (x := 125) (by norm_num),bigT (x := 175) (by norm_num),
      bigT (x := 225) (by norm_num),bigT (x := 275) (by norm_num),
      bigT (x := 325) (by norm_num),bigT (x := 375) (by norm_num),
      bigT (x := 425) (by norm_num),smallT 25,smallT 75,smallT 125,
      smallT 175,smallT 225,smallT 275,smallT 325,smallT 375,smallT 425]

theorem infimum : IsGLB {β | admissible β} critical ∧ ¬ admissible critical := by
  obtain ⟨u,hu,_⟩ := level_of_admissible example250
  refine ⟨⟨fun _ h => (strict_threshold h).le,?_⟩,fun h => lt_irrefl _ (strict_threshold h)⟩
  intro β hβ
  by_contra! he
  obtain ⟨γ,hγ,hg⟩ := approximate ⟨u,hu⟩ he
  exact not_le_of_gt hg (hβ hγ)

end
end Five


end

-- Compare

noncomputable section
open Real Set
namespace Five

lemma D_order {x y : ℝ} (h : |x| < |y|) : D y < D x := by
  rw [D_eq,D_eq]
  exact one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_left₀ (cosh_lt_cosh.mpr h) (cosh_pos x).le (by norm_num))

lemma D_shift {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : D (x+a) < D (x-a) := by
  apply D_order
  rw [abs_of_pos (add_pos hx ha),abs_lt]
  constructor <;> linarith

lemma fixedX {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun a => R a x) (Ici 0) := by
  have aux (a : ℝ) : HasDerivAt (fun b => R b x)
      ((-2*D (x-2*a) - D (x-a) + D (x+a) + 2*D (x+2*a))/x) a := by
    have l (k : ℝ) : HasDerivAt (fun b => tanh (x-k*b)) (D (x-k*a) * (-k)) a := by
      simpa only [mul_one,Function.comp_def] using
        (dT (x-k*a)).comp a (((hasDerivAt_id' a).const_mul k).const_sub x)
    have r (k : ℝ) : HasDerivAt (fun b => tanh (x+k*b)) (D (x+k*a) * k) a := by
      simpa only [mul_one,Function.comp_def] using
        (dT (x+k*a)).comp a (((hasDerivAt_id' a).const_mul k).const_add x)
    have u := l 1
    have v := r 1
    simp only [one_mul] at u v
    convert (((((l 2).add u).add_const (tanh x)).add v).add (r 2)).div_const x using 1
    ring
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun a => (aux a).continuousAt).continuousOn
  intro a ha
  rw [interior_Ici,mem_Ioi] at ha
  rw [(aux a).deriv]
  exact div_neg_of_neg_of_pos (by linarith [D_shift ha hx,D_shift (show 0 < 2*a by positivity) hx]) hx

def V (a z : ℝ) := tanh (z+3*a) - tanh (z-2*a)

lemma V_two (a z : ℝ) : V a z < 2 := by
  have h := smallT (-(z-2*a))
  rw [tanh_neg] at h
  unfold V
  linarith [smallT (z+3*a)]

lemma V_anti {a : ℝ} (ha : 0 < a) : StrictAntiOn (V a) (Ici 0) := by
  have aux (z : ℝ) : HasDerivAt (V a) (D (z+3*a) - D (z-2*a)) z := by
    simpa only [mul_one,Function.comp_def] using
      ((dT (z+3*a)).comp z ((hasDerivAt_id' z).add_const (3*a))).sub
        ((dT (z-2*a)).comp z ((hasDerivAt_id' z).sub_const (2*a)))
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun z => (aux z).continuousAt).continuousOn
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  rw [(aux z).deriv,sub_neg]
  apply D_order
  rw [abs_of_pos (by positivity : 0 < z+3*a),abs_lt]
  constructor <;> linarith

lemma compare_lower {a x b : ℝ} (ha : 0 < a) (hx : 0 < x) (e : b ≤ R a x)
    (f : a*b < V a x) : b < R a (x+a) := by
  rw [R,le_div_iff₀ hx] at e
  rw [R,lt_div_iff₀ (add_pos hx ha),shift]
  unfold V at f
  linarith

lemma compare_upper {a x b : ℝ} (ha : 0 < a) (hx : 0 < x) (e : R a x ≤ b)
    (f : 2 ≤ a*b) : R a (x+a) < b := by
  rw [R,div_le_iff₀ hx] at e
  rw [R,div_lt_iff₀ (add_pos hx ha),shift]
  have g := V_two a x
  unfold V at g
  linarith

lemma upper_tail {a b : ℝ} (ha : 0 < a) (hb : 2 ≤ a*b)
    (h : ∀ z ∈ Icc (a/2) (3*a/2), R a z ≤ b) :
    ∀ x : ℝ, 3*a/2 ≤ x → R a x < b := by
  have step (n : ℕ) : ∀ x : ℝ, 3*a/2 ≤ x → x ≤ 3*a/2 + (n+1:ℝ)*a → R a x < b := by
    induction n with
    | zero =>
      intro x hx hy
      rw [Nat.cast_zero] at hy
      simpa using compare_upper ha (show 0 < x-a by linarith)
        (h (x-a) ⟨by linarith,by linarith⟩) hb
    | succ n ih =>
      intro x hx hy
      rw [Nat.cast_succ] at hy
      have e : R a (x-a) ≤ b := by
        rcases le_total (x-a) (3*a/2) with l|l
        · exact h _ ⟨by linarith,l⟩
        · exact (ih _ l (by linarith)).le
      simpa using compare_upper ha (show 0 < x-a by linarith) e hb
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (x/a)
  exact step n x hx (by linarith [(div_lt_iff₀ ha).mp hn])

end Five

end

-- Outer

noncomputable section
open Real Set Filter Topology
namespace Five

def A (x : ℝ) := 1 / tanh x - 3*tanh x
def B (x : ℝ) := -(D x / tanh x ^ 2) - 3*D x
def ratio (b y : ℝ) := phi (b-y) / phi y
def speed (b y : ℝ) := -A (b-y) - A y

lemma T_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos _)

lemma phi_pos {x : ℝ} (hx : 0 < x) : 0 < phi x := mul_pos (T_pos hx) (D_pos _)

lemma dp {x : ℝ} (hx : 0 < x) : HasDerivAt phi (phi x * A x) x := by
  have h := (T_pos hx).ne'
  convert (dT x).mul (dD x) using 1
  unfold A phi D
  field_simp
  ring

lemma da {x : ℝ} (hx : 0 < x) : HasDerivAt A (B x) x := by
  convert ((hasDerivAt_const x (1 : ℝ)).div (dT x) (T_pos hx).ne').sub
    ((dT x).const_mul 3) using 1
  unfold B
  ring

lemma B_increasing {x y : ℝ} (hx : 0 < x) (xy : x < y) : B x < B y := by
  have d := D_order (show |x| < |y| by rwa [abs_of_pos hx,abs_of_pos (hx.trans xy)])
  have e : tanh x < tanh y := (strictMono_of_deriv_pos (f := tanh)
    (fun z => by rw [(dT z).deriv]; exact D_pos z)) xy
  have g := div_lt_div_of_pos_right d (pow_pos (T_pos hx) 2)
  have j := div_lt_div_of_pos_left (D_pos y) (pow_pos (T_pos hx) 2)
    (pow_lt_pow_left₀ e (T_pos hx).le (by norm_num : 2 ≠ 0))
  unfold B
  linarith

lemma dr {b y : ℝ} (hy : 0 < y) (hb : y < b) :
    HasDerivAt (ratio b) (ratio b y * speed b y) y := by
  have h := (phi_pos hy).ne'
  convert (((dp (sub_pos.mpr hb)).comp y ((hasDerivAt_id' y).const_sub b)).div
    (dp hy) h) using 1
  unfold ratio speed
  simp only [Function.comp_apply]
  field_simp
  ring

lemma ratioConvex {b a : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    StrictConvexOn ℝ (Ioo 0 (a/2)) (ratio b) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
  · intro y hy
    exact (dr hy.1 (hy.2.trans_le (by linarith))).continuousAt.continuousWithinAt
  intro y hy
  obtain ⟨h,g⟩ := hy
  have l : y < b := by linarith
  have ds : HasDerivAt (speed b) (B (b-y) - B y) y := by
    convert (((da (sub_pos.mpr l)).comp y ((hasDerivAt_id' y).const_sub b)).neg).sub
      (da h) using 1
    ring
  have hh := (dr h l).mul ds
  have he : deriv (ratio b) =ᶠ[𝓝 y] fun z => ratio b z * speed b z := by
    filter_upwards [Ioo_mem_nhds h l] with z hz
    exact (dr hz.1 hz.2).deriv
  change 0 < deriv (deriv (ratio b)) y
  rw [(hh.congr_of_eventuallyEq he).deriv]
  have p : 0 < ratio b y := div_pos (phi_pos (sub_pos.mpr l)) (phi_pos h)
  have q := sub_pos.mpr (B_increasing h (show y < b-y by linarith))
  exact add_pos_of_nonneg_of_pos (by rw [mul_assoc,← sq]; exact mul_nonneg p.le (sq_nonneg _))
    (mul_pos p q)

def total (a : ℝ) := ratio a + ratio (2*a) + ratio (3*a) + ratio (4*a)

lemma totalConvex {a : ℝ} (ha : 0 < a) : StrictConvexOn ℝ (Ioo 0 (a/2)) (total a) :=
  (((ratioConvex ha le_rfl).add (ratioConvex ha (show a ≤ 2*a by linarith))).add
    (ratioConvex ha (show a ≤ 3*a by linarith))).add (ratioConvex ha (by linarith))

lemma J_outer (a : ℝ) {y : ℝ} (hy : 0 < y) :
    total a y = 1 ↔ J a (2*a-y) = 0 := by
  unfold total J sum5
  simp only [Pi.add_apply,ratio,← add_div]
  rw [div_eq_iff (phi_pos hy).ne',one_mul,
    show 2*a-y-2*a = -y by ring,show 2*a-y-a = a-y by ring,
    show 2*a-y+a = 3*a-y by ring,show 2*a-y+2*a = 4*a-y by ring]
  have e : phi (-y) = -phi y := by simp [phi,D,tanh_neg]
  rw [e]
  constructor <;> intro e' <;> linarith

theorem outer_bound {a u v w : ℝ} (ha : 0 < a) (hu : 3*a/2 < u)
    (uv : u < v) (vw : v < w) (hw : w < 2*a)
    (eu : J a u = 0) (ev : J a v = 0) (ew : J a w = 0) : False := by
  have f (x : ℝ) (h : x < 2*a) (e : J a x = 0) : total a (2*a-x) = 1 := by
    rw [J_outer a (sub_pos.mpr h),sub_sub_cancel,e]
  have d := (totalConvex ha).lt_on_openSegment
    (show 2*a-w ∈ Ioo 0 (a/2) from ⟨by linarith,by linarith⟩)
    (show 2*a-u ∈ Ioo 0 (a/2) from ⟨by linarith,by linarith⟩) (by linarith)
    (show 2*a-v ∈ openSegment ℝ (2*a-w) (2*a-u) by
      rw [openSegment_eq_Ioo (by linarith : 2*a-w < 2*a-u)]
      exact ⟨by linarith,by linarith⟩)
  rw [f w hw ew,f u (by linarith) eu,f v (by linarith) ev,max_self] at d
  exact lt_irrefl _ d

end Five

end
