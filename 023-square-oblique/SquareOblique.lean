import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
namespace Oblique
open Set

/-! A finite cover proves finiteness and bounds the number of distinct solutions at once.
The separation lemma ranks each solution by the number of separators below it. -/
def Bound {α : Type} (p : α → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset α, s.card ≤ n ∧ ∀ x, p x → x ∈ s

lemma Bound.map {α β : Type} {p : α → Prop} {r : β → Prop} {n : ℕ}
    (h : Bound p n) (f : α → β) (hr : ∀ y, r y → ∃ x, p x ∧ f x = y) :
    Bound r n := by
  classical
  obtain ⟨s, hs, hp⟩ := h
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hr y hy
  exact Finset.mem_image.mpr ⟨x,hp x hx,rfl⟩

lemma Bound.join {α : Type} {p q r : α → Prop} {m n : ℕ}
    (hp : Bound p m) (hq : Bound q n) (h : ∀ x, r x → p x ∨ q x) :
    Bound r (m+n) := by
  classical
  obtain ⟨s, hs, hp⟩ := hp
  obtain ⟨t, ht, hq⟩ := hq
  exact ⟨s ∪ t, (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht),
    fun x hx => Finset.mem_union.mpr ((h x hx).imp (hp x) (hq x))⟩

lemma emptyBound {α : Type} {p : α → Prop} (h : ∀ x, ¬ p x) : Bound p 0 :=
  ⟨∅, le_rfl, fun x hx => (h x hx).elim⟩

lemma separate {p q : ℝ → Prop} {n : ℕ} (h : Bound q n)
    (step : ∀ a b, p a → p b → a < b → ∃ c ∈ Ioo a b, q c) : Bound p (n+1) := by
  classical
  obtain ⟨s,hs,hq⟩ := h
  let f (a : ℝ) := (s.filter (· < a)).card
  have inc : ∀ a b, p a → p b → a < b → f a < f b := by
    intro a b ha hb hab
    obtain ⟨c,⟨ac,cb⟩,hc⟩ := step a b ha hb hab
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun bad => ?_⟩
    · obtain ⟨hx,xa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx,xa.trans hab⟩
    · exact (not_lt_of_ge ac.le) (Finset.mem_filter.mp
        (bad (Finset.mem_filter.mpr ⟨hq c hc,cb⟩))).2
  let g (i : ℕ) := if h : ∃ x, p x ∧ f x = i then h.choose else 0
  refine ⟨(Finset.range (n+1)).image g, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx
  have hi : f x ≤ n := (Finset.card_filter_le _ _).trans hs
  refine Finset.mem_image.mpr ⟨f x, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
  have ex : ∃ z, p z ∧ f z = f x := ⟨x,hx,rfl⟩
  dsimp only [g]
  rw [dif_pos ex]
  obtain ⟨hp,he⟩ := ex.choose_spec
  exact le_antisymm (le_of_not_gt fun h => (inc _ _ hx hp h).ne he.symm)
    (le_of_not_gt fun h => (inc _ _ hp hx h).ne he)

def Roots (f : ℝ → ℝ) (n : ℕ) := Bound (fun x => 0 < x ∧ f x = 0) n

/-- Rolle's theorem for the quotient by a monomial on the positive ray. -/
lemma weighted {f d : ℝ → ℝ} {n : ℕ} (k : ℕ)
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (d x) x)
    (h : Roots (fun x => x*d x - k*f x) n) : Roots f (n+1) := by
  refine separate h ?_
  rintro a b ⟨ha,fa⟩ ⟨_,fb⟩ hab
  let F (x : ℝ) := f x / x^k
  have diff (x : ℝ) (hx : 0 < x) := (hd x hx).div ((hasDerivAt_id' x).pow k)
    (pow_ne_zero k hx.ne')
  obtain ⟨c,hc,hz⟩ := exists_deriv_eq_zero (f := F) hab
    (fun x hx => (diff x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (by simp [F,fa,fb])
  have cp := ha.trans hc.1
  rw [(diff c cp).deriv] at hz
  have hn := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  refine ⟨c,hc,cp,?_⟩
  cases k with
  | zero => simp at hn; simp [hn]
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ] at hn
    apply mul_left_cancel₀ (pow_ne_zero k cp.ne')
    linear_combination hn
end Oblique

end
set_option maxHeartbeats 600000
noncomputable section
namespace Oblique

def poly (a b c d e f g x : ℝ) := a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6

theorem cut {a b c d e f g : ℝ} {n : ℕ} (k : ℕ)
    (h : Roots (poly (-(k:ℝ)*a) ((1-k:ℝ)*b) ((2-k:ℝ)*c) ((3-k:ℝ)*d)
      ((4-k:ℝ)*e) ((5-k:ℝ)*f) ((6-k:ℝ)*g)) n) :
    Roots (poly a b c d e f g) (n+1) := by
  let D (x : ℝ) := b+c*2*x+d*3*x^2+e*4*x^3+f*5*x^4+g*6*x^5
  have hd (x : ℝ) (_ : 0 < x) : HasDerivAt (poly a b c d e f g) (D x) x := by
    have t := hasDerivAt_id' x
    convert ((((((hasDerivAt_const x a).add (t.const_mul b)).add
      ((t.pow 2).const_mul c)).add ((t.pow 3).const_mul d)).add
      ((t.pow 4).const_mul e)).add ((t.pow 5).const_mul f)).add
      ((t.pow 6).const_mul g) using 1
    all_goals norm_num [D, poly]; ring
  apply weighted k hd
  convert h using 1
  funext x
  unfold poly D
  ring

theorem nonePoly {a b c d e f g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 < g) :
    Roots (poly a b c d e f g) 0 := by
  apply emptyBound
  rintro x ⟨hx,hz⟩
  exact (show 0 < poly a b c d e f g x by unfold poly; positivity).ne' hz

theorem three {a b c d e f g : ℝ} (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    Roots (poly a b c d e f g) 3 := by
  apply cut 0
  apply cut 1
  apply cut 2
  apply nonePoly <;> norm_num <;> positivity

theorem one {a b c d e f g : ℝ} (ha : a < 0) (hc : 0 ≤ c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    Roots (poly a b c d e f g) 1 := by
  apply cut 1
  apply nonePoly <;> norm_num <;> linarith

theorem rising {a b c d e f g : ℝ} (_hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hh : ∀ x : ℝ, 0 < x → 0 < b + 2*c*x + 3*d*x^2) :
    Roots (poly a b c d e f g) 1 := by
  apply cut 0
  apply emptyBound
  rintro x ⟨hx,hz⟩
  have pos : 0 < x*(b+2*c*x+3*d*x^2)+4*e*x^4+5*f*x^5+6*g*x^6 := by
    have := hh x hx
    positivity
  norm_num [poly] at hz
  linarith only [pos,hz]

theorem two {a b c d e f g : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : d < 0)
    (hg : 0 < g) (shape : 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ f ∨
      c ≤ 0 ∧ 0 ≤ f ∨ c ≤ 0 ∧ e ≤ 0) :
    Roots (poly a b c d e f g) 2 := by
  rcases shape with ⟨hc,he,hf⟩ | ⟨hc,hf⟩ | ⟨hc,he⟩
  · apply cut 3
    apply cut 3
    apply nonePoly <;> norm_num <;> linarith
  · apply cut 2
    apply cut 4
    apply nonePoly <;> norm_num <;> linarith
  · apply cut 2
    apply cut 5
    apply nonePoly <;> norm_num <;> linarith

end Oblique
end
noncomputable section
namespace Oblique

/-! Coefficients of the two transformed critical polynomials. -/
def a₁ (g : ℝ) := (1-g)*(25*g-14*g^2-5)
def a₂ (g : ℝ) := 35*g^3-34*g^2-13*g+6
def a₃ (g : ℝ) := 2*(18*g^3+11*g^2+6*g+11)
def a₄ (g : ℝ) := 19*g^3+25*g^2+53*g+15
def a₅ (g : ℝ) := 6*g^3+5*g^2+30*g+3
def a₆ (g : ℝ) := g*(g^2+5)

def plus (g : ℝ) := poly ((g-1)^3) (a₁ g) (a₂ g) (a₃ g) (a₄ g) (a₅ g) (a₆ g)
def minus (g : ℝ) := poly (-((-g-1)^3)) (-a₁ (-g)) (-a₂ (-g))
  (-a₃ (-g)) (-a₄ (-g)) (-a₅ (-g)) (-a₆ (-g))

private theorem cert {l g r : ℝ} (lo : l ≤ g) (hi : g ≤ r) :
    0 ≤ (g-l)^3 ∧ 0 ≤ (g-l)^2*(r-g) ∧ 0 ≤ (g-l)*(r-g)^2 ∧ 0 ≤ (r-g)^3 := by
  have := sub_nonneg.mpr lo
  have := sub_nonneg.mpr hi
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem plusSmall (g : ℝ) (hg : 0 < g) (hu : g ≤ 2/3) : Roots (plus g) 1 := by
  have h₃ : 0 < a₃ g := by unfold a₃; positivity
  have h₄ : 0 < a₄ g := by unfold a₄; positivity
  have h₅ : 0 < a₅ g := by unfold a₅; positivity
  have h₆ : 0 < a₆ g := by unfold a₆; positivity
  by_cases h : g ≤ 1/4
  · refine one ?_ ?_ h₃ h₄ h₅ h₆
    · exact Odd.pow_neg (⟨1, rfl⟩ : Odd 3) (by linarith : g - 1 < 0)
    · obtain ⟨u,v,w,z⟩ := cert hg.le h
      unfold a₂
      linarith only [u,v,w,z]
  refine rising h₃ h₄ h₅ h₆ ?_
  intro x hx
  have d : 22 ≤ a₃ g := by
    unfold a₃
    linarith only [show 0 < 18*g^3+11*g^2+6*g by positivity]
  by_cases h' : g ≤ 1/3
  · obtain ⟨u,v,w,z⟩ := cert (le_of_not_ge h) h'
    have b : 1/4 ≤ a₁ g := by unfold a₁; linarith only [u,v,w,z]
    have c : -3 ≤ a₂ g := by unfold a₂; linarith only [u,v,w,z]
    linarith only [b,mul_le_mul_of_nonneg_right c hx.le,
      mul_le_mul_of_nonneg_right d (sq_nonneg x),sq_nonneg (11*x-1/2)]
  · obtain ⟨u,v,w,z⟩ := cert (le_of_not_ge h') hu
    have b : 1 ≤ a₁ g := by unfold a₁; linarith only [u,v,w,z]
    have c : -8 ≤ a₂ g := by unfold a₂; linarith only [u,v,w,z]
    linarith only [b,mul_le_mul_of_nonneg_right c hx.le,
      mul_le_mul_of_nonneg_right d (sq_nonneg x),sq_nonneg (33*x-4)]

theorem plusLarge (g : ℝ) (hg : 0 < g) : Roots (plus g) 3 := by
  apply three <;> simp only [a₃,a₄,a₅,a₆] <;> positivity


theorem minusSmall (g : ℝ) (hg : 0 < g) (hu : g ≤ 2/3) : Roots (minus g) 2 := by
  have h₀ : 0 < -((-g-1)^3) := by
    rw [show -((-g-1)^3) = (g+1)^3 by ring]; positivity
  have h₁ : 0 < -a₁ (-g) := by
    rw [show -a₁ (-g) = (1+g)*(25*g+14*g^2+5) by unfold a₁; ring]; positivity
  have h₆ : 0 < -a₆ (-g) := by
    rw [show -a₆ (-g) = g*(g^2+5) by unfold a₆; ring]; positivity
  obtain ⟨u,v,w,z⟩ := cert hg.le hu
  have h₃ : -a₃ (-g) < 0 := by unfold a₃; linarith only [u,v,w,z]
  refine two h₀ h₁ h₃ h₆ ?_
  by_cases h : g ≤ 1/3
  · obtain ⟨i,j,k,l⟩ := cert hg.le h
    have h₂ : -a₂ (-g) ≤ 0 := by unfold a₂; linarith only [i,j,k,l]
    right
    by_cases h' : g ≤ 1/6
    · obtain ⟨i,j,k,l⟩ := cert hg.le h'
      exact Or.inr ⟨h₂,by unfold a₄; linarith only [i,j,k,l]⟩
    · obtain ⟨i,j,k,l⟩ := cert (le_of_not_ge h') h
      exact Or.inl ⟨h₂,by unfold a₅; linarith only [i,j,k,l]⟩
  · obtain ⟨i,j,k,l⟩ := cert (le_of_not_ge h) hu
    have h₄ : 0 ≤ -a₄ (-g) := by unfold a₄; linarith only [i,j,k,l]
    have h₅ : 0 ≤ -a₅ (-g) := by unfold a₅; linarith only [i,j,k,l]
    rcases le_total 0 (-a₂ (-g)) with he|he
    · exact Or.inl ⟨he,h₄,h₅⟩
    · exact Or.inr (Or.inl ⟨he,h₅⟩)

theorem minusLarge (g : ℝ) (hg : 2/3 ≤ g) (hu : g < 1) : Roots (minus g) 0 := by
  obtain ⟨u,v,w,z⟩ := cert hg hu.le
  have h₀ : 0 < -((-g-1)^3) := by linarith only [u,v,w,z]
  have h₁ : 0 < -a₁ (-g) := by unfold a₁; linarith only [u,v,w,z]
  have h₂ : 10 ≤ -a₂ (-g) := by unfold a₂; linarith only [u,v,w,z]
  have h₃ : -14 ≤ -a₃ (-g) := by unfold a₃; linarith only [u,v,w,z]
  have h₄ : 14 ≤ -a₄ (-g) := by unfold a₄; linarith only [u,v,w,z]
  have h₅ : 0 < -a₅ (-g) := by unfold a₅; linarith only [u,v,w,z]
  have h₆ : 0 < -a₆ (-g) := by unfold a₆; linarith only [u,v,w,z]
  apply emptyBound
  rintro x ⟨hx,hz⟩
  have ht : 0 < -a₂ (-g)+(-a₃ (-g))*x+(-a₄ (-g))*x^2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ hx.le,
      mul_le_mul_of_nonneg_right h₄ (sq_nonneg x),sq_nonneg (2*x-1)]
  unfold minus poly at hz
  linarith only [hz,h₀,mul_pos h₁ hx,mul_pos ht (pow_pos hx 2),
    mul_pos h₅ (pow_pos hx 5),mul_pos h₆ (pow_pos hx 6)]
end Oblique
end
noncomputable section
open Set
namespace Oblique

def M (x : ℝ) := 1-2*x^2
def N (g x : ℝ) := M x + g*x
def D (g x : ℝ) := 1-2*g*x+g^2
def P (g x : ℝ) := (-x*N g x+(1-x^2)*(g-4*x))*M x*D g x +
  (1-x^2)*N g x*(8*x*D g x+4*g*M x)

lemma dp {g x : ℝ} (hg : 0 < g) (hu : g < 1) (hx : x ≤ 1) : 0 < D g x := by
  unfold D
  linarith only [sq_pos_of_pos (sub_pos.mpr hu),mul_le_mul_of_nonneg_left hx hg.le]

set_option maxHeartbeats 900000 in
lemma project (g x : ℝ) (hx : 0 < x) :
    plus g (1/x-1) * x^6 = P g x := by
  unfold plus poly a₁ a₂ a₃ a₄ a₅ a₆ P N M D
  field_simp
  ring

lemma mirror (g x : ℝ) (hx : x < 0) :
    minus g (1/(-x)-1) * (-x)^6 = P g x := by
  have h := project (-g) (-x) (neg_pos.mpr hx)
  rw [show minus g (1/(-x)-1) = -plus (-g) (1/(-x)-1) by
    unfold minus plus poly; ring, neg_mul, h]
  unfold P N M D
  ring

lemma critical (g : ℝ) (hg : 0 < g) (hu : g < 1) :
    Bound (fun x => x ∈ Ioo (-1:ℝ) 1 ∧ P g x = 0) 3 := by
  have combine (m n : ℕ) (h₁ : Roots (plus g) m) (h₂ : Roots (minus g) n) :
      Bound (fun x => x ∈ Ioo (-1:ℝ) 1 ∧ P g x = 0) (m+n) := by
    let p (x : ℝ) := 0 < x ∧ x < 1 ∧ P g x = 0
    let q (x : ℝ) := -1 < x ∧ x < 0 ∧ P g x = 0
    have hp : Bound p m := by
      apply Bound.map h₁ (fun y => 1/(1+y))
      rintro x ⟨hx,h,hz⟩
      refine ⟨1/x-1,⟨sub_pos.mpr ((one_lt_div hx).mpr h),?_⟩,?_⟩
      · exact (mul_eq_zero.mp ((project g x hx).trans hz)).resolve_right (by positivity)
      · rw [add_comm,sub_add_cancel]; simp
    have hq : Bound q n := by
      apply Bound.map h₂ (fun y => -(1/(1+y)))
      rintro x ⟨h,hx,hz⟩
      have xp := neg_pos.mpr hx
      refine ⟨1/(-x)-1,⟨sub_pos.mpr ((one_lt_div xp).mpr (by linarith)),?_⟩,?_⟩
      · exact (mul_eq_zero.mp ((mirror g x hx).trans hz)).resolve_right (by positivity)
      · rw [add_comm,sub_add_cancel]; simp
    apply hp.join hq
    rintro x ⟨⟨hl,hr⟩,hz⟩
    rcases lt_trichotomy x 0 with h|rfl|h
    · exact Or.inr ⟨hl,h,hz⟩
    · have he : 0 < P g 0 := by norm_num [P,N,M,D]; positivity
      exact (he.ne' hz).elim
    · exact Or.inl ⟨h,hr,hz⟩
  rcases le_total g (2/3) with h|h
  · exact combine 1 2 (plusSmall g hg h) (minusSmall g hg h)
  · exact combine 3 0 (plusLarge g hg) (minusLarge g h hu)

/-- The sign of M is included in the level in Root. -/
def F (g x : ℝ) := g * Real.sqrt (1-x^2) * N g x / ((M x)^2 * (D g x)^2)
def Root (A g x : ℝ) : Prop :=
  x ∈ Ioo (-1:ℝ) 1 ∧ ((0 < M x ∧ F g x = A) ∨ (M x < 0 ∧ F g x = -A))

lemma rad {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by
  linarith only [mul_pos (sub_pos.mpr h.2) (show 0 < 1+x by linarith [h.1])]

lemma fc (g : ℝ) (hg : 0 < g) (hu : g < 1) {a b : ℝ} (hb : b ≤ 1)
    (hm : ∀ x ∈ Icc a b, M x ≠ 0) : ContinuousOn (F g) (Icc a b) := by
  unfold F
  apply ContinuousOn.div
  · unfold N M; fun_prop
  · unfold M D; fun_prop
  intro x hx
  exact mul_ne_zero (pow_ne_zero _ (hm x hx))
    (pow_ne_zero _ (dp hg hu (hx.2.trans hb)).ne')

set_option maxHeartbeats 700000 in
lemma stationary (g : ℝ) (hg : 0 < g) (hu : g < 1) (x : ℝ)
    (hx : x ∈ Ioo (-1:ℝ) 1) (hm : M x ≠ 0) (hz : deriv (F g) x = 0) : P g x = 0 := by
  have hd := dp hg hu hx.2.le
  have hs := Real.sqrt_pos.2 (rad hx)
  have t := hasDerivAt_id' x
  have dm : HasDerivAt M (-4*x) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub ((t.pow 2).const_mul 2) using 1
    all_goals norm_num [M]; ring
  have dn : HasDerivAt (N g) (g-4*x) x := by
    convert dm.add (t.const_mul g) using 1
    all_goals ring
  have dd : HasDerivAt (D g) (-2*g) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub (t.const_mul (2*g))).add
      (hasDerivAt_const x (g^2)) using 1
    all_goals ring
  have ds : HasDerivAt (fun y : ℝ => 1-y^2) (-2*x) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (t.pow 2) using 1
    all_goals norm_num
  have H := (((ds.sqrt (rad hx).ne').const_mul g).mul dn).div
    ((dm.pow 2).mul (dd.pow 2)) (mul_ne_zero (pow_ne_zero _ hm) (by positivity))
  unfold F at hz
  rw [H.deriv] at hz
  have E := (div_eq_zero_iff.mp hz).resolve_right
    (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hm) (by positivity)))
  norm_num at E
  have es := Real.sq_sqrt (rad hx).le
  have he : -2*x / (2*Real.sqrt (1-x^2)) * Real.sqrt (1-x^2) = -x := by field_simp; ring
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hg.ne' hm) hd.ne')
  unfold P
  linear_combination Real.sqrt (1-x^2) * E -
    g * M x * D g x * ((g-4*x)*M x*D g x + N g x*(8*x*D g x+4*g*M x))*es -
    g * N g x * M x^2 * D g x^2 * he

theorem rootBound {g : ℝ} (A : ℝ) (hg : 0 < g) (hu : g < 1) :
    Bound (Root A g) 6 := by
  have poles : Bound (fun x => M x = 0) 2 := by
    refine ⟨{Real.sqrt (1/2),-Real.sqrt (1/2)}, (Finset.card_insert_le _ _).trans
      (by simp), ?_⟩
    intro x hx
    unfold M at hx
    have h : x^2 = Real.sqrt (1/2)^2 := by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; linarith
    simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp h)
  have allc : Bound (fun x => M x = 0 ∨ x ∈ Ioo (-1:ℝ) 1 ∧ P g x = 0) 5 :=
    poles.join (critical g hg hu) (fun _ h => h)
  refine separate allc ?_
  rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩ hab
  have ma : M a ≠ 0 := sa.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have mb : M b ≠ 0 := sb.elim (fun h => h.1.ne') (fun h => h.1.ne)
  by_cases h : ∃ c ∈ Ioo a b, M c = 0
  · obtain ⟨c,hc,hz⟩ := h
    exact ⟨c,hc,Or.inl hz⟩
  have hm (x : ℝ) (hx : x ∈ Icc a b) : M x ≠ 0 := by
    intro hz
    exact h ⟨x,⟨lt_of_le_of_ne hx.1 (by rintro rfl; contradiction),
      lt_of_le_of_ne hx.2 (by rintro rfl; contradiction)⟩,hz⟩
  have cm : ContinuousOn M (Icc a b) := by unfold M; fun_prop
  have eq : F g a = F g b := by
    rcases sa with ⟨u,v⟩|⟨u,v⟩ <;> rcases sb with ⟨w,z⟩|⟨w,z⟩
    · exact v.trans z.symm
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' hab.le cm ⟨w.le,u.le⟩
      exact (hm x hx hz).elim
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hab.le cm ⟨u.le,w.le⟩
      exact (hm x hx hz).elim
    · exact v.trans z.symm
  obtain ⟨x,hx,hz⟩ := exists_deriv_eq_zero hab (fc g hg hu hb.2.le hm) eq
  have ix : x ∈ Ioo (-1:ℝ) 1 := ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩
  exact ⟨x,hx,Or.inr ⟨ix,stationary g hg hu x ix (hm x (Ioo_subset_Icc_self hx)) hz⟩⟩
end Oblique
end
noncomputable section
open scoped ComplexConjugate
open Complex
namespace Oblique

/-- The complex shear phase exp(iπ/4), in rectangular coordinates. -/
def phase : ℂ := ⟨Real.sqrt (1/2),Real.sqrt (1/2)⟩
/-- The four terms are ordered by lens positions a, -a, ia, -ia. -/
def Images (a g : ℝ) : Set ℂ := {z |
    z - a ≠ 0 ∧ z + a ≠ 0 ∧
    z + a * Complex.I ≠ 0 ∧ z - a * Complex.I ≠ 0 ∧
    conj z - (g:ℂ) * phase * z - (1/4 : ℂ) *
      (1/(z - a) + 1/(z + a) +
       1/(z + a * Complex.I) + 1/(z - a * Complex.I)) = 0}

private lemma factor (w : ℂ) (a : ℝ) :
    w^4 - (↑(a^4) : ℂ) =
    (w - a) * (w + a) * (w + a * Complex.I) * (w - a * Complex.I) := by
  rw [Complex.ofReal_pow]
  linear_combination ((a : ℂ)^2 * (w^2 - a^2)) * Complex.I_sq

private lemma deflection {w : ℂ} {a : ℝ} (h₁ : w - a ≠ 0) (h₂ : w + a ≠ 0)
    (h₃ : w + a * Complex.I ≠ 0) (h₄ : w - a * Complex.I ≠ 0) :
    (1/4 : ℂ) * (1/(w - a) + 1/(w + a) + 1/(w + a * Complex.I) +
      1/(w - a * Complex.I)) * (w^4 - (↑(a^4) : ℂ)) = w^3 := by
  rw [factor]
  let b := (a : ℂ) * Complex.I
  have hb : b^2 = -(a : ℂ)^2 := by
    simp [b, mul_pow, Complex.I_sq]
  change (1/4 : ℂ) * (1/(w - a) + 1/(w + a) + 1/(w + b) + 1/(w - b)) *
    ((w - a) * (w + a) * (w + b) * (w - b)) = w^3
  have e₃ : 1/(w+b) * (w+b) = 1 := div_mul_cancel₀ _ h₃
  have e₄ : 1/(w-b) * (w-b) = 1 := div_mul_cancel₀ _ h₄
  linear_combination
    (w+a)*(w+b)*(w-b)/4 * (div_mul_cancel₀ (1 : ℂ) h₁) +
    (w-a)*(w+b)*(w-b)/4 * (div_mul_cancel₀ (1 : ℂ) h₂) +
    (w-a)*(w+a)*(w-b)/4 * e₃ +
    (w-a)*(w+a)*(w+b)/4 * e₄ - w/2 * hb

theorem clear_iff {a g : ℝ} (ha : 0 < a) (z : ℂ) :
    z ∈ Images a g ↔
    (conj z - (g:ℂ) * phase * z) * (z ^ 4 - (↑(a^4) : ℂ)) - z ^ 3 = 0 := by
  have aux (h : z ^ 4 - (↑(a^4) : ℂ) ≠ 0) :
      z - a ≠ 0 ∧ z + a ≠ 0 ∧
      z + a * Complex.I ≠ 0 ∧ z - a * Complex.I ≠ 0 := by
    simpa only [factor, ne_eq, mul_eq_zero, not_or, and_assoc] using h
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,he⟩
    rw [sub_eq_zero.mp he, deflection h₁ h₂ h₃ h₄, sub_self]
  · intro he
    have hn : z ^ 4 - (↑(a^4) : ℂ) ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_sub, neg_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0)] at he
      rw [he, zero_pow (by decide : 4 ≠ 0), zero_sub, neg_eq_zero] at hz
      exact (Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 ha.ne')) hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := aux hn
    refine ⟨h₁,h₂,h₃,h₄, mul_right_cancel₀ hn ?_⟩
    rw [sub_mul, deflection h₁ h₂ h₃ h₄, zero_mul]
    exact he



lemma phase_sq : phase^2 = I := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  apply Complex.ext <;> simp only [phase,pow_two,Complex.mul_re,Complex.mul_im,I_re,I_im] <;> nlinarith

lemma phase_unit : normSq phase = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [normSq_apply,phase]
  nlinarith

/-- The doubled direction rotated by the shear phase. -/
def angle (z : ℂ) := phase*z^2 / (normSq z : ℂ)

lemma angle_eq {z : ℂ} (hz : z ≠ 0) :
    phase*z^2 = normSq z * angle z := by
  unfold angle
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr (normSq_pos.mpr hz).ne')]

lemma unit_angle {z : ℂ} (hz : z ≠ 0) : normSq (angle z) = 1 := by
  have he := congrArg normSq (angle_eq hz)
  rw [normSq_mul,phase_unit,map_pow,one_mul,normSq_mul,normSq_ofReal,← sq] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 (normSq_pos.mpr hz).ne') (he.symm.trans (mul_one _).symm)

def Normal (A g t : ℝ) (u : ℂ) : Prop :=
  (1-g*u)*((t:ℂ)^2-A*(I*(conj u)^2)) = t

lemma normalize {a g : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) :
    z ∈ Images a g ↔ Normal (a^4) g (normSq z) (angle z) := by
  have ht : (normSq z : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr hz).ne'
  have h₁ : (conj z - (g:ℂ)*phase*z)*z = (normSq z:ℂ)*(1-g*angle z) := by
    calc
      _ = (normSq z:ℂ) - g*(phase*z^2) := by rw [normSq_eq_conj_mul_self]; ring
      _ = _ := by rw [angle_eq hz]; ring
  have h₂ : I*z^4 = (normSq z:ℂ)^2 * angle z^2 := by
    rw [← phase_sq, ← mul_pow, ← angle_eq hz]; ring
  have hu : angle z * conj (angle z) = 1 := by rw [mul_conj,unit_angle hz,ofReal_one]
  have h₃ : I*(conj (angle z))^2*z^4 = (normSq z:ℂ)^2 := by
    rw [mul_right_comm, h₂, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  have e : ((conj z - (g:ℂ)*phase*z)*(z^4-(↑(a^4):ℂ))-z^3)*z*(normSq z:ℂ) =
      ((1-g*angle z)*((normSq z:ℂ)^2-(↑(a^4):ℂ)*(I*(conj (angle z))^2))-
      (normSq z:ℂ))*z^4 := by
    rw [sub_mul, mul_right_comm (conj z - _), h₁]
    linear_combination (1-g*angle z)*(↑(a^4):ℂ)*h₃
  rw [clear_iff ha]
  unfold Normal
  conv_rhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_right (pow_ne_zero 4 hz),
    ← e, mul_eq_zero_iff_right ht, mul_eq_zero_iff_right hz]

def liftSq (t : ℝ) (u : ℂ) := (t:ℂ)*u/phase

lemma lift_props {z u : ℂ} {t : ℝ} (ht : 0 < t) (hu : normSq u = 1)
    (he : z^2 = liftSq t u) : z ≠ 0 ∧ normSq z = t ∧ angle z = u := by
  have hp : phase ≠ 0 := normSq_pos.mp (by rw [phase_unit]; norm_num)
  have h : phase*z^2 = (t:ℂ)*u := by rw [he,liftSq,mul_div_cancel₀ _ hp]
  have e := congrArg normSq h
  rw [normSq_mul,phase_unit,map_pow,one_mul,normSq_mul,normSq_ofReal,hu,mul_one,← sq] at e
  have eq : normSq z = t := by nlinarith [normSq_nonneg z]
  have hz := normSq_pos.mp (eq.symm ▸ ht : 0 < normSq z)
  exact ⟨hz,eq,mul_left_cancel₀ (ofReal_ne_zero.mpr ht.ne')
    (by rw [← h, angle_eq hz, eq])⟩
end Oblique
end
noncomputable section
namespace Oblique
open Complex Set
open scoped ComplexConjugate

lemma normal_iff {A g t : ℝ} {u : ℂ} (hg : 0 < g) (hu : g < 1) (hs : normSq u = 1) :
    Normal A g t u ↔
    (t^2-2*A*u.re*u.im)*D g u.re = t*(1-g*u.re) ∧
    A*M u.re*D g u.re = t*g*u.im := by
  have hc : u.re^2+u.im^2 = 1 := by simpa [normSq_apply,pow_two] using hs
  have hd := dp hg hu (show u.re ≤ 1 by nlinarith [sq_nonneg u.im])
  let w : ℂ := 1-(g:ℂ)*u
  have he : conj w * w = (D g u.re:ℂ) := by
    rw [← normSq_eq_conj_mul_self]
    congr 1
    simp [w,normSq_apply,D]
    linear_combination g^2*hc
  have hn : conj w ≠ 0 := left_ne_zero_of_mul (show conj w * w ≠ 0 by rw [he]; exact ofReal_ne_zero.mpr hd.ne')
  unfold Normal
  change w * _ = _ ↔ _
  rw [← mul_right_inj' hn, ← mul_assoc, he, Complex.ext_iff]
  simp only [w,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    Complex.conj_im, Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im]
  unfold M
  constructor <;> rintro ⟨h,k⟩ <;> constructor
  · linear_combination h
  · linear_combination k - A*D g u.re*hc
  · linear_combination h
  · linear_combination k + A*D g u.re*hc

def Y (x : ℝ) := if 0 < M x then Real.sqrt (1-x^2) else -Real.sqrt (1-x^2)
def T (A g x : ℝ) := A*M x*D g x/(g*Y x)
def U (x : ℝ) : ℂ := ⟨x,Y x⟩

lemma scalar {A g t x y : ℝ} (hg : 0 < g) (hu : g < 1) (hc : x^2+y^2=1)
    (hy : y ≠ 0) (h : A*M x*D g x = t*g*y) :
    (t^2-2*A*x*y)*D g x = t*(1-g*x) ↔ t^2*(g*y)=A*N g x := by
  have hd := dp hg hu (show x ≤ 1 by nlinarith [sq_nonneg y])
  have e : ((t^2-2*A*x*y)*D g x - t*(1-g*x))*(g*y) =
      (t^2*(g*y)-A*N g x)*D g x := by
    unfold N; unfold M at h ⊢
    linear_combination (1-g*x)*h - 2*A*x*g*D g x*hc
  conv_lhs => rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hg.ne' hy), e,
    mul_eq_zero_iff_right hd.ne',sub_eq_zero]

lemma reduce {A g t : ℝ} {u : ℂ} (ha : 0 < A) (hg : 0 < g) (hu : g < 1)
    (ht : 0 < t) (hs : normSq u = 1) (hn : Normal A g t u) :
    Root A g u.re ∧ T A g u.re = t ∧ U u.re = u := by
  obtain ⟨r,h⟩ := (normal_iff hg hu hs).mp hn
  have hc : u.re^2+u.im^2 = 1 := by simpa [normSq_apply,pow_two] using hs
  have hd := dp hg hu (show u.re ≤ 1 by nlinarith [sq_nonneg u.im])
  have hy : u.im ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    have hm : M u.re = -1 := by unfold M; nlinarith
    rw [hm] at h
    nlinarith [mul_pos ha hd]
  have hi : u.re ∈ Ioo (-1:ℝ) 1 := by
    constructor <;> nlinarith [sq_pos_of_ne_zero hy]
  have sp : 0 < M u.re ↔ 0 < u.im := by
    rw [← mul_pos_iff_of_pos_left ha, ← mul_pos_iff_of_pos_right hd,h,
      mul_pos_iff_of_pos_left (mul_pos ht hg)]
  have sm : M u.re ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_mul] at h
    exact mul_ne_zero (mul_ne_zero ht.ne' hg.ne') hy h.symm
  have sy : Y u.re = u.im := by
    unfold Y
    simp only [sp]
    rw [show 1-u.re^2=u.im^2 by linarith,Real.sqrt_sq_eq_abs]
    split
    · exact abs_of_pos (by assumption)
    · rw [abs_of_nonpos (by linarith),neg_neg]
  have eq := (scalar hg hu hc hy h).mp r
  have val : A*(M u.re^2*D g u.re^2) = g*u.im*N g u.re := by
    apply mul_left_cancel₀ ha.ne'
    calc
      _ = (A*M u.re*D g u.re)^2 := by ring
      _ = _ := by rw [h]; linear_combination g*u.im*eq
  refine ⟨⟨hi,?_⟩,?_,?_⟩
  · have den := mul_ne_zero (pow_ne_zero 2 sm) (pow_ne_zero 2 hd.ne')
    unfold F
    unfold Y at sy
    rcases lt_or_gt_of_ne sm with hneg|hpos
    · right
      rw [if_neg hneg.asymm] at sy
      refine ⟨hneg,(div_eq_iff den).mpr ?_⟩
      rw [show Real.sqrt (1-u.re^2) = -u.im by linarith]
      linear_combination val
    · left
      rw [if_pos hpos] at sy
      exact ⟨hpos,(div_eq_iff den).mpr (by rw [sy,val])⟩
  · unfold T
    rw [sy,div_eq_iff (mul_ne_zero hg.ne' hy),h,mul_assoc]
  · exact Complex.ext rfl sy


lemma recover {A g x : ℝ} (ha : 0 < A) (hg : 0 < g) (hu : g < 1)
    (hr : Root A g x) :
    0 < T A g x ∧ normSq (U x) = 1 ∧ Normal A g (T A g x) (U x) := by
  obtain ⟨hi,hr⟩ := hr
  have hd := dp hg hu hi.2.le
  have hs := Real.sqrt_pos.mpr (rad hi)
  have hc : x^2 + Y x^2 = 1 := by
    unfold Y
    split <;> simp only [neg_sq,Real.sq_sqrt (rad hi).le] <;> ring
  have he : normSq (U x) = 1 := by simpa [U,normSq_apply,pow_two] using hc
  have hy : Y x ≠ 0 := by unfold Y; split <;> simp [hs.ne']
  have hm : M x ≠ 0 := hr.elim (fun h => h.1.ne') (fun h => h.1.ne)
  have den := mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hd.ne')
  have ht : 0 < T A g x := by
    unfold T Y
    rcases lt_or_gt_of_ne hm with h|h
    · rw [if_neg h.asymm]
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha h) hd)
        (mul_neg_of_pos_of_neg hg (neg_neg_of_pos hs))
    · rw [if_pos h]; positivity
  have val : A*(M x^2*D g x^2) = g*Y x*N g x := by
    unfold Y
    rcases hr with ⟨h,f⟩ | ⟨h,f⟩
    · rw [if_pos h]; exact ((div_eq_iff den).mp f).symm
    · rw [if_neg h.asymm]; linear_combination (div_eq_iff den).mp f
  have e : A*M x*D g x = T A g x*g*Y x := by
    rw [mul_assoc (T A g x),T,div_mul_cancel₀ _ (mul_ne_zero hg.ne' hy)]
  refine ⟨ht,he,(normal_iff hg hu he).mpr ⟨?_,e⟩⟩
  apply (scalar hg hu hc hy e).mpr
  apply mul_right_cancel₀ (mul_ne_zero hg.ne' hy)
  calc
    _ = (T A g x*g*Y x)^2 := by ring
    _ = _ := by rw [← e]; linear_combination A*val

def point (A g x : ℝ) := (liftSq (T A g x) (U x)) ^ ((2:ℂ)⁻¹)
lemma point_sq (A g x : ℝ) : point A g x ^ 2 = liftSq (T A g x) (U x) := by
  simp [point]

theorem classify {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hu : g < 1) (z : ℂ) :
    z ∈ Images a g ↔ z = 0 ∨ ∃ x, Root (a^4) g x ∧
      (z = point (a^4) g x ∨ z = -point (a^4) g x) := by
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    obtain ⟨hr,ht,he⟩ := reduce (pow_pos ha 4) hg hu (normSq_pos.mpr hz) (unit_angle hz)
      ((normalize ha hz).mp h)
    refine Or.inr ⟨_,hr,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    have hp : phase ≠ 0 := normSq_pos.mp (by rw [phase_unit]; norm_num)
    rw [point_sq,ht,he,liftSq,eq_div_iff hp,mul_comm,angle_eq hz]
  · rintro (rfl | ⟨x,hr,hz⟩)
    · rw [clear_iff ha]; simp
    have eq : z^2 = liftSq (T (a^4) g x) (U x) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mpr hz).trans (point_sq _ _ _)
    obtain ⟨ht,he,hn⟩ := recover (pow_pos ha 4) hg hu hr
    obtain ⟨h,ht',he'⟩ := lift_props ht he eq
    rwa [normalize ha h,ht',he']

end Oblique
end
noncomputable section
namespace Oblique
open Set

def roots (A g : ℝ) := {x | Root A g x}

lemma finiteRoots {A g : ℝ} (hg : 0 < g) (hu : g < 1) :
    (roots A g).Finite ∧ (roots A g).ncard ≤ 6 := by
  obtain ⟨s,h,hs⟩ := rootBound A hg hu
  have sub : roots A g ⊆ (s : Set ℝ) := fun x hx => hs x hx
  exact ⟨s.finite_toSet.subset sub,(ncard_le_ncard sub).trans (by simpa using h)⟩

private lemma inside (a b : ℝ) (ha : -(7/10) ≤ a) (hb : b ≤ 7/10)
    (hab : a ≤ b)
    (s : (F (1/20) a < 1/10 ∧ 1/10 < F (1/20) b) ∨
      (F (1/20) b < 1/10 ∧ 1/10 < F (1/20) a)) :
    ∃ x ∈ roots (1/10) (1/20), a < x ∧ x < b := by
  have hm (x : ℝ) (hx : x ∈ Icc a b) : 0 < M x := by
    unfold M
    nlinarith only [mul_nonneg (sub_nonneg.mpr (ha.trans hx.1))
      (sub_nonneg.mpr (hx.2.trans hb))]
  have h := fc (1/20) (by norm_num) (by norm_num) (by linarith : b ≤ 1)
    (fun x hx => (hm x hx).ne')
  have ex : (1/10:ℝ) ∈ F (1/20) '' Ioo a b :=
    s.elim (fun hh => intermediate_value_Ioo hab h hh) (fun hh => intermediate_value_Ioo' hab h hh)
  obtain ⟨x,hx,e⟩ := ex
  exact ⟨x,⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,
    Or.inl ⟨hm x (Ioo_subset_Icc_self hx),e⟩⟩,hx⟩

private lemma outside (a b : ℝ) (ha : -1 ≤ a) (hb : b ≤ 1)
    (out : b ≤ -(71/100) ∨ 71/100 ≤ a) (hab : a ≤ b)
    (s : (F (1/20) a < -(1/10) ∧ -(1/10) < F (1/20) b) ∨
      (F (1/20) b < -(1/10) ∧ -(1/10) < F (1/20) a)) :
    ∃ x ∈ roots (1/10) (1/20), a < x ∧ x < b := by
  have hm (x : ℝ) (hx : x ∈ Icc a b) : M x < 0 := by
    unfold M
    rcases out with hl|hr
    · nlinarith [hx.2]
    · nlinarith [hx.1]
  have h := fc (1/20) (by norm_num) (by norm_num) hb (fun x hx => (hm x hx).ne)
  have ex : -(1/10:ℝ) ∈ F (1/20) '' Ioo a b :=
    s.elim (fun hh => intermediate_value_Ioo hab h hh) (fun hh => intermediate_value_Ioo' hab h hh)
  obtain ⟨x,hx,e⟩ := ex
  exact ⟨x,⟨⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩,
    Or.inr ⟨hm x (Ioo_subset_Icc_self hx),e⟩⟩,hx⟩

private lemma six {s : Set ℝ} (hs : s.Finite) {a b c d e f : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s) (hf : f ∈ s)
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) :
    6 ≤ s.ncard := by
  have sub : ({a,b,c,d,e,f} : Set ℝ) ⊆ s := by
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  apply le_trans _ (ncard_le_ncard sub hs)
  iterate 5 rw [ncard_insert_of_not_mem (by simp; repeat' first | apply And.intro | linarith)]
  simp

set_option maxHeartbeats 1000000 in
theorem witness : (roots (1/10) (1/20)).ncard = 6 := by
  obtain ⟨hs,ub⟩ := finiteRoots (A := 1/10) (g := 1/20) (by norm_num) (by norm_num)
  have l : F (1/20) (-(71/100)) < -(1/10) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(-(71/100:ℝ))^2)
    have p := Real.sqrt_nonneg (1-(-(71/100:ℝ))^2)
    norm_num [F,N,M,D] at h p ⊢
    nlinarith
  have m : 1/10 < F (1/20) (-(68/100)) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(-(68/100:ℝ))^2)
    have p := Real.sqrt_nonneg (1-(-(68/100:ℝ))^2)
    norm_num [F,N,M,D] at h p ⊢
    nlinarith
  have r : 1/10 < F (1/20) (7/10) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(7/10:ℝ)^2)
    have p := Real.sqrt_nonneg (1-(7/10:ℝ)^2)
    norm_num [F,N,M,D] at h p ⊢
    nlinarith
  have t : F (1/20) (73/100) < -(1/10) := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(73/100:ℝ)^2)
    have p := Real.sqrt_nonneg (1-(73/100:ℝ)^2)
    norm_num [F,N,M,D] at h p ⊢
    nlinarith
  have z : F (1/20) 0 < 1/10 := by norm_num [F,N,M,D]
  have u : F (1/20) (-(7/10)) < 1/10 := by
    have p := Real.sqrt_nonneg (1-(-(7/10:ℝ))^2)
    norm_num [F,N,M,D] at p ⊢
    linarith
  have v : -(1/10) < F (1/20) (71/100) := by
    have p := Real.sqrt_nonneg (1-(71/100:ℝ)^2)
    norm_num [F,N,M,D] at p ⊢
    linarith
  obtain ⟨a,ha,_,a'⟩ := outside (-1) (-(71/100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inr ⟨l,by norm_num [F,N,M,D]⟩)
  obtain ⟨b,hb,b₁,b₂⟩ := inside (-(7/10)) (-(68/100)) (by norm_num) (by norm_num)
    (by norm_num) (.inl ⟨u,m⟩)
  obtain ⟨c,hc,c₁,c₂⟩ := inside (-(68/100)) 0 (by norm_num) (by norm_num)
    (by norm_num) (.inr ⟨z,m⟩)
  obtain ⟨d,hd,d₁,d₂⟩ := inside 0 (7/10) (by norm_num) (by norm_num)
    (by norm_num) (.inl ⟨z,r⟩)
  obtain ⟨e,he,e₁,e₂⟩ := outside (71/100) (73/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inr ⟨t,v⟩)
  obtain ⟨f,hf,f₁,_⟩ := outside (73/100) 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.inl ⟨t,by norm_num [F,N,M,D]⟩)
  exact le_antisymm ub (six hs ha hb hc hd he hf (by linarith) (b₂.trans c₁)
    (c₂.trans d₁) (by linarith) (e₂.trans f₁))
end Oblique
end
noncomputable section
open Set
namespace Oblique

theorem count {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (hu : g < 1) :
    (Images a g).Finite ∧ (Images a g).ncard = 2 * (roots (a^4) g).ncard + 1 := by
  let s := roots (a^4) g
  let p := point (a^4) g
  let q (x : ℝ) := -p x
  have fs : s.Finite := (finiteRoots hg hu).1
  have each (x : ℝ) (hx : x ∈ s) (z : ℂ) (hz : z = p x ∨ z = q x) :
      z ≠ 0 ∧ (angle z).re = x := by
    obtain ⟨ht,he,_⟩ := recover (pow_pos ha 4) hg hu hx
    have hsq : z^2 = liftSq (T (a^4) g x) (U x) :=
      (sq_eq_sq_iff_eq_or_eq_neg.mpr hz).trans (point_sq _ _ _)
    obtain ⟨hn,_,hw⟩ := lift_props ht he hsq
    exact ⟨hn,by rw [hw]; rfl⟩
  have pi : InjOn p s := by
    intro x hx y hy h
    exact (each x hx (p x) (.inl rfl)).2.symm.trans (each y hy (p x) (.inl h)).2
  have qi : InjOn q s := by
    intro x hx y hy h
    exact (each x hx (q x) (.inr rfl)).2.symm.trans (each y hy (q x) (.inr h)).2
  have dis : Disjoint (p '' s) (q '' s) := by
    rw [Set.disjoint_left]
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    obtain ⟨hn,he⟩ := each x hx (p x) (.inl rfl)
    have ex := he.symm.trans (each y hy (p x) (.inr h.symm)).2
    subst y
    change -p x = p x at h
    apply hn
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    linear_combination -h
  have zero : (0:ℂ) ∉ p '' s ∪ q '' s := by
    rintro (⟨x,hx,h⟩|⟨x,hx,h⟩)
    · exact (each x hx _ (.inl rfl)).1 h
    · exact (each x hx _ (.inr rfl)).1 h
  have eq : Images a g = insert 0 (p '' s ∪ q '' s) := by
    ext z
    rw [classify ha hg hu]
    simp only [mem_insert_iff,mem_union,mem_image]
    constructor
    · rintro (h|⟨x,hx,h|h⟩)
      · exact .inl h
      · exact .inr (.inl ⟨x,hx,h.symm⟩)
      · exact .inr (.inr ⟨x,hx,h.symm⟩)
    · rintro (h|⟨x,hx,h⟩|⟨x,hx,h⟩)
      · exact .inl h
      · exact .inr ⟨x,hx,.inl h.symm⟩
      · exact .inr ⟨x,hx,.inr h.symm⟩
  have ff := (fs.image p).union (fs.image q)
  rw [eq,ncard_insert_of_not_mem zero ff,ncard_union_eq dis (fs.image p) (fs.image q),
    ncard_image_of_injOn pi,ncard_image_of_injOn qi,two_mul]
  exact ⟨ff.insert _,rfl⟩

/-- The sharp bound for distinct finite images, with a specified attaining example. -/
theorem maximum :
    (∀ a g : ℝ, 0 < a → 0 < g → g < 1 →
      (Images a g).Finite ∧ (Images a g).ncard ≤ 13) ∧
    (∃ a : ℝ, 0 < a ∧ a^4 = 1/10 ∧ (Images a (1/20)).ncard = 13) := by
  constructor
  · intro a g ha hg hu
    obtain ⟨h,e⟩ := count ha hg hu
    have b := (finiteRoots (A := a^4) hg hu).2
    exact ⟨h,by omega⟩
  · let a := Real.sqrt (Real.sqrt (1/10))
    have ha : 0 < a := by unfold a; positivity
    have h : a^4 = 1/10 := by
      unfold a
      rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
    refine ⟨a,ha,h,?_⟩
    rw [(count ha (by norm_num : (0:ℝ) < 1/20) (by norm_num)).2,h,witness]

#print axioms maximum
end Oblique
end

