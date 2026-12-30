import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Chain
open Complex

structure Cell where
  m : ℝ
  c : ℝ
  d : ℝ
  hm : 0 < m
  hc : 0 < c
  hd : 0 < d

def Band (x : ℝ) := 0 < x ∧ x < 4
def s (x : ℝ) := Real.sqrt (x*(4-x)/4)
def h (x : ℝ) : ℂ := ⟨-x/2, s x⟩
def g (x : ℝ) : ℂ := ⟨-x/2, -s x⟩

lemma ss {x : ℝ} (hx : Band x) : s x ^ 2 = x*(4-x)/4 :=
  Real.sq_sqrt (by have := hx.1; have := sub_pos.mpr hx.2; positivity)

lemma dispersion {x : ℝ} (hx : Band x) :
    h x * g x = (x : ℂ) ∧ h x + g x = -(x : ℂ) := by
  constructor
  · apply Complex.ext
    · simp [h, g, mul_re]
      nlinarith [ss hx]
    · simp [h, g, mul_im]; ring
  · apply Complex.ext <;> simp [h, g]

namespace Cell
variable (K : Cell)

def A := 1 + K.m - K.c - K.d
def B := K.m * (K.c*K.d - (K.c+K.d)/2)
def C := K.m * (K.c-K.d)
def H := K.A + 4*K.B
def P (x : ℝ) := (K.A + K.B*x)^2 + K.C^2*(x*(4-x)/4)
def W (x : ℝ) := 4-x+x*K.P x
def T (x : ℝ) := (4-x)/K.W x

def p (x : ℝ) := 1-K.m*x*K.d
def q (x : ℝ) := K.c+K.d-K.m*x*K.c*K.d
def u (x : ℝ) := -K.m*x
def v (x : ℝ) := 1-K.m*x*K.c
lemma det (x : ℝ) : K.p x*K.v x-K.q x*K.u x = 1 := by
  unfold p v q u
  ring

/-- Eliminate only the internal displacement and forces by substitution. -/
def Match (x : ℝ) (r t : ℂ) : Prop :=
  let f := h x + g x*r
  let y := 1+r+(K.c : ℂ)*f
  let j := f-(K.m : ℂ)*x*y
  t = y+(K.d : ℂ)*j ∧ j = -g x*t

def L (x : ℝ) (w : ℂ) := (K.p x : ℂ)+(K.q x : ℂ)*w
def F (x : ℝ) (w : ℂ) := (K.u x : ℂ)+(K.v x : ℂ)*w
def D (x : ℝ) := K.F x (g x) + g x*K.L x (g x)
def N (x : ℝ) := -(K.F x (h x) + g x*K.L x (h x))

lemma transfer (x : ℝ) (r t : ℂ) : K.Match x r t ↔
    t = K.L x (h x) + K.L x (g x)*r ∧ K.D x*r = K.N x := by
  unfold Match
  dsimp only
  have e₁ : 1+r+(K.c : ℂ)*(h x + g x*r) + (K.d : ℂ)*
      (h x + g x*r-(K.m : ℂ)*x*(1+r+(K.c : ℂ)*(h x + g x*r))) =
      K.L x (h x) + K.L x (g x)*r := by
    unfold L p q
    push_cast
    ring
  have e₂ : h x + g x*r-(K.m : ℂ)*x*(1+r+(K.c : ℂ)*(h x + g x*r)) =
      K.F x (h x) + K.F x (g x)*r := by
    unfold F u v
    push_cast
    ring
  rw [e₁, e₂, and_congr_right_iff]
  intro ht
  rw [ht]
  unfold D N
  constructor <;> intro e <;> linear_combination e

lemma numerator {x : ℝ} (hx : Band x) :
    K.N x = (x : ℂ) * (⟨K.A+K.B*x, K.C*s x⟩ : ℂ) := by
  have aux : K.N x = -((K.u x : ℂ)+K.v x*h x+K.p x*g x+K.q x*x) := by
    unfold N F L
    linear_combination -(K.q x : ℂ) * (dispersion hx).1
  rw [aux]
  apply Complex.ext <;> simp [A,B,C,p,q,u,v,h,g,mul_re,mul_im] <;> ring

private lemma gap (a b c d y z : ℝ) :
    let i : ℂ := ⟨y,z⟩
    let j : ℂ := ⟨y,-z⟩
    normSq ((c : ℂ)+d*j+j*(a+b*j)) - normSq (-((c : ℂ)+d*i+j*(a+b*i))) =
      4*z^2*(a*d-b*c) := by
  dsimp only
  rw [normSq_neg]
  simp [normSq_apply, mul_re, mul_im]
  ring

lemma norms {x : ℝ} (hx : Band x) :
    normSq (K.N x) = x^2*K.P x ∧ normSq (K.D x) = x*K.W x := by
  have hn : normSq (K.N x) = x^2*K.P x := by
    rw [K.numerator hx, normSq_mul, normSq_apply, normSq_apply]
    simp only [ofReal_re, ofReal_im, P, ← ss hx]
    ring
  have hg : normSq (K.D x) - normSq (K.N x) =
      4*s x^2*(K.p x*K.v x-K.q x*K.u x) :=
    gap (K.p x) (K.q x) (K.u x) (K.v x) (-x/2) (s x)
  rw [K.det, ss hx, hn] at hg
  refine ⟨hn, ?_⟩
  unfold W
  linear_combination hg

lemma wp {x : ℝ} (hx : Band x) : 0 < K.W x := by
  have h₀ := hx.1
  have h₁ := sub_pos.mpr hx.2
  unfold W P
  positivity

lemma dne {x : ℝ} (hx : Band x) : K.D x ≠ 0 := by
  rw [Ne, ← normSq_eq_zero, (K.norms hx).2]
  exact (mul_pos hx.1 (K.wp hx)).ne'

def R (x : ℝ) := K.N x / K.D x
def S (x : ℝ) := (g x - h x) / K.D x

theorem solve {x : ℝ} (hx : Band x) (r t : ℂ) :
    K.Match x r t ↔ r = K.R x ∧ t = K.S x := by
  have hd := K.dne hx
  have he : K.L x (h x)*K.D x+K.L x (g x)*K.N x = g x-h x := by
    have e := congrArg Complex.ofReal (K.det x)
    push_cast at e
    unfold D N F L
    linear_combination (g x-h x)*e
  have ht : K.L x (h x) + K.L x (g x)*K.R x = K.S x := by
    unfold R S
    field_simp
    linear_combination he
  rw [K.transfer, mul_comm (K.D x), ← eq_div_iff hd]
  change (_ ∧ r = K.R x) ↔ _
  constructor
  · rintro ⟨a,b⟩
    exact ⟨b, by rw [a,b,ht]⟩
  · rintro ⟨a,b⟩
    exact ⟨by rw [a,b,ht],a⟩

theorem powers {x : ℝ} (hx : Band x) :
    normSq (K.S x) = K.T x ∧ normSq (K.R x) = 1-K.T x := by
  have e : normSq (g x-h x) = x*(4-x) := by
    simp [normSq_apply, g, h]
    linear_combination 4 * ss hx
  have hw := (K.wp hx).ne'
  have hx' := hx.1.ne'
  unfold S R T
  rw [normSq_div, normSq_div, e, (K.norms hx).1, (K.norms hx).2]
  constructor
  · field_simp; ring
  · field_simp
    unfold W
    ring

end Cell
end Chain
end

noncomputable section
namespace Chain.Cell
open Complex
variable (K : Cell)

def Free := K.m = 1 ∧ K.c = 1 ∧ K.d = 1
def Clear (x : ℝ) := Band x ∧ K.T x = 1

lemma zeroC : K.C = 0 ↔ K.c = K.d := by
  unfold C
  rw [mul_eq_zero, or_iff_right K.hm.ne', sub_eq_zero]

lemma flat : K.A = 0 ∧ K.B = 0 ∧ K.C = 0 ↔ K.Free := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    have eq := K.zeroC.mp hc
    have e : K.m*K.c*(K.c-1) = 0 := by
      unfold B at hb
      rw [← eq] at hb
      linear_combination hb
    have ec := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos K.hm K.hc).ne')
    unfold A at ha
    exact ⟨by linarith, ec, eq.symm.trans ec⟩
  · rintro ⟨a,b,c⟩
    unfold A B C
    rw [a,b,c]
    norm_num

theorem matching {x : ℝ} (hx : Band x) :
    K.T x = 1 ↔ K.C = 0 ∧ K.A+K.B*x = 0 := by
  have hp : 0 < x*(4-x)/4 := div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  rw [T, div_eq_iff (K.wp hx).ne', one_mul, W]
  constructor
  · intro e
    have ez := (mul_eq_zero.mp (show x*K.P x = 0 by linarith)).resolve_left hx.1.ne'
    unfold P at ez
    have nc := mul_nonneg (sq_nonneg K.C) hp.le
    have a : (K.A+K.B*x)^2 = 0 := by nlinarith [sq_nonneg (K.A+K.B*x)]
    rw [a, zero_add] at ez
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp ez).resolve_right hp.ne'), sq_eq_zero_iff.mp a⟩
  · rintro ⟨c,a⟩
    simp [P,c,a]

theorem reflection {x : ℝ} (hx : Band x) :
    K.R x = 0 ↔ K.T x = 1 := by
  rw [← normSq_eq_zero, (K.powers hx).2, sub_eq_zero, eq_comm]

theorem twoPoint {x y : ℝ} (e : x ≠ y) (hx : K.Clear x) (hy : K.Clear y) : K.Free := by
  obtain ⟨hc,ha⟩ := (K.matching hx.1).mp hx.2
  have hb := ((K.matching hy.1).mp hy.2).2
  have hB := (mul_eq_zero.mp (show K.B*(x-y) = 0 by linear_combination ha - hb)).resolve_right
    (sub_ne_zero.mpr e)
  rw [hB, zero_mul, add_zero] at ha
  exact K.flat.mp ⟨ha,hB,hc⟩

theorem full : (∀ x, Band x → K.T x = 1) ↔ K.Free := by
  constructor
  · intro t
    exact K.twoPoint (show (1:ℝ) ≠ 2 by norm_num)
      ⟨by unfold Band; norm_num, t _ (by unfold Band; norm_num)⟩
      ⟨by unfold Band; norm_num, t _ (by unfold Band; norm_num)⟩
  · intro e x hx
    obtain ⟨a,b,c⟩ := K.flat.mpr e
    exact (K.matching hx).mpr ⟨c,by rw [a,b]; ring⟩

lemma slope {x : ℝ} (nf : ¬K.Free) (h : K.Clear x) : K.B ≠ 0 := by
  obtain ⟨c,a⟩ := (K.matching h.1).mp h.2
  intro b
  rw [b, zero_mul, add_zero] at a
  exact nf (K.flat.mp ⟨a,b,c⟩)

theorem count (nf : ¬ K.Free) :
    (∃! x, K.Clear x) ↔ K.c = K.d ∧ K.A*K.H < 0 := by
  constructor
  · rintro ⟨x,h,_⟩
    obtain ⟨c,a⟩ := (K.matching h.1).mp h.2
    have b := K.slope nf h
    have e : K.A*K.H = -(K.B^2*x*(4-x)) := by
      unfold H
      linear_combination (K.A + K.B*(4-x))*a
    rw [e]
    exact ⟨K.zeroC.mp c, neg_neg_of_pos
      (mul_pos (mul_pos (sq_pos_of_ne_zero b) h.1.1) (sub_pos.mpr h.1.2))⟩
  · rintro ⟨cd,sg⟩
    unfold H at sg
    have b : K.B ≠ 0 := by
      intro bz
      rw [bz] at sg
      nlinarith [sq_nonneg K.A]
    let x := -K.A/K.B
    have a : K.A+K.B*x = 0 := by unfold x; field_simp; ring
    have px : 0 < x*(4-x) := by
      apply pos_of_mul_pos_right _ (sq_nonneg K.B)
      have e : K.B^2*(x*(4-x)) = -(K.A*(K.A+4*K.B)) := by
        linear_combination (K.A+K.B*(4-x))*a
      rw [e]
      exact neg_pos.mpr sg
    have hx : Band x := by constructor <;> nlinarith [sq_nonneg x, sq_nonneg (4-x)]
    have h : K.Clear x := ⟨hx,(K.matching hx).mpr ⟨K.zeroC.mpr cd,a⟩⟩
    exact ⟨x,h,fun y hy => by_contra fun ne => nf (K.twoPoint ne hy h)⟩

theorem location {x : ℝ} (nf : ¬ K.Free) (h : K.Clear x) : x = -K.A/K.B := by
  rw [eq_div_iff (K.slope nf h)]
  linarith [((K.matching h.1).mp h.2).2]

theorem none (nf : ¬ K.Free) (bad : ¬(K.c = K.d ∧ K.A*K.H < 0)) :
    ¬∃ x, K.Clear x := by
  rintro ⟨x,h⟩
  apply bad
  exact (K.count nf).mp ⟨x,h,fun y hy => by_contra fun ne => nf (K.twoPoint ne hy h)⟩

end Chain.Cell
end

noncomputable section
namespace Chain.Cell
open Complex Filter Topology Set
variable (K : Cell)

lemma contW (x : ℝ) : ContinuousAt K.W x := by
  unfold W P
  fun_prop

lemma contD {x : ℝ} : ContinuousAt K.D x := by
  have cg : Continuous (fun t : ℝ => g t) := by
    have e : g = fun t : ℝ => ((-t/2 : ℝ) : ℂ) + ((-s t : ℝ) : ℂ) * I := by
      funext t
      apply Complex.ext <;> simp [g]
    change Continuous g
    rw [e]
    unfold s
    fun_prop
  unfold D L F p q u v
  fun_prop

/-- Exact first and second orders via continuous nonvanishing factors. -/
theorem orderAtRoot {x : ℝ} (nf : ¬ K.Free) (hx : K.Clear x) :
    ∃ (f : ℝ → ℂ) (w : ℝ → ℝ),
    ContinuousAt f x ∧ f x ≠ 0 ∧ ContinuousAt w x ∧ 0 < w x ∧
    ∀ y, Band y → K.R y = ((y-x : ℝ) : ℂ)*f y ∧
      1-K.T y = (y-x)^2*w y := by
  obtain ⟨c,a⟩ := (K.matching hx.1).mp hx.2
  have b := K.slope nf hx
  have xx := hx.1.1
  have hw := K.wp hx.1
  refine ⟨fun y => ((y*K.B : ℝ) : ℂ)/K.D y, fun y => y*K.B^2/K.W y,
    ContinuousAt.div (by fun_prop) K.contD (K.dne hx.1), ?_,
    ContinuousAt.div (by fun_prop) (K.contW x) hw.ne', ?_, ?_⟩
  · exact div_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero xx.ne' b)) (K.dne hx.1)
  · exact div_pos (mul_pos xx (sq_pos_of_ne_zero b)) hw
  · intro y hy
    have eq : K.A+K.B*y = (y-x)*K.B := by linear_combination a
    constructor
    · rw [R, K.numerator hy,c,eq,zero_mul, ← mul_div_assoc]
      have em : (⟨(y-x)*K.B,0⟩ : ℂ) = (((y-x)*K.B : ℝ) : ℂ) := rfl
      rw [em]
      push_cast
      ring
    · have hw' := (K.wp hy).ne'
      unfold T
      field_simp
      unfold W P
      rw [c,eq]
      ring

def side (x : ℝ) := 𝓝[Ioo (0 : ℝ) 4] x
lemma inside (x : ℝ) : ∀ᶠ y in side x, Band y :=
  self_mem_nhdsWithin

theorem lower : Tendsto K.T (side 0) (𝓝 1) := by
  have w : K.W 0 = 4 := by simp [W]
  have e : ContinuousAt K.T 0 :=
    ContinuousAt.div (by fun_prop) (K.contW 0) (by rw [w]; norm_num)
  have t : K.T 0 = 1 := by rw [T,w]; norm_num
  rw [← t]
  exact e.continuousWithinAt

def topDen (x : ℝ) := 1+x*K.B^2*(4-x)+K.C^2*x^2/4

lemma cancelTop (e : K.H = 0) {x : ℝ} (hx : Band x) :
    K.T x = 1/K.topDen x := by
  have a : K.A+K.B*x = -K.B*(4-x) := by unfold H at e; linear_combination e
  have w : K.W x = (4-x)*K.topDen x := by
    unfold W P topDen
    rw [a]
    ring
  rw [T,w, ← mul_div_mul_left (1:ℝ) (K.topDen x) (sub_pos.mpr hx.2).ne',mul_one]

theorem upper :
    Tendsto K.T (side 4) (𝓝 (if K.H = 0 then 1/(1+4*K.C^2) else 0)) := by
  split
  next e =>
    have hd : K.topDen 4 = 1+4*K.C^2 := by unfold topDen; ring
    have f : ContinuousAt (fun x => 1/K.topDen x) 4 := by
      apply ContinuousAt.div continuousAt_const
      · unfold topDen; fun_prop
      · rw [hd]; positivity
    rw [← hd]
    apply (f.continuousWithinAt (s := Ioo 0 4)).tendsto.congr'
    exact (inside 4).mono fun _ h => (K.cancelTop e h).symm
  next e =>
    have w : K.W 4 = 4*K.H^2 := by unfold W P H; ring
    have f : ContinuousAt K.T 4 :=
      ContinuousAt.div (by fun_prop) (K.contW 4) (by rw [w]; positivity)
    have t : K.T 4 = 0 := by simp [T]
    exact t ▸ f.continuousWithinAt (s := Ioo 0 4)


theorem branches : K.H = 0 ∧ K.C = 0 ↔
    K.c = K.d ∧ (K.c = 1/2 ∨ K.c = (1+1/K.m)/2) := by
  rw [K.zeroC, and_comm]
  refine and_congr_right fun cd => ?_
  have e : K.H = (1-2*K.c)*(1+K.m*(1-2*K.c)) := by
    unfold H A B
    rw [← cd]
    ring
  rw [e, mul_eq_zero]
  have hm := K.hm.ne'
  apply or_congr
  · constructor <;> intro h <;> linarith
  · rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      field_simp at h
      linarith

theorem threshold :
    (∃ w : ℝ, w = K.p 4 - 2*K.q 4 ∧ K.u 4 - 2*K.v 4 = 2*w) ↔ K.H = 0 := by
  have e : K.u 4 - 2*K.v 4 - 2*(K.p 4 - 2*K.q 4) = -4*K.H := by
    unfold u v p q H A B
    ring
  constructor
  · rintro ⟨w,rfl,h⟩
    linarith
  · intro h
    exact ⟨_,rfl,by linarith⟩

theorem joint : K.A = 0 ∧ K.H = 0 ↔
    K.c+K.d = 1+K.m ∧ 2*K.c*K.d = 1+K.m := by
  unfold H
  have hb : K.B = 0 ↔ 2*K.c*K.d = K.c+K.d := by
    unfold B
    rw [mul_eq_zero, or_iff_right K.hm.ne']
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨a,h⟩
    have e := hb.mp (by linarith)
    unfold A at a
    constructor <;> linarith
  · rintro ⟨a,h⟩
    have e := hb.mpr (by linarith)
    unfold A
    constructor <;> linarith

theorem jointPower (a : K.A = 0) (h : K.H = 0) {x : ℝ} (hx : Band x) :
    1 ≤ K.m ∧ K.T x = 1/(1+K.m^2*(K.m^2-1)*x^2/4) := by
  obtain ⟨i,j⟩ := K.joint.mp ⟨a,h⟩
  have e : (K.c-K.d)^2 = K.m^2-1 := by
    linear_combination (K.c+K.d+1+K.m)*i - 2*j
  have b : K.B = 0 := by unfold H at h; linarith
  have f : K.C^2 = K.m^2*(K.m^2-1) := by rw [C,mul_pow,e]
  constructor
  · nlinarith [K.hm,sq_nonneg (K.c-K.d)]
  · rw [K.cancelTop h hx,topDen,f,b]
    ring

end Chain.Cell


end

noncomputable section
namespace Chain.Cell
open Filter Topology
variable (K : Cell)

/-- Power loss divided by the indicated power has positive limiting coefficient.
The coordinate for the loss is squared frequency. -/
def LossOrder (z : ℝ) (n : ℕ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousAt f z ∧ 0 < f z ∧
    ∀ x, Band x → 1-K.T x = (x-z)^n*f x

lemma loss {x : ℝ} (hx : Band x) : 1-K.T x = x*K.P x / K.W x := by
  have w := (K.wp hx).ne'
  unfold T
  field_simp
  unfold W
  ring

theorem acoustic (nf : ¬ K.Free) :
    K.LossOrder 0 (if K.A = 0 then if K.C = 0 then 3 else 2 else 1) := by
  have w : 0 < K.W 0 := by simp [W]
  split
  next a =>
    split
    next c =>
      have b : K.B ≠ 0 := fun e => nf (K.flat.mp ⟨a,e,c⟩)
      refine ⟨fun x => K.B^2 / K.W x,
        continuousAt_const.div (K.contW 0) w.ne', div_pos (sq_pos_of_ne_zero b) w, ?_⟩
      intro x hx
      rw [K.loss hx, P, a, c]
      ring
    next c =>
      refine ⟨fun x => (K.B^2*x+K.C^2*(4-x)/4)/K.W x,
        ContinuousAt.div (by fun_prop) (K.contW 0) w.ne', ?_, ?_⟩
      · apply div_pos _ w
        simp only [mul_zero,zero_add, sub_zero]
        positivity
      · intro x hx
        rw [K.loss hx, P,a]
        ring
  next a =>
    refine ⟨fun x => K.P x/K.W x, ContinuousAt.div ?_ (K.contW 0) w.ne', ?_, ?_⟩
    · unfold P; fun_prop
    · apply div_pos _ w
      simpa [P] using sq_pos_of_ne_zero a
    · intro x hx
      rw [K.loss hx]
      ring

theorem optical (nf : ¬ K.Free) (h : K.H = 0) (c : K.C = 0) :
    ∃ f : ℝ → ℝ, ContinuousAt f 4 ∧ 0 < f 4 ∧
      ∀ x, Band x → 1-K.T x = (4-x)*f x := by
  have b : K.B ≠ 0 := by
    intro e
    unfold H at h
    exact nf (K.flat.mp ⟨by linarith,e,c⟩)
  have hd : K.topDen 4 = 1 := by simp [topDen,c]
  refine ⟨fun x => x*K.B^2/K.topDen x,
    ContinuousAt.div (by fun_prop) (by unfold topDen; fun_prop) (by rw [hd]; norm_num), ?_, ?_⟩
  · dsimp only; rw [hd]; positivity
  · intro x hx
    have xx := hx.1
    have yy := sub_pos.mpr hx.2
    have hp : 0 < K.topDen x := by unfold topDen; positivity
    rw [K.cancelTop h hx]
    have hn := hp.ne'
    field_simp
    unfold topDen
    rw [c]
    ring

theorem jointDesign (a : K.A = 0) (h : K.H = 0) :
    K.c = (1+K.m+Real.sqrt (K.m^2-1))/2 ∧ K.d = (1+K.m-Real.sqrt (K.m^2-1))/2 ∨
    K.d = (1+K.m+Real.sqrt (K.m^2-1))/2 ∧ K.c = (1+K.m-Real.sqrt (K.m^2-1))/2 := by
  obtain ⟨i,j⟩ := K.joint.mp ⟨a,h⟩
  have e : (K.c-K.d)^2 = K.m^2-1 := by
    linear_combination (K.c+K.d+1+K.m)*i - 2*j
  rw [← e,Real.sqrt_sq_eq_abs]
  rcases le_total K.d K.c with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    left; constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    right; constructor <;> linarith

theorem construct (m : ℝ) (hm : 1 ≤ m) :
    ∃ J : Cell, J.m = m ∧ J.A = 0 ∧ J.H = 0 := by
  let z := Real.sqrt (m^2-1)
  have hz : z^2 = m^2-1 := Real.sq_sqrt (by nlinarith)
  have hp : 0 < (1+m+z)/2 := by linarith [show 0 ≤ z from Real.sqrt_nonneg _]
  have hn : 0 < (1+m-z)/2 := by nlinarith [sq_nonneg (z-(1+m))]
  let J : Cell := ⟨m,(1+m+z)/2,(1+m-z)/2,by linarith,hp,hn⟩
  refine ⟨J,rfl,J.joint.mpr ?_⟩
  dsimp [J]
  constructor
  · ring
  · linear_combination -1/2 * hz

end Chain.Cell

namespace Chain.Cell
open Complex
variable (K : Cell)

/-- Displacements at -2,-1,1,2 supplied by the two plane waves.
The two Hooke laws use compliance. The three other equations are force balance. -/
def Sites (x : ℝ) (r t : ℂ) : Prop :=
  let l := 1 + r
  let ll := 1 + g x + (1 + h x)*r
  let rr := (1 + h x)*t
  ∃ f y j : ℂ, f = l-ll-(x : ℂ)*l ∧ y-l = (K.c : ℂ)*f ∧
    j = f-(K.m : ℂ)*x*y ∧ t-y = (K.d : ℂ)*j ∧ rr-t = j-(x : ℂ)*t

theorem sites {x : ℝ} (hx : Band x) (r t : ℂ) :
    K.Sites x r t ↔ r = K.R x ∧ t = K.S x := by
  rw [← K.solve hx]
  have left : 1+r-(1+g x+(1+h x)*r)-(x : ℂ)*(1+r) = h x+g x*r := by
    linear_combination -(1+r)*(dispersion hx).2
  have right (j : ℂ) : (1+h x)*t-t = j-(x : ℂ)*t ↔ j = -g x*t := by
    constructor
    · intro a
      linear_combination t*(dispersion hx).2 - a
    · intro a
      linear_combination t*(dispersion hx).2 - a
  unfold Sites Match
  dsimp only
  rw [left]
  constructor
  · rintro ⟨f,y,j,rfl,hy,rfl,ht,he⟩
    rw [sub_eq_iff_eq_add'] at hy ht
    subst y
    exact ⟨ht,(right _).mp he⟩
  · rintro ⟨ht,he⟩
    exact ⟨_,_,_,rfl,sub_eq_iff_eq_add'.mpr rfl,rfl,sub_eq_iff_eq_add'.mpr ht,
      (right _).mpr he⟩

theorem topClear : (if K.H = 0 then 1/(1+4*K.C^2) else (0:ℝ)) = 1 ↔
    K.c = K.d ∧ (K.c = 1/2 ∨ K.c = (1+1/K.m)/2) := by
  rw [← K.branches]
  split
  next e =>
    rw [div_eq_iff (by positivity : (1+4*K.C^2) ≠ 0)]
    constructor
    · intro h
      exact ⟨e, sq_eq_zero_iff.mp (by linarith)⟩
    · rintro ⟨_,c⟩
      rw [c]
      ring
  next e => simp [e]

end Chain.Cell
end
open Chain.Cell
#print axioms Chain.dispersion
#print axioms Chain.Cell.transfer
#print axioms Chain.Cell.numerator
#print axioms Chain.Cell.norms
#print axioms Chain.Cell.solve
#print axioms Chain.Cell.powers
#print axioms Chain.Cell.matching
#print axioms Chain.Cell.reflection
#print axioms Chain.Cell.twoPoint
#print axioms Chain.Cell.full
#print axioms Chain.Cell.count
#print axioms Chain.Cell.location
#print axioms Chain.Cell.none
#print axioms Chain.Cell.orderAtRoot
#print axioms Chain.Cell.lower
#print axioms Chain.Cell.upper
#print axioms Chain.Cell.branches
#print axioms Chain.Cell.threshold
#print axioms Chain.Cell.joint
#print axioms Chain.Cell.jointPower
#print axioms Chain.Cell.acoustic
#print axioms Chain.Cell.optical
#print axioms Chain.Cell.jointDesign
#print axioms Chain.Cell.construct
#print axioms Chain.Cell.sites
#print axioms Chain.Cell.topClear
