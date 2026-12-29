/- Independent rotation and central mass for the square ring.
   Coordinates and parameter conventions are specified in the accompanying paper. -/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

noncomputable section
open Set Real
namespace Square

/- Midpoint ray, in half-side units. R is the nearer distance for x positive. -/
def A (x : ℝ) := (x-1)^2+1
def R (x : ℝ) := √(A x)
def P (x : ℝ) := -3*x^3+7*x^2-5*x+2
def T (x : ℝ) := 8*x^4-41*x^3+55*x^2-28*x+8
def D (x : ℝ) := 32*x^3-123*x^2+110*x-28
def G (x : ℝ) := (x-1)/x/(R x)^3
def J (x : ℝ) := x^2*P x/(R x)^5
def K (m x : ℝ) := m/x^3+2*(G x+G (-x))
def E (x : ℝ) := (2/3)*(J x-J (-x))
def H (x : ℝ) := T x*(R (-x))^7
def Q (x : ℝ) := H x-H (-x)

lemma ap (x : ℝ) : 0 < A x := by unfold A; positivity
lemma rp (x : ℝ) : 0 < R x := Real.sqrt_pos.2 (ap x)
lemma rs (x : ℝ) : R x ^ 2 = A x := Real.sq_sqrt (ap x).le

lemma rd (x : ℝ) : HasDerivAt R ((x-1)/R x) x := by
  have h : HasDerivAt A (2*(x-1)) x := by
    convert (((hasDerivAt_id' x).sub_const 1).pow 2).add_const 1 using 1
    norm_num
  convert h.sqrt (ap x).ne' using 1
  unfold R
  ring

lemma gd {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt G (P x/x^2/(R x)^5) x := by
  have hr := (rp x).ne'
  have h := ((hasDerivAt_id' x).sub_const 1).div (hasDerivAt_id' x) hx
  convert h.div ((rd x).pow 3) (pow_ne_zero 3 hr) using 1
  norm_num
  field_simp
  unfold P
  have e := rs x
  unfold A at e
  linear_combination - x^3*(R x)^7*e

lemma jd (x : ℝ) : HasDerivAt J (x*T x/(R x)^7) x := by
  have hr := (rp x).ne'
  have i := hasDerivAt_id' x
  have h : HasDerivAt P (-9*x^2+14*x-5) x := by
    convert ((((i.pow 3).const_mul (-3)).add ((i.pow 2).const_mul 7)).sub
      (i.const_mul 5)).add_const 2 using 1
    ring
  convert ((i.pow 2).mul h).div ((rd x).pow 5) (pow_ne_zero 5 hr) using 1
  norm_num
  field_simp
  unfold T P
  have e := rs x
  unfold A at e
  linear_combination - (R x)^11*(2*x*(-3*x^3+7*x^2-5*x+2)+x^2*(-9*x^2+14*x-5))*e

lemma kd (m : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (K m) (3*(E x-m)/x^4) x := by
  have i := hasDerivAt_id' x
  have h := (gd hx.ne').add ((gd (neg_ne_zero.mpr hx.ne')).comp x i.neg)
  convert ((hasDerivAt_const x m).div (i.pow 3) (pow_ne_zero 3 hx.ne')).add
    (h.const_mul 2) using 1
  norm_num
  unfold E J
  have a := rp x
  have b := rp (-x)
  field_simp
  ring

lemma ed (x : ℝ) :
    HasDerivAt E (2*x*Q x/(3*(R x)^7*(R (-x))^7)) x := by
  convert ((jd x).sub ((jd (-x)).comp x (hasDerivAt_id' x).neg)).const_mul (2/3) using 1
  unfold Q H
  rw [neg_neg]
  have a := rp x
  have b := rp (-x)
  field_simp
  ring

lemma hd (x : ℝ) :
    HasDerivAt H ((R (-x))^5*(D x*A (-x)+7*(x+1)*T x)) x := by
  have i := hasDerivAt_id' x
  have h : HasDerivAt T (D x) x := by
    convert (((((i.pow 4).const_mul 8).sub ((i.pow 3).const_mul 41)).add
      ((i.pow 2).const_mul 55)).sub (i.const_mul 28)).add_const 8 using 1
    unfold D
    ring
  convert h.mul (((rd (-x)).comp x i.neg).pow 7) using 1
  rw [← rs]
  have a := rp (-x)
  field_simp
  ring

lemma ec : Continuous E := continuous_iff_continuousAt.2 fun x => (ed x).continuousAt
lemma qc : Continuous Q := by
  have h : Continuous H := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  exact h.sub (h.comp continuous_neg)
end Square



noncomputable section
open Set Real
namespace Square

lemma TnegArg {x : ℝ} (h : 0 < x) : 0 < T (-x) := by
  unfold T
  ring_nf
  positivity

/- The polynomial comparison avoids squaring a difference of radicals. -/
lemma Qleft {x : ℝ} (h : 0 < x) (h1 : x ≤ 1) : 0 < Q x := by
  have z : x^2 ≤ 1 := by nlinarith
  have zz : (x^2)^2 ≤ x^2 := by nlinarith [sq_nonneg x]
  have zzz : (x^2)^3 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_left zz (sq_nonneg x)]
  have v : 0 < 5*(x^2)^4 - 71*(x^2)^3 - 178*(x^2)^2 + 196*x^2 + 168 := by
    linarith [sq_nonneg ((x^2)^2)]
  let s := x^2+2
  have sm : 0 < s-x := by unfold s; nlinarith
  have sp : 0 < s+x := by linarith
  have a := ap x
  have b := ap (-x)
  have t := TnegArg h
  have u : T (-x)*A x^3*(s-x) < T x*A (-x)^3*(s+x) := by
    have iden : T x*A (-x)^3*(s+x) - T (-x)*A x^3*(s-x) =
        6*x^3*(5*(x^2)^4 - 71*(x^2)^3 - 178*(x^2)^2 + 196*x^2 + 168) := by
      unfold T A s
      ring
    apply sub_pos.mp
    rw [iden]
    positivity
  have r := rp x
  have rb := rp (-x)
  have w : R x*(s+x) < R (-x)*(s-x) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, rs, rs]
    unfold A s
    nlinarith [pow_pos h 3]
  have tu : 0 < T x*A (-x)^3 := pos_of_mul_pos_left
    (lt_trans (by positivity : 0 < T (-x)*A x^3*(s-x)) u) sp.le
  unfold Q H
  rw [neg_neg]
  apply sub_pos.mpr
  have seven (y : ℝ) : R y ^ 7 = A y ^ 3 * R y := by
    rw [← rs y]; ring
  rw [seven,seven]
  apply lt_of_mul_lt_mul_right _ sm.le
  calc
    _ = T (-x)*A x^3*(s-x)*R x := by ring
    _ < T x*A (-x)^3*(s+x)*R x := mul_lt_mul_of_pos_right u r
    _ = T x*A (-x)^3*(R x*(s+x)) := by ring
    _ < T x*A (-x)^3*(R (-x)*(s-x)) := mul_lt_mul_of_pos_left w tu
    _ = _ := by ring

lemma Tshift (x : ℝ) : T x =
    2-9*(x-1)-20*(x-1)^2-(x-1)^3*(9-8*(x-1)) := by unfold T; ring

lemma Qright {x : ℝ} (l : 6/5 ≤ x) (u : x ≤ 2) : Q x < 0 := by
  have h : 0 < x := by linarith
  have t : T x < 0 := by
    rw [Tshift]
    have w : 0 ≤ x-1 := by linarith
    have e : 0 ≤ 9-8*(x-1) := by linarith
    nlinarith [mul_nonneg (pow_nonneg w 3) e, sq_nonneg (x-6/5)]
  have tn := TnegArg h
  have r := rp x
  exact sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos t (pow_pos (rp (-x)) 7))
    (by unfold H; rw [neg_neg]; positivity))

lemma Qslope {x : ℝ} (l : 1 ≤ x) (u : x ≤ 6/5) :
    HasDerivAt Q ((R (-x))^5*(D x*A (-x)+7*(x+1)*T x) +
      (R x)^5*(D (-x)*A x+7*(-x+1)*T (-x))) x ∧ deriv Q x < 0 := by
  have h : 0 < x := by linarith
  have w : 0 ≤ x-1 := by linarith
  have e : 0 ≤ 9-8*(x-1) := by linarith
  have t : T x ≤ 2 := by
    rw [Tshift]; linarith [mul_nonneg (pow_nonneg w 3) e, sq_nonneg (x-1)]
  have d : D x ≤ -9 := by
    have a : 0 ≤ 27-32*(x-1) := by linarith
    unfold D
    nlinarith [mul_nonneg (sq_nonneg (x-1)) a]
  have b : 5 ≤ A (-x) := by unfold A; nlinarith
  have m : D x*A (-x)+7*(x+1)*T x < 0 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr d) (ap (-x)).le,
      mul_le_mul_of_nonneg_left t (show 0 ≤ x+1 by linarith)]
  have n : D (-x) < 0 := by unfold D; nlinarith [pow_pos h 3]
  have o : D (-x)*A x+7*(-x+1)*T (-x) < 0 :=
    add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos n (ap x))
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (TnegArg h).le)
  have g := (hd x).sub ((hd (-x)).comp x (hasDerivAt_id' x).neg)
  simp only [neg_neg, mul_neg, mul_one, sub_neg_eq_add] at g
  refine ⟨g, ?_⟩
  change deriv (fun y => H y - (H ∘ Neg.neg) y) x < 0
  rw [g.deriv]
  exact add_neg (mul_neg_of_pos_of_neg (pow_pos (rp _) 5) m)
    (mul_neg_of_pos_of_neg (pow_pos (rp _) 5) o)

lemma Efar {x : ℝ} (h : 2 ≤ x) : E x < 0 := by
  have a : 0 < x := by linarith
  have n : P x < 0 := by
    rw [show P x = -3*(x-2)^3-11*(x-2)^2-13*(x-2)-4 by unfold P; ring]
    linarith [pow_nonneg (sub_nonneg.mpr h) 3, sq_nonneg (x-2)]
  have p : 0 < P (-x) := by unfold P; ring_nf; positivity
  exact mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 2/3)
    (sub_neg.mpr (lt_trans (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos a 2) n) (pow_pos (rp _) 5))
        (div_pos (mul_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr a.ne')) p)
          (pow_pos (rp _) 5))))

end Square


noncomputable section
open Set Real
namespace Square

lemma cross {f : ℝ → ℝ} {a b v : ℝ} (ab : a < b) (h : ContinuousOn f (Icc a b))
    (l : f a < v) (r : v < f b) : ∃ x ∈ Ioo a b, f x = v := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc ab.le h (show v ∈ Icc (f a) (f b) from ⟨l.le,r.le⟩)
  exact ⟨x, ⟨hx.1.lt_of_ne (fun w => l.ne ((congrArg f w).trans e)),
    hx.2.lt_of_ne (fun w => r.ne (e.symm.trans (congrArg f w)))⟩, e⟩

lemma down {f : ℝ → ℝ} {a b v : ℝ} (ab : a < b) (h : ContinuousOn f (Icc a b))
    (l : v < f a) (r : f b < v) : ∃ x ∈ Ioo a b, f x = v := by
  obtain ⟨x,hx,e⟩ := cross ab h.neg (neg_lt_neg l) (neg_lt_neg r)
  exact ⟨x,hx,neg_injective e⟩

structure Peak (c : ℝ) : Prop where
  low : 1 < c
  high : c < 6/5
  zero : Q c = 0
  slope : deriv Q c < 0
  up : StrictMonoOn E (Icc 0 c)
  dn : StrictAntiOn E (Icc c 2)

lemma peak_exists : ∃ c, Peak c := by
  have h : StrictAntiOn Q (Icc 1 (6/5)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) qc.continuousOn
    rw [interior_Icc]
    exact fun x hx => (Qslope hx.1.le hx.2.le).2
  obtain ⟨c,hc,e⟩ := down (by norm_num : (1:ℝ) < 6/5) qc.continuousOn
    (Qleft zero_lt_one le_rfl) (Qright le_rfl (by norm_num))
  have cm : c ∈ Icc (1:ℝ) (6/5) := ⟨hc.1.le,hc.2.le⟩
  refine ⟨c,hc.1,hc.2,e,(Qslope cm.1 cm.2).2,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ec.continuousOn
    rw [interior_Icc]
    intro x hx
    have q : 0 < Q x := by
      rcases le_total x 1 with l|l
      · exact Qleft hx.1 l
      · rw [← e]
        exact h ⟨l,hx.2.le.trans cm.2⟩ cm hx.2
    rw [(ed x).deriv]
    have a := hx.1
    have b := rp x
    have d := rp (-x)
    positivity
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ec.continuousOn
    rw [interior_Icc]
    intro x hx
    have q : Q x < 0 := by
      rcases le_total (6/5) x with l|l
      · exact Qright l hx.2.le
      · rw [← e]
        exact h cm ⟨cm.1.trans hx.1.le,l⟩ hx.1
    rw [(ed x).deriv]
    have a : 0 < x := lt_trans zero_lt_one (hc.1.trans hx.1)
    have b := rp x
    have d := rp (-x)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) q) (by positivity)

lemma ez : E 0 = 0 := by simp [E]
lemma Peak.cp {c : ℝ} (h : Peak c) : 0 < c := zero_lt_one.trans h.low
lemma Peak.ct {c : ℝ} (h : Peak c) : c < 2 := by linarith [h.high]
lemma Peak.mp {c : ℝ} (h : Peak c) : 0 < E c := by
  rw [← ez] -- use E 0 as the lower value
  exact h.up ⟨le_rfl,h.cp.le⟩ ⟨h.cp.le,le_rfl⟩ h.cp

lemma kc (m : ℝ) : ContinuousOn (K m) (Ioi 0) :=
  fun _ hx => (kd m hx).continuousAt.continuousWithinAt

lemma ka {m x y : ℝ} (x0 : 0 < x) (xy : x < y)
    (h : ∀ z ∈ Ioo x y, E z < m) : K m y < K m x := by
  have a : StrictAntiOn (K m) (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ((kc m).mono (fun _ hz => x0.trans_le hz.1))
    rw [interior_Icc]
    intro z hz
    have zp := x0.trans hz.1
    rw [(kd m zp).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (sub_neg.mpr (h _ hz))) (pow_pos zp 4)
  exact a (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy

lemma km {m x y : ℝ} (x0 : 0 < x) (xy : x < y)
    (h : ∀ z ∈ Ioo x y, m < E z) : K m x < K m y := by
  have a : StrictMonoOn (K m) (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((kc m).mono (fun _ hz => x0.trans_le hz.1))
    rw [interior_Icc]
    intro z hz
    have zp := x0.trans hz.1
    rw [(kd m zp).deriv]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr (h _ hz))) (pow_pos zp 4)
  exact a (left_mem_Icc.mpr xy.le) (right_mem_Icc.mpr xy.le) xy


structure Turns (m p q : ℝ) : Prop where
  pos : 0 < p
  lt : p < q
  ep : E p = m
  eq : E q = m
  left : StrictAntiOn (K m) (Ioc 0 p)
  mid : StrictMonoOn (K m) (Icc p q)
  right : StrictAntiOn (K m) (Ici q)
  stat : ∀ x, 0 < x → (E x = m ↔ x = p ∨ x = q)

lemma Peak.two {c m : ℝ} (h : Peak c) (hm : 0 < m) (ml : m < E c) :
    ∃ p q, p < c ∧ c < q ∧ q < 2 ∧ Turns m p q := by
  obtain ⟨p,hp,ep⟩ := cross h.cp ec.continuousOn (ez.trans_lt hm) ml
  obtain ⟨q,hq,eq⟩ := down h.ct ec.continuousOn ml ((Efar le_rfl).trans hm)
  have pm : p ∈ Icc (0:ℝ) c := ⟨hp.1.le,hp.2.le⟩
  have qm : q ∈ Icc c (2:ℝ) := ⟨hq.1.le,hq.2.le⟩
  have pq := hp.2.trans hq.1
  have l : ∀ x, 0 < x → x < p → E x < m := fun x x0 xp =>
    (h.up ⟨x0.le,(xp.trans hp.2).le⟩ pm xp).trans_eq ep
  have r : ∀ x, q < x → E x < m := by
    intro x qx
    rcases le_total x 2 with a|a
    · exact (h.dn qm ⟨(hq.1.trans qx).le,a⟩ qx).trans_eq eq
    exact (Efar a).trans hm
  have i : ∀ x, p < x → x < q → m < E x := by
    intro x px xq
    rcases le_total x c with a|a
    · exact ep.symm.trans_lt (h.up pm ⟨(hp.1.trans px).le,a⟩ px)
    exact eq.symm.trans_lt (h.dn ⟨a,(xq.trans hq.2).le⟩ qm xq)
  refine ⟨p,q,hp.2,hq.1,hq.2,hp.1,pq,ep,eq,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    exact ka hx.1 xy fun z hz => l z (hx.1.trans hz.1) (hz.2.trans_le hy.2)
  · intro x hx y hy xy
    exact km (hp.1.trans_le hx.1) xy fun z hz =>
      i z (hx.1.trans_lt hz.1) (hz.2.trans_le hy.2)
  · intro x hx y hy xy
    exact ka ((hp.1.trans pq).trans_le hx) xy fun z hz => r z (lt_of_le_of_lt hx hz.1)
  · intro x x0
    constructor
    · intro e
      rcases lt_trichotomy x p with a|a|a
      · exact False.elim ((l x x0 a).ne e)
      · exact Or.inl a
      rcases lt_trichotomy x q with b|b|b
      · exact False.elim ((i x a b).ne e.symm)
      · exact Or.inr b
      exact False.elim ((r x b).ne e)
    rintro (rfl|rfl) <;> assumption

lemma Peak.one {c m : ℝ} (h : Peak c) (ml : E c ≤ m) :
    StrictAntiOn (K m) (Ioi 0) := by
  have l : ∀ x, 0 < x → x < c → E x < m := fun x x0 xc =>
    (h.up ⟨x0.le,xc.le⟩ ⟨h.cp.le,le_rfl⟩ xc).trans_le ml
  have r : ∀ x, c < x → E x < m := by
    intro x cx
    rcases le_total x 2 with a|a
    · exact (h.dn ⟨le_rfl,h.ct.le⟩ ⟨cx.le,a⟩ cx).trans_le ml
    exact ((Efar a).trans h.mp).trans_le ml
  intro x hx y hy xy
  change 0 < x at hx
  rcases le_or_gt y c with a|a
  · exact ka hx xy fun z hz => l z (hx.trans hz.1) (hz.2.trans_le a)
  rcases le_or_gt c x with b|b
  · exact ka hx xy fun z hz => r z (b.trans_lt hz.1)
  exact (ka h.cp a fun z hz => r z hz.1).trans (ka hx b fun z hz => l z (hx.trans hz.1) hz.2)

lemma stationary {m x : ℝ} (hx : 0 < x) : deriv (K m) x = 0 ↔ E x = m := by
  rw [(kd m hx).deriv]
  simp [div_eq_zero_iff, hx.ne', sub_eq_zero]

end Square


noncomputable section
open Set Real
namespace Square

lemma kpos {m x : ℝ} (hm : 0 < m) (h : 1 ≤ x) : 0 < K m x := by
  have a : 0 < x := by linarith
  have b := rp x
  have c := rp (-x)
  have d := sub_nonneg.mpr h
  unfold K G
  rw [show (-x-1)/(-x)=(x+1)/x by ring]
  positivity

def clearK (m k x : ℝ) := m-k*x^3+
  2*x^2*((x-1)/(R x)^3+(x+1)/(R (-x))^3)

lemma clearEq {m k x : ℝ} (hx : 0 < x) : clearK m k x = (K m x-k)*x^3 := by
  unfold clearK K G
  have a := rp x
  have b := rp (-x)
  field_simp
  ring

lemma before {m k y : ℝ} (hm : 0 < m) (hy : 0 < y) (h : K m y < k) :
    ∃ x ∈ Ioo 0 y, K m x = k := by
  have rc : Continuous R := continuous_iff_continuousAt.2 fun x => (rd x).continuousAt
  have co : Continuous (clearK m k) := by
    unfold clearK
    refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop) ?_)
    exact Continuous.add (Continuous.div (by fun_prop) (by fun_prop)
      (fun x => pow_ne_zero _ (rp x).ne')) (Continuous.div (by fun_prop) (by fun_prop)
      (fun x => pow_ne_zero _ (rp (-x)).ne'))
  have a : 0 < clearK m k 0 := by simpa [clearK] using hm
  have b : clearK m k y < 0 := by
    rw [clearEq hy]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (pow_pos hy _)
  obtain ⟨x,hx,e⟩ := down hy co.continuousOn a b
  rw [clearEq hx.1] at e
  exact ⟨x,hx,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hx.1.ne'))⟩

lemma rbound (x : ℝ) : |x-1| ≤ R x ^ 3 := by
  have a : |x-1| ≤ R x := by
    apply le_of_lt
    apply lt_of_pow_lt_pow_left₀ 2 (rp x).le
    rw [sq_abs,rs]
    unfold A
    linarith
  have b : 1 ≤ R x ^ 2 := by rw [rs]; unfold A; nlinarith [sq_nonneg (x-1)]
  calc
    _ ≤ R x := a
    _ = 1 * R x := by ring
    _ ≤ R x ^ 2 * R x := mul_le_mul_of_nonneg_right b (rp x).le
    _ = _ := by ring

lemma ksmall {m k y : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ∃ x, y < x ∧ 1 < x ∧ K m x < k := by
  obtain ⟨x,hx⟩ := exists_gt (max (max y 1) ((m+4)/k))
  obtain ⟨hy,h1⟩ := max_lt_iff.mp (max_lt_iff.mp hx).1
  have a : 0 < x := by linarith
  have b : m+4 < x*k := (div_lt_iff₀ hk).mp (max_lt_iff.mp hx).2
  have c : m/x^3 ≤ m/x :=
    div_le_div_of_nonneg_left hm.le a (by nlinarith [mul_nonneg (show 0 ≤ x^2-1 by nlinarith) a.le])
  have d : G x ≤ 1/x := by
    unfold G
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right ((div_le_one (pow_pos (rp x) 3)).mpr
      ((le_abs_self _).trans (rbound x))) a.le
  have e : G (-x) ≤ 1/x := by
    unfold G
    rw [show (-x-1)/(-x)=(x+1)/x by ring,div_right_comm]
    apply div_le_div_of_nonneg_right _ a.le
    apply (div_le_one (pow_pos (rp _) _)).mpr
    exact le_trans (by linarith [neg_le_abs (-x-1)]) (rbound (-x))
  refine ⟨x,hy,h1,?_⟩
  have g : (m+4)/x < k := (div_lt_iff₀ a).mpr (by linarith)
  unfold K
  rw [show (m+4)/x = m/x+2*(1/x+1/x) by ring] at g
  linarith

end Square


noncomputable section
open Set Real
namespace Square

/- Exact cardinality via an exhaustive finite set of distinct witnesses. -/
def Count {α : Type} (p : α → Prop) (n : ℕ) :=
  ∃ s : Finset α, (∀ x, x ∈ s ↔ p x) ∧ s.card = n

lemma Count.congr {α : Type} {p q : α → Prop} {n : ℕ} (h : Count p n)
    (e : ∀ x, p x ↔ q x) : Count q n := by
  obtain ⟨s,hs,hc⟩ := h
  exact ⟨s,fun x => (hs x).trans (e x),hc⟩

lemma Count.sum {α : Type} {p q : α → Prop} {n l : ℕ} (h : Count p n)
    (g : Count q l) (d : ∀ x, p x → q x → False) : Count (fun x => p x ∨ q x) (n+l) := by
  classical
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := g
  exact ⟨s ∪ t,fun x => by simp [hs,ht],Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun {x} a b => d x ((hs x).mp a) ((ht x).mp b))⟩

lemma Count.single {α : Type} {p : α → Prop} {x : α} (h : p x)
    (u : ∀ y, p y → y = x) : Count p 1 := by
  classical
  exact ⟨{x},fun y => Finset.mem_singleton.trans ⟨fun e => e.symm ▸ h,u y⟩,rfl⟩

open Classical in
def bit (p : Prop) : ℕ := if p then 1 else 0

lemma optional {s : Set ℝ} {f : ℝ → ℝ} {k : ℝ} {b : Prop}
    (h : InjOn f s) (e : (∃ x ∈ s, f x = k) ↔ b) :
    Count (fun x => x ∈ s ∧ f x = k) (bit b) := by
  classical
  by_cases a : b
  · obtain ⟨x,hx,ex⟩ := e.mpr a
    rw [bit,if_pos a]
    exact Count.single (x := x) ⟨hx,ex⟩ fun y hy => h hy.1 hx (hy.2.trans ex.symm)
  · rw [bit,if_neg a]
    exact ⟨∅,fun x => iff_of_false (by simp) (fun hx => a (e.mp ⟨x,hx⟩)),rfl⟩

def Root (m k x : ℝ) := 0 < x ∧ K m x = k

lemma kcc {a b m : ℝ} (ha : 0 < a) : ContinuousOn (K m) (Icc a b) :=
  (kc m).mono fun _ hx => ha.trans_le hx.1

lemma after {m k y : ℝ} (hm : 0 < m) (hk : 0 < k) (hy : 0 < y) (h : k < K m y) :
    ∃ x, y < x ∧ K m x = k := by
  obtain ⟨x,hx,_,he⟩ := ksmall (y := y) hm hk
  obtain ⟨z,hz,ez⟩ := down hx (kcc hy) h he
  exact ⟨z,hz.1,ez⟩

lemma uniqueBranch {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (u : StrictAntiOn (K m) (Ioi 0)) : Count (Root m k) 1 := by
  obtain ⟨y,_,hy,he⟩ := ksmall (y := 1) hm hk
  obtain ⟨x,hx,e⟩ := before hm (zero_lt_one.trans hy) he
  exact Count.single (x := x) ⟨hx.1,e⟩ fun z hz => u.injOn hz.1 hx.1 (hz.2.trans e.symm)

lemma Turns.qp {m p q : ℝ} (t : Turns m p q) : 0 < q := t.pos.trans t.lt
lemma Turns.gap {m p q : ℝ} (t : Turns m p q) : K m p < K m q :=
  t.mid ⟨le_rfl,t.lt.le⟩ ⟨t.lt.le,le_rfl⟩ t.lt

lemma firstBranch {m k p : ℝ} (hm : 0 < m) (hp : 0 < p)
    (u : StrictAntiOn (K m) (Ioc 0 p)) :
    Count (fun x => x ∈ Ioc 0 p ∧ K m x = k) (bit (K m p ≤ k)) := by
  apply optional u.injOn
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact u.antitoneOn hx ⟨hp,le_rfl⟩ hx.2
  intro h
  rcases h.eq_or_lt with a|a
  · exact ⟨p,⟨hp,le_rfl⟩,a⟩
  obtain ⟨x,hx,e⟩ := before hm hp a
  exact ⟨x,⟨hx.1,hx.2.le⟩,e⟩

lemma midBranch {m k p q : ℝ} (hp : 0 < p) (pq : p < q)
    (u : StrictMonoOn (K m) (Icc p q)) :
    Count (fun x => x ∈ Ioo p q ∧ K m x = k) (bit (K m p < k ∧ k < K m q)) := by
  apply optional (u.injOn.mono Ioo_subset_Icc_self)
  constructor
  · rintro ⟨x,hx,rfl⟩
    have xc : x ∈ Icc p q := ⟨hx.1.le,hx.2.le⟩
    exact ⟨u ⟨le_rfl,pq.le⟩ xc hx.1,u xc ⟨pq.le,le_rfl⟩ hx.2⟩
  exact fun h => cross pq (kcc hp) h.1 h.2

def number (l u k : ℝ) := bit (l ≤ k) + bit (l < k ∧ k < u) + bit (k ≤ u)

lemma Turns.count {m k p q : ℝ} (t : Turns m p q) (hm : 0 < m) (hk : 0 < k) :
    Count (Root m k) (number (K m p) (K m q) k) := by
  have a := firstBranch (k := k) hm t.pos t.left
  have b := midBranch (k := k) t.pos t.lt t.mid
  have d : Count (fun x => x ∈ Ici q ∧ K m x = k) (bit (k ≤ K m q)) := by
    apply optional t.right.injOn
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact t.right.antitoneOn (le_refl q) hx hx
    intro h
    rcases h.eq_or_lt with e|e
    · exact ⟨q,le_refl q,e.symm⟩
    obtain ⟨x,hx,ex⟩ := after hm hk t.qp e
    exact ⟨x,hx.le,ex⟩
  have ab := a.sum b fun x h g => (not_lt.mpr h.1.2) g.1.1
  have all := ab.sum d (by
    rintro x (h|h) g
    · exact (not_lt.mpr g.1) (h.1.2.trans_lt t.lt)
    exact (not_lt.mpr g.1) h.1.2)
  apply all.congr
  intro x
  simp only [mem_Ioc,mem_Ioo,mem_Ici,Root]
  constructor
  · rintro ((h|h)|h)
    · exact ⟨h.1.1,h.2⟩
    · exact ⟨t.pos.trans h.1.1,h.2⟩
    exact ⟨t.qp.trans_le h.1,h.2⟩
  rintro ⟨h,e⟩
  rcases le_or_gt x p with g|g
  · exact Or.inl (Or.inl ⟨⟨h,g⟩,e⟩)
  rcases le_or_gt q x with l|l
  · exact Or.inr ⟨l,e⟩
  exact Or.inl (Or.inr ⟨⟨g,l⟩,e⟩)
end Square


noncomputable section
open Set Real
namespace Square

def Z (t : ℝ) := √(1+t^2)
def core (m t : ℝ) := m/t^3 + 2/(Z t)^3
def vi (m t : ℝ) := core m t - 4/(1-t^2)^2
def vo (m t : ℝ) := core m t + 1/(t*(t-1)^2) + 1/(t*(t+1)^2)
def Vroot (m v t : ℝ) := (t ∈ Ioo 0 1 ∧ vi m t = v) ∨ (1 < t ∧ vo m t = v)
lemma zp (t : ℝ) : 0 < Z t := by unfold Z; positivity
lemma zc : Continuous Z := by unfold Z; fun_prop

lemma coreAnti {m : ℝ} (hm : 0 < m) : StrictAntiOn (core m) (Ioi 0) := by
  intro x hx y hy xy
  change 0 < x at hx
  have h : Z x < Z y := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact add_lt_add (div_lt_div_of_pos_left hm (pow_pos hx 3)
    (pow_lt_pow_left₀ xy hx.le (by decide)))
    (div_lt_div_of_pos_left (by norm_num) (pow_pos (zp x) 3)
      (pow_lt_pow_left₀ h (zp x).le (by decide)))

lemma viAnti {m : ℝ} (hm : 0 < m) : StrictAntiOn (vi m) (Ioo 0 1) := by
  intro x hx y hy xy
  have h : 0 < 1-y^2 := by nlinarith [hy.1,hy.2]
  have g : 1-y^2 < 1-x^2 := by nlinarith [hx.1]
  exact sub_lt_sub (coreAnti hm hx.1 hy.1 xy)
    (div_lt_div_of_pos_left (by norm_num) (pow_pos h 2)
      (pow_lt_pow_left₀ g h.le (by decide)))

lemma voAnti {m : ℝ} (hm : 0 < m) : StrictAntiOn (vo m) (Ioi 1) := by
  intro x hx y hy xy
  change 1 < x at hx
  have a := zero_lt_one.trans hx
  have b := a.trans xy
  have l : 0 < x-1 := by linarith
  refine add_lt_add (add_lt_add (coreAnti hm a b xy) ?_) ?_
  · exact div_lt_div_of_pos_left one_pos (by positivity) (by gcongr)
  · exact div_lt_div_of_pos_left one_pos (by positivity) (by gcongr)

lemma viOne {m : ℝ} (hm : 0 < m) (v : ℝ) :
    Count (fun t => t ∈ Ioo 0 1 ∧ vi m t = v) 1 := by
  let F := fun t : ℝ => (m+(2/(Z t)^3-v)*t^3)*(1-t^2)^2-4*t^3
  have co : Continuous F := by
    have g : Continuous (fun t => (2:ℝ)/(Z t)^3) :=
      continuous_const.div (zc.pow 3) fun t => pow_ne_zero _ (zp t).ne'
    unfold F
    fun_prop
  obtain ⟨x,hx,e⟩ := down zero_lt_one co.continuousOn
    (show 0 < F 0 by simpa [F] using hm) (show F 1 < 0 by norm_num [F])
  have a := hx.1
  have b : 0 < 1-x^2 := by nlinarith [hx.2]
  have iden : F x = (vi m x-v)*x^3*(1-x^2)^2 := by
    unfold F vi core
    have p := zp x
    field_simp
    ring
  rw [iden] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (pow_ne_zero 2 b.ne'))).resolve_right (pow_ne_zero 3 a.ne'))
  exact Count.single (x := x) ⟨hx,eq⟩ fun y hy => (viAnti hm).injOn hy.1 hx (hy.2.trans eq.symm)

lemma voOne {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Count (fun t => 1 < t ∧ vo m t = v) 1 := by
  obtain ⟨y,h⟩ := exists_gt (max 2 ((m+4)/v))
  obtain ⟨hy,b⟩ := max_lt_iff.mp h
  have a : 0 < y := by linarith
  have l : 1 < y := by linarith
  have z : y ≤ Z y := by
    unfold Z
    exact Real.le_sqrt a.le (by positivity) |>.mpr (by linarith)
  have c : y ≤ y^3 := by nlinarith [mul_nonneg a.le (show 0 ≤ y^2-1 by nlinarith)]
  have g : vo m y < v := by
    apply lt_of_le_of_lt _ (show (m+4)/y < v from (div_lt_iff₀ a).mpr (by linarith [(div_lt_iff₀ hv).mp b]))
    unfold vo core
    calc
      _ ≤ m/y + 2/y + 1/y + 1/y := by
        refine add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_left hm.le a c)
          (div_le_div_of_nonneg_left (by norm_num) a
            (c.trans (pow_le_pow_left₀ a.le z 3)))) ?_) ?_
        · exact div_le_div_of_nonneg_left zero_le_one a
            (le_mul_of_one_le_right a.le (by nlinarith))
        · exact div_le_div_of_nonneg_left zero_le_one a
            (le_mul_of_one_le_right a.le (by nlinarith))
      _ = (m+4)/y := by ring
  let F := fun t : ℝ => (core m t-v)*(t-1)^2+1/t+(t-1)^2/(t*(t+1)^2)
  have co : ContinuousOn F (Icc 1 y) := by
    intro t ht
    have p := zero_lt_one.trans_le ht.1
    have u := zp t
    have zt := zc.continuousAt (x := t)
    apply ContinuousAt.continuousWithinAt
    unfold F core
    fun_prop (disch := positivity)
  have iden : ∀ t, 1 < t → F t = (vo m t-v)*(t-1)^2 := by
    intro t ht
    have p := zero_lt_one.trans ht
    have u := sub_pos.mpr ht
    unfold F vo
    field_simp
    ring
  have r : F y < 0 := by
    rw [iden y l]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr g) (pow_pos (sub_pos.mpr l) 2)
  obtain ⟨x,hx,e⟩ := down l co (show 0 < F 1 by norm_num [F]) r
  rw [iden x hx.1] at e
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (pow_ne_zero 2 (sub_pos.mpr hx.1).ne'))
  exact Count.single (x := x) ⟨hx.1,eq⟩ fun y hy => (voAnti hm).injOn hy.1 hx.1 (hy.2.trans eq.symm)

lemma vertexCount {m v : ℝ} (hm : 0 < m) (hv : 0 < v) : Count (Vroot m v) 2 :=
  (viOne hm v).sum (voOne hm hv) fun _ h g => (not_lt.mpr h.1.2.le) g.1
end Square


noncomputable section
open Set Real
namespace Square

def a (d s : ℝ) := √(d-2*s)
def b (d s : ℝ) := √(d+2*s)
def diff (d s : ℝ) := 1/(a d s)^3 - 1/(b d s)^3
def tot (d s : ℝ) := 1/(a d s)^3 + 1/(b d s)^3
def phi (d s : ℝ) := 4*(2*d/(a d s*b d s)^3 + 1/(a d s*b d s)^2) /
    (a d s + b d s)

lemma factorDiff {d s : ℝ} (l : 0 < d-2*s) (r : 0 < d+2*s) :
    diff d s = s*phi d s := by
  have x : 0 < a d s := Real.sqrt_pos.mpr l
  have y : 0 < b d s := Real.sqrt_pos.mpr r
  have h : a d s ^ 2 = d-2*s := Real.sq_sqrt l.le
  have g : b d s ^ 2 = d+2*s := Real.sq_sqrt r.le
  have i : d = ((a d s)^2+(b d s)^2)/2 := by linarith
  have j : s = ((b d s)^2-(a d s)^2)/4 := by linarith
  unfold diff phi
  generalize a d s = u at x i j ⊢
  generalize b d s = v at y i j ⊢
  rw [i,j]
  field_simp
  ring

lemma phiMono {d x y : ℝ} (x0 : 0 ≤ x) (xy : x < y) (l : 0 < d-2*y) :
    phi d x < phi d y := by
  have d0 : 0 < d := by linarith
  have a1 : 0 < a d x := Real.sqrt_pos.mpr (by linarith)
  have b1 : 0 < b d x := Real.sqrt_pos.mpr (by linarith)
  have a2 : 0 < a d y := Real.sqrt_pos.mpr l
  have b2 : 0 < b d y := Real.sqrt_pos.mpr (by linarith)
  have h1 : a d x ^ 2 = d-2*x := Real.sq_sqrt (by linarith)
  have h2 : a d y ^ 2 = d-2*y := Real.sq_sqrt l.le
  have g1 : b d x ^ 2 = d+2*x := Real.sq_sqrt (by linarith)
  have g2 : b d y ^ 2 = d+2*y := Real.sq_sqrt (by linarith)
  have e : a d y*b d y < a d x*b d x := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,mul_pow,h1,h2,g1,g2]
    nlinarith
  have f : a d y+b d y < a d x+b d x := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith
  unfold phi
  have v := mul_pos a2 b2
  have w := mul_pos a1 b1
  apply lt_trans (div_lt_div_of_pos_left (by positivity) (add_pos a2 b2) f)
  apply div_lt_div_of_pos_right _ (add_pos a2 b2)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact add_lt_add (div_lt_div_of_pos_left (by positivity) (pow_pos v 3)
    (pow_lt_pow_left₀ e v.le (by decide))) (div_lt_div_of_pos_left one_pos
      (pow_pos v 2) (pow_lt_pow_left₀ e v.le (by decide)))

def loadAt (m u v : ℝ) := m/(√(u^2+v^2))^3 +
    tot (1+(u^2+v^2)) u + tot (1+(u^2+v^2)) v
def rate (k : ℝ) := 2*√2*k
/- Force equations in vertex coordinates. The quarter includes its first axis
   and excludes its second. The last two positivity checks exclude collisions. -/
def Balance (m k u v : ℝ) :=
  0 < u ∧ 0 ≤ v ∧ 0 < 1+(u^2+v^2)-2*u ∧ 0 < 1+(u^2+v^2)-2*v ∧
    u * (loadAt m u v - rate k) = diff (1+(u^2+v^2)) u ∧
    v * (loadAt m u v - rate k) = diff (1+(u^2+v^2)) v

lemma rays {m k u v : ℝ} (h : Balance m k u v) : v = 0 ∨ u = v := by
  obtain ⟨hu,hv,l,r,f,g⟩ := h
  rcases hv.eq_or_lt with e|e
  · exact Or.inl e.symm
  rw [factorDiff l (by nlinarith)] at f
  rw [factorDiff r (by nlinarith)] at g
  have w := (mul_left_cancel₀ hu.ne' f).symm.trans (mul_left_cancel₀ e.ne' g)
  rcases lt_trichotomy u v with a|a|a
  · exact False.elim ((phiMono hu.le a r).ne w)
  · exact Or.inr a
  exact False.elim ((phiMono hv a l).ne w.symm)

lemma axis_eq {m k t : ℝ} (p : 0 < t) (ne : t ≠ 1) :
    Balance m k t 0 ↔
      core m t + (t-1)/t/|t-1|^3+(t+1)/t/(t+1)^3 = rate k := by
  have l : 0 < 1+(t^2+(0:ℝ)^2)-2*t := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have r : 0 < 1+(t^2+(0:ℝ)^2)-2*0 := by nlinarith
  have d : a (1+(t^2+0^2)) t = |t-1| := by
    unfold a; rw [show 1+(t^2+(0:ℝ)^2)-2*t = (t-1)^2 by ring,Real.sqrt_sq_eq_abs]
  have e : b (1+(t^2+0^2)) t = t+1 := by
    unfold b; rw [show 1+(t^2+(0:ℝ)^2)+2*t = (t+1)^2 by ring,Real.sqrt_sq (by positivity)]
  have f : ∀ z, diff z 0 = 0 := by simp [diff,a,b]
  have g : tot (1+(t^2+0^2)) 0 = 2/(Z t)^3 := by simp [tot,a,b,Z]; ring
  simp only [Balance,p,le_refl,l,r,f,zero_mul,true_and,and_true]
  unfold loadAt
  rw [g]
  unfold tot diff core
  rw [d,e,show √(t^2+0^2) = t by simp [Real.sqrt_sq p.le]]
  have w : t*((t-1)/t/|t-1|^3) = (t-1)/|t-1|^3 := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ p.ne']
  have z : t*((t+1)/t/(t+1)^3) = (t+1)/(t+1)^3 := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ p.ne']
  constructor
  · intro h
    apply mul_left_cancel₀ p.ne'
    linear_combination h + w + z
  intro h
  linear_combination t*h - w - z

end Square


noncomputable section
open Set Real
namespace Square

lemma axis {m k t : ℝ} : Balance m k t 0 ↔ Vroot m (rate k) t := by
  by_cases h : 0 < t ∧ t ≠ 1
  · rw [axis_eq h.1 h.2]
    have p := h.1
    rcases lt_or_gt_of_ne h.2 with l|l
    · have e : core m t + (t-1)/t/|t-1|^3+(t+1)/t/(t+1)^3 = vi m t := by
        rw [abs_of_neg (sub_neg.mpr l)]
        have a := sub_pos.mpr l
        have b : 0 < 1-t^2 := by nlinarith
        unfold vi
        rw [neg_sub]
        field_simp
        ring
      simp [e,Vroot,p,l,not_lt.mpr l.le]
    · have e : core m t + (t-1)/t/|t-1|^3+(t+1)/t/(t+1)^3 = vo m t := by
        have a := sub_pos.mpr l
        rw [abs_of_pos a]
        unfold vo
        field_simp
        ring
      simp [e,Vroot,l,not_lt.mpr l.le]
  apply iff_of_false
  · intro g
    exact h ⟨g.1,fun e => by have w := g.2.2.1; rw [e] at w; norm_num at w⟩
  rintro (g|g)
  · exact h ⟨g.1.1,g.1.2.ne⟩
  exact h ⟨zero_lt_one.trans g.1,g.1.ne'⟩

lemma diag {m k x : ℝ} (h : 0 < x) : Balance m k (x/2) (x/2) ↔ K m x = k := by
  have r : 0 < √(2:ℝ) := by positivity
  have p : 0 < x/2 := by positivity
  have w : 1+((x/2)^2+(x/2)^2)-2*(x/2) = A x/2 := by unfold A; ring
  have g : 1+((x/2)^2+(x/2)^2)+2*(x/2) = A (-x)/2 := by unfold A; ring
  have l : 0 < 1+((x/2)^2+(x/2)^2)-2*(x/2) := w.symm ▸ half_pos (ap x)
  have u : a (1+((x/2)^2+(x/2)^2)) (x/2) = R x / √2 := by
    unfold a R; rw [w, Real.sqrt_div (ap _).le]
  have v : b (1+((x/2)^2+(x/2)^2)) (x/2) = R (-x) / √2 := by
    unfold b R; rw [g, Real.sqrt_div (ap _).le]
  have c : √((x/2)^2+(x/2)^2) = x / √2 := by
    rw [show (x/2)^2+(x/2)^2=x^2/2 by ring,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq h.le]
  simp only [Balance,p,p.le,l,true_and,and_self]
  have iden : x/2*(loadAt m (x/2) (x/2)-rate k) -
      diff (1+((x/2)^2+(x/2)^2)) (x/2) = x*√2*(K m x-k) := by
    unfold loadAt tot diff rate K G
    rw [u,v,c]
    have j := rp x
    have i := rp (-x)
    simp only [div_pow,show (√(2:ℝ))^3 = 2*√2 by rw [pow_succ,Real.sq_sqrt (by norm_num)]]
    field_simp
    ring
  rw [← sub_eq_zero,iden,mul_eq_zero,or_iff_right (mul_pos h r).ne',sub_eq_zero]

def Quarter (m k : ℝ) (p : ℝ × ℝ) := Balance m k p.1 p.2
/- A point is encoded by its quarter-turn index and the two coordinates
   after undoing that turn. Balance enforces the half-open sector. -/
def Equilibrium (m k : ℝ) (z : Fin 4 × (ℝ × ℝ)) := Quarter m k z.2

lemma Count.map {α β : Type} {P : α → Prop} {n : ℕ} (h : Count P n)
    {f : α → β} (i : Function.Injective f) :
    Count (fun y => ∃ x, P x ∧ f x = y) n := by
  classical
  obtain ⟨s,hs,rfl⟩ := h
  exact ⟨s.image f,fun y => by simp [hs],Finset.card_image_of_injective s i⟩

lemma liftCount {m k : ℝ} {n : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hc : Count (Root m k) n) : Count (Equilibrium m k) (4*(2+n)) := by
  have hv := vertexCount hm (show 0 < rate k by unfold rate; positivity)
  have a := hv.map (f := fun t => (t,(0:ℝ))) (fun _ _ h => congrArg Prod.fst h)
  have b := hc.map (f := fun x => (x/2,x/2)) (by
    intro x y h
    have e : x/2 = y/2 := congrArg Prod.fst h
    linarith)
  have g : Count (Quarter m k) (2+n) := by
    apply (a.sum b (by
      rintro _ ⟨t,_,rfl⟩ ⟨x,h,e⟩
      have w : x/2 = 0 := congrArg Prod.snd e
      linarith [h.1])).congr
    rintro ⟨u,v⟩
    change _ ↔ Balance m k u v
    constructor
    · rintro (⟨t,h,e⟩|⟨x,h,e⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact axis.mpr h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (diag h.1).mpr h.2
    intro h
    rcases rays h with rfl|rfl
    · exact Or.inl ⟨u,axis.mp h,rfl⟩
    have p := h.1
    have e : 2*u/2 = u := by ring
    exact Or.inr ⟨2*u,⟨by positivity,(diag (by positivity : 0 < 2*u)).mp (by rwa [e])⟩,
      by simp only [e]⟩
  obtain ⟨s,hs,e⟩ := g
  exact ⟨(Finset.univ : Finset (Fin 4)) ×ˢ s,fun z => by simp [Equilibrium,hs],
    by simp [e]⟩
end Square


noncomputable section
open Set Real
namespace Square

lemma bitBound (b : Prop) : bit b ≤ 1 := by unfold bit; split <;> decide

theorem classification {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ∃ c, Peak c ∧
    (E c ≤ m → Count (Equilibrium m k) 12) ∧
    (m < E c → ∃ p q, p < c ∧ c < q ∧ q < 2 ∧ Turns m p q ∧
      K m p < K m q ∧ 0 < K m q ∧
      Count (Equilibrium m k) (4*(2+number (K m p) (K m q) k))) := by
  obtain ⟨c,h⟩ := peak_exists
  refine ⟨c,h,fun e => liftCount hm hk (uniqueBranch hm hk (h.one e)),?_⟩
  intro e
  obtain ⟨p,q,a,b,d,t⟩ := h.two hm e
  exact ⟨p,q,a,b,d,t,t.gap,kpos hm (h.low.trans b).le,liftCount hm hk (t.count hm hk)⟩

theorem bound {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ∃ n ≤ 20, Count (Equilibrium m k) n := by
  obtain ⟨c,_,one,two⟩ := classification hm hk
  rcases le_or_gt (E c) m with l|l
  · exact ⟨12,by decide,one l⟩
  obtain ⟨p,q,_,_,_,_,_,_,h⟩ := two l
  refine ⟨_,?_,h⟩
  unfold number
  have a := bitBound (K m p ≤ k)
  have b := bitBound (K m p < k ∧ k < K m q)
  have d := bitBound (k ≤ K m q)
  omega

theorem sharp : ∃ m k, 0 < m ∧ 0 < k ∧ Count (Equilibrium m k) 20 := by
  obtain ⟨c,h⟩ := peak_exists
  obtain ⟨m,hm,mc⟩ := exists_between h.mp
  obtain ⟨p,q,_,b,_,t⟩ := h.two hm mc
  obtain ⟨k,l,u⟩ := exists_between (max_lt (kpos hm (h.low.trans b).le) t.gap)
  obtain ⟨hk,kl⟩ := max_lt_iff.mp l
  have g := liftCount hm hk (t.count hm hk)
  have e : number (K m p) (K m q) k = 3 := by simp [number,bit,kl,kl.le,u,u.le]
  rw [e] at g
  exact ⟨m,k,hm,hk,g⟩
end Square


noncomputable section
open Set Real
namespace Square

def Inner (m k r x : ℝ) := x ∈ Ioo 0 r ∧ K m x = k

lemma innerAnti {m k r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (a : StrictAntiOn (K m) (Ioc 0 r)) :
    Count (Inner m k r) (bit (K m r < k)) := by
  apply optional (a.injOn.mono (show Ioo 0 r ⊆ Ioc 0 r from fun _ h => ⟨h.1,h.2.le⟩))
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact a ⟨hx.1,hx.2.le⟩ ⟨hr,le_rfl⟩ hx.2
  exact before hm hr

lemma innerTwo {m k r p : ℝ} (hm : 0 < m) (hp : 0 < p) (pr : p < r)
    (l : StrictAntiOn (K m) (Ioc 0 p)) (u : StrictMonoOn (K m) (Icc p r)) :
    Count (Inner m k r) (bit (K m p ≤ k) + bit (K m p < k ∧ k < K m r)) := by
  have a := firstBranch (k := k) hm hp l
  have b := midBranch (k := k) hp pr u
  apply (a.sum b fun _ h g => (not_lt.mpr h.1.2) g.1.1).congr
  intro x
  constructor
  · rintro (h|h)
    · exact ⟨⟨h.1.1,h.1.2.trans_lt pr⟩,h.2⟩
    exact ⟨⟨hp.trans h.1.1,h.1.2⟩,h.2⟩
  rintro ⟨⟨h,g⟩,e⟩
  rcases le_or_gt x p with a|a
  · exact Or.inl ⟨⟨h,a⟩,e⟩
  exact Or.inr ⟨⟨a,g⟩,e⟩

lemma Turns.innerThree {m k r p q : ℝ} (t : Turns m p q) (hm : 0 < m) (qr : q < r) :
    Count (Inner m k r) (bit (K m p ≤ k) + bit (K m p < k ∧ k < K m q) +
      bit (K m r < k ∧ k ≤ K m q)) := by
  have a := innerTwo (k := k) hm t.pos t.lt t.left t.mid
  have b : Count (fun x => x ∈ Ico q r ∧ K m x = k) (bit (K m r < k ∧ k ≤ K m q)) := by
    apply optional (t.right.injOn.mono (show Ico q r ⊆ Ici q from fun _ h => h.1))
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨t.right hx.1 qr.le hx.2,t.right.antitoneOn (le_refl q) hx.1 hx.1⟩
    rintro ⟨g,h⟩
    rcases h.eq_or_lt with e|e
    · exact ⟨q,⟨le_rfl,qr⟩,e.symm⟩
    obtain ⟨x,hx,w⟩ := down qr (kcc t.qp) e g
    exact ⟨x,⟨hx.1.le,hx.2⟩,w⟩
  apply (a.sum b fun _ h g => (not_lt.mpr g.1.1) h.1.2).congr
  intro x
  constructor
  · rintro (h|h)
    · exact ⟨⟨h.1.1,h.1.2.trans qr⟩,h.2⟩
    exact ⟨⟨t.qp.trans_le h.1.1,h.1.2⟩,h.2⟩
  rintro ⟨⟨h,g⟩,e⟩
  rcases lt_or_ge x q with a|a
  · exact Or.inl ⟨⟨h,a⟩,e⟩
  exact Or.inr ⟨⟨a,g⟩,e⟩

theorem insideSquare {m k : ℝ} (hm : 0 < m) :
    (E 1 ≤ m → Count (Inner m k 1) (bit (K m 1 < k))) ∧
    (m < E 1 → ∃ p ∈ Ioo 0 1, E p = m ∧ K m p < K m 1 ∧
      Count (Inner m k 1) (bit (K m p ≤ k)+bit (K m p < k ∧ k < K m 1))) := by
  obtain ⟨c,h⟩ := peak_exists
  have i := h.up.mono (show Icc 0 1 ⊆ Icc 0 c from fun _ g => ⟨g.1,g.2.trans h.low.le⟩)
  constructor
  · intro l
    apply innerAnti hm zero_lt_one
    intro x hx y hy xy
    exact ka hx.1 xy fun z hz => (i ⟨(hx.1.trans hz.1).le,hz.2.le.trans hy.2⟩
      ⟨zero_le_one,le_rfl⟩ (hz.2.trans_le hy.2)).trans_le l
  intro l
  obtain ⟨p,hp,e⟩ := cross zero_lt_one ec.continuousOn (ez.trans_lt hm) l
  have pc : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.le⟩
  have u : StrictMonoOn (K m) (Icc p 1) := by
    intro x hx y hy xy
    exact km (hp.1.trans_le hx.1) xy fun z hz => e.symm.trans_lt (i pc
      ⟨((hp.1.trans_le hx.1).trans hz.1).le,hz.2.le.trans hy.2⟩ (hx.1.trans_lt hz.1))
  refine ⟨p,hp,e,u ⟨le_rfl,hp.2.le⟩ ⟨hp.2.le,le_rfl⟩ hp.2,innerTwo hm hp.1 hp.2 ?_ u⟩
  intro x hx y hy xy
  exact ka hx.1 xy fun z hz => (i ⟨(hx.1.trans hz.1).le,(hz.2.le.trans hy.2).trans hp.2.le⟩
    pc (hz.2.trans_le hy.2)).trans_eq e

end Square


noncomputable section
open Set Real
namespace Square

/- On the two possible rays, use the vertex cutoff 1 and midpoint cutoff r. -/
def InRegion (m k r : ℝ) (z : Fin 4 × (ℝ × ℝ)) :=
  Equilibrium m k z ∧ (if z.2.2 = 0 then z.2.1 < 1 else 2*z.2.1 < r)

lemma liftInner {m k r : ℝ} {n : ℕ} (hm : 0 < m)
    (hc : Count (Inner m k r) n) : Count (InRegion m k r) (4*(1+n)) := by
  have a := (viOne hm (rate k)).map (f := fun t => (t,(0:ℝ)))
    (fun _ _ h => congrArg Prod.fst h)
  have b := hc.map (f := fun x => (x/2,x/2)) (by
    intro x y h
    have e : x/2 = y/2 := congrArg Prod.fst h
    linarith)
  have g : Count (fun p : ℝ × ℝ => Quarter m k p ∧
      (if p.2 = 0 then p.1 < 1 else 2*p.1 < r)) (1+n) := by
    apply (a.sum b (by
      rintro _ ⟨t,_,rfl⟩ ⟨x,h,e⟩
      have w : x/2 = 0 := congrArg Prod.snd e
      linarith [h.1.1])).congr
    rintro ⟨u,v⟩
    change _ ↔ Balance m k u v ∧ (if v = 0 then u < 1 else 2*u < r)
    constructor
    · rintro (⟨t,h,e⟩|⟨x,h,e⟩)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨axis.mpr (Or.inl h),by simpa using h.1.2⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      refine ⟨(diag h.1.1).mpr h.2,?_⟩
      rw [if_neg (half_pos h.1.1).ne']
      linarith [h.1.2]
    rintro ⟨h,j⟩
    rcases rays h with rfl|rfl
    · rw [if_pos rfl] at j
      rcases axis.mp h with a|a
      · exact Or.inl ⟨u,a,rfl⟩
      exact False.elim (not_lt.mpr j.le a.1)
    have p := h.1
    rw [if_neg p.ne'] at j
    have e : 2*u/2 = u := by ring
    exact Or.inr ⟨2*u,⟨⟨by positivity,j⟩,(diag (by positivity : 0 < 2*u)).mp (by rwa [e])⟩,
      by simp only [e]⟩
  obtain ⟨s,hs,e⟩ := g
  exact ⟨(Finset.univ : Finset (Fin 4)) ×ˢ s,fun z => by simp [InRegion,Equilibrium,hs],
    by simp [e]⟩

theorem squareMax :
    (∀ m k, 0 < m → 0 < k → ∃ n ≤ 12, Count (InRegion m k 1) n) ∧
    (∃ m k, 0 < m ∧ 0 < k ∧ Count (InRegion m k 1) 12) := by
  constructor
  · intro m k hm _
    rcases le_or_gt (E 1) m with h|h
    · exact ⟨_,by have := bitBound (K m 1 < k); omega,
        liftInner hm ((insideSquare (k := k) hm).1 h)⟩
    obtain ⟨p,_,_,_,e⟩ := (insideSquare (k := k) hm).2 h
    refine ⟨_,?_,liftInner hm e⟩
    have := bitBound (K m p ≤ k)
    have := bitBound (K m p < k ∧ k < K m 1)
    omega
  obtain ⟨c,h⟩ := peak_exists
  have a : 0 < E 1 := ez.symm.trans_lt
    (h.up ⟨le_rfl,h.cp.le⟩ ⟨zero_le_one,h.low.le⟩ zero_lt_one)
  obtain ⟨m,hm,l⟩ := exists_between a
  obtain ⟨p,hp,e,g,_⟩ := (insideSquare (k := 0) hm).2 l
  obtain ⟨k,v,u⟩ := exists_between (max_lt (kpos hm (le_refl 1)) g)
  obtain ⟨hk,w⟩ := max_lt_iff.mp v
  obtain ⟨q,hq,f,_,z⟩ := (insideSquare (k := k) hm).2 l
  have pq : p = q := h.up.injOn ⟨hp.1.le,hp.2.le.trans h.low.le⟩
    ⟨hq.1.le,hq.2.le.trans h.low.le⟩ (e.trans f.symm)
  subst q
  have i : bit (K m p ≤ k)+bit (K m p < k ∧ k < K m 1) = 2 := by simp [bit,w,w.le,u]
  rw [i] at z
  exact ⟨m,k,hm,hk,liftInner hm z⟩

end Square


noncomputable section
open Set Real
namespace Square

lemma subcount {α : Type} {P Q : α → Prop} {n : ℕ} (h : Count P n)
    (l : ∀ x, Q x → P x) : ∃ j ≤ n, Count Q j := by
  classical
  obtain ⟨s,g,rfl⟩ := h
  refine ⟨_,Finset.card_filter_le s Q,s.filter Q,?_,rfl⟩
  intro x
  rw [Finset.mem_filter,g,and_iff_right_of_imp (l x)]

theorem diskMax :
    (∀ m k, 0 < m → 0 < k → ∃ n ≤ 16, Count (InRegion m k (√2)) n) ∧
    (∃ m k, 0 < m ∧ 0 < k ∧ Count (InRegion m k (√2)) 16) := by
  constructor
  · intro m k hm hk
    obtain ⟨c,h⟩ := peak_exists
    have g : ∃ n ≤ 3, Count (Root m k) n := by
      rcases le_or_gt (E c) m with e|e
      · exact ⟨1,by decide,uniqueBranch hm hk (h.one e)⟩
      obtain ⟨p,q,_,_,_,t⟩ := h.two hm e
      refine ⟨_,?_,t.count hm hk⟩
      unfold number
      exact add_le_add (add_le_add (bitBound _) (bitBound _)) (bitBound _)
    obtain ⟨n,hn,hc⟩ := g
    obtain ⟨j,hj,hg⟩ := subcount (Q := Inner m k (√2)) hc fun x xh => ⟨xh.1.1,xh.2⟩
    exact ⟨4*(1+j),by omega,liftInner hm hg⟩
  obtain ⟨c,h⟩ := peak_exists
  have cr : c < √2 := h.high.trans (by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num)
  have rt : √(2:ℝ) < 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have d := h.dn ⟨le_rfl,h.ct.le⟩ ⟨cr.le,rt.le⟩ cr
  obtain ⟨m,l,w⟩ := exists_between (max_lt h.mp d)
  obtain ⟨hm,rm⟩ := max_lt_iff.mp l
  obtain ⟨p,q,_,cq,qt,t⟩ := h.two hm w
  have qr : q < √2 := by
    by_contra! e
    exact (not_le.mpr rm) (t.eq.symm.trans_le (h.dn.antitoneOn ⟨cr.le,rt.le⟩ ⟨cq.le,qt.le⟩ e))
  have f := t.right (le_refl q) qr.le qr
  obtain ⟨k,j,u⟩ := exists_between (max_lt (max_lt (kpos hm (h.low.trans cq).le) t.gap) f)
  obtain ⟨jk,v⟩ := max_lt_iff.mp j
  obtain ⟨hk,z⟩ := max_lt_iff.mp jk
  have g := t.innerThree (k := k) hm qr
  have e : bit (K m p ≤ k) + bit (K m p < k ∧ k < K m q) +
      bit (K m (√2) < k ∧ k ≤ K m q) = 3 := by simp [bit,z,z.le,u,u.le,v]
  rw [e] at g
  exact ⟨m,k,hm,hk,liftInner hm g⟩

end Square


noncomputable section
open Set Real
namespace Square

theorem foldCurve {m k x : ℝ} (hx : 0 < x) :
    (Root m k x ∧ deriv (K m) x = 0) ↔ m = E x ∧ k = K (E x) x := by
  rw [stationary hx]
  constructor
  · rintro ⟨⟨_,g⟩,rfl⟩
    exact ⟨rfl,g.symm⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨hx,rfl⟩,rfl⟩

theorem Peak.top {c x : ℝ} (h : Peak c) (hx : 0 < x) (ne : x ≠ c) :
    E x < E c := by
  rcases lt_or_gt_of_ne ne with l|l
  · exact h.up ⟨hx.le,l.le⟩ ⟨h.cp.le,le_rfl⟩ l
  rcases le_total x 2 with a|a
  · exact h.dn ⟨le_rfl,h.ct.le⟩ ⟨l.le,a⟩ l
  exact (Efar a).trans h.mp

theorem Peak.only {c d : ℝ} (h : Peak c) (g : Peak d) : c = d := by
  by_contra ne
  exact (not_le.mpr (h.top g.cp (Ne.symm ne))) (g.top h.cp ne).le

theorem Peak.stationary {m c x : ℝ} (h : Peak c) (hm : E c ≤ m) (hx : 0 < x) :
    deriv (K m) x = 0 ↔ x = c ∧ m = E c := by
  rw [Square.stationary hx]
  constructor
  · intro e
    have w : x = c := by
      by_contra n
      exact (not_le.mpr (h.top hx n)) (hm.trans_eq e.symm)
    exact ⟨w,e.symm.trans (congrArg E w)⟩
  rintro ⟨rfl,rfl⟩
  rfl

end Square

namespace Square

/-- Number of midpoint roots strictly before r when both turning points exist. -/
noncomputable def cutCount (m k p q r : ℝ) :=
  if r ≤ p then bit (K m r < k)
  else if r ≤ q then bit (K m p ≤ k) + bit (K m p < k ∧ k < K m r)
  else bit (K m p ≤ k) + bit (K m p < k ∧ k < K m q) +
      bit (K m r < k ∧ k ≤ K m q)

theorem truncated {m k r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    ∃ c, Peak c ∧
    (E c ≤ m → Count (InRegion m k r) (4*(1+bit (K m r < k)))) ∧
    (m < E c → ∃ p q, p < c ∧ c < q ∧ q < 2 ∧ Turns m p q ∧
      Count (InRegion m k r) (4*(1+cutCount m k p q r))) := by
  obtain ⟨c,h⟩ := peak_exists
  refine ⟨c,h,?_,?_⟩
  · intro e
    exact liftInner hm (innerAnti hm hr ((h.one e).mono fun _ g => g.1))
  intro e
  obtain ⟨p,q,a,b,d,t⟩ := h.two hm e
  refine ⟨p,q,a,b,d,t,liftInner hm ?_⟩
  unfold cutCount
  split
  next l =>
      exact innerAnti hm hr (t.left.mono fun _ g => ⟨g.1,g.2.trans l⟩)
  next l =>
      split
      next u =>
          exact innerTwo hm t.pos (lt_of_not_ge l) t.left
            (t.mid.mono fun _ g => ⟨g.1,g.2.trans u⟩)
      next u => exact t.innerThree hm (lt_of_not_ge u)

end Square

#print axioms Square.truncated
#print axioms Square.kd
#print axioms Square.ed
#print axioms Square.peak_exists
#print axioms Square.foldCurve
#print axioms Square.Peak.stationary
#print axioms Square.Peak.only
#print axioms Square.classification
#print axioms Square.bound
#print axioms Square.sharp
#print axioms Square.insideSquare
#print axioms Square.innerAnti
#print axioms Square.innerTwo
#print axioms Square.Turns.innerThree
#print axioms Square.liftInner
#print axioms Square.squareMax
#print axioms Square.diskMax
