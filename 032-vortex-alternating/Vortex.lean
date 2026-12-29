import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Vortex

/- Normalize the sum of squared radii to 2. The stronger pair lies on the
   horizontal axis. A and C are the squared radii, U and V the rescaled
   circulations, and 2*w the corresponding angular velocity. -/
def A (h : ℝ) := 1 - h
def C (h : ℝ) := 1 + h
def U (h : ℝ) := 1 + h - 2*h^2
def V (h : ℝ) := 1 - h - 2*h^2
def w (h : ℝ) := 3/4 - h^2
def k (h : ℝ) := 1 - h^2
def I (h : ℝ) := 4*h - w h
def T (h : ℝ) := 9 - 6*h - 36*h^2 - 40*h^3

structure Range (h : ℝ) : Prop where
  lo : 0 ≤ h
  hi : h < 1/2

structure Good (h : ℝ) : Prop where
  a : 0 < A h
  c : 0 < C h
  u : 0 < U h
  v : 0 < V h
  speed : 0 < w h
  prod : 0 < k h
  small : h^2 < 1/4

lemma good {h : ℝ} (l : -(1/2) < h) (u : h < 1/2) : Good h := by
  have s : h^2 < 1/4 := by nlinarith
  constructor
  · unfold A; linarith
  · unfold C; linarith
  · unfold U; linarith
  · unfold V; linarith
  · unfold w; linarith
  · unfold k; linarith
  · exact s

lemma Range.goodPos {h : ℝ} (H : Range h) : Good h :=
  good (by linarith [H.lo]) H.hi

lemma Range.goodNeg {h : ℝ} (H : Range h) : Good (-h) :=
  good (by linarith [H.hi]) (by linarith [H.lo])

def Ratio (q : ℝ) := min q (1/q)

lemma ratio_bounds {q : ℝ} (p : 0 < q) : 0 < Ratio q ∧ Ratio q ≤ 1 := by
  refine ⟨lt_min p (by positivity), ?_⟩
  rcases le_total q 1 with a|a
  · exact (min_le_left _ _).trans a
  · exact (min_le_right _ _).trans ((div_le_iff₀ p).2 (by linarith))

def Balanced (m h : ℝ) : Prop :=
  1 / (2*A h) + m = m / (2*C h) + 1

theorem equilibrium {m h : ℝ} (ha : 0 < A h) (hc : 0 < C h) :
    Balanced m h ↔ m * U h = V h := by
  unfold Balanced
  field_simp
  unfold A C U V
  constructor <;> intro e <;> linarith

lemma speed {m h : ℝ} (H : Good h) (b : m * U h = V h) :
    U h * (1 / (2*A h) + m) = 2 * w h := by
  rw [mul_add, mul_comm (U h) m, b]
  have := H.a
  field_simp
  unfold U V A w
  ring

theorem bounds {m h : ℝ} (hm : 0 < m) (hu : m ≤ 1)
    (ha : 0 < A h) (hc : 0 < C h) (b : Balanced m h) : Range h := by
  have e := (equilibrium ha hc).1 b
  have a : -(1/2) < h := by
    by_contra! n
    have nU : U h ≤ 0 := by unfold U; nlinarith
    have pV : 0 < V h := by
      rw [show V h = C h * (1-2*h) by unfold V C; ring]
      exact mul_pos hc (by linarith)
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le nU)) (e.symm ▸ pV)
  have u : 0 < U h := by
    rw [show U h = A h * (1+2*h) by unfold U A; ring]
    exact mul_pos ha (by linarith)
  have v : 0 < V h := e ▸ mul_pos hm u
  constructor
  · have s := mul_le_mul_of_nonneg_right hu u.le
    unfold U V at *
    linarith
  · unfold V at v; nlinarith

theorem shape {q : ℝ} (p : 0 < q) :
    ∃! h, Range h ∧ Balanced (Ratio q) h := by
  obtain ⟨lo, hi⟩ := ratio_bounds p
  let f := fun h => Ratio q * U h - V h
  have a : f 0 ≤ 0 := by unfold f U V; linarith
  have b : 0 ≤ f (1/2) := by unfold f U V; linarith
  have c : Continuous f := by unfold f U V; fun_prop
  obtain ⟨h, hh, z⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1/2)
    (by norm_num) c.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (1/2)) from ⟨a,b⟩)
  have e := sub_eq_zero.mp (show Ratio q * U h - V h = 0 from z)
  have ha : 0 < A h := by unfold A; linarith [hh.2]
  have hc : 0 < C h := by unfold C; linarith [hh.1]
  have bal := (equilibrium ha hc).2 e
  refine ⟨h, ⟨bounds lo hi ha hc bal, bal⟩, ?_⟩
  rintro t ⟨ht,bt⟩
  have et := (equilibrium ht.goodPos.a ht.goodPos.c).1 bt
  have d : (t-h) * (2+4*t*h) = 0 := by
    unfold U V at e et
    linear_combination (1+h-2*h^2)*et - (1+t-2*t^2)*e
  have ht0 := ht.lo
  have hh0 := hh.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (by positivity))

lemma I_inc {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : I x < I y := by
  unfold I w; nlinarith

lemma T_dec {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : T y < T x := by
  have h2 : x^2 < y^2 := by nlinarith
  have h3 : x^2*x < y^2*y :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2.le hx)
      (mul_lt_mul_of_pos_left h (by nlinarith))
  unfold T
  linarith

theorem thresholds :
    ∃ a b : ℝ, 0 < a ∧ a < 1/4 ∧ 1/4 < b ∧ b < 1/2 ∧ I a = 0 ∧ T b = 0 ∧
      ∀ h : ℝ, Range h → (0 < I h ↔ a < h) ∧ (0 < T h ↔ h < b) ∧
        (I h = 0 ↔ h = a) ∧ (T h = 0 ↔ h = b) := by
  have ci : Continuous I := by unfold I w; fun_prop
  have ct : Continuous T := by unfold T; fun_prop
  obtain ⟨a, ha, ea⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1/4)
    (by norm_num) ci.continuousOn (show (0:ℝ) ∈ Set.Icc (I 0) (I (1/4)) by
      norm_num [Set.mem_Icc,I,w])
  obtain ⟨b, hb, eb⟩ := intermediate_value_Icc' (a := (1/4:ℝ)) (b := 1/2)
    (by norm_num) ct.continuousOn (show (0:ℝ) ∈ Set.Icc (T (1/2)) (T (1/4)) by
      norm_num [Set.mem_Icc,T])
  have l : 0 < a := lt_of_le_of_ne ha.1 (by intro e; rw [← e] at ea; norm_num [I,w] at ea)
  have r : a < 1/4 := lt_of_le_of_ne ha.2 (by intro e; rw [e] at ea; norm_num [I,w] at ea)
  have s : 1/4 < b := lt_of_le_of_ne hb.1 (by intro e; rw [← e] at eb; norm_num [T] at eb)
  have u : b < 1/2 := lt_of_le_of_ne hb.2 (by intro e; rw [e] at eb; norm_num [T] at eb)
  refine ⟨a,b,l,r,s,u,ea,eb,?_⟩
  intro h H
  have bp : 0 ≤ b := by linarith
  have i : (0 < I h ↔ a < h) ∧ (I h = 0 ↔ h = a) := by
    rcases lt_trichotomy h a with e|e|e
    · have := I_inc H.lo e; constructor <;> constructor <;> intro <;> linarith
    · simp [e,ea]
    · have := I_inc l.le e; constructor <;> constructor <;> intro <;> linarith
  have t : (0 < T h ↔ h < b) ∧ (T h = 0 ↔ h = b) := by
    rcases lt_trichotomy h b with e|e|e
    · have := T_dec H.lo e; constructor <;> constructor <;> intro <;> linarith
    · simp [e,eb]
    · have := T_dec bp e; constructor <;> constructor <;> intro <;> linarith
  exact ⟨i.1,t.1,i.2,t.2⟩

end Vortex
end



noncomputable section
namespace Vortex

lemma split_quad {a b c t : ℝ} (pa : 0 < a) (neg : a*t^2+b*t+c < 0) :
    ∃ l u : ℝ, l < t ∧ t < u ∧ a*(l+u) = -b ∧ a*l*u = c ∧
      ∀ r : ℝ, a*r^2+b*r+c = a*(r-l)*(r-u) := by
  let d := Real.sqrt (b^2-4*a*c)
  have big : (2*a*t+b)^2 < b^2-4*a*c := by
    nlinarith only [mul_neg_of_pos_of_neg pa neg]
  have d2 : d^2 = b^2-4*a*c := Real.sq_sqrt (by nlinarith only [big,sq_nonneg (2*a*t+b)])
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  have p : 0 < 2*a := by positivity
  refine ⟨(-b-d)/(2*a), (-b+d)/(2*a), (div_lt_iff₀ p).2 ?_,
    (lt_div_iff₀ p).2 ?_, ?_, ?_, ?_⟩
  · nlinarith only [d2,big,dp]
  · nlinarith only [d2,big,dp]
  · field_simp; ring
  · field_simp; linarith only [congrArg (fun z : ℝ => a*z) d2]
  · intro r
    field_simp
    linarith only [congrArg (fun z : ℝ => a*z) d2]

def axis (h r : ℝ) :=
  w h*(r-A h)*(r+C h)-U h*(r+C h)-V h*(r-A h)
def P (h r : ℝ) :=
  w h*(r^2+k h)-2*(1-2*h^2)*r
def Z (h r : ℝ) := (k h*w h-2*h^3)*r-h*k h*w h
def X (h r : ℝ) := Z h r / (2*k h*w h)

structure AxisRoots (h l u : ℝ) : Prop where
  inner : l < A h
  outer : A h < u
  factor : ∀ r, axis h r = w h*(r-l)*(r-u)
  crossing : w h*u*l = k h*I (-h)

lemma axisRoots {h : ℝ} (H : Good h) : ∃ l u, AxisRoots h l u := by
  let b := w h*(C h-A h)-U h-V h
  let c := -w h*A h*C h-U h*C h+V h*A h
  have f (r : ℝ) : w h*r^2+b*r+c = axis h r := by unfold axis b c; ring
  have neg : w h*(A h)^2+b*A h+c < 0 := by
    rw [f]; unfold axis
    have := mul_pos H.u (add_pos H.a H.c)
    linarith
  obtain ⟨l,u,il,ou,_,prod,fac⟩ := split_quad H.speed neg
  refine ⟨l,u,il,ou,fun r => (f r).symm.trans (fac r),?_⟩
  rw [mul_right_comm,prod]
  unfold c I w A C V U k
  ring

structure Radial (h l u : ℝ) : Prop where
  pos : 0 < l
  inner : l < A h
  outer : C h < u
  factor : ∀ r, P h r = w h*(r-l)*(r-u)
  sum : w h*(l+u) = 2*(1-2*h^2)
  prod : l*u = k h

lemma radial {h : ℝ} (H : Range h) : ∃ l u, Radial h l u := by
  have g := H.goodPos
  have f (r : ℝ) :
      w h*r^2+(-(2*(1-2*h^2)))*r+w h*k h = P h r := by unfold P; ring
  have na : P h (A h) < 0 := by
    convert mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) g.a)
      (sub_neg.mpr g.small) using 1
    unfold P A w k; ring
  have nc : P h (C h) < 0 := by
    convert mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<2) g.c)
      (sub_neg.mpr g.small) using 1
    unfold P C w k; ring
  rw [← f] at na
  obtain ⟨l,u,il,ou,s,p,fac⟩ := split_quad g.speed na
  have pr : l*u = k h := mul_left_cancel₀ g.speed.ne' (by rw [← mul_assoc,p])
  have up := g.a.trans ou
  have lp : 0 < l := pos_of_mul_pos_left (pr.symm ▸ g.prod : 0 < l*u) up.le
  have F (r : ℝ) := (f r).symm.trans (fac r)
  have cl : 0 < C h-l := by unfold C; unfold A at il; linarith [H.lo]
  rw [F] at nc
  have cu : C h < u := sub_neg.mp (neg_of_mul_neg_right nc (mul_pos g.speed cl).le)
  exact ⟨l,u,lp,il,cu,F,by simpa using s,pr⟩

lemma Z_mul {h l u : ℝ} (R : Radial h l u) :
    Z h l * Z h u = k h ^2 * (1-2*h)*T h/16 := by
  calc
    _ = (k h*w h-2*h^3)^2*(l*u)
        -h*k h*(k h*w h-2*h^3)*(w h*(l+u)) + (h*k h*w h)^2 := by unfold Z; ring
    _ = _ := by rw [R.prod,R.sum]; unfold k w T; ring

lemma Z_outer {h l u : ℝ} (H : Range h) (R : Radial h l u) : 0 < Z h u := by
  have g := H.goodPos
  have hp := H.lo
  have pc : 0 < Z h (C h) := by
    rw [show Z h (C h) = C h*(1-2*h)*(h^2/2+3*h/4+3/4) by unfold Z k w C; ring]
    exact mul_pos (mul_pos g.c (by linarith [H.hi])) (by positivity)
  have p : 0 < k h*w h-2*h^3 := by
    apply pos_of_mul_pos_left _ g.c.le
    unfold Z at pc
    linarith [mul_nonneg (mul_nonneg hp g.prod.le) g.speed.le]
  unfold Z at *
  linarith [mul_lt_mul_of_pos_left R.outer p]

lemma Z_inner {h l u : ℝ} (H : Range h) (R : Radial h l u) :
    (0 < Z h l ↔ 0 < T h) ∧ (Z h l = 0 ↔ T h = 0) := by
  have a := Z_outer H R
  have b : 0 < k h ^2*(1-2*h) := mul_pos (pow_pos H.goodPos.prod _) (by linarith [H.hi])
  have e := Z_mul R
  constructor
  · rw [← mul_pos_iff_of_pos_right a,e,div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<16),
      mul_pos_iff_of_pos_left b]
  · rw [← mul_eq_zero_iff_left a.ne',mul_comm (Z h u),e,div_eq_zero_iff]
    simp [b.ne']

lemma Z_neg_pos {h r : ℝ} (H : Range h) (p : 0 < r) : 0 < Z (-h) r := by
  have a := H.goodNeg.prod
  have b := H.goodNeg.speed
  have c := H.lo
  unfold Z
  rw [show (-h)^3 = -h^3 by ring,mul_neg,sub_neg_eq_add,neg_mul,neg_mul,sub_neg_eq_add]
  positivity

lemma X_sign {h r : ℝ} (g : Good h) : (0 < X h r ↔ 0 < Z h r) ∧ (X h r = 0 ↔ Z h r = 0) := by
  have p := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) g.prod) g.speed
  exact ⟨div_pos_iff_of_pos_right p, by simp [X,div_eq_zero_iff,p.ne']⟩

lemma X_sum {h : ℝ} (g : Good h) (r : ℝ) : X h r + X (-h) r = r := by
  unfold X Z
  rw [show k (-h) = k h by unfold k; ring, show w (-h) = w h by unfold w; ring]
  have := g.prod.ne'
  have := g.speed.ne'
  field_simp
  ring

end Vortex
end



noncomputable section
namespace Vortex

def D (h r z : ℝ) := (r+A h)^2-4*A h*z
def F (h r z t : ℝ) :=
  (r-A h)*(U h/D h r z)+(r+C h)*(V h/D (-h) r t)-w h
/-- Finite fluid stagnation point in the co-rotating frame.
    D is the product of squared distances to a pair. After a quarter-turn
    and a factor of two, the two products below are the velocity field. -/
def Stop (h x y : ℝ) : Prop :=
  let r := x^2+y^2
  0 < D h r (x^2) ∧ 0 < D (-h) r (y^2) ∧
  x*F h r (x^2) (y^2) = 0 ∧ y*F (-h) r (y^2) (x^2) = 0

lemma swap (h x y : ℝ) : Stop h x y ↔ Stop (-h) y x := by
  unfold Stop
  rw [neg_neg,add_comm (x^2)]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,a,d,c⟩,fun ⟨a,b,c,d⟩ => ⟨b,a,d,c⟩⟩

lemma origin {h : ℝ} (g : Good h) : Stop h 0 0 := by
  have a := g.a
  have c := g.c
  simp [Stop,D,show A (-h) = C h by unfold A C; ring,pow_pos a,pow_pos c]

lemma along {h x : ℝ} (g : Good h) (nx : x ≠ 0) :
    Stop h x 0 ↔ axis h (x^2) = 0 := by
  have c : 0 < x^2+C h := add_pos_of_nonneg_of_pos (sq_nonneg _) g.c
  have d : D h (x^2) (x^2) = (x^2-A h)^2 := by unfold D; ring
  have e : D (-h) (x^2) 0 = (x^2+C h)^2 := by unfold D A C; ring
  simp only [Stop,ne_eq,zero_pow (by decide : 2 ≠ 0),add_zero,d,e,
    pow_pos c,zero_mul,and_true,true_and,mul_eq_zero,nx,false_or]
  by_cases a : x^2-A h = 0
  · have n : axis h (x^2) ≠ 0 := by
      unfold axis; rw [a]; linarith [mul_pos g.u c]
    simp [a,n]
  · have p := sq_pos_of_ne_zero a
    rw [and_iff_right p]
    unfold F axis
    rw [d,e]
    field_simp
    constructor
    · intro v
      apply mul_left_cancel₀ (mul_ne_zero a c.ne')
      linear_combination -v
    · intro v
      linear_combination -(x^2-A h)*(x^2+C h)*v

lemma flipF (h r z t : ℝ) : F (-h) r t z =
    (r+A h)*(U h/D h r z)+(r-C h)*(V h/D (-h) r t)-w h := by
  unfold F
  rw [neg_neg,show U (-h) = V h by unfold U V;ring,
      show V (-h) = U h by unfold U V;ring, show A (-h) = C h by unfold A C;ring,
      show C (-h) = A h by unfold A C;ring,show w (-h) = w h by unfold w;ring]
  ring

lemma linear_pair {h r m n : ℝ} (p : 0 < r) :
    ((r-A h)*m+(r+C h)*n-w h = 0 ∧ (r+A h)*m+(r-C h)*n-w h = 0) ↔
      (2*r*m = C h*w h ∧ 2*r*n = A h*w h) := by
  constructor
  · rintro ⟨e,f⟩
    constructor
    · unfold A C at *
      linear_combination (1+h-r)/2*e + (1+h+r)/2*f
    · unfold A C at *
      linear_combination (1-h+r)/2*e + (1-h-r)/2*f
  · rintro ⟨e,f⟩
    constructor
    · apply mul_left_cancel₀ (show 2*r ≠ 0 by positivity)
      unfold A C at *
      linear_combination (r-1+h)*e + (r+1+h)*f
    · apply mul_left_cancel₀ (show 2*r ≠ 0 by positivity)
      unfold A C at *
      linear_combination (r+1-h)*e + (r-1-h)*f

def R (h r z : ℝ) := C h*w h*D h r z-2*r*U h

lemma off_pair {h x y : ℝ} (g : Good h) (nx : x ≠ 0) (ny : y ≠ 0) :
    Stop h x y ↔ R h (x^2+y^2) (x^2) = 0 ∧ R (-h) (x^2+y^2) (y^2) = 0 := by
  let r := x^2+y^2
  have p : 0 < r := add_pos (sq_pos_of_ne_zero nx) (sq_pos_of_ne_zero ny)
  have f : R (-h) r (y^2) = A h*w h*D (-h) r (y^2)-2*r*V h := by
    unfold R
    rw [show C (-h) = A h by unfold C A;ring, show w (-h) = w h by unfold w;ring,
        show U (-h) = V h by unfold U V;ring]
  change (0 < D h r (x^2) ∧ 0 < D (-h) r (y^2) ∧ x*F h r (x^2) (y^2) = 0 ∧
          y*F (-h) r (y^2) (x^2) = 0) ↔ R h r (x^2) = 0 ∧ R (-h) r (y^2) = 0
  rw [f,flipF,mul_eq_zero,mul_eq_zero,or_iff_right nx,or_iff_right ny]
  unfold F R
  rw [linear_pair p, ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨sub_eq_zero.mpr ((div_eq_iff a.ne').mp c).symm,
           sub_eq_zero.mpr ((div_eq_iff b.ne').mp d).symm⟩
  · rintro ⟨a,b⟩
    have e := (sub_eq_zero.mp a).symm
    have f' := (sub_eq_zero.mp b).symm
    have m := mul_pos (by norm_num : (0:ℝ)<2) p
    have c := pos_of_mul_pos_right (e ▸ mul_pos m g.u : 0 < C h*w h*D h r (x^2))
      (mul_pos g.c g.speed).le
    have d := pos_of_mul_pos_right (f' ▸ mul_pos m g.v : 0 < A h*w h*D (-h) r (y^2))
      (mul_pos g.a g.speed).le
    exact ⟨c,d,(div_eq_iff c.ne').mpr e,(div_eq_iff d.ne').mpr f'⟩

lemma reduction (h r z : ℝ) :
    R h r z = C h*P h r + 2*(Z h r - 2*k h*w h*z) := by
  unfold R D P Z A C k w U
  ring

lemma equivalent {h r z : ℝ} (g : Good h) (e : P h r = 0) :
    R h r z = 0 ↔ z = X h r := by
  have n := (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) g.prod) g.speed).ne'
  rw [reduction,e, X,eq_div_iff n]
  constructor <;> intro a <;> linarith

lemma off {h x y : ℝ} (H : Range h) (nx : x ≠ 0) (ny : y ≠ 0) :
    Stop h x y ↔ P h (x^2+y^2) = 0 ∧ x^2 = X h (x^2+y^2) ∧ y^2 = X (-h) (x^2+y^2) := by
  rw [off_pair H.goodPos nx ny]
  have symm (r : ℝ) : P (-h) r = P h r := by unfold P w k; ring
  constructor
  · rintro ⟨a,b⟩
    have e : P h (x^2+y^2) = 0 := by
      have id : R h (x^2+y^2) (x^2) + R (-h) (x^2+y^2) (y^2) = 2*P h (x^2+y^2) := by
        unfold R D P A C U w k
        ring
      linarith
    exact ⟨e,(equivalent H.goodPos e).mp a,(equivalent H.goodNeg ((symm _).trans e)).mp b⟩
  · rintro ⟨e,a,b⟩
    exact ⟨(equivalent H.goodPos e).mpr a,(equivalent H.goodNeg ((symm _).trans e)).mpr b⟩

end Vortex
end



noncomputable section
namespace Vortex
open Finset

/-- Nonzero coordinates only. Axis points and the origin are counted separately. -/
def signs (t : ℝ) : Finset ℝ := if 0 < t then {Real.sqrt t,-Real.sqrt t} else ∅

lemma in_signs {x t : ℝ} : x ∈ signs t ↔ x ≠ 0 ∧ x^2 = t := by
  unfold signs
  split
  next p =>
    have s := Real.sqrt_pos.2 p
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨s.ne',Real.sq_sqrt p.le⟩
      · exact ⟨by linarith, by rw [neg_sq,Real.sq_sqrt p.le]⟩
    · rintro ⟨_,e⟩
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans (Real.sq_sqrt p.le).symm)
  next n =>
    simp only [not_mem_empty,false_iff]
    rintro ⟨nx,rfl⟩
    exact n (sq_pos_of_ne_zero nx)

lemma sign_card (t : ℝ) : (signs t).card = if 0 < t then 2 else 0 := by
  unfold signs
  split
  next p =>
    have s := Real.sqrt_pos.2 p
    rw [card_insert_of_not_mem (by simp;linarith),card_singleton]
  next => rfl

lemma no_overlap {a b : ℝ} (e : a ≠ b) : Disjoint (signs a) (signs b) := by
  exact disjoint_left.mpr fun _ x y => e ((in_signs.mp x).2.symm.trans (in_signs.mp y).2)

def line (l u : ℝ) := signs l ∪ signs u

lemma line_mem {h l u x : ℝ} (g : Good h) (B : AxisRoots h l u) :
    x ∈ line l u ↔ x ≠ 0 ∧ Stop h x 0 := by
  unfold line
  rw [mem_union,in_signs,in_signs,← and_or_left]
  by_cases p : x = 0
  · simp [p]
  · rw [along g p,B.factor]
    simp [mul_eq_zero,g.speed.ne',sub_eq_zero]

lemma line_card {h l u : ℝ} (g : Good h) (B : AxisRoots h l u) :
    (line l u).card = (if 0 < I (-h) then 2 else 0) + 2 := by
  have up := g.a.trans B.outer
  have p : 0 < l ↔ 0 < I (-h) := by
    rw [← mul_pos_iff_of_pos_left (mul_pos g.speed up),B.crossing,mul_pos_iff_of_pos_left g.prod]
  unfold line
  rw [card_union_of_disjoint (no_overlap (B.inner.trans B.outer).ne)]
  simp only [sign_card,p,if_pos up]

def orbit (h r : ℝ) := signs (X h r) ×ˢ signs (X (-h) r)

lemma orbit_mem {h r x y : ℝ} :
    (x,y) ∈ orbit h r ↔ (x ≠ 0 ∧ x^2 = X h r) ∧ (y ≠ 0 ∧ y^2 = X (-h) r) := by
  rw [orbit,mem_product,in_signs,in_signs]

lemma radius_mem {h r x y : ℝ} (g : Good h) (a : (x,y) ∈ orbit h r) :
    x^2+y^2 = r := by
  obtain ⟨⟨_,e⟩,⟨_,f⟩⟩ := orbit_mem.mp a
  rw [e,f,X_sum g]

def quads (h l u : ℝ) := orbit h l ∪ orbit h u

lemma quad_mem {h l u x y : ℝ} (H : Range h) (R : Radial h l u) :
    (x,y) ∈ quads h l u ↔ (x ≠ 0 ∧ y ≠ 0 ∧ Stop h x y) := by
  have g := H.goodPos
  have m (r : ℝ) (p : P h r = 0) (a : (x,y) ∈ orbit h r) : x ≠ 0 ∧ y ≠ 0 ∧ Stop h x y := by
    have e := radius_mem g a
    obtain ⟨⟨nx,s⟩,⟨ny,t⟩⟩ := orbit_mem.mp a
    refine ⟨nx,ny,(off H nx ny).mpr ?_⟩
    rw [e]
    exact ⟨p,s,t⟩
  rw [quads,mem_union]
  constructor
  · intro t; exact Or.elim t (m l (by rw [R.factor];ring)) (m u (by rw [R.factor];ring))
  · rintro ⟨nx,ny,f⟩
    obtain ⟨p,a,b⟩ := (off H nx ny).mp f
    have v : (x,y) ∈ orbit h (x^2+y^2) := orbit_mem.mpr ⟨⟨nx,a⟩,⟨ny,b⟩⟩
    rw [R.factor] at p
    simp only [mul_eq_zero,g.speed.ne',false_or,sub_eq_zero] at p
    rcases p with t|t
    · exact Or.inl (t ▸ v)
    · exact Or.inr (t ▸ v)

lemma quad_card {h l u : ℝ} (H : Range h) (R : Radial h l u) :
    (quads h l u).card = (if 0 < T h then 4 else 0) + 4 := by
  have g := H.goodPos
  have a : A h ≤ C h := by unfold A C;linarith [H.lo]
  have b := R.inner.trans_le a
  have e : Disjoint (orbit h l) (orbit h u) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ m n
    exact (b.trans R.outer).ne ((radius_mem g m).symm.trans (radius_mem g n))
  have y (r : ℝ) (p : 0 < r) : 0 < X (-h) r :=
    (X_sign H.goodNeg).1.mpr (Z_neg_pos H p)
  have x := (X_sign g (r:=l)).1.trans (Z_inner H R).1
  have z := (X_sign g).1.mpr (Z_outer H R)
  rw [quads,card_union_of_disjoint e]
  simp only [orbit,card_product,sign_card,x,if_pos z,if_pos (y l R.pos),if_pos (y u (g.c.trans R.outer))]
  split <;> rfl

def count (h : ℝ) : ℕ := 9 + (if 0 < I h then 2 else 0) + (if 0 < T h then 4 else 0)

theorem enumeration {h : ℝ} (H : Range h) :
    ∃ S : Finset (ℝ × ℝ), (∀ x y : ℝ, (x,y) ∈ S ↔ Stop h x y) ∧ S.card = count h := by
  have g := H.goodPos
  obtain ⟨a,b,B⟩ := axisRoots g
  obtain ⟨c,d,E⟩ := axisRoots H.goodNeg
  obtain ⟨l,u,R⟩ := radial H
  let M := line a b ×ˢ ({0} : Finset ℝ)
  let N := ({0} : Finset ℝ) ×ˢ line c d
  let Q := quads h l u
  have m (x y : ℝ) : (x,y) ∈ M ↔ (x ≠ 0 ∧ Stop h x 0) ∧ y = 0 := by
    simp only [M,mem_product,line_mem g B,mem_singleton]
  have n (x y : ℝ) : (x,y) ∈ N ↔ x = 0 ∧ y ≠ 0 ∧ Stop h 0 y := by
    simp only [N,mem_product,line_mem H.goodNeg E,mem_singleton,← swap h 0 y]
  have q (x y : ℝ) : (x,y) ∈ Q ↔ x ≠ 0 ∧ y ≠ 0 ∧ Stop h x y := quad_mem H R
  refine ⟨insert (0,0) ((M ∪ N) ∪ Q),?_,?_⟩
  · intro x y
    simp only [mem_insert,Prod.mk.injEq,mem_union,m,n,q]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,origin g]
  · have mn : Disjoint M N := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ i j
      exact ((m x y).mp i).1.1 ((n x y).mp j).1
    have mq : Disjoint (M ∪ N) Q := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ i j
      have e := (q x y).mp j
      rcases mem_union.mp i with i|i
      · exact e.2.1 ((m x y).mp i).2
      · exact e.1 ((n x y).mp i).1
    have nz : ((0,0) : ℝ × ℝ) ∉ ((M ∪ N) ∪ Q) := by simp [m,n,q]
    have neg : ¬ 0 < I (-h) := by unfold I w; nlinarith [H.lo,g.small]
    rw [card_insert_of_not_mem nz,card_union_of_disjoint mq,card_union_of_disjoint mn]
    simp only [M,N,Q,card_product,card_singleton,line_card g B,line_card H.goodNeg E,
      quad_card H R,neg_neg,if_neg neg,count]
    omega

end Vortex
end



noncomputable section
namespace Vortex

/-- The two vanishing squared coordinates, including their signs and their
    collision locations. The exact product identities provide the crossing factors. -/
def Events (h : ℝ) : Prop :=
  ∃ i j l u : ℝ, AxisRoots (-h) i j ∧ Radial h l u ∧
    (0 < i ↔ 0 < I h) ∧ (i = 0 ↔ I h = 0) ∧
    (0 < X h l ↔ 0 < T h) ∧ (X h l = 0 ↔ T h = 0) ∧
    (T h = 0 → l = i ∧ X (-h) l = i) ∧
    0 < X (-h) l ∧ 0 < X h u ∧ 0 < X (-h) u

lemma merger {h l u i j : ℝ} (H : Range h) (B : AxisRoots (-h) i j)
    (S : Radial h l u) (e : X h l = 0) : l = i ∧ X (-h) l = i := by
  have a := H.goodPos
  have b := H.goodNeg
  have p : P h l = 0 := by rw [S.factor];ring
  have t := (equivalent a p (z := 0)).mpr e.symm
  have y := X_sum a l
  rw [e,zero_add] at y
  have p' : P (-h) l = 0 := by
    unfold P k w at *
    convert p using 1
    ring
  have v := (equivalent b p' (z := l)).mpr y.symm
  have r : axis (-h) l = 0 := by
    have id : 2*l*axis (-h) l =
        (l-C h)*R h l 0 + (l+A h)*R (-h) l l := by
      unfold axis R D A C U V w
      ring
    rw [t,v,mul_zero,mul_zero,add_zero] at id
    exact (mul_eq_zero.mp id).resolve_left (mul_pos (by norm_num) S.pos).ne'
  have ne : l ≠ j := by
    have k := S.inner
    have m := B.outer
    unfold A at k m
    linarith [H.lo]
  rw [B.factor] at r
  have ll := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp r).resolve_right
    (sub_ne_zero.mpr ne))).resolve_left b.speed.ne')
  exact ⟨ll,y.trans ll⟩

theorem events {h : ℝ} (H : Range h) : Events h := by
  obtain ⟨i,j,B⟩ := axisRoots H.goodNeg
  obtain ⟨l,u,S⟩ := radial H
  have g := H.goodNeg
  have a := H.goodPos
  have c := B.crossing
  rw [neg_neg] at c
  have z := (X_sign a (r:=l)).2.trans (Z_inner H S).2
  have jp := mul_pos g.speed (g.a.trans B.outer)
  refine ⟨i,j,l,u,B,S,?_,?_,(X_sign a).1.trans (Z_inner H S).1,z,
    fun e => merger H B S (z.mpr e), (X_sign g).1.mpr (Z_neg_pos H S.pos),
    (X_sign a).1.mpr (Z_outer H S), (X_sign g).1.mpr (Z_neg_pos H (a.c.trans S.outer))⟩
  · rw [← mul_pos_iff_of_pos_left jp,c,mul_pos_iff_of_pos_left g.prod]
  · constructor
    · intro e
      rw [e,mul_zero] at c
      exact (mul_eq_zero.mp c.symm).resolve_left g.prod.ne'
    · intro e
      rw [e,mul_zero] at c
      exact (mul_eq_zero.mp c).resolve_left jp.ne'

/-- For every positive ratio, the normalized equilibrium is unique.
    The point set is characterized in both directions, including at both
    collisions. The thresholds do not depend on the ratio. -/
theorem classification :
    ∃ a b : ℝ, 0 < a ∧ a < 1/4 ∧ 1/4 < b ∧ b < 1/2 ∧ I a = 0 ∧ T b = 0 ∧
    ∀ q : ℝ, 0 < q → ∃ h, Range h ∧ Balanced (Ratio q) h ∧
      (∀ t, 0 < A t → 0 < C t → Balanced (Ratio q) t → t = h) ∧
      U h * (1/(2*A h) + Ratio q) = 2*w h ∧ Events h ∧
      (I h = 0 ↔ h = a) ∧ (T h = 0 ↔ h = b) ∧
      ∃ S : Finset (ℝ × ℝ), (∀ x y, (x,y) ∈ S ↔ Stop h x y) ∧
        S.card = if h ≤ a then 13 else if h < b then 15 else 11 := by
  obtain ⟨a,b,la,ua,lb,ub,ea,eb,f⟩ := thresholds
  refine ⟨a,b,la,ua,lb,ub,ea,eb,?_⟩
  intro q p
  obtain ⟨h,⟨H,B⟩,unique⟩ := shape p
  obtain ⟨m,n⟩ := ratio_bounds p
  have g := H.goodPos
  obtain ⟨i,t,e,r⟩ := f h H
  obtain ⟨S,s,c⟩ := enumeration H
  refine ⟨h,H,B,fun y v u d => unique y ⟨bounds m n v u d,d⟩,
    speed g ((equilibrium g.a g.c).mp B),events H,e,r,S,s,?_⟩
  simp only [c,count,i,t]
  by_cases l : h ≤ a
  · simp only [if_pos l,if_neg (not_lt.mpr l),if_pos (show h < b by linarith)]
  · rw [if_neg l,if_pos (lt_of_not_ge l)]
    split <;> rfl

#print axioms classification
#print axioms enumeration
#print axioms events
#print axioms thresholds
#print axioms Z_mul
end Vortex
end



noncomputable section
namespace Vortex

theorem ratio_order {h t : ℝ} (H : Range h) (L : Range t) (lt : h < t) :
    V t / U t < V h / U h := by
  rw [div_lt_div_iff₀ L.goodPos.u H.goodPos.u]
  have p := H.lo
  have q := L.lo
  have n := mul_pos (sub_pos.mpr lt) (show 0 < 2+4*t*h by positivity)
  unfold U V
  linarith

/-- Explicit positive factors for the two branches. -/
theorem crossings {h a b i j l u : ℝ} (H : Range h) (ha : 0 < a) (hb : 0 < b)
    (ea : I a = 0) (eb : T b = 0) (B : AxisRoots (-h) i j) (S : Radial h l u) :
    let f := 4 + h + a
    let g := 6 + 36*(b+h) + 40*(b^2+b*h+h^2)
    0 < f ∧ 0 < g ∧
    i = (k (-h)*f / (w (-h)*j)) * (h-a) ∧
    X h l = (k h ^2*(1-2*h)*g / (16*Z h u*(2*k h*w h))) * (b-h) ∧
    0 < k (-h)*f / (w (-h)*j) ∧
    0 < k h ^2*(1-2*h)*g / (16*Z h u*(2*k h*w h)) := by
  have hp := H.lo
  have n := H.goodNeg
  have p := H.goodPos
  have jp := n.a.trans B.outer
  have zp := Z_outer H S
  have wp := n.speed
  have sp := p.speed
  have kp := p.prod
  have kn := n.prod
  have hn : 0 < 1-2*h := by linarith [H.hi]
  have e : I h = (4+h+a)*(h-a) := by unfold I w at *;linarith
  have t : T h = (6+36*(b+h)+40*(b^2+b*h+h^2))*(b-h) := by
    unfold T at *;linarith
  have c := B.crossing
  rw [neg_neg,e] at c
  have z := Z_mul S
  rw [t] at z
  dsimp only
  refine ⟨by positivity,by positivity,?_,?_,by positivity,by positivity⟩
  · rw [div_mul_eq_mul_div,eq_div_iff (mul_pos wp jp).ne']
    linarith only [c]
  · unfold X
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (16*(2*k h*w h))*z

#print axioms ratio_order
#print axioms crossings
end Vortex
end
