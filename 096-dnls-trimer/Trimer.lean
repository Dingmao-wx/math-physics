import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Real normalized open trimer. See the accompanying paper for conventions. -/
noncomputable section

namespace Trimer
variable {g v a b c m t : ℝ}

def State (g v a b c m : ℝ) : Prop :=
  a^2+b^2+c^2 = 1 ∧ b+g*a^3 = m*a ∧ a+c+v*b+g*b^3 = m*b ∧ b+g*c^3 = m*c

def E (g v a b c : ℝ) := 2*b*(a+c)+v*b^2+g*(a^4+b^4+c^4)/2

theorem flip : State (-g) (-v) a (-b) c (-m) ↔ State g v a b c m := by
  unfold State
  constructor <;> rintro ⟨h,i,j,k⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,i,j,k]

theorem dark (ha : a^2 = 1/2) (g v : ℝ) :
    State g v a 0 (-a) (g/2) ∧ E g v a 0 (-a) = g/4 := by
  unfold State E
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · linear_combination 2*ha
  · linear_combination g*a*ha
  · ring
  · linear_combination -g*a*ha
  · linear_combination g*(a^2+1/2)*ha

-- A tangent vector is (x,y,x). The polar form is that of the
-- Lagrangian Hessian of E/2 restricted to these vectors.
def Hess (g v a x y z w : ℝ) :=
  2*(3*g*a^2-g/2)*x*z + 2*x*w + 2*y*z + (v-g/2)*y*w

theorem degeneracy (ha : a^2 = 1/2) (g v : ℝ) :
    (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ ∀ z w, Hess g v a x y z w = 0) ↔
      g*(v-g/2) = 2 := by
  simp only [Hess, ha]
  constructor
  · rintro ⟨x,y,h,k⟩
    have hy : y = -g*x := by linarith only [k 1 0]
    have hx : x ≠ 0 := by
      rintro rfl
      simp [hy] at h
    have hh := k 0 1
    rw [hy] at hh
    apply mul_right_cancel₀ hx
    linarith only [hh]
  · intro h
    refine ⟨1,-g,Or.inl one_ne_zero, fun z w => ?_⟩
    linear_combination -w*h

def V (g t : ℝ) := 1/t+t+(g-2*t)*(1-t^2)/(1+t^2)
def S (g t : ℝ) := (g-2*t)/(g*(1+t^2))
def D (g t : ℝ) := S g t + 4*t/g

theorem reduce (h : State g v a b c m) (hn : a^2 ≠ c^2) :
    g ≠ 0 ∧ -g*a*c ≠ 0 ∧ b = -(-g*a*c)*(a+c) ∧
    m = g*(a+c)^2+(-g*a*c) ∧ (a+c)^2 = S g (-g*a*c) ∧
    (a-c)^2 = D g (-g*a*c) ∧ v = V g (-g*a*c) := by
  obtain ⟨hu,hl,hb,hr⟩ := h
  have hd : a-c ≠ 0 := fun e => hn (by rw [sub_eq_zero.mp e])
  have hs : a+c ≠ 0 := fun e => hn (by rw [eq_neg_of_add_eq_zero_left e, neg_sq])
  have hm : m = g*(a+c)^2+(-g*a*c) := by
    apply mul_right_cancel₀ hd
    linear_combination hr - hl
  have he : b = -(-g*a*c)*(a+c) := by linear_combination hl + a*hm
  generalize ht : -g*a*c = t at hm he ⊢
  rw [he] at hu hb
  rw [hm] at hb
  have nt : t ≠ 0 := by
    intro e
    rw [e] at hb
    exact hs (by linarith only [hb])
  have ng : g ≠ 0 := by
    intro e
    exact nt (by rw [←ht,e]; ring)
  have hp : 1+t^2 ≠ 0 := by positivity
  have hS : (a+c)^2 = S g t := by
    unfold S
    apply (eq_div_iff (mul_ne_zero ng hp)).2
    linear_combination g*hu - 2*ht
  refine ⟨ng,nt,he,hm,hS,?_,?_⟩
  · unfold D
    rw [← hS, add_comm ((a+c)^2), ← sub_eq_iff_eq_add]
    apply (eq_div_iff ng).2
    linear_combination 4*ht
  · have hv : v*t = 1+t^2+g*t*(a+c)^2*(1-t^2) := by
      apply mul_right_cancel₀ hs
      linear_combination -hb
    rw [hS] at hv
    apply mul_right_cancel₀ nt
    rw [hv]
    unfold V S
    field_simp
    ring

theorem build (ng : g ≠ 0) (nt : t ≠ 0) (hs : (a+c)^2 = S g t)
    (hd : (a-c)^2 = D g t) :
    -g*a*c = t ∧ State g (V g t) a (-t*(a+c)) c (g*(a+c)^2+t) := by
  have hp : 1+t^2 ≠ 0 := by positivity
  unfold D at hd
  rw [← hs, add_comm ((a+c)^2), ← sub_eq_iff_eq_add, eq_div_iff ng] at hd
  have ht : -g*a*c = t := by linear_combination hd/4
  have hv : V g t*t = 1+t^2+g*t*(a+c)^2*(1-t^2) := by
    rw [hs]
    unfold V S
    field_simp
    ring
  unfold S at hs
  rw [eq_div_iff (mul_ne_zero ng hp)] at hs
  refine ⟨ht,?_,?_,?_,?_⟩
  · apply mul_right_cancel₀ ng
    linear_combination hs + 2*ht
  · linear_combination (2*a+c)*ht
  · linear_combination -(a+c)*hv
  · linear_combination (a+2*c)*ht

end Trimer

namespace Trimer
variable {g v a b c m t : ℝ}

def Fiber (g v t a b c m : ℝ) : Prop :=
  State g v a b c m ∧ a^2 ≠ c^2 ∧ -g*a*c = t ∧ c < a

def Valid (g v t : ℝ) : Prop :=
  g ≠ 0 ∧ t ≠ 0 ∧ 0 < S g t ∧ 0 < D g t ∧ v = V g t

theorem chart : Fiber g v t a b c m ↔ Valid g v t ∧
    ((a+c) = Real.sqrt (S g t) ∨ (a+c) = -Real.sqrt (S g t)) ∧
    a-c = Real.sqrt (D g t) ∧ b = -t*(a+c) ∧ m = g*(a+c)^2+t := by
  constructor
  · rintro ⟨h,n,rfl,lt⟩
    obtain ⟨ng,nt,hb,hm,hs,hd,hv⟩ := reduce h n
    have nn : a+c ≠ 0 := fun e => n (by rw [eq_neg_of_add_eq_zero_left e,neg_sq])
    have p := sub_pos.mpr lt
    refine ⟨⟨ng,nt,hs ▸ sq_pos_of_ne_zero nn,hd ▸ sq_pos_of_pos p,hv⟩,?_,?_,hb,hm⟩
    · rw [← hs,Real.sqrt_sq_eq_abs]
      rcases le_total 0 (a+c) with hp|hp
      · exact Or.inl (abs_of_nonneg hp).symm
      · right
        rw [abs_of_nonpos hp,neg_neg]
    · rw [← hd,Real.sqrt_sq p.le]
  · rintro ⟨⟨ng,nt,ps,pd,rfl⟩,hs,hd,rfl,rfl⟩
    have ss : (a+c)^2 = S g t := by
      rcases hs with h|h <;> rw [h] <;> simp [Real.sq_sqrt ps.le]
    have dd : (a-c)^2 = D g t := by rw [hd,Real.sq_sqrt pd.le]
    obtain ⟨ht,h⟩ := build ng nt ss dd
    have hp : 0 < a-c := hd.symm ▸ Real.sqrt_pos.2 pd
    refine ⟨h,?_,ht,sub_pos.mp hp⟩
    intro e
    have hz : (a+c)*(a-c) = 0 := by linear_combination e
    have := (mul_eq_zero.mp hz).resolve_right hp.ne'
    rw [this] at ss
    linarith

theorem realize (h : Valid g v t) {s : ℝ} (hs : s^2 = S g t) :
    ∃ a b c m, Fiber g v t a b c m ∧ a+c = s := by
  let d := Real.sqrt (D g t)
  let a := (s+d)/2
  let c := (s-d)/2
  have sc : a+c = s := by unfold a c; ring
  refine ⟨a,-t*(a+c),c,g*(a+c)^2+t,chart.mpr ⟨h,?_,?_,rfl,rfl⟩,sc⟩
  · rw [sc,← hs,Real.sqrt_sq_eq_abs]
    rcases le_total 0 s with p|p
    · exact Or.inl (abs_of_nonneg p).symm
    · right
      rw [abs_of_nonpos p,neg_neg]
  · unfold a c d
    ring

theorem gap (h : State g v a b c m) (hn : a^2 ≠ c^2) (ht : -g*a*c = t) :
    E g v a b c - g/4 = g*(a+c)^4*(1-t^2)*(1+3*t^2)/4 := by
  obtain ⟨ng,nt,hb,_,hs,_,hv⟩ := reduce h hn
  rw [ht] at nt hb hs hv
  have hp : 1+t^2 ≠ 0 := by positivity
  have H : v*t = 1+t^2+g*t*(a+c)^2*(1-t^2) := by
    rw [hv,hs]
    unfold S V
    field_simp
    ring
  unfold S at hs
  rw [eq_div_iff (mul_ne_zero ng hp)] at hs
  have he : E g v a b c - g/4 =
      2*b*(a+c)+v*b^2+g/4*((a+c)^2-b^2)*(2-(a+c)^2-3*b^2) := by
    unfold E
    linear_combination g/4*(a^2+c^2+1-b^2+2*(a+c)^2)*h.1
  rw [he,hb]
  linear_combination t*(a+c)^2*H - (a+c)^2*(1-t^2)/2*hs

theorem equal_iff (h : State g v a b c m) (hn : a^2 ≠ c^2) (ht : -g*a*c = t) :
    E g v a b c = g/4 ↔ t = 1 ∨ t = -1 := by
  have ng := (reduce h hn).1
  have ns : a+c ≠ 0 := fun e => hn (by rw [eq_neg_of_add_eq_zero_left e,neg_sq])
  have np : 1+3*t^2 ≠ 0 := by positivity
  rw [← sub_eq_zero, gap h hn ht]
  have f : 1-t^2 = -(t-1)*(t+1) := by ring
  rw [f]
  simp [ng,ns,np,sub_eq_zero,add_eq_zero_iff_eq_neg]
  rw [eq_comm]

end Trimer

namespace Trimer
variable {g v t : ℝ}

theorem levels (hg : 0 < g) :
    (∃ a b c m, Fiber g v t a b c m ∧ E g v a b c = g/4) ↔
    (t = 1 ∧ v = 2 ∧ 2 < g) ∨ (t = -1 ∧ v = -2 ∧ 6 < g) := by
  have hd : D g (-1) = (g-6)/(g*2) := by
    unfold D S
    field_simp
    ring
  have hp : V g 1 = 2 := by unfold V; ring
  have hm : V g (-1) = -2 := by unfold V; ring
  constructor
  · rintro ⟨a,b,c,m,f,e⟩
    obtain ⟨_,_,ps,pd,hv⟩ := (chart.mp f).1
    rcases (equal_iff f.1 f.2.1 f.2.2.1).mp e with rfl|rfl
    · refine Or.inl ⟨rfl,hv.trans hp,?_⟩
      unfold S at ps
      have := (div_pos_iff_of_pos_right (show 0 < g*(1+(1:ℝ)^2) by positivity)).mp ps
      linarith
    · rw [hd] at pd
      exact Or.inr ⟨rfl,hv.trans hm,sub_pos.mp ((div_pos_iff_of_pos_right (by positivity)).mp pd)⟩
  · intro h
    have val : Valid g v t := by
      rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
      · have p : 0 < S g 1 := div_pos (by linarith) (by positivity)
        exact ⟨hg.ne',one_ne_zero,p,add_pos p (by positivity),hp.symm⟩
      · refine ⟨hg.ne',by norm_num,?_,?_,hm.symm⟩
        · unfold S
          exact div_pos (by linarith) (by positivity)
        · rw [hd]
          exact div_pos (by linarith) (by positivity)
    obtain ⟨a,b,c,m,f,_⟩ := realize val (Real.sq_sqrt val.2.2.1.le)
    refine ⟨a,b,c,m,f,(equal_iff f.1 f.2.1 f.2.2.1).mpr ?_⟩
    exact h.imp (fun x => x.1) (fun x => x.1)

theorem opposite (hg : 0 < g) :
    (Valid g v t ∧ 0 < t) ↔ 0 < t ∧ t < g/2 ∧ v = V g t := by
  have sp : 0 < S g t ↔ t < g/2 := by
    unfold S
    rw [div_pos_iff_of_pos_right (by positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · exact fun ⟨h,p⟩ => ⟨p,sp.mp h.2.2.1,h.2.2.2.2⟩
  · rintro ⟨ht,lt,rfl⟩
    exact ⟨⟨hg.ne',ht.ne',sp.mpr lt,add_pos (sp.mpr lt) (by positivity),rfl⟩,ht⟩

end Trimer


namespace Trimer
open Set
variable {g t r k v : ℝ}

def K (x : ℝ) := (3*x^3 + 9*x - 3/x - 1/x^3)/4

theorem incK : StrictMonoOn K (Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold K
  gcongr

theorem endpoint (ht : 0 < t) :
    K t - 2*t = (t^2-1)*(3*t^2+1)*(t^2+1)/(4*t^3) := by
  unfold K
  field_simp
  ring

theorem dV (g : ℝ) (ht : 0 < t) :
    HasDerivAt (V g) (4*t*(K t-g)/(1+t^2)^2) t := by
  have i := hasDerivAt_id' t
  have c := hasDerivAt_const t (1:ℝ)
  have j := i.pow 2
  have h := (((c.div i ht.ne').add i).add ((((hasDerivAt_const t g).sub
    (i.const_mul 2)).mul (c.sub j)).div (c.add j) (by dsimp; positivity)))
  convert h using 1
  unfold K
  dsimp
  field_simp
  ring

theorem leftMono (hr : 0 < r) (hk : K r ≤ g) :
    StrictAntiOn (V g) (Ioc 0 r) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun x hx => (dV g hx.1).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro x hx
  rw [(dV g hx.1).deriv]
  have ha := (incK hx.1 hr hx.2).trans_le hk
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hx.1)
    (sub_neg.mpr ha)) (by positivity)

theorem rightMono (hk : 0 < k) (he : K k = g) :
    StrictMonoOn (V g) (Ici k) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x hx => (dV g (hk.trans_le hx)).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro x hx
  have hp := hk.trans (show k < x from hx)
  rw [(dV g hp).deriv]
  have ha := incK hk hp hx
  rw [he] at ha
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr ha)) (by positivity)

-- The polynomial extends across zero, where it is strictly positive.
def P (g v t : ℝ) := 1+3*t^4+g*t*(1-t^2)-v*t*(1+t^2)

theorem poly (g v : ℝ) (ht : 0 < t) :
    P g v t = (V g t-v)*(t*(1+t^2)) := by
  unfold P V
  field_simp
  ring

def OneOrNone (p : ℝ → Prop) (q : Prop) : Prop :=
  ((∃ x, p x) ↔ q) ∧ ∀ x y, p x → p y → x = y

theorem leftCount (hr : 0 < r) (hk : K r ≤ g) (v : ℝ) :
    OneOrNone (fun x => 0 < x ∧ x < r ∧ V g x = v) (V g r < v) := by
  have hm := leftMono hr hk
  constructor
  · constructor
    · rintro ⟨x,hx,lt,rfl⟩
      exact hm ⟨hx,lt.le⟩ ⟨hr,le_rfl⟩ lt
    · intro h
      have hc : ContinuousOn (P g v) (Icc 0 r) := by unfold P; fun_prop
      have hu : P g v r < 0 := by
        rw [poly g v hr]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)
      obtain ⟨x,⟨hx,lt⟩,e⟩ := intermediate_value_Ioo' hr.le hc
        (show (0:ℝ) ∈ Ioo (P g v r) (P g v 0) from ⟨hu,by norm_num [P]⟩)
      rw [poly g v hx] at e
      exact ⟨x,hx,lt,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))⟩
  · rintro x y ⟨hx,lt,ex⟩ ⟨hy,ly,ey⟩
    exact hm.injOn ⟨hx,lt.le⟩ ⟨hy,ly.le⟩ (ex.trans ey.symm)

theorem rightCount (hk : 0 < k) (he : K k = g) (hr : k < r) (v : ℝ) :
    OneOrNone (fun x => k < x ∧ x < r ∧ V g x = v) (V g k < v ∧ v < V g r) := by
  have hm := rightMono hk he
  constructor
  · constructor
    · rintro ⟨x,hx,lt,rfl⟩
      exact ⟨hm (show k ∈ Ici k from le_refl k) hx.le hx,hm hx.le hr.le lt⟩
    · intro h
      have hc : ContinuousOn (V g) (Icc k r) :=
        fun x hx => (dV g (hk.trans_le hx.1)).continuousAt.continuousWithinAt
      obtain ⟨x,⟨hx,lt⟩,e⟩ := intermediate_value_Ioo hr.le hc (show v ∈ Ioo _ _ from h)
      exact ⟨x,hx,lt,e⟩
  · rintro x y ⟨hx,_,ex⟩ ⟨hy,_,ey⟩
    exact hm.injOn hx.le hy.le (ex.trans ey.symm)


def C (g : ℝ) := g/2+2/g

theorem edge (g : ℝ) : V g (g/2) = C g := by
  unfold C V
  rw [show g-2*(g/2) = 0 by ring,zero_mul,zero_div,add_zero]
  by_cases z : g = 0
  · simp [z]
  field_simp
  ring

theorem low (hg : 0 < g) (hl : g ≤ 2) (v : ℝ) :
    OneOrNone (fun x => 0 < x ∧ x < g/2 ∧ V g x = v) (C g < v) := by
  have hp : 0 < g/2 := by positivity
  have h : K (g/2) ≤ g := by
    have e := endpoint hp
    have hs : (g/2)^2 - 1 ≤ 0 := by nlinarith
    have le := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hs (show 0 ≤ 3*(g/2)^2+1 by positivity))
        (show 0 ≤ (g/2)^2+1 by positivity)) (show 0 ≤ 4*(g/2)^3 by positivity)
    linarith
  rw [← edge]
  exact leftCount hp h v

theorem high (hg : 2 < g) :
    ∃ k, 1 < k ∧ k < g/2 ∧ K k = g ∧ V g k < 2 ∧ 2 < C g ∧
      (∀ v, OneOrNone (fun x => 0 < x ∧ x < k ∧ V g x = v) (V g k < v)) ∧
      (∀ v, OneOrNone (fun x => k < x ∧ x < g/2 ∧ V g x = v)
        (V g k < v ∧ v < C g)) := by
  have hh : 1 < g/2 := by linarith
  have hp : 0 < g/2 := by linarith
  have he : g < K (g/2) := by
    have e := endpoint hp
    have hs : 0 < (g/2)^2 - 1 := by nlinarith
    have p : 0 < ((g/2)^2-1)*(3*(g/2)^2+1)*((g/2)^2+1)/(4*(g/2)^3) :=
      div_pos (mul_pos (mul_pos hs (by positivity)) (by positivity)) (by positivity)
    linarith
  have hc : ContinuousOn K (Icc 1 (g/2)) := by
    intro x hx
    have h : 0 < x := lt_of_lt_of_le one_pos hx.1
    apply ContinuousAt.continuousWithinAt
    unfold K
    fun_prop (disch := positivity)
  obtain ⟨k,⟨hk,hr⟩,e⟩ := intermediate_value_Ioo hh.le hc
    (show g ∈ Ioo (K 1) (K (g/2)) from ⟨by norm_num [K]; exact hg,he⟩)
  have pk := one_pos.trans hk
  refine ⟨k,hk,hr,e,?_,?_,leftCount pk e.le,?_⟩
  · have p := leftMono pk e.le ⟨one_pos,hk.le⟩ ⟨pk,le_rfl⟩ hk
    rwa [show V g 1 = 2 by unfold V; ring] at p
  · have pg : 0 < g := by linarith
    unfold C
    field_simp
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hg)]
  · rw [← edge]
    exact rightCount pk e hr

theorem quartic (ht : 0 < t) :
    V 2 t - 2 = (S 2 t)^2 * ((1+t^2)^2/t + 2*(1+t)*(1+t^2)) := by
  unfold S V
  field_simp
  ring
end Trimer


namespace Trimer
variable {g v t : ℝ}

-- The signed sum is a complete label in each oriented fibre.
theorem rigid {a b c m A B F M : ℝ} (f : Fiber g v t a b c m)
    (h : Fiber g v t A B F M) (e : a+c = A+F) :
    a = A ∧ b = B ∧ c = F ∧ m = M := by
  obtain ⟨_,_,d,i,j⟩ := chart.mp f
  obtain ⟨_,_,D',i',j'⟩ := chart.mp h
  rw [e] at i j
  exact ⟨by linarith only [d,D',e],i.trans i'.symm,by linarith only [d,D',e],j.trans j'.symm⟩

def PairAt (g v t : ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ,
    (∃ a b c m, Fiber g v t a b c m ∧ a+c = r) ↔ r = s ∨ r = -s

theorem pair_iff : PairAt g v t ↔ Valid g v t := by
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨a,b,c,m,f,_⟩ := (h s).mpr (Or.inl rfl)
    exact (chart.mp f).1
  · intro h
    have p := h.2.2.1
    refine ⟨Real.sqrt (S g t),Real.sqrt_pos.mpr p,fun r => ⟨?_,?_⟩⟩
    · rintro ⟨a,b,c,m,f,rfl⟩
      exact (chart.mp f).2.1
    · intro e
      apply realize h
      rcases e with rfl|rfl <;> simp [Real.sq_sqrt p.le]

theorem pair_window (hg : 0 < g) :
    (0 < t ∧ PairAt g v t) ↔ 0 < t ∧ t < g/2 ∧ V g t = v := by
  rw [pair_iff,and_comm,opposite hg,eq_comm]

theorem small_count (hg : 0 < g) (hl : g ≤ 2) (v : ℝ) :
    OneOrNone (fun t => 0 < t ∧ PairAt g v t) (C g < v) := by
  simp only [pair_window hg]
  exact low hg hl v

theorem large_count (hg : 2 < g) :
    ∃ k, 1 < k ∧ k < g/2 ∧ K k = g ∧ V g k < 2 ∧ 2 < C g ∧
      (∀ v, OneOrNone (fun t => 0 < t ∧ t < k ∧ PairAt g v t) (V g k < v)) ∧
      (∀ v, PairAt g v k ↔ V g k = v) ∧
      (∀ v, OneOrNone (fun t => k < t ∧ PairAt g v t) (V g k < v ∧ v < C g)) := by
  obtain ⟨k,hk,hr,e,i,j,l,r⟩ := high hg
  have pg : 0 < g := by linarith
  have pk : 0 < k := by linarith
  refine ⟨k,hk,hr,e,i,j,?_,?_,?_⟩
  · intro v
    have eq : (fun t => 0 < t ∧ t < k ∧ PairAt g v t) =
        (fun t => 0 < t ∧ t < k ∧ V g t = v) := by
      funext t
      apply propext
      exact ⟨fun ⟨p,q,h⟩ => ⟨p,q,((pair_window pg).mp ⟨p,h⟩).2.2⟩,
        fun ⟨p,q,h⟩ => ⟨p,q,((pair_window pg).mpr ⟨p,q.trans hr,h⟩).2⟩⟩
    rw [eq]
    exact l v
  · intro v
    simpa only [pk,hr,true_and] using (pair_window (t := k) (v := v) pg)
  · intro v
    have eq : (fun t => k < t ∧ PairAt g v t) =
        (fun t => k < t ∧ t < g/2 ∧ V g t = v) := by
      funext t
      apply propext
      exact ⟨fun ⟨p,h⟩ => ⟨p,((pair_window pg).mp ⟨pk.trans p,h⟩).2⟩,
        fun ⟨p,h⟩ => ⟨p,((pair_window pg).mpr ⟨pk.trans p,h⟩).2⟩⟩
    rw [eq]
    exact r v
end Trimer
namespace Trimer
variable {g t : ℝ}

theorem localization (g : ℝ) (ht : 0 < t) :
    (t-1)^2 ≤ t*(|V g t-2| + |g-2|) := by
  have e : V 2 t - 2 = (t-1)^2/t + 2*(t-1)^2*(1+t)/(1+t^2) := by
    unfold V
    field_simp
    ring
  have pos : 0 ≤ 2*(t-1)^2*(1+t)/(1+t^2) := by positivity
  have d : V 2 t - V g t = (2-g)*((1-t^2)/(1+t^2)) := by
    unfold V
    ring
  have le : |(1-t^2)/(1+t^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < 1+t^2 by positivity),div_le_iff₀ (by positivity)]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have b : |V 2 t - V g t| ≤ |g-2| := by
    rw [d,abs_mul,abs_sub_comm 2 g]
    exact mul_le_of_le_one_right (abs_nonneg _) le
  rw [mul_comm t,← div_le_iff₀ ht]
  linarith only [e,pos,(le_abs_self _).trans b,le_abs_self (V g t-2)]

-- Continuity of the two reconstructed arcs in the coordinates (v,s,d).
def arc (g σ t : ℝ) := (V g t, σ * Real.sqrt (S g t), Real.sqrt (D g t))

theorem attachment (hg : 0 < g) (σ : ℝ) :
    ContinuousAt (arc g σ) (g/2) ∧ arc g σ (g/2) = (C g,0,Real.sqrt 2) := by
  have h : 0 < g/2 := by positivity
  have hs : S g (g/2) = 0 := by
    unfold S
    rw [show g-2*(g/2) = 0 by ring,zero_div]
  have hd : D g (g/2) = 2 := by
    unfold D
    rw [hs,zero_add]
    field_simp
    ring
  constructor
  · have hc : ContinuousAt (S g) (g/2) := by
      unfold S
      fun_prop (disch := positivity)
    have hc' : ContinuousAt (D g) (g/2) := by
      unfold D
      fun_prop (disch := positivity)
    exact (dV g h).continuousAt.prodMk
      ((continuousAt_const.mul hc.sqrt).prodMk hc'.sqrt)
  · simp [arc,edge,hs,hd]

theorem energy_flip (g v a b c : ℝ) : E (-g) (-v) a (-b) c = -E g v a b c := by
  unfold E
  ring
end Trimer

namespace Trimer
variable {a g v : ℝ}

-- Exact first-order expansion of the three residuals along a line,
-- with the multiplier held at its dark value.
theorem first_variation (ha : a^2 = 1/2) (g v x y z u : ℝ) :
    (u*y+g*(a+u*x)^3-g/2*(a+u*x) =
      u*(g*x+y)+u^2*g*x^2*(3*a+u*x)) ∧
    (a+u*x+(-a+u*z)+v*(u*y)+g*(u*y)^3-g/2*(u*y) =
      u*(x+z+(v-g/2)*y)+u^3*g*y^3) ∧
    (u*y+g*(-a+u*z)^3-g/2*(-a+u*z) =
      u*(g*z+y)+u^2*g*z^2*(-3*a+u*z)) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination g*(a+3*u*x)*ha
  · ring
  · linear_combination g*(-a+3*u*z)*ha

theorem constrained (ha : a^2 = 1/2) (g v : ℝ) :
    (∃ x y z l : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*x-a*z = 0 ∧ g*x+y = l*a ∧ x+z+(v-g/2)*y = 0 ∧ g*z+y = -l*a)
    ↔ g*(v-g/2) = 2 := by
  have na : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
  constructor
  · rintro ⟨x,y,z,l,n,t,i,j,k⟩
    have ex : x = z := mul_left_cancel₀ na (sub_eq_zero.mp t)
    subst z
    have hy : y = -g*x := by linarith only [i,k]
    have hx : x ≠ 0 := by
      intro e
      simp [e,hy] at n
    rw [hy] at j
    apply mul_right_cancel₀ hx
    linarith only [j]
  · intro h
    exact ⟨1,-g,1,0,Or.inl one_ne_zero,by ring,by ring,by linarith only [h],by ring⟩
end Trimer

#print axioms Trimer.first_variation
#print axioms Trimer.constrained
#print axioms Trimer.flip
#print axioms Trimer.dark
#print axioms Trimer.degeneracy
#print axioms Trimer.reduce
#print axioms Trimer.build
#print axioms Trimer.chart
#print axioms Trimer.realize
#print axioms Trimer.gap
#print axioms Trimer.equal_iff
#print axioms Trimer.levels
#print axioms Trimer.opposite
#print axioms Trimer.incK
#print axioms Trimer.endpoint
#print axioms Trimer.dV
#print axioms Trimer.leftMono
#print axioms Trimer.rightMono
#print axioms Trimer.poly
#print axioms Trimer.leftCount
#print axioms Trimer.rightCount
#print axioms Trimer.edge
#print axioms Trimer.low
#print axioms Trimer.high
#print axioms Trimer.quartic
#print axioms Trimer.rigid
#print axioms Trimer.pair_iff
#print axioms Trimer.pair_window
#print axioms Trimer.small_count
#print axioms Trimer.large_count
#print axioms Trimer.localization
#print axioms Trimer.attachment
#print axioms Trimer.energy_flip
end
#eval Lean.versionString
