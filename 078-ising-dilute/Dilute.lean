import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Real Set
namespace Dilute
noncomputable section
set_option linter.unusedSectionVars false
def E (x : ℝ) := exp (2*x)
def t (x : ℝ) := exp (-2*x)
def D (T x : ℝ) := 1 - (2*(T+x)+1)*t x
def U (T x : ℝ) := (2*(T-x)+1)*E x - 1
def Y (T x : ℝ) := T+1-x-(T+1+x)*t x
def G (T W x : ℝ) := (E x + W)*Y T x
def J (T W x : ℝ) := U T x - W*D T x
def V (T x : ℝ) := U T x / D T x
def K (T x : ℝ) := (T-x) - (4*(T^2-x^2)+2*T)*t x+(T+x)*t x^2
def L (T x : ℝ) := -1+(8*(T^2-x^2)+4*T+8*x)*t x+(1-4*(T+x))*t x^2

theorem ep (x : ℝ) : 0 < E x := exp_pos _
theorem tp (x : ℝ) : 0 < t x := exp_pos _
theorem et (x : ℝ) : E x * t x = 1 := by
  unfold E t
  rw [← exp_add, show 2*x + -2*x = 0 by ring, exp_zero]

theorem de (x : ℝ) : HasDerivAt E (2*E x) x := by
  convert ((hasDerivAt_id' x).const_mul (2:ℝ)).exp using 1
  unfold E
  ring
theorem dt (x : ℝ) : HasDerivAt t (-2*t x) x := by
  convert ((hasDerivAt_id' x).const_mul (-2:ℝ)).exp using 1
  unfold t
  ring
theorem dd (T x : ℝ) : HasDerivAt (D T) (4*(T+x)*t x) x := by
  convert (((((hasDerivAt_id' x).const_add T).const_mul 2).add_const 1).mul (dt x)).const_sub 1 using 1
  ring
theorem du (T x : ℝ) : HasDerivAt (U T) (4*(T-x)*E x) x := by
  convert (((((hasDerivAt_id' x).const_sub T).const_mul 2).add_const 1).mul (de x)).sub_const 1 using 1
  ring
theorem dy (T x : ℝ) : HasDerivAt (Y T) (-D T x) x := by
  convert ((hasDerivAt_id' x).const_sub (T+1)).sub (((hasDerivAt_id' x).const_add (T+1)).mul (dt x)) using 1
  unfold D
  ring
theorem dg (T W x : ℝ) : HasDerivAt (G T W) (J T W x) x := by
  convert ((de x).add_const W).mul (dy T x) using 1
  unfold J U D Y
  linear_combination et x
theorem dj (T W x : ℝ) : HasDerivAt (J T W) (4*((T-x)*E x-W*(T+x)*t x)) x := by
  convert (du T x).sub ((dd T x).const_mul W) using 1
  ring
theorem dv (T x : ℝ) (h : 0 < D T x) :
    HasDerivAt (V T) (4*E x*K T x / D T x^2) x := by
  convert (du T x).div (dd T x) h.ne' using 1
  unfold U D K
  congr 1
  linear_combination 4*(T+x)*t x*(et x)
theorem dk (T x : ℝ) : HasDerivAt (K T) (L T x) x := by
  have i := hasDerivAt_id' x
  convert ((i.const_sub T).sub (((((i.pow 2).const_sub (T^2)).const_mul 4).add_const (2*T)).mul (dt x))).add
    ((i.const_add T).mul ((dt x).pow 2)) using 1
  unfold L
  ring
theorem dl (T x : ℝ) : HasDerivAt (L T)
    (-16*t x*(T^2-x^2+2*x+T/2-1/2-(T+x-1/2)*t x)) x := by
  have i := hasDerivAt_id' x
  convert (((((((i.pow 2).const_sub (T^2)).const_mul 8).add_const (4*T)).add
    (i.const_mul 8)).mul (dt x)).const_add (-1)).add
    ((((i.const_add T).const_mul 4).const_sub 1).mul ((dt x).pow 2)) using 1
  ring

theorem inc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (pos : ∀ x ∈ Ioo a b, 0 < g x) : f a < f b := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun z hz => (df z hz).continuousAt.continuousWithinAt)
    (fun z hz => df z (Ioo_subset_Icc_self hz))
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (h ▸ pos x hx))

theorem dec {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (neg : ∀ x ∈ Ioo a b, g x < 0) : f b < f a := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun z hz => (df z hz).continuousAt.continuousWithinAt)
    (fun z hz => df z (Ioo_subset_Icc_self hz))
  have e := neg x hx
  rw [h, div_lt_iff₀ (sub_pos.mpr hab)] at e
  linarith

theorem rolle {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (he : f a = f b) : ∃ x ∈ Ioo a b, g x = 0 :=
  exists_hasDerivAt_eq_zero hab (fun z hz => (df z hz).continuousAt.continuousWithinAt)
    he (fun z hz => df z (Ioo_subset_Icc_self hz))

theorem tan (x : ℝ) : tanh x = (E x-1)/(E x+1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  unfold E
  rw [two_mul,exp_add]
  have h := exp_pos x
  field_simp


def Eqn (T H b x : ℝ) : Prop := x = (T+1-b)*tanh x + b*tanh (x-H)

theorem transform (T H b x : ℝ) :
    Eqn T H b x ↔ G T (E H) x = 2*(E H-1)*b := by
  have e := ep x
  have w := ep H
  have r : E (x-H) = E x / E H := by unfold E; rw [mul_sub,exp_sub]
  have s : t x = 1/E x := (eq_div_iff e.ne').mpr (by rw [mul_comm,et])
  have k : (E x/E H-1)/(E x/E H+1) = (E x-E H)/(E x+E H) := by
    field_simp
  unfold Eqn G Y
  rw [tan,tan,r,k,s]
  field_simp
  constructor <;> intro he
  · linear_combination -he
  · linear_combination -he

set_option maxHeartbeats 600000
variable {T W a b c d x y z : ℝ}

theorem tm (hx : 0 ≤ x) : t x ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

theorem growingD (ha : 0 ≤ T+a) (h : a < b) : D T a < D T b := by
  refine inc h (fun x _ => dd T x) ?_
  intro u hu
  exact mul_pos (mul_pos (by norm_num) (by linarith [hu.1])) (tp u)

theorem shape (hT : 8 ≤ T) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    L T b < L T a := by
  refine dec hab (fun x _ => dl T x) ?_
  intro u hu
  have h := ha.trans hu.1.le
  have k := hu.2.trans_le hb
  have h1 := mul_le_of_le_one_right (show 0 ≤ T+u-1/2 by linarith) (tm h)
  have h2 := mul_nonneg (show 0 ≤ T-u by linarith) (show 0 ≤ T+u-1 by linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (tp u))
    (by nlinarith)

theorem noThreeK (ht : 8 ≤ T) (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ T) (ka : K T a = 0) (kb : K T b = 0) (kc : K T c = 0) : False := by
  obtain ⟨u,hu,ku⟩ := rolle hab (fun x _ => dk T x) (ka.trans kb.symm)
  obtain ⟨v,hv,kv⟩ := rolle hbc (fun x _ => dk T x) (kb.trans kc.symm)
  exact (shape ht (ha.trans hu.1.le) (hu.2.trans hv.1) (hv.2.le.trans hc)).ne (kv.trans ku.symm)

theorem kid (T x : ℝ) :
    K T x = (T-x)*D T x-(T+x)*t x*(2*(T-x)+1-t x) := by
  unfold K D
  ring

theorem Upos (hT : 8 ≤ T) (hx : 0 ≤ x) (h : x ≤ T) : 0 < U T x := by
  unfold U
  have e : 1 ≤ E x := one_le_exp_iff.mpr (by linarith)
  rcases h.lt_or_eq with k|k
  · nlinarith [mul_pos (sub_pos.mpr k) (ep x)]
  · have : 1 < E x := one_lt_exp_iff.mpr (by linarith)
    rw [← k, sub_self]
    linarith

theorem stat (ht : 8 ≤ T) (hw : 1 < W) (hx : 0 ≤ x) (hj : J T W x = 0) :
    0 < D T x ∧ V T x = W ∧ x < T+1/2 := by
  have hh : U T x = W*D T x := sub_eq_zero.mp hj
  have hd : 0 < D T x := by
    by_cases h : x ≤ T
    · have hh' := Upos ht hx h
      rw [hh] at hh'
      exact pos_of_mul_pos_right hh' (by linarith)
    have h1 := add_one_le_exp (2*x)
    change 2*x+1 ≤ E x at h1
    have e : 2*(T+x)+1 < E x := by
      have z := add_one_le_exp x
      unfold E
      rw [two_mul x,exp_add]
      nlinarith [mul_self_le_mul_self (show 0 ≤ x+1 by linarith) z]
    unfold D
    nlinarith [mul_lt_mul_of_pos_right e (tp x), et x]
  refine ⟨hd, (div_eq_iff hd.ne').mpr hh, ?_⟩
  have g : 0 < U T x := hh.symm ▸ mul_pos (by linarith : 0 < W) hd
  unfold U at g
  have := pos_of_mul_pos_left (by linarith : 0 < (2*(T-x)+1)*E x) (ep x).le
  linarith


theorem between (ht : 8 ≤ T) (hw : 1 < W) (ha : 0 ≤ a) (hab : a < b)
    (ja : J T W a = 0) (jb : J T W b = 0) :
    ∃ u ∈ Ioo a b, u < T ∧ K T u = 0 := by
  obtain ⟨da,va,_⟩ := stat ht hw ha ja
  obtain ⟨_,vb,hb⟩ := stat ht hw (ha.trans hab.le) jb
  have hd : ∀ u ∈ Icc a b, 0 < D T u := by
    intro u hu
    rcases hu.1.eq_or_lt with h|h
    · rwa [← h]
    exact da.trans (growingD (by linarith) h)
  obtain ⟨u,hu,ku⟩ := rolle hab (fun x hx => dv T x (hd x hx)) (va.trans vb.symm)
  have du := hd u (Ioo_subset_Icc_self hu)
  have k : K T u = 0 := by
    have w := (div_eq_zero_iff.mp ku).resolve_right (pow_ne_zero _ du.ne')
    exact (mul_eq_zero.mp w).resolve_left (mul_pos (by norm_num) (ep u)).ne'
  refine ⟨u,hu,?_,k⟩
  by_contra! h
  rw [kid] at k
  have ub : 0 < U T b := by
    rw [sub_eq_zero.mp jb]
    exact mul_pos (by linarith) (stat ht hw (ha.trans hab.le) jb).1
  have e : U T b < U T u := by
    refine dec hu.2 (fun z _ => Dilute.du T z) ?_
    intro z hz
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith [hz.1])) (ep z)
  have p : 0 < 2*(T-u)+1-t u := by
    have w := mul_pos (ub.trans e) (tp u)
    unfold U at w
    rw [sub_mul,mul_assoc,et] at w
    linarith
  have := mul_pos (mul_pos (show 0 < T+u by linarith) (tp u)) p
  linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) du.le]


theorem noFour (ht : 8 ≤ T) (hw : 1 < W) (ha : 0 ≤ a) (ab : a < b) (bc : b < c)
    (cd : c < d) (ja : J T W a = 0) (jb : J T W b = 0) (jc : J T W c = 0)
    (jd : J T W d = 0) : False := by
  obtain ⟨u,hu,_,ku⟩ := between ht hw ha ab ja jb
  obtain ⟨v,hv,_,kv⟩ := between ht hw (ha.trans ab.le) bc jb jc
  obtain ⟨w,hw',wt,kw⟩ := between ht hw (ha.trans (ab.trans bc).le) cd jc jd
  exact noThreeK ht (ha.trans hu.1.le) (hu.2.trans hv.1) (hv.2.trans hw'.1) wt.le ku kv kw

theorem jpos (ht : 8 ≤ T) (hw : 1 < W) (hx : -T ≤ x) (h : x ≤ 0) :
    0 < J T W x := by
  have q : D T x ≤ -2*T := by
    have e : D T 0 = -2*T := by simp [D,t]
    rcases h.eq_or_lt with k|k
    · rw [k,e]
    exact (growingD (by linarith) k).le.trans e.le
  unfold J U
  nlinarith [mul_pos (show 0 < 2*(T-x)+1 by linarith) (ep x),
    mul_neg_of_pos_of_neg (sub_pos.mpr hw) (show D T x < 0 by linarith)]

theorem jneg (ht : 8 ≤ T) (hw : 1 < W) : J T W (T+1) < 0 := by
  have h : 0 < D T (T+1) := by
    have e : 2*(T+(T+1))+1 < E (T+1) := by
      unfold E
      rw [two_mul (T+1),exp_add]
      nlinarith [mul_self_le_mul_self (show 0 ≤ T+1+1 by linarith) (add_one_le_exp (T+1))]
    unfold D
    nlinarith [mul_lt_mul_of_pos_right e (tp (T+1)), et (T+1)]
  unfold J U
  nlinarith [ep (T+1),mul_pos (show 0 < W by linarith) h]

theorem ends (ht : 8 ≤ T) (hw : 1 < W) (hb : 0 < b) (hb' : b < T+1) :
    G T W 0 < 2*(W-1)*b ∧ G T W (T+1) < 2*(W-1)*b ∧
      2*(W-1)*b < G T W (-(T+1)) := by
  have u := mul_pos (show 0 < 2*(W-1) by linarith) hb
  have w : 0 < W := by linarith
  refine ⟨?_,?_,?_⟩
  · simpa [G,Y,t] using u
  · apply lt_trans _ u
    unfold G Y
    apply mul_neg_of_pos_of_neg (add_pos (ep _) w)
    linarith [mul_pos (show 0 < T+1+(T+1) by linarith) (tp (T+1))]
  · have h := mul_lt_mul_of_pos_left hb' (show 0 < 2*(W-1) by linarith)
    unfold G Y
    rw [add_neg_cancel,zero_mul,sub_zero,sub_neg_eq_add]
    nlinarith [mul_pos (ep (-(T+1))) (show 0 < T+1 by linarith)]

theorem negUnique (ht : 8 ≤ T) (hw : 1 < W)
    (xy : x < y) (hy : y ≤ 0) (eq : G T W x = G T W y)
    (lt : G T W 0 < G T W x) : False := by
  obtain ⟨u,hu,ju⟩ := rolle xy (fun z _ => dg T W z) eq
  have k : u < -T := lt_of_not_ge fun hh => (jpos ht hw hh (hu.2.le.trans hy)).ne' ju
  have j2 : G T W y < G T W 0 ∨ G T W y = G T W 0 := by
    apply le_iff_lt_or_eq.mp
    rcases hy.eq_or_lt with h|h
    · rw [h]
    apply le_of_lt
    refine inc h (fun z _ => dg T W z) ?_
    intro z hz
    by_cases l : -T ≤ z
    · exact jpos ht hw l hz.2.le
    rw [← ju]
    refine inc (hu.2.trans hz.1) (fun s _ => dj T W s) ?_
    intro s hs
    have n := mul_neg_of_pos_of_neg (show 0 < W by linarith) (show T+s < 0 by linarith [hs.2])
    exact mul_pos (by norm_num) (sub_pos.mpr ((mul_neg_of_neg_of_pos n (tp s)).trans
      (mul_pos (by linarith [hs.2]) (ep s))))
  exact (not_lt_of_ge (le_of_lt_or_eq j2)) (by rw [← eq]; exact lt)


def Four (f : ℝ → Prop) : Prop :=
  ∃ p q r s : ℝ, 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ f p ∧ f q ∧ f r ∧ f s

def Band (T W u : ℝ) : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ J T W a = 0 ∧ J T W b = 0 ∧ J T W c = 0 ∧
    G T W b < u ∧ u < G T W a ∧ u < G T W c

theorem gc (T W : ℝ) : Continuous (G T W) := continuous_iff_continuousAt.mpr
  (fun x => (dg T W x).continuousAt)
theorem jc (T W : ℝ) : Continuous (J T W) := continuous_iff_continuousAt.mpr
  (fun x => (dj T W x).continuousAt)

theorem enough {u : ℝ} (ht : 8 ≤ T) (hw : 1 < W) (h0 : G T W 0 < u) (h1 : G T W (T+1) < u)
    (e : Band T W u) : Four (fun x => G T W x = u) := by
  obtain ⟨a,b,c,ha,ab,bc,ja,jb,jc',bb,aa,cc⟩ := e
  have hct := (stat ht hw (ha.trans (ab.trans bc)).le jc').2.2
  have cn := gc T W
  obtain ⟨p,hp,ep⟩ := intermediate_value_Ioo ha.le cn.continuousOn (show u ∈ Ioo _ _ from ⟨h0,aa⟩)
  obtain ⟨q,hq,eq⟩ := intermediate_value_Ioo' ab.le cn.continuousOn (show u ∈ Ioo _ _ from ⟨bb,aa⟩)
  obtain ⟨r,hr,er⟩ := intermediate_value_Ioo bc.le cn.continuousOn (show u ∈ Ioo _ _ from ⟨bb,cc⟩)
  obtain ⟨s,hs,es⟩ := intermediate_value_Ioo' (show c ≤ T+1 by linarith) cn.continuousOn
    (show u ∈ Ioo _ _ from ⟨h1,cc⟩)
  exact ⟨p,q,r,s,hp.1,hp.2.trans hq.1,hq.2.trans hr.1,hr.2.trans hs.1,ep,eq,er,es⟩

theorem necessary {u : ℝ} (ht : 8 ≤ T) (hw : 1 < W)
    (f : Four (fun x => G T W x = u)) : Band T W u := by
  obtain ⟨p,q,r,s,hp,pq,qr,rs,ep,eq,er,es⟩ := f
  obtain ⟨i,hi,ji⟩ := rolle pq (fun x _ => dg T W x) (ep.trans eq.symm)
  obtain ⟨j,hj,jj⟩ := rolle qr (fun x _ => dg T W x) (eq.trans er.symm)
  obtain ⟨k,hk,jk⟩ := rolle rs (fun x _ => dg T W x) (er.trans es.symm)
  have ij := hi.2.trans hj.1
  have jk' := hj.2.trans hk.1
  have ip := hp.trans hi.1
  have kp := ip.trans (ij.trans jk')
  have kn := (stat ht hw kp.le jk).2.2
  have cn := jc T W
  have fi : u < G T W i := by
    rw [← ep]
    refine inc hi.1 (fun x _ => dg T W x) ?_
    intro z hz
    by_contra! e
    obtain ⟨w,hw',ew⟩ := intermediate_value_Icc' (hp.trans hz.1).le cn.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨e,(jpos ht hw (by linarith) le_rfl).le⟩)
    exact noFour ht hw hw'.1 (hw'.2.trans_lt hz.2) ij jk' ew ji jj jk
  have fj : G T W j < u := by
    obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope (G T W) (J T W) hi.2
      (gc T W).continuousOn (fun x _ => dg T W x)
    have h : J T W z < 0 := by
      rw [ez,eq]
      exact div_neg_of_neg_of_pos (sub_neg.mpr fi) (sub_pos.mpr hi.2)
    rw [← eq]
    refine dec hj.1 (fun x _ => dg T W x) ?_
    intro w hw'
    by_contra! e
    obtain ⟨v,hv,ev⟩ := intermediate_value_Icc (hz.2.trans hw'.1).le cn.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨h.le,e⟩)
    exact noFour ht hw ip.le (hz.1.trans_le hv.1) (hv.2.trans_lt hw'.2) jk' ji ev jj jk
  have fk : u < G T W k := by
    rw [← es]
    refine dec hk.2 (fun x _ => dg T W x) ?_
    intro z hz
    by_contra! e
    by_cases g : z < T+1
    · obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' g.le cn.continuousOn
        (show (0:ℝ) ∈ Icc _ _ from ⟨(jneg ht hw).le,e⟩)
      exact noFour ht hw ip.le ij jk' (hz.1.trans_le hv.1) ji jj jk ev
    have l : J T W z ≤ J T W (T+1) := by
      rcases (not_lt.mp g).eq_or_lt with h|h
      · rw [h]
      apply le_of_lt
      refine dec h (fun x _ => dj T W x) ?_
      intro v hv
      have n := mul_pos (mul_pos (show 0 < W by linarith) (show 0 < T+v by linarith [hv.1])) (tp v)
      exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr
        ((mul_neg_of_neg_of_pos (by linarith [hv.1]) (Dilute.ep v)).trans n))
    exact not_lt_of_ge (e.trans l) (jneg ht hw)
  exact ⟨i,j,k,ip,ij,jk',ji,jj,jk,fj,fi,fk⟩


def Five (f : ℝ → Prop) : Prop :=
  ∃ a b c d e : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ f a ∧ f b ∧ f c ∧ f d ∧ f e
def Six (f : ℝ → Prop) : Prop :=
  ∃ a b c d e g : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < g ∧ f a ∧ f b ∧ f c ∧ f d ∧ f e ∧ f g

theorem count {H : ℝ} (ht : 8 ≤ T) (hh : 0 < H) (hb : 0 < b) (hb' : b < T+1) :
    (Five (Eqn T H b) ∧ ¬ Six (Eqn T H b)) ↔ Band T (E H) (2*(E H-1)*b) := by
  have hw : 1 < E H := one_lt_exp_iff.mpr (by linarith)
  obtain ⟨h0,h1,h2⟩ := ends ht hw hb hb'
  have r : Eqn T H b = (fun x => G T (E H) x = 2*(E H-1)*b) :=
    funext (fun x => propext (transform T H b x))
  rw [r]
  have pos : ∀ {x y : ℝ}, x < y → G T (E H) x = 2*(E H-1)*b →
      G T (E H) y = 2*(E H-1)*b → 0 < y := by
    intro x y xy ex ey
    exact lt_of_not_ge (fun h => negUnique ht hw xy h (ex.trans ey.symm) (ex.symm ▸ h0))
  constructor
  · rintro ⟨⟨p,q,r,s,v,pq,qr,rs,sv,ep,eq,er,es,ev⟩,_⟩
    exact necessary ht hw ⟨q,r,s,v,pos pq ep eq,qr,rs,sv,eq,er,es,ev⟩
  intro e
  constructor
  · obtain ⟨p,q,r,s,hp,pq,qr,rs,ep,eq,er,es⟩ := enough ht hw h0 h1 e
    obtain ⟨z,hz,ez⟩ := intermediate_value_Ioo' (show -(T+1) ≤ 0 by linarith)
      (gc T (E H)).continuousOn (show 2*(E H-1)*b ∈ Ioo _ _ from ⟨h0,h2⟩)
    exact ⟨z,p,q,r,s,hz.2.trans hp,pq,qr,rs,ez,ep,eq,er,es⟩
  rintro ⟨p,q,r,s,u,v,pq,qr,rs,su,uv,ep,eq,er,es,eu,ev⟩
  obtain ⟨i,hi,ji⟩ := rolle qr (fun x _ => dg T (E H) x) (eq.trans er.symm)
  obtain ⟨j,hj,jj⟩ := rolle rs (fun x _ => dg T (E H) x) (er.trans es.symm)
  obtain ⟨k,hk,jk⟩ := rolle su (fun x _ => dg T (E H) x) (es.trans eu.symm)
  obtain ⟨l,hl,jl⟩ := rolle uv (fun x _ => dg T (E H) x) (eu.trans ev.symm)
  exact noFour ht hw ((pos pq ep eq).trans hi.1).le (hi.2.trans hj.1) (hj.2.trans hk.1)
    (hk.2.trans hl.1) ji jj jk jl


def B (T x : ℝ) := G T (V T x) x / (2*(V T x-1))
def Approximant (T x : ℝ) := log ((2*(T-x)+1)*E x / D T x) / 2

theorem fourpow (x : ℝ) (hx : 0 ≤ x) : x^4 ≤ 256 * exp x := by
  have h := pow_le_pow_left₀ (show 0 ≤ x/4 by linarith)
    (show x/4 ≤ exp (x/4) by linarith [add_one_le_exp (x/4)]) 4
  rw [← exp_nat_mul] at h
  norm_num at h
  rw [show 4*(x/4) = x by ring] at h
  linarith

theorem far (ht : 128 ≤ T) (hx : T/2 ≤ x) (hu : x < T+1/2) :
    T^4 ≤ 256*E x ∧ 1/2 ≤ D T x := by
  have h : T^4 ≤ 256*E x := (fourpow T (by linarith)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : T ≤ 2*x)) (by norm_num))
  refine ⟨h,?_⟩
  have q : 2*(2*(T+x)+1) ≤ E x := by
    have l := pow_le_pow_left₀ (show (0:ℝ) ≤ 128 by norm_num) ht 3
    nlinarith [mul_le_mul_of_nonneg_right l (show 0 ≤ T by linarith)]
  unfold D
  nlinarith [mul_le_mul_of_nonneg_right q (tp x).le,et x]

theorem yid (T x : ℝ) : 2*Y T x = U T x*t x+D T x := by
  unfold Y U D
  rw [sub_mul,mul_assoc,et]
  ring

theorem largeU (ht : 128 ≤ T) (hw : 1 < W) (hx : 0 ≤ x)
    (h : J T W x = 0) (hb : G T W x ≤ 2*(W-1)*(T+1)) :
    T^2 ≤ 8192*U T x := by
  obtain ⟨hd,_,hu⟩ := stat (by linarith) hw hx h
  rcases le_total x (T/2) with l|l
  · have e : 2*T < E x := by
      unfold D at hd
      have k := mul_lt_mul_of_pos_left (show (2*(T+x)+1)*t x < 1 by linarith) (ep x)
      rw [mul_left_comm,et] at k
      linarith
    unfold U
    nlinarith [mul_pos (show 0 < 2*(T-x)+1-T by linarith) (ep x),
      mul_pos (show 0 < T by linarith) (sub_pos.mpr e)]
  obtain ⟨f,p⟩ := far ht l hu
  have g : E x ≤ 4*G T W x := by
    have r := yid T x
    rw [sub_eq_zero.mp h] at r
    have m := mul_pos (mul_pos (show 0 < W by linarith) hd) (tp x)
    have v : 1 ≤ 4*Y T x := by linarith
    unfold G
    nlinarith [mul_le_mul_of_nonneg_left v (ep x).le,
      mul_pos (show 0 < W by linarith) (show 0 < Y T x by linarith)]
  have s : W ≤ 2*U T x := by
    rw [sub_eq_zero.mp h]
    nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ W by linarith)]
  have v : T^4 ≤ 8192*U T x*T := by
    have q := mul_le_mul_of_nonneg_right s (show 0 ≤ T by linarith)
    nlinarith [mul_nonneg (show 0 ≤ W by linarith) (show 0 ≤ T-1 by linarith)]
  apply le_of_mul_le_mul_right _ (show 0 < T by linarith)
  nlinarith [mul_nonneg (show 0 ≤ T-1 by linarith) (pow_nonneg (show 0 ≤ T by linarith) 3)]

theorem uniform {H : ℝ} (ht : 128 ≤ T) (hh : 0 < H) (hx : 0 ≤ x)
    (h : J T (E H) x = 0) (hb : G T (E H) x ≤ 2*(E H-1)*(T+1)) :
    0 ≤ Approximant T x-H ∧ (Approximant T x-H)*T^2 ≤ 4096 := by
  have hw : 1 < E H := one_lt_exp_iff.mpr (by linarith)
  have hd := (stat (by linarith) hw hx h).1
  have ub := largeU ht hw hx h hb
  have pu : 0 < U T x := by nlinarith
  have k : (2*(T-x)+1)*E x / D T x = E H * (1+1/U T x) := by
    have m : (2*(T-x)+1)*E x = U T x+1 := by unfold U; ring
    rw [m,sub_eq_zero.mp h]
    have ew := ep H
    field_simp
    ring
  have q := one_div_pos.mpr pu
  have s : 0 < 1+1/U T x := by linarith
  unfold Approximant
  rw [k,log_mul (ep H).ne' s.ne',E,log_exp]
  have p := log_nonneg (by linarith : 1 ≤ 1+1/U T x)
  have u := log_le_sub_one_of_pos s
  have v : (1/U T x)*T^2 ≤ 8192 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ pu]
    linarith
  constructor
  · linarith
  nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg T)]


theorem firstSmall (ht : 128 ≤ T) (hw : 1 < W) (ha : 0 < a) (ab : a < b) (bc : b < c)
    (ja : J T W a = 0) (jb : J T W b = 0) (jc : J T W c = 0) : a < T/2 := by
  have l : 8 ≤ T := by linarith
  obtain ⟨u,hu,ut,ku⟩ := between l hw ha.le ab ja jb
  obtain ⟨v,hv,vt,kv⟩ := between l hw (ha.trans ab).le bc jb jc
  have k0 : K T 0 < 0 := by
    unfold K t
    rw [mul_zero,exp_zero]
    nlinarith
  have kh : 0 < K T (T/2) := by
    have e : 8*T+8 < E (T/2) := by
      have z := fourpow T (by linarith)
      unfold E
      rw [show 2*(T/2) = T by ring]
      have p := pow_le_pow_left₀ (show (0:ℝ) ≤ 128 by norm_num) ht 3
      nlinarith [mul_le_mul_of_nonneg_right p (show 0 ≤ T by linarith)]
    have m := mul_lt_mul_of_pos_right e (tp (T/2))
    rw [et] at m
    unfold K
    have n := mul_pos (show 0 < T+T/2 by linarith) (pow_pos (tp (T/2)) 2)
    nlinarith [mul_lt_mul_of_pos_left m (show 0 < T by linarith),
      mul_pos (show 0 < T*T+2*T by nlinarith) (tp (T/2))]
  obtain ⟨w,hw',kw⟩ := intermediate_value_Ioo (show 0 ≤ T/2 by linarith)
    (show ContinuousOn (K T) _ from fun x _ => (dk T x).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨k0,kh⟩)
  by_contra! h
  exact noThreeK l hw'.1.le (hw'.2.trans_le (h.trans hu.1.le)) (hu.2.trans hv.1) vt.le kw ku kv

theorem upper (ht : 128 ≤ T) (hw : 1 < W) (hx : 0 ≤ x) (hx' : x < T/2)
    (h : J T W x = 0) (hb : 2*(W-1)*b < G T W x) :
    4*b < 2*(T+1) - log T + 12 := by
  obtain ⟨hd,_,_⟩ := stat (by linarith) hw hx h
  have e : 2*T < E x := by
    unfold D at hd
    have k := mul_lt_mul_of_pos_left (show (2*(T+x)+1)*t x < 1 by linarith) (ep x)
    rw [mul_left_comm,et] at k
    linarith
  have xl := log_le_log (show 0 < T by linarith) (show T ≤ E x by linarith)
  unfold E at xl
  rw [log_exp] at xl
  have y : Y T x ≤ T+1-x := by
    unfold Y
    linarith [mul_pos (show 0 < T+1+x by linarith) (tp x)]
  have w : T*E x ≤ W := by
    have k : D T x < 1 := by
      unfold D
      linarith [mul_pos (show 0 < 2*(T+x)+1 by linarith) (tp x)]
    have f := sub_eq_zero.mp h
    change U T x = W*D T x at f
    unfold U at f
    nlinarith [mul_lt_mul_of_pos_left k (show 0 < W by linarith),
      mul_pos (show 0 < T-2*x by linarith) (ep x)]
  have m : 2*b < T+1-x+6 := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hw).le
    unfold G at hb
    have q := mul_le_mul_of_nonneg_left y (show 0 ≤ E x+W by linarith)
    nlinarith [mul_nonneg hx (ep x).le]
  linarith

theorem lower (ht : 128 ≤ T) (hw : 1 < W) (hx : 0 ≤ x)
    (h : J T W x = 0) (hb : G T W x < 2*(W-1)*b) :
    T-8192 < T*b := by
  obtain ⟨hd,_,hu⟩ := stat (by linarith) hw hx h
  have w : 0 < W := by linarith
  rcases le_total x (T/2) with l|l
  · have y : 2 < Y T x := by
      have p := tm hx
      unfold D at hd
      unfold Y
      nlinarith [mul_nonneg (show 0 ≤ T+x by linarith) (tp x).le]
    have bb : 1 < b := by
      unfold G at hb
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(W-1) by linarith)
      nlinarith [mul_pos (add_pos (ep x) w) (sub_pos.mpr y), ep x]
    nlinarith [mul_pos (by linarith : 0 < T) (sub_pos.mpr bb)]
  obtain ⟨f,p⟩ := far ht l hu
  have dt' : T-8192 ≤ T*D T x := by
    have q : T*(2*(T+x)+1) ≤ 8192*E x := by
      have z := mul_le_mul_of_nonneg_right (show 1 ≤ T^2 by nlinarith) (sq_nonneg T)
      nlinarith [mul_lt_mul_of_pos_left hu (show 0 < T by linarith)]
    have r := mul_le_mul_of_nonneg_right q (tp x).le
    rw [mul_assoc (8192:ℝ), et] at r
    unfold D
    linarith
  have bb : D T x < b := by
    have yy := yid T x
    rw [show U T x = W*D T x from sub_eq_zero.mp h] at yy
    have y : 2*Y T x = (E x+W)*t x*D T x := by rw [yy,add_mul,et]; ring
    have q : 4*W*D T x ≤ 2*G T W x := by
      have k := mul_nonneg (mul_nonneg (sq_nonneg (E x-W)) (tp x).le) hd.le
      unfold G
      rw [mul_left_comm, y]
      linear_combination k - 4*W*D T x*(et x)
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(W-1) by linarith)
    linarith
  exact dt'.trans_lt (mul_lt_mul_of_pos_left bb (by linarith))


theorem limitsTan (x : ℝ) : -1 < tanh x ∧ tanh x < 1 := by
  rw [tan]
  have e := ep x
  rw [lt_div_iff₀ (by linarith : 0 < E x+1), div_lt_iff₀ (by linarith : 0 < E x+1)]
  constructor <;> linarith

theorem loss (x : ℝ) : (1-tanh x)*(E x+1) = 2 := by
  rw [tan,sub_mul,div_mul_cancel₀ _ (by linarith [ep x] : E x+1 ≠ 0)]
  ring

theorem margin (ht : 1024 ≤ T) (hb : T+4 ≤ T*b) :
    1/T + 1/T^2 < b*tanh (1/T) := by
  have h : 0 < T := by linarith
  have p : 0 < b := pos_of_mul_pos_right (by linarith : 0 < T*b) h.le
  have e : 1/(T+1) ≤ tanh (1/T) := by
    rw [tan, div_le_div_iff₀ (by linarith : 0 < T+1) (by linarith [ep (1/T)] : 0 < E (1/T)+1)]
    have k := mul_le_mul_of_nonneg_right (add_one_le_exp (2*(1/T))) h.le
    change (2*(1/T)+1)*T ≤ E (1/T)*T at k
    rw [add_mul,mul_assoc,one_div_mul_cancel h.ne'] at k
    linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left e p.le)
  rw [show 1/T + 1/T^2 = (T+1)/T^2 by field_simp; ring, mul_one_div,
    div_lt_div_iff₀ (pow_pos h 2) (by linarith : 0 < T+1)]
  nlinarith [mul_le_mul_of_nonneg_left hb h.le]

theorem high (ht : 1024 ≤ T) (hx : T/2 ≤ x) (hu : x < T+1/2)
    (_ha : 0 < a) (ha' : a ≤ T+1) : a*(1-tanh x) < 1/T^2 := by
  have h := (far (by linarith) hx hu).1
  have f : 2*(T+1)*T^2 < E x+1 := by
    have g := mul_le_mul_of_nonneg_right ht (pow_nonneg (by linarith : 0 ≤ T) 3)
    have j := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
    nlinarith
  rw [lt_div_iff₀ (pow_pos (by linarith : 0 < T) 2)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ E x+1 by linarith [ep x])
  calc
    _ = a*((1-tanh x)*(E x+1))*T^2 := by ring
    _ < _ := by rw [loss]; nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg T)]

def R (T H b x : ℝ) := (T+1-b)*tanh x + b*tanh (x-H)-x

theorem inside (ht : 1024 ≤ T) (hb : T+4 ≤ T*b)
    (hb' : 4*b < 2*(T+1)-log T-8) :
    Five (Eqn T (T+1-b) b) ∧ ¬ Six (Eqn T (T+1-b) b) := by
  let A := T+1-b
  let p := log T/2
  let u := 1/T
  have h : 0 < T := by linarith
  have lp : 0 < log T := log_pos (by linarith)
  have bp : 1 < b := by
    apply lt_of_mul_lt_mul_left _ h.le
    linarith
  have b0 : 0 < b := by linarith
  have ba : b < T+1 := by linarith
  have a0 : 0 < A := by unfold A; linarith
  have up : 0 < u := one_div_pos.mpr h
  have ul : u < 1/2 := (div_lt_iff₀ h).mpr (by linarith)
  have pp : 0 < p := by unfold p; linarith
  have pu : p < A-u := by unfold p A; linarith [log_le_sub_one_of_pos h]
  have su : A-u < A+u := by linarith
  have ue : A+u < T+1 := by unfold A; linarith
  have g : R T A b 0 < 0 := by
    unfold R
    rw [tanh_zero,zero_sub,Real.tanh_neg]
    have pos : 0 < tanh A := by
      rw [tan]
      exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith : 0 < 2*A))) (by linarith [ep A])
    nlinarith
  have l : 0 < R T A b p := by
    have e : E p = T := by unfold E p; rw [show 2*(log T/2) = log T by ring,exp_log h]
    have m := loss p
    rw [e] at m
    have k := mul_lt_mul_of_pos_left (limitsTan (p-A)).1 b0
    unfold R
    change 0 < A*tanh p + b*tanh (p-A)-p
    have i : A*(1-tanh p) ≤ 2 := by
      have := mul_le_mul_of_nonneg_right (show A ≤ T+1 by unfold A; linarith)
        (sub_nonneg.mpr (limitsTan p).2.le)
      nlinarith
    unfold p A at i k ⊢
    linarith
  have m : R T A b (A-u) < 0 := by
    unfold R
    rw [show A-u-A = -u by ring,Real.tanh_neg]
    change A*tanh (A-u) + b*(-tanh u)-(A-u) < 0
    have v : u + 1/T^2 < b*tanh u := margin ht hb
    nlinarith [mul_lt_mul_of_pos_left (limitsTan (A-u)).2 a0, one_div_pos.mpr (pow_pos h 2)]
  have n : 0 < R T A b (A+u) := by
    have i := high ht (show T/2 ≤ A+u by unfold A; linarith)
      (show A+u < T+1/2 by unfold A; linarith) a0 (by unfold A; linarith)
    unfold R
    rw [show A+u-A = u by ring]
    change 0 < A*tanh (A+u) + b*tanh u-(A+u)
    have v : u + 1/T^2 < b*tanh u := margin ht hb
    rw [mul_sub,mul_one] at i
    have z := lt_trans (add_lt_add_of_le_of_lt (le_refl u) i) v
    apply sub_pos.mpr
    calc
      A+u = A*tanh (A+u) + (u+(A-A*tanh (A+u))) := by ring
      _ < _ := add_lt_add_of_le_of_lt le_rfl z
  have o : R T A b (T+1) < 0 := by
    unfold R
    linarith [mul_lt_mul_of_pos_left (limitsTan (T+1)).2 (show 0 < T+1-b from a0),
      mul_lt_mul_of_pos_left (limitsTan (T+1-A)).2 b0]
  have ct : Continuous (fun x : ℝ => tanh x) := by
    simp_rw [tan]
    have ce : Continuous E := continuous_iff_continuousAt.mpr (fun x => (de x).continuousAt)
    exact (ce.sub continuous_const).div (ce.add continuous_const) (fun x => by
      change E x+1 ≠ 0; linarith [ep x])
  have cr : Continuous (R T A b) :=
    ((continuous_const.mul ct).add
      (continuous_const.mul (ct.comp (continuous_id.sub continuous_const)))).sub continuous_id
  obtain ⟨i,hi,ei⟩ := intermediate_value_Ioo pp.le cr.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨g,l⟩)
  obtain ⟨j,hj,ej⟩ := intermediate_value_Ioo' pu.le cr.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨m,l⟩)
  obtain ⟨k,hk,ek⟩ := intermediate_value_Ioo su.le cr.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨m,n⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo' ue.le cr.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨o,n⟩)
  have f : ∀ x, R T A b x = 0 → G T (E A) x = 2*(E A-1)*b :=
    fun x e => (transform T A b x).mp (sub_eq_zero.mp e).symm
  exact (count (by linarith) a0 b0 ba).mpr (necessary (by linarith)
    (show 1 < E A from one_lt_exp_iff.mpr (by linarith))
    ⟨i,j,k,v,hi.1,hi.2.trans hj.1,hj.2.trans hk.1,hk.2.trans hv.1,f i ei,f j ej,f k ek,f v ev⟩)


structure Triple (T W i j k : ℝ) : Prop where
  ip : 0 < i
  ij : i < j
  jk : j < k
  ji : J T W i = 0
  jj : J T W j = 0
  jK : J T W k = 0

variable {i j k H : ℝ}
theorem sorted (ht : 8 ≤ T) (hw : 1 < W) (q : Triple T W i j k) (s : Triple T W a b c) :
    i = a ∧ j = b ∧ k = c := by
  have e : i = a := by
    rcases lt_trichotomy i a with h|h|h
    · exact (noFour ht hw q.ip.le h s.ij s.jk q.ji s.ji s.jj s.jK).elim
    · exact h
    exact (noFour ht hw s.ip.le h q.ij q.jk s.ji q.ji q.jj q.jK).elim
  have f : j = b := by
    rcases lt_trichotomy j b with h|h|h
    · exact (noFour ht hw q.ip.le q.ij h s.jk q.ji q.jj s.jj s.jK).elim
    · exact h
    exact (noFour ht hw s.ip.le s.ij h q.jk s.ji s.jj q.jj q.jK).elim
  refine ⟨e,f,?_⟩
  rcases lt_trichotomy k c with h|h|h
  · exact (noFour ht hw q.ip.le q.ij q.jk h q.ji q.jj q.jK s.jK).elim
  · exact h
  exact (noFour ht hw s.ip.le s.ij s.jk h s.ji s.jj s.jK q.jK).elim

theorem scale (ht : 8 ≤ T) (hw : 1 < W) (hx : 0 ≤ x) (h : J T W x = 0) :
    2*(W-1)*B T x = G T W x := by
  unfold B
  rw [(stat ht hw hx h).2.1, mul_comm (2*(W-1)), div_mul_cancel₀ _ (by linarith : 2*(W-1) ≠ 0)]

theorem band_iff (ht : 8 ≤ T) (hw : 1 < W) (q : Triple T W i j k) :
    Band T W (2*(W-1)*b) ↔ B T j < b ∧ b < min (B T i) (B T k) := by
  have r := scale ht hw q.ip.le q.ji
  have s := scale ht hw (q.ip.trans q.ij).le q.jj
  have v := scale ht hw ((q.ip.trans q.ij).trans q.jk).le q.jK
  have h : 0 < 2*(W-1) := by linarith
  have mu : ∀ x y : ℝ, 2*(W-1)*x < 2*(W-1)*y ↔ x < y :=
    fun x y => ⟨fun e => lt_of_mul_lt_mul_left e h.le,fun e => mul_lt_mul_of_pos_left e h⟩
  rw [lt_min_iff, ← mu (B T j) b, ← mu b (B T i), ← mu b (B T k),r,s,v]
  constructor
  · rintro ⟨x,y,z,hx,xy,yz,jx,jy,jz,f,g,l⟩
    obtain ⟨rfl,rfl,rfl⟩ := sorted ht hw q (show Triple T W x y z from ⟨hx,xy,yz,jx,jy,jz⟩)
    exact ⟨f,g,l⟩
  rintro ⟨f,g,l⟩
  exact ⟨i,j,k,q.ip,q.ij,q.jk,q.ji,q.jj,q.jK,f,g,l⟩

def Exact (T H b : ℝ) := Five (Eqn T H b) ∧ ¬ Six (Eqn T H b)

theorem twoBranches (ht : 128 ≤ T) (hh : 0 < H) :
    (∀ b, 0 < b → b < T+1 → Exact T H b →
      (∃ i j k, Triple T (E H) i j k) ∧
      4*b < 2*(T+1)-log T+12 ∧ T-8192 < T*b) ∧
    (∀ i j k, Triple T (E H) i j k →
      (∀ b, 0 < b → b < T+1 → (Exact T H b ↔ B T j < b ∧ b < min (B T i) (B T k))) ∧
      (∀ x, (x = i ∨ x = j ∨ x = k) → B T x ≤ T+1 →
        0 ≤ Approximant T x - H ∧ (Approximant T x - H)*T^2 ≤ 4096)) := by
  have t8 : 8 ≤ T := by linarith
  have hw : 1 < E H := one_lt_exp_iff.mpr (by linarith)
  constructor
  · intro b hb hh' e
    obtain ⟨i,j,k,ip,ij,jk,ji,jj,jk',s,r,_⟩ := (count t8 hh hb hh').mp e
    exact ⟨⟨i,j,k,ip,ij,jk,ji,jj,jk'⟩, upper ht hw ip.le
      (firstSmall ht hw ip ij jk ji jj jk') ji r,lower ht hw (ip.trans ij).le jj s⟩
  intro i j k q
  refine ⟨fun b p r => (count t8 hh p r).trans (band_iff t8 hw q),?_⟩
  intro x hx hb
  have g : 0 ≤ x ∧ J T (E H) x = 0 := by
    rcases hx with rfl|rfl|rfl
    · exact ⟨q.ip.le,q.ji⟩
    · exact ⟨(q.ip.trans q.ij).le,q.jj⟩
    · exact ⟨((q.ip.trans q.ij).trans q.jk).le,q.jK⟩
  apply uniform ht hh g.1 g.2
  rw [← scale t8 hw g.1 g.2]
  exact mul_le_mul_of_nonneg_left hb (by linarith)

theorem endpoints (ht : 1024 ≤ T) :
    (∀ b, T+4 ≤ T*b → 4*b < 2*(T+1)-log T-8 → ∃ H, 0 < H ∧ Exact T H b) ∧
    (∀ b, 0 < b → b < T+1 → (∃ H, 0 < H ∧ Exact T H b) →
      4*b < 2*(T+1)-log T+12 ∧ T-8192 < T*b) := by
  constructor
  · intro b p r
    exact ⟨T+1-b,by linarith [log_pos (show 1 < T by linarith)],inside ht p r⟩
  rintro b p r ⟨H,h,e⟩
  exact ((twoBranches (by linarith : 128 ≤ T) h).1 b p r e).2

#print axioms twoBranches
#print axioms endpoints



/-- The unscaled equation in magnetization coordinates. -/
def SelfConsistent (β q h m : ℝ) : Prop :=
  m = q*tanh (β*m)+(1-q)*tanh (β*(m-h))

theorem orderedTransport {p r : ℝ → Prop} {f : ℝ → ℝ} (hf : StrictMono f)
    (hr : ∀ x, p x → r (f x)) : (Five p → Five r) ∧ (Six p → Six r) := by
  constructor
  · rintro ⟨a,b,c,d,e,ab,bc,cd,de,ha,hb,hc,hd,he⟩
    exact ⟨f a,f b,f c,f d,f e,hf ab,hf bc,hf cd,hf de,hr _ ha,hr _ hb,hr _ hc,hr _ hd,hr _ he⟩
  rintro ⟨a,b,c,d,e,g,ab,bc,cd,de,eg,ha,hb,hc,hd,he,hg⟩
  exact ⟨f a,f b,f c,f d,f e,f g,hf ab,hf bc,hf cd,hf de,hf eg,hr _ ha,hr _ hb,
    hr _ hc,hr _ hd,hr _ he,hr _ hg⟩

theorem physical {β q h : ℝ} (hp : 0 < β) :
    (Five (SelfConsistent β q h) ∧ ¬ Six (SelfConsistent β q h)) ↔
      Exact (β-1) (β*h) (β*(1-q)) := by
  have f : ∀ m, SelfConsistent β q h m ↔ Eqn (β-1) (β*h) (β*(1-q)) (β*m) := by
    intro m
    unfold SelfConsistent Eqn
    rw [mul_sub β m h]
    constructor
    · intro e
      linear_combination β*e
    intro e
    apply mul_left_cancel₀ hp.ne'
    linear_combination e
  have a := orderedTransport (f := fun m => β*m) (fun _ _ h => mul_lt_mul_of_pos_left h hp)
    (fun m => (f m).mp)
  have b := orderedTransport (p := Eqn (β-1) (β*h) (β*(1-q))) (r := SelfConsistent β q h)
    (f := fun x => x/β) (fun _ _ h => div_lt_div_of_pos_right h hp)
    (fun x hx => (f _).mpr (by rw [mul_comm β (x/β),div_mul_cancel₀ _ hp.ne']; exact hx))
  exact ⟨fun e => ⟨a.1 e.1,fun s => e.2 (b.2 s)⟩,fun e => ⟨b.1 e.1,fun s => e.2 (a.2 s)⟩⟩

#print axioms physical
#print axioms count
#print axioms uniform
end
end Dilute


