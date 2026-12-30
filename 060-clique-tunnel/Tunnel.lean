import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Set
namespace Tunnel
def h (R x : ℝ) := x^2-R*x-1
def P (m R d x : ℝ) := (x-m)*(h R x ^2-d^2*x^2)-2*h R x
def dp (m R d x : ℝ) := h R x ^2-d^2*x^2+
    (x-m)*(2*h R x*(2*x-R)-2*d^2*x)-2*(2*x-R)
variable {m R d x : ℝ}

lemma derP (m R d x : ℝ) : HasDerivAt (P m R d) (dp m R d x) x := by
  have i := hasDerivAt_id' x
  have j := ((i.pow 2).sub (i.const_mul R)).sub_const 1
  unfold P dp h
  convert (((i.sub_const m).mul ((j.pow 2).sub ((i.pow 2).const_mul (d^2)))).sub
    (j.const_mul 2)) using 1
  ring

-- Leaf 1, leaf 2, their neighbours and the sum of all clique coordinates.
def green (m R d x l r y z t : ℝ) : Prop :=
  (x-R-d)*l-y=1 ∧ (x-R+d)*r-z=0 ∧ x*y=l+t ∧ x*z=r+t ∧ (x-m)*t=l+r

lemma numerator {l r y z t : ℝ} (g : green m R d x l r y z t) :
    P m R d x * r = x := by
  obtain ⟨g1,g2,g3,g4,g5⟩ := g
  have a : (h R x-d*x)*l-t=x := by unfold h; linear_combination x*g1+g3
  have b : (h R x+d*x)*r-t=0 := by unfold h; linear_combination x*g2+g4
  unfold P
  linear_combination a + ((x-m)*(h R x-d*x)-1)*b + (h R x-d*x)*g5

def D (R d b : ℝ) := d^2 - (h R b / b)^2
def den (m b w : ℝ) := 2+2/b^2+(b+(b-m)+(b-m)^2+(b*(b-m))^2)*w

lemma center {b : ℝ} (hb : 0 < b) (e : P m R d b = 0) :
    2*h R b = -(b-m)*b^2*D R d b ∧ -dp m R d b = b*den m b (D R d b) := by
  have eq : 2*h R b = -(b-m)*b^2*D R d b := by
    unfold P at e
    unfold D
    field_simp
    linear_combination -b^2*e
  refine ⟨eq, ?_⟩
  have ee : d^2*b^2 = D R d b*b^2 + h R b^2 := by
    unfold D
    field_simp
  have he : h R b = b^2-R*b-1 := rfl
  unfold den dp
  field_simp
  -- collect terms before using the root equation
  linear_combination b*(3*b-2*m)*ee + b*(1-(b-m)*(b^2+1))*eq + 2*b*((b-m)*h R b-1)*he

lemma crossing {f : ℝ → ℝ} {a b : ℝ} (cf : Continuous f)
    (ab : a < b) (fa : f a < 0) (fb : 0 < f b) :
    ∃ c, a < c ∧ c < b ∧ f c = 0 := by
  obtain ⟨c,⟨ca,cb⟩,e⟩ := intermediate_value_Icc ab.le cf.continuousOn
    (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨fa.le,fb.le⟩)
  exact ⟨c,lt_of_le_of_ne ca (by rintro rfl; linarith),
    lt_of_le_of_ne cb (by rintro rfl; linarith),e⟩

open scoped Topology

lemma down {f : ℝ → ℝ} {a y l : ℝ} (f' : HasDerivAt f y a) (hy : y < 0)
    (hl : l < a) :
    (∃ x, l < x ∧ x < a ∧ f a < f x) ∧ (∃ x, a < x ∧ f x < f a) := by
  constructor
  · have hh : ∀ᶠ t in 𝓝[<] (0:ℝ), l-a < t :=
      (eventually_gt_nhds (sub_neg.mpr hl)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht',e⟩ := (hh.and ((show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin).and
      (f'.tendsto_slope_zero_left.eventually (gt_mem_nhds hy)))).exists
    change t < 0 at ht'
    change t⁻¹ * (f (a+t) - f a) < 0 at e
    refine ⟨a+t, by linarith, by linarith, ?_⟩
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
      (inv_nonpos.mpr ht'.le) (sub_nonpos.mpr hn))) e
  · obtain ⟨t,ht,e⟩ := ((f'.tendsto_slope_zero_right.eventually
      (gt_mem_nhds hy)).and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
    change 0 < t at e
    change t⁻¹ * (f (a+t) - f a) < 0 at ht
    exact ⟨a+t, by linarith, sub_neg.mp
      (by by_contra! hn; exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr e.le) hn)) ht)⟩

lemma dpos {w b : ℝ} (hw : 0 ≤ w) (hb : 2 ≤ b) (m : ℝ) :
    2 + b*w/2 + (b*(b-m))^2*w ≤ den m b w := by
  unfold den
  have h1 : 0 ≤ b/2+(b-m)+(b-m)^2 := by nlinarith [sq_nonneg (b-m+1/2)]
  linarith [mul_nonneg h1 hw, show 0 ≤ 2/b^2 by positivity]

lemma quad (R : ℝ) : ∃ x, 0 < x ∧ h R x = 0 := by
  obtain ⟨x,hx,_,he⟩ := crossing (f:=h R) (by unfold h; fun_prop)
    (show 0 < |R|+2 by positivity) (by norm_num [h])
    (by unfold h; nlinarith [abs_nonneg R, le_abs_self R, mul_le_mul_of_nonneg_right (le_abs_self R) (abs_nonneg R)])
  exact ⟨x,hx,he⟩

lemma middle (hm : 2 ≤ m) (hr : 4 ≤ R) (d : ℝ) :
    ∃ b, 2 ≤ b ∧ P m R d b = 0 ∧ 0 ≤ D R d b := by
  obtain ⟨l,hl,el⟩ := quad (R-|d|)
  obtain ⟨u,hu,eu⟩ := quad (R+|d|)
  have el' : h R l = -|d| * l := by unfold h at *; linarith
  have eu' : h R u = |d| * u := by unfold h at *; linarith
  have inc : ∀ {a b : ℝ}, 0 < a → a ≤ b → h R a / a ≤ h R b / b := by
    intro a b ha ab
    rw [div_le_div_iff₀ ha (ha.trans_le ab)]
    unfold h
    nlinarith [mul_nonneg (sub_nonneg.mpr ab) (mul_pos ha (ha.trans_le ab)).le]
  have dl : h R l / l = -|d| := (div_eq_iff hl.ne').mpr el'
  have du : h R u / u = |d| := (div_eq_iff hu.ne').mpr eu'
  have lu : l ≤ u := by
    by_contra! e
    have aux := inc hu e.le
    rw [dl,du] at aux
    have q : |d| = 0 := by linarith [abs_nonneg d]
    rw [q] at el' eu'
    unfold h at el' eu'
    nlinarith [mul_pos (sub_pos.mpr e) (mul_pos hl hu),congrArg (fun t : ℝ => t * u) el',
      congrArg (fun t : ℝ => t * l) eu']
  have cc : Continuous (P m R d) := by unfold P h; fun_prop
  obtain ⟨b,⟨lb,bu⟩,eb⟩ := intermediate_value_Icc' lu cc.continuousOn
    (show (0:ℝ) ∈ Icc (P m R d u) (P m R d l) from by
      unfold P
      rw [el',eu',mul_pow,mul_pow,neg_sq,sq_abs]
      constructor <;> nlinarith [abs_nonneg d])
  have bp := hl.trans_le lb
  have h1 := inc hl lb
  have h2 := inc bp bu
  rw [dl] at h1
  rw [du] at h2
  have dw : 0 ≤ D R d b := by
    unfold D
    nlinarith [sq_abs d,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h1)]
  refine ⟨b,?_,eb,dw⟩
  by_contra! lt
  have eq := (center bp eb).1
  unfold h at eq
  have aux := mul_nonneg (mul_nonneg (neg_nonneg.mpr
    (sub_nonpos.mpr (lt.le.trans hm))) (sq_nonneg b)) dw
  nlinarith

end Tunnel

open Filter

noncomputable section
namespace Tunnel
variable {m R d : ℝ}
structure Spectrum (m R d : ℝ) where
  r : ℝ
  s : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  rs : r < s
  sn : s ≤ 0
  ap : 0 < a
  ab : a < b
  bc : b < c
  b2 : 2 ≤ b
  dw : 0 ≤ D R d b
  er : P m R d r = 0
  es : P m R d s = 0
  ea : P m R d a = 0
  eb : P m R d b = 0
  ec : P m R d c = 0

lemma remote {x : ℝ} (hr : 4 ≤ R) (ha : R+|d|+4 ≤ |x|) :
    0 < h R x ∧ 2*h R x < h R x ^2-d^2*x^2 := by
  have hx : |d| * |x| + 3 < h R x := by
    unfold h
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x),sq_abs x,
      mul_le_mul_of_nonneg_left (le_abs_self x) (show 0 ≤ R by linarith), abs_nonneg d]
  have hp := mul_nonneg (abs_nonneg d) (abs_nonneg x)
  have he : (|d| * |x|)^2 = d^2*x^2 := by rw [mul_pow,sq_abs,sq_abs]
  constructor
  · linarith
  · nlinarith [sq_lt_sq' (show -(h R x-3) < |d| * |x| by linarith)
      (show |d| * |x| < h R x-3 by linarith)]

lemma negative_test (hm : 2 ≤ m) (hr : 4 ≤ R) (d : ℝ) :
    ∃ z, -1 < z ∧ z < 0 ∧ 0 < P m R d z := by
  let w := 1/(m+1)
  have mp : 0 < m+1 := by linarith
  have wp : 0 < w := by unfold w; positivity
  have we : (m+1)*w=1 := by unfold w; field_simp
  have w1 : w < 1 := by nlinarith
  obtain ⟨z,z1,z2,e⟩ := crossing (f:=fun t => -(h R t+w)) (by unfold h; fun_prop)
    (show (-1:ℝ)<0 by norm_num) (by norm_num [h]; linarith)
    (by norm_num [h]; linarith)
  have ez : h R z = -w := by linarith
  refine ⟨z,z1,z2,?_⟩
  unfold P
  rw [ez]
  have aux : (m-z)*w < 1 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_right aux wp,
    mul_nonneg (show 0 ≤ m-z by linarith) (mul_nonneg (sq_nonneg d) (sq_nonneg z))]


theorem exists_spectrum (hm : 2 ≤ m) (hr : 4 ≤ R) (d : ℝ) : Nonempty (Spectrum m R d) := by
  have cc : Continuous (P m R d) := by unfold P h; fun_prop
  have cnn : Continuous (fun x => -P m R d x) := cc.neg
  have dd := abs_nonneg d
  obtain ⟨b,b2,eb,dw⟩ := middle hm hr d
  have bp : 0 < b := by linarith
  have dn := dpos dw b2 m
  have denp : 0 < den m b (D R d b) := by
    linarith [mul_nonneg bp.le dw, mul_nonneg (sq_nonneg (b*(b-m))) dw]
  have dpn : dp m R d b < 0 := by
    linarith [(center bp eb).2, mul_pos bp denp]
  obtain ⟨⟨i,ip,ib,ei⟩,⟨j,bj,ej⟩⟩ := down (derP m R d b) dpn bp
  obtain ⟨z,z1,z2,ez⟩ := negative_test hm hr d
  let T := R+|d|+4+m+j
  have tp : 0 < T := by unfold T; linarith
  have tl : R+|d|+4 ≤ T := by unfold T; linarith
  obtain ⟨h1,h2⟩ := remote (d:=d) (x:=-T) hr (by rw [abs_neg,abs_of_pos tp]; exact tl)
  obtain ⟨h3,h4⟩ := remote (d:=d) (x:=T) hr (by rw [abs_of_pos tp]; exact tl)
  have em : P m R d (-T) < 0 := by
    unfold P
    exact sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos (by linarith)
      (by linarith)) (by linarith))
  have ep : 0 < P m R d T := by
    unfold P
    apply sub_pos.mpr
    exact h4.trans_le (le_mul_of_one_le_left (by linarith) (by unfold T; linarith))
  obtain ⟨r,_,rz,er⟩ := crossing cc (show -T < z by linarith) em ez
  have e0 : P m R d 0 = 2-m := by unfold P h; ring
  have ss : ∃ s, z < s ∧ s ≤ 0 ∧ P m R d s = 0 := by
    rcases hm.eq_or_lt with eh|lt
    · exact ⟨0,z2,le_rfl,by linarith⟩
    obtain ⟨s,zs,s0,es⟩ := crossing cnn z2 (by simpa using ez) (by simp; linarith)
    exact ⟨s,zs,s0.le,neg_eq_zero.mp es⟩
  obtain ⟨s,zs,s0,es⟩ := ss
  have aa : ∃ a, 0 < a ∧ a < i ∧ P m R d a = 0 := by
    rcases hm.eq_or_lt with eh|lt
    · have en : dp m R d 0 < 0 := by unfold dp h; rw [←eh]; nlinarith
      have exi : ∃ y, 0 < y ∧ y < i ∧ P m R d y < 0 := by
        have hf := (derP m R d 0).tendsto_slope_zero_right.eventually (gt_mem_nhds en)
        obtain ⟨t,ht,hp,hi⟩ := (hf.and (Filter.Eventually.and (show ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)
          ((eventually_lt_nhds ip).filter_mono nhdsWithin_le_nhds))).exists
        change 0 < t at hp
        change t⁻¹ * (P m R d (0+t) - P m R d 0) < 0 at ht
        rw [zero_add, show P m R d 0 = 0 by linarith, sub_zero] at ht
        refine ⟨t,hp,hi,?_⟩
        by_contra! hn
        exact (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hp.le) hn)) ht
      obtain ⟨y,yp,yi,ey⟩ := exi
      obtain ⟨a,ya,ai,ea⟩ := crossing cc yi ey (by linarith)
      exact ⟨a,yp.trans ya,ai,ea⟩
    exact crossing cc ip (by linarith) (by linarith)
  obtain ⟨a,ap,ai,ea⟩ := aa
  obtain ⟨c',jc,_,ec⟩ := crossing cc (show j < T by unfold T; linarith) (by linarith) ep
  exact ⟨⟨r,s,a,b,c',rz.trans zs,s0,ap,ai.trans ib,bj.trans jc,b2,dw,er,es,ea,eb,ec⟩⟩

end Tunnel


noncomputable section
namespace Tunnel
variable {m R d : ℝ}

def q4 (u v w y z x : ℝ) := u*x^4 + v*x^3 + w*x^2 + y*x + z

lemma vanish {r s a b c u v w y z : ℝ} (rs : r < s) (sa : s < a)
    (ab : a < b) (bc : b < c)
    (hr : q4 u v w y z r = 0) (hs : q4 u v w y z s = 0)
    (ha : q4 u v w y z a = 0) (hb : q4 u v w y z b = 0)
    (hc : q4 u v w y z c = 0) :
    u = 0 ∧ ∀ x, q4 u v w y z x = 0 := by
  unfold q4 at *
  have l1 : ∀ x, r < x → u*x^4+v*x^3+w*x^2+y*x+z=0 →
      u*x^3+(v+r*u)*x^2+(w+r*(v+r*u))*x+(y+r*(w+r*(v+r*u)))=0 := by
    intro x hx ex
    apply (mul_eq_zero.mp (show (x-r)*_ = 0 from ?_)).resolve_left (sub_ne_zero.mpr hx.ne')
    linear_combination ex-hr
  let V := v+r*u
  let W := w+r*V
  let Y := y+r*W
  have ls : u*s^3+V*s^2+W*s+Y=0 := l1 s rs hs
  have l2 : ∀ x, s < x → u*x^4+v*x^3+w*x^2+y*x+z=0 →
      u*x^2+(V+s*u)*x+(W+s*(V+s*u))=0 := by
    intro x hx ex
    have e : u*x^3+V*x^2+W*x+Y=0 := l1 x (rs.trans hx) ex
    apply (mul_eq_zero.mp (show (x-s)*_ = 0 from ?_)).resolve_left (sub_ne_zero.mpr hx.ne')
    linear_combination e-ls
  have la := l2 a sa ha
  have l3 : ∀ x, a < x → u*x^4+v*x^3+w*x^2+y*x+z=0 → u*x+(V+s*u+a*u)=0 := by
    intro x hx ex
    have e := l2 x (sa.trans hx) ex
    apply (mul_eq_zero.mp (show (x-a)*_ = 0 from ?_)).resolve_left (sub_ne_zero.mpr hx.ne')
    linear_combination e-la
  have lb := l3 b ab hb
  have lc := l3 c (ab.trans bc) hc
  have e : u = 0 := by
    apply (mul_eq_zero.mp (show (c-b)*u = 0 from ?_)).resolve_left (sub_ne_zero.mpr bc.ne')
    linear_combination lc-lb
  refine ⟨e,fun x => ?_⟩
  dsimp [Y,W,V] at ls la lb
  rw [e] at lb la ls hr ⊢
  have ev : v=0 := by linarith
  rw [ev] at la ls hr ⊢
  have ew : w=0 := by linarith
  rw [ew] at ls hr ⊢
  have ey : y=0 := by linarith
  rw [ey] at hr ⊢
  linarith


lemma factors {r s a b c : ℝ} (rs : r < s) (sa : s < a) (ab : a < b) (bc : b < c)
    (er : P m R d r = 0) (es : P m R d s = 0) (ea : P m R d a = 0)
    (eb : P m R d b = 0) (ec : P m R d c = 0) :
    ∀ x, P m R d x = ((x-r)*(x-s)*(x-a)*(x-b)*(x-c)) := by
  let f := q4 (-2*R-m+(r+s+a+b+c))
    (R^2-2-d^2+2*m*R-(r*s+r*a+r*b+r*c+s*a+s*b+s*c+a*b+a*c+b*c))
    (2*R-m*(R^2-2-d^2)-2+(r*s*a+r*s*b+r*s*c+r*a*b+r*a*c+r*b*c+s*a*b+s*a*c+s*b*c+a*b*c))
    (1-2*m*R+2*R-(r*s*a*b+r*s*a*c+r*s*b*c+r*a*b*c+s*a*b*c))
    (2-m+(r*s*a*b*c))
  have ef (x : ℝ) : f x = P m R d x - ((x-r)*(x-s)*(x-a)*(x-b)*(x-c)) := by
    unfold f q4 P h
    ring
  have e := (vanish rs sa ab bc (u:=(-2*R-m+(r+s+a+b+c)))
    (show f r = 0 by rw [ef,er]; ring)
    (show f s = 0 by rw [ef,es]; ring)
    (show f a = 0 by rw [ef,ea]; ring)
    (show f b = 0 by rw [ef,eb]; ring)
    (show f c = 0 by rw [ef,ec]; ring)).2
  intro x
  exact sub_eq_zero.mp ((ef x).symm.trans (e x))

lemma sum_aux {r s a b c R₁ S₁ A₁ B₁ C₁ : ℝ} (rs : r < s) (sa : s < a) (ab : a < b) (bc : b < c)
    (er : R₁*((r-s)*(r-a)*(r-b)*(r-c)) = r)
    (es : S₁*((s-r)*(s-a)*(s-b)*(s-c)) = s)
    (ea : A₁*((a-r)*(a-s)*(a-b)*(a-c)) = a)
    (eb : B₁*((b-r)*(b-s)*(b-a)*(b-c)) = b)
    (ec : C₁*((c-r)*(c-s)*(c-a)*(c-b)) = c) :
    R₁+S₁+A₁+B₁+C₁ = 0 := by
  let f := q4 (R₁+S₁+A₁+B₁+C₁)
    (-(R₁*(s+a+b+c)+S₁*(r+a+b+c)+A₁*(r+s+b+c)+B₁*(r+s+a+c)+C₁*(r+s+a+b)))
    (R₁*(s*a+s*b+s*c+a*b+a*c+b*c)+S₁*(r*a+r*b+r*c+a*b+a*c+b*c)+A₁*(r*s+r*b+r*c+s*b+s*c+b*c)+B₁*(r*s+r*a+r*c+s*a+s*c+a*c)+C₁*(r*s+r*a+r*b+s*a+s*b+a*b))
    (-(R₁*(s*a*b+s*a*c+s*b*c+a*b*c)+S₁*(r*a*b+r*a*c+r*b*c+a*b*c)+A₁*(r*s*b+r*s*c+r*b*c+s*b*c)+B₁*(r*s*a+r*s*c+r*a*c+s*a*c)+C₁*(r*s*a+r*s*b+r*a*b+s*a*b)+1))
    (R₁*(s*a*b*c)+S₁*(r*a*b*c)+A₁*(r*s*b*c)+B₁*(r*s*a*c)+C₁*(r*s*a*b))
  have ef (x : ℝ) : f x = (R₁*((x-s)*(x-a)*(x-b)*(x-c)))+
    (S₁*((x-r)*(x-a)*(x-b)*(x-c)))+
    (A₁*((x-r)*(x-s)*(x-b)*(x-c)))+
    (B₁*((x-r)*(x-s)*(x-a)*(x-c)))+
    (C₁*((x-r)*(x-s)*(x-a)*(x-b)))-x := by
    unfold f q4
    ring
  have e0 : f r = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,er,sub_self]
  have e1 : f s = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,es,sub_self]
  have e2 : f a = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,ea,sub_self]
  have e3 : f b = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,eb,sub_self]
  have e4 : f c = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,ec,sub_self]
  exact (vanish rs sa ab bc e0 e1 e2 e3 e4).1


def wt (m R d x : ℝ) := x / dp m R d x

lemma slope_prod {x s a b c : ℝ}
    (e : ∀ t, P m R d t = (t-x)*(t-s)*(t-a)*(t-b)*(t-c)) :
    dp m R d x = (x-s)*(x-a)*(x-b)*(x-c) := by
  have i := hasDerivAt_id' x
  have p := ((((i.sub_const x).mul (i.sub_const s)).mul (i.sub_const a)).mul
    (i.sub_const b)).mul (i.sub_const c)
  have q := derP m R d x
  rw [funext e] at q
  exact (q.unique p).trans (by ring)

lemma weights {r s a b c : ℝ} (rs : r < s) (sa : s < a) (ab : a < b) (bc : b < c)
    (er : P m R d r = 0) (es : P m R d s = 0) (ea : P m R d a = 0)
    (eb : P m R d b = 0) (ec : P m R d c = 0) :
    wt m R d r+wt m R d s+wt m R d a+wt m R d b+wt m R d c = 0 ∧
    dp m R d a = ((a-r)*(a-s)*(a-b)*(a-c)) ∧
    dp m R d b = ((b-r)*(b-s)*(b-a)*(b-c)) ∧
    dp m R d c = ((c-r)*(c-s)*(c-a)*(c-b)) := by
  have e := factors rs sa ab bc er es ea eb ec
  have pr : dp m R d r = ((r-s)*(r-a)*(r-b)*(r-c)) := by
    apply slope_prod
    intro t
    rw [e]
  have ps : dp m R d s = ((s-r)*(s-a)*(s-b)*(s-c)) := by
    apply slope_prod
    intro t
    rw [e]
    ring
  have pa : dp m R d a = ((a-r)*(a-s)*(a-b)*(a-c)) := by
    apply slope_prod
    intro t
    rw [e]
    ring
  have pb : dp m R d b = ((b-r)*(b-s)*(b-a)*(b-c)) := by
    apply slope_prod
    intro t
    rw [e]
    ring
  have pc : dp m R d c = ((c-r)*(c-s)*(c-a)*(c-b)) := by
    apply slope_prod
    intro t
    rw [e]
    ring
  refine ⟨sum_aux rs sa ab bc ?_ ?_ ?_ ?_ ?_,pa,pb,pc⟩
  · rw [←pr]
    exact div_mul_cancel₀ _ (by
      rw [pr]
      repeat' apply mul_ne_zero
      all_goals linarith)
  · rw [←ps]
    exact div_mul_cancel₀ _ (by
      rw [ps]
      repeat' apply mul_ne_zero
      all_goals linarith)
  · rw [←pa]
    exact div_mul_cancel₀ _ (by
      rw [pa]
      repeat' apply mul_ne_zero
      all_goals linarith)
  · rw [←pb]
    exact div_mul_cancel₀ _ (by
      rw [pb]
      repeat' apply mul_ne_zero
      all_goals linarith)
  · rw [←pc]
    exact div_mul_cancel₀ _ (by
      rw [pc]
      repeat' apply mul_ne_zero
      all_goals linarith)

end Tunnel

noncomputable section
namespace Tunnel
variable {m R d x : ℝ}

lemma low_calc {y M H L p : ℝ} (hr : 4 ≤ R) (hy : 0 < y)
    (hm : 2+y ≤ M) (eh : H = y^2+R*y-1)
    (el : L = 1+M*H) (ll : 1 ≤ L^2)
    (ep : M*y*p = 2*(M*L*(y^2+1)-H*(M+y))) :
    R*y ≤ |p| := by
  have mp : 0 < M := by linarith
  have my := mul_pos mp hy
  have rr : 0 < R*y := by exact mul_pos (by linarith) hy
  by_cases hp : 0 ≤ H
  · have a : 2*M+y ≤ M^2 := by nlinarith
    have b : M*(R*y) ≤ M*L-H*(M+y) := by
      rw [el,eh]
      rw [eh] at hp
      nlinarith only [mul_nonneg (sub_nonneg.mpr a) hp, mul_nonneg mp.le (sq_nonneg y)]
    have c : 0 ≤ L := by nlinarith
    have e : M*(R*y) ≤ M*y*p := by
      nlinarith only [ep,b,mul_nonneg (mul_nonneg mp.le c) (sq_nonneg y), mul_pos mp rr]
    apply le_trans _ (le_abs_self p)
    apply le_of_mul_le_mul_left _ my
    have e2 : M*y*(R*y) ≤ M*y*p := by
      by_cases hj : y ≤ 1
      · nlinarith only [e,mul_nonneg (mul_pos mp rr).le (sub_nonneg.mpr hj)]
      · have l2 : R*y ≤ L := by nlinarith
        nlinarith only [ep,b,mul_nonneg (mul_nonneg mp.le c) (sq_nonneg y),
          mul_nonneg (mul_nonneg mp.le (sq_nonneg y)) (sub_nonneg.mpr l2),
          mul_nonneg (mul_pos mp rr).le (show 0 ≤ y^2-y by nlinarith),mul_pos mp rr]
    exact e2
  · have hneg : H < 0 := lt_of_not_ge hp
    have ln : L ≤ -1 := by nlinarith [mul_neg_of_pos_of_neg mp hneg]
    have ht : y < 1 := by nlinarith
    have a : -M*L*(y^2+1)+H*(M+y) ≥ M*(R*y)-y := by
      nlinarith only [mul_nonneg mp.le (sub_nonneg.mpr ln),
        mul_nonneg (mul_nonneg mp.le (show 0 ≤ -L by linarith)) (sq_nonneg y),
        mul_nonneg mp.le (sq_nonneg y),congrArg (fun q : ℝ => M*q) eh,
        mul_nonneg hy.le (show 0 ≤ H+1 by nlinarith)]
    apply le_trans _ (neg_le_abs p)
    apply le_of_mul_le_mul_left _ my
    nlinarith only [ep,a, mul_nonneg (mul_pos mp rr).le (sub_nonneg.mpr ht.le),
      mul_nonneg hy.le (show 0 ≤ M*R-2 by nlinarith)]

lemma low (hm : 2 ≤ m) (hr : 4 ≤ R) (hx : x ≤ 0) (ex : P m R d x = 0) :
    |wt m R d x| ≤ 1/R := by
  have rp : 0 < R := by linarith
  rcases hx.eq_or_lt with e|lt
  · rw [e]; unfold wt; rw [zero_div,abs_zero]; positivity
  have le : R*(-x) ≤ |dp m R d x| := by
    apply low_calc (H:=h R x) (M:=m-x) (L:=1+(m-x)*h R x) hr (by linarith)
      (by linarith) (by unfold h; ring) rfl
    · unfold P at ex
      nlinarith only [congrArg (fun q : ℝ => (m-x)*q) ex, sq_nonneg ((m-x)*d*x)]
    · unfold P at ex
      unfold dp
      have e : h R x = x^2-R*x-1 := rfl
      linear_combination (x-2*(m-x))*ex - 2*(m-x)*(1+(m-x)*h R x)*e
  have p : 0 < |dp m R d x| := lt_of_lt_of_le (mul_pos rp (by linarith)) le
  rw [wt,abs_div,abs_of_neg lt,div_le_div_iff₀ p rp]
  linarith

lemma small_center {b : ℝ} (_hr : 4 ≤ R) (hb : 2 ≤ b)
    (e : P m R d b = 0) (hw : 0 ≤ D R d b) (hs : b < R/2) :
    R ≤ den m b (D R d b) := by
  have bp : 0 < b := by linarith
  have eq := (center bp e).1
  unfold h at eq
  have h1 : b*(b-m) ≤ b/2+(b*(b-m))^2 := by nlinarith [sq_nonneg (b*(b-m)-1/2)]
  have h2 := mul_le_mul_of_nonneg_right h1 hw
  have h3 := dpos hw hb m
  apply le_of_mul_le_mul_left _ bp
  nlinarith only [eq,mul_le_mul_of_nonneg_left h2 bp.le,
    mul_le_mul_of_nonneg_left h3 bp.le,bp,mul_pos bp (sub_pos.mpr hs)]

lemma ratio_bound {b c r s : ℝ} (bp : 0 < b) (bc : b < c)
    (rn : r ≤ 0) (sn : s ≤ 0) :
    |c*(b-r)*(b-s)/(b*(c-r)*(c-s)) - 1| ≤ (c-b)/b := by
  have cr : 0 < c-r := by linarith
  have cs : 0 < c-s := by linarith
  have cp := bp.trans bc
  have aux : |r*s-b*c| ≤ (c-r)*(c-s) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos rn sn]
  have e : c*(b-r)*(b-s)/(b*(c-r)*(c-s)) - 1 =
      ((c-b)*(r*s-b*c))/(b*(c-r)*(c-s)) := by field_simp; ring
  rw [e,abs_div,abs_mul,abs_of_pos (sub_pos.mpr bc),abs_of_pos (by positivity : 0 < b*(c-r)*(c-s))]
  rw [div_le_div_iff₀ (by positivity) bp]
  nlinarith only [mul_le_mul_of_nonneg_left aux (mul_pos bp (sub_pos.mpr bc)).le]

lemma coefficient {u v b B C t : ℝ} (up : 0 < u) (vp : 0 < v)
    (bp : 0 < b) (b2 : 2 ≤ b) (Bp : 0 < B) (Bs : B ≤ 1/2) (prod : b*B*u*v ≤ 1)
    (eq : C=B*(u/(u+v))*t) (tr : |t-1| ≤ v/b) :
    |C-B*(u/(u+v))| ≤ 1/b := by
  have kp : 0 < u/(u+v) := by positivity
  rw [eq,←mul_sub_one,abs_mul,abs_of_pos (mul_pos Bp kp)]
  apply le_trans (mul_le_mul_of_nonneg_left tr (mul_pos Bp kp).le)
  rw [←mul_div_assoc,div_le_div_iff₀ bp bp]
  apply mul_le_mul_of_nonneg_right _ bp.le
  rw [←mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  rcases le_total v 1 with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h (mul_pos Bp up).le]
  · nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ b by linarith) (mul_pos (mul_pos Bp up) vp).le]


set_option maxHeartbeats 500000 in
lemma estimate {r s a b c : ℝ} (hm : 2 ≤ m) (hr : 4 ≤ R)
    (rs : r < s) (sn : s ≤ 0) (ap : 0 < a) (ab : a < b) (bc : b < c)
    (b2 : 2 ≤ b) (dw : 0 ≤ D R d b)
    (er : P m R d r = 0) (es : P m R d s = 0) (ea : P m R d a = 0)
    (eb : P m R d b = 0) (ec : P m R d c = 0) :
    let B := 1/den m b (D R d b)
    let k := (b-a)/(b-a+(c-b))
    wt m R d b = -B ∧ 0 < B ∧
    |wt m R d r| + |wt m R d s| +
      |wt m R d a - B*(1-k)| + |wt m R d c - B*k| ≤ 10/R := by
  intro B k
  have rn := rs.le.trans sn
  have bp := ap.trans ab
  have cp := bp.trans bc
  have rp : 0 < R := by linarith
  have br : 0 < b-r := by linarith
  have bs : 0 < b-s := by linarith
  have cr : 0 < c-r := by linarith
  have cs : 0 < c-s := by linarith
  have ba := sub_pos.mpr ab
  have cb := sub_pos.mpr bc
  have ca := sub_pos.mpr (ab.trans bc)
  have lr := low hm hr rn er
  have ls := low hm hr sn es
  obtain ⟨tot,pa,pb,pc⟩ := weights rs (sn.trans_lt ap) ab bc er es ea eb ec
  have dn : 2 ≤ den m b (D R d b) := by
    linarith [dpos dw b2 m,mul_nonneg bp.le dw,mul_nonneg (sq_nonneg (b*(b-m))) dw]
  have dp0 : 0 < den m b (D R d b) := by linarith
  have Bp : 0 < B := one_div_pos.mpr dp0
  have Bu : B ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) dn
  have be : wt m R d b = -B := by
    have eq : dp m R d b = -(b*den m b (D R d b)) := by linarith [(center bp eb).2]
    rw [wt,eq]
    unfold B
    field_simp
  refine ⟨be,Bp,?_⟩
  rw [be] at tot
  have wp : 0 < wt m R d a := by
    rw [wt,pa]
    exact div_pos ap (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith))
  have wc : 0 < wt m R d c := by rw [wt,pc]; positivity
  have sk : 0 < k := by unfold k; positivity
  have kl : k ≤ 1 := by unfold k; rw [div_le_iff₀ (by positivity)]; linarith
  have eq3 : 3/R = 3*(1/R) := by ring
  have eq5 : 5/R = 5*(1/R) := by ring
  have eq10 : 10/R = 10*(1/R) := by ring
  have aux : |wt m R d c-B*k| ≤ 3/R := by
    by_cases hj : b < R/2
    · have bnd : B ≤ 1/R := one_div_le_one_div_of_le rp (small_center hr b2 eb dw hj)
      rw [abs_le]
      constructor <;> linarith only [eq3,wp,wc,bnd,lr,ls,tot,Bp,mul_le_of_le_one_right Bp.le kl,
        mul_pos Bp sk,neg_le_abs (wt m R d r),neg_le_abs (wt m R d s)]
    have eB : B = b/((b-r)*(b-s)*(b-a)*(c-b)) := by
      rw [wt,pb,show b-c= -(c-b) by ring,mul_neg,div_neg] at be
      exact (neg_inj.mp be).symm
    have prod : b*B*(b-a)*(c-b) ≤ 1 := by
      have red : b*B*(b-a)*(c-b) = b^2/((b-r)*(b-s)) := by
        rw [eB]
        field_simp
        ring
      rw [red,div_le_iff₀ (mul_pos br bs)]
      linarith only [mul_nonneg_of_nonpos_of_nonpos rn sn,mul_nonpos_of_nonneg_of_nonpos bp.le rn,mul_nonpos_of_nonneg_of_nonpos bp.le sn]
    have eq : wt m R d c = B*k*(c*(b-r)*(b-s)/(b*(c-r)*(c-s))) := by
      rw [wt,pc,eB]
      unfold k
      rw [show b-a+(c-b) = c-a by ring]
      field_simp
      ring
    exact (coefficient ba cb bp b2 Bp Bu prod eq (ratio_bound bp bc rn sn)).trans
      (by rw [div_le_div_iff₀ bp rp]; linarith)
  have aux2 : |wt m R d a-B*(1-k)| ≤ 5/R := by
    rw [abs_le] at aux ⊢
    constructor <;> linarith only [eq3,eq5,tot,lr,ls,aux.1,aux.2,le_abs_self (wt m R d r),le_abs_self (wt m R d s),
      neg_le_abs (wt m R d r),neg_le_abs (wt m R d s)]
  linarith only [lr,ls,aux,aux2,eq3,eq5,eq10]

end Tunnel


noncomputable section
open Set Real Filter
open scoped Topology
namespace Tunnel

lemma second {f g : ℝ → ℝ} {x z : ℝ} (df : ∀ t, HasDerivAt f (g t) t)
    (dg : HasDerivAt g z x) (h : IsLocalMax f x) : z ≤ 0 := by
  by_contra! hz
  have e := h.hasDerivAt_eq_zero (df x)
  have gt : ∀ᶠ y in 𝓝[>] x, 0 < g y := by
    have aux := (hasDerivAt_iff_tendsto_slope.mp dg).mono_left (nhdsGT_le_nhdsNE x)
    filter_upwards [aux.eventually (lt_mem_nhds hz), self_mem_nhdsWithin] with y hy hxy
    change x < y at hxy
    change 0 < slope g x y at hy
    rw [slope_def_field,e,sub_zero] at hy
    simpa using (lt_div_iff₀ (sub_pos.mpr hxy)).mp hy
  obtain ⟨b,bx,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp gt
  have hm : ∀ᶠ y in 𝓝[>] x, f y ≤ f x := Filter.Eventually.filter_mono
    nhdsWithin_le_nhds h
  obtain ⟨y,hy,hyx,hyb⟩ := (hm.and ((show ∀ᶠ t in 𝓝[>] x, x < t from self_mem_nhdsWithin).and
    ((eventually_lt_nhds bx).filter_mono nhdsWithin_le_nhds))).exists
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  obtain ⟨c,⟨xc,cy⟩,hc⟩ := exists_hasDerivAt_eq_slope f g hyx cf.continuousOn (fun t _ => df t)
  have pos : 0 < g c := hr (show c ∈ Ioo x b from ⟨xc,cy.trans hyb⟩)
  rw [hc] at pos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy)
    (sub_pos.mpr hyx).le)) pos

def wave (k t : ℝ) := 1+(1-k)^2+k^2+2*k*(1-k)*cos (2*t)
    -2*(1-k)*cos (2*k*t)-2*k*cos (2*(1-k)*t)
def vel (k t : ℝ) := 4*k*(1-k)*(sin (2*k*t)+sin (2*(1-k)*t)-sin (2*t))
def acc (k t : ℝ) := 8*k*(1-k)*(k*cos (2*k*t)+(1-k)*cos (2*(1-k)*t)-cos (2*t))

lemma dWave (k t : ℝ) : HasDerivAt (wave k) (vel k t) t := by
  have i := hasDerivAt_id' t
  unfold wave vel
  convert (((((i.const_mul 2).cos.const_mul (2*k*(1-k))).const_add (1+(1-k)^2+k^2)).sub
    ((i.const_mul (2*k)).cos.const_mul (2*(1-k)))).sub
    ((i.const_mul (2*(1-k))).cos.const_mul (2*k))) using 1
  ring

lemma dVel (k t : ℝ) : HasDerivAt (vel k) (acc k t) t := by
  have i := hasDerivAt_id' t
  unfold vel acc
  convert ((((i.const_mul (2*k)).sin.add (i.const_mul (2*(1-k))).sin).sub
    (i.const_mul 2).sin).const_mul (4*k*(1-k))) using 1
  ring

lemma trig (x y : ℝ) : sin (2*x)+sin (2*y)-sin (2*(x+y)) =
    4*sin (x+y)*sin x*sin y := by
  rw [show 2*(x+y)=2*x+2*y by ring,sin_add,sin_add,sin_two_mul,sin_two_mul,
    cos_two_mul,cos_two_mul]
  linear_combination -4*sin x*cos x*(sin_sq_add_cos_sq y)-4*sin y*cos y*(sin_sq_add_cos_sq x)

lemma cusp {k t : ℝ} (kp : 0 < k) (kl : k < 1) (hm : IsLocalMax (wave k) t) :
    sin t = 0 := by
  have e := hm.hasDerivAt_eq_zero (dWave k t)
  have s := second (dWave k) (dVel k t) hm
  have lp := sub_pos.mpr kl
  unfold vel at e
  have tt := trig (k*t) ((1-k)*t)
  rw [show k*t+(1-k)*t=t by ring] at tt
  rw [mul_assoc 2 k,mul_assoc 2 (1-k),tt] at e
  by_contra hn
  have hz : sin (k*t) = 0 ∨ sin ((1-k)*t) = 0 := by
    simp only [mul_eq_zero, (by norm_num : (4:ℝ) ≠ 0), kp.ne', lp.ne', hn, false_or] at e
    exact e
  have v : cos (2*t) < 1 := by
    rw [cos_two_mul]
    nlinarith [sin_sq_add_cos_sq t,sq_pos_of_ne_zero hn]
  have aux (x : ℝ) (hx : sin x = 0) : cos (2*x) = 1 ∧ cos (2*t-2*x)=cos (2*t) := by
    have ex : cos (2*x)=1 := by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq x]
    rw [cos_sub,ex,sin_two_mul x,hx]
    simp
  unfold acc at s
  have w : k*cos (2*k*t)+(1-k)*cos (2*(1-k)*t)-cos (2*t) ≤ 0 := by
    by_contra! p
    exact (not_lt_of_ge s) (mul_pos (mul_pos (mul_pos (by norm_num) kp) lp) p)
  rw [mul_assoc 2 k,mul_assoc 2 (1-k)] at w
  rcases hz with h|h
  · obtain ⟨e1,e2⟩ := aux _ h
    rw [e1,show 2*((1-k)*t)=2*t-2*(k*t) by ring,e2] at w
    nlinarith
  · obtain ⟨e1,e2⟩ := aux _ h
    rw [e1,show 2*(k*t)=2*t-2*((1-k)*t) by ring,e2] at w
    nlinarith


end Tunnel


noncomputable section
open Set Real
namespace Tunnel

lemma at_node (k t : ℝ) (ht : sin t = 0) : wave k t = 4*sin (k*t)^2 := by
  have hc : cos (2*t) = 1 := by rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq t]
  have hs : sin (2*t) = 0 := by rw [sin_two_mul,ht]; ring
  unfold wave
  rw [show 2*(1-k)*t=2*t-2*k*t by ring,cos_sub,hc,hs,mul_assoc 2 k t,cos_two_mul]
  linear_combination -4*(sin_sq_add_cos_sq (k*t))

lemma peak {k : ℝ} (kp : 0 < k) (kl : k < 1) (x : ℝ) :
    ∃ n : ℤ, wave k x ≤ 4*sin (k*(n*π))^2 := by
  obtain ⟨a,ha⟩ := exists_int_lt (x/π)
  obtain ⟨b,hb⟩ := exists_int_gt (x/π)
  have ax := (lt_div_iff₀ pi_pos).mp ha
  have xb := (div_lt_iff₀ pi_pos).mp hb
  have wx : x ∈ Icc ((a:ℝ)*π) ((b:ℝ)*π) := ⟨ax.le,xb.le⟩
  have cf : Continuous (wave k) := continuous_iff_continuousAt.mpr
    fun y => (dWave k y).continuousAt
  obtain ⟨t,⟨lt,rt⟩,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,wx⟩ cf.continuousOn
  have st : sin t = 0 := by
    rcases lt.eq_or_lt with eq|l
    · rw [←eq,sin_int_mul_pi]
    rcases rt.eq_or_lt with eq|r
    · rw [eq,sin_int_mul_pi]
    exact cusp kp kl (hm.isLocalMax (Icc_mem_nhds l r))
  obtain ⟨n,en⟩ := sin_eq_zero_iff.mp st
  refine ⟨n,?_⟩
  rw [en,← at_node k t st]
  exact hm wx

def rot (x : ℝ) : ℂ := ⟨cos x,sin x⟩
lemma unit_rot (x : ℝ) : ‖rot x‖ = 1 := by
  have e : ‖rot x‖^2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change cos x*cos x+sin x*sin x=1
    nlinarith [sin_sq_add_cos_sq x]
  nlinarith [norm_nonneg (rot x)]

def profile (k t : ℝ) : ℂ :=
    ((1-k : ℝ):ℂ)*rot (-(2*k*t)) + (k:ℂ)*rot (2*(1-k)*t) - 1

lemma profile_sq (k t : ℝ) : ‖profile k t‖^2 = wave k t := by
  have cs : cos (2*t) = cos (2*k*t)*cos (2*(1-k)*t)-sin (2*k*t)*sin (2*(1-k)*t) := by
    rw [←cos_add,show 2*k*t+2*(1-k)*t=2*t by ring]
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [profile,rot,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.sub_im,Complex.add_im,
    Complex.mul_im,Complex.one_im,cos_neg,sin_neg]
  unfold wave
  rw [cs]
  linear_combination (1-k)^2*(sin_sq_add_cos_sq (2*k*t))+k^2*(sin_sq_add_cos_sq (2*(1-k)*t))

lemma profile_peak {k : ℝ} (kp : 0 < k) (kl : k < 1) (x : ℝ) :
    ∃ n : ℤ, ‖profile k x‖ ≤ 2*|sin (k*(n*π))| := by
  obtain ⟨n,h⟩ := peak kp kl x
  rw [←profile_sq] at h
  exact ⟨n,by nlinarith [sq_abs (sin (k*(n*π))), abs_nonneg (sin (k*(n*π)))]⟩

lemma node_norm (k : ℝ) (n : ℤ) :
    ‖profile k (n*π)‖ = 2*|sin (k*(n*π))| := by
  have h := (profile_sq k (n*π)).trans (at_node k _ (sin_int_mul_pi n))
  nlinarith [norm_nonneg (profile k (n*π)),sq_abs (sin (k*(n*π))), abs_nonneg (sin (k*(n*π)))]

end Tunnel


noncomputable section
open Real Set
namespace Tunnel
variable {m R d : ℝ}

lemma resolvent (m R d x : ℝ) (ne : P m R d x ≠ 0) :
    ∃ l y z t, green m R d x l (x/P m R d x) y z t := by
  let l := x*((h R x+d*x)*(x-m)-1)/P m R d x
  refine ⟨l,(x-R-d)*l-1,(x-R+d)*(x/P m R d x),
    x*(h R x+d*x)/P m R d x,?_⟩
  unfold green l
  refine ⟨by ring,by ring,?_,?_,?_⟩ <;> field_simp <;> simp only [P,h] <;> ring

def amp (R d m r s a b c t : ℝ) : ℂ :=
    (wt m R d r:ℂ)*rot ((r-b)*t) + (wt m R d s:ℂ)*rot ((s-b)*t) +
    (wt m R d a:ℂ)*rot ((a-b)*t) + (wt m R d b:ℂ) +
    (wt m R d c:ℂ)*rot ((c-b)*t)

lemma approx {r s a b c A B C L M k t : ℝ} (ac : a < c)
    (ke : k = (b-a)/(b-a+(c-b))) (bp : 0 < B) :
    |‖(L:ℂ)*rot ((r-b)*t) + (M:ℂ)*rot ((s-b)*t) + (A:ℂ)*rot ((a-b)*t) +
      ((-B:ℝ):ℂ) + (C:ℂ)*rot ((c-b)*t)‖ -
      B*‖profile k ((c-a)*t/2)‖| ≤ |L|+|M|+|A-B*(1-k)|+|C-B*k| := by
  have en : k*(c-a) = b-a := by
    rw [ke,show b-a+(c-b)=c-a by ring,div_mul_cancel₀ _ (sub_pos.mpr ac).ne']
  have e1 : -(2*k*((c-a)*t/2))=(a-b)*t := by linear_combination -t*en
  have e2 : 2*(1-k)*((c-a)*t/2)=(c-b)*t := by linear_combination -t*en
  have q : ‖(B:ℂ)*profile k ((c-a)*t/2)‖ = B*‖profile k ((c-a)*t/2)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp]
  rw [←q]
  apply le_trans (abs_norm_sub_norm_le _ _)
  unfold profile
  rw [e1,e2]
  have n (w x : ℝ) : ‖(w:ℂ)*rot x‖ = |w| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,unit_rot,mul_one]
  let X := (L:ℂ)*rot ((r-b)*t)
  let Y := (M:ℂ)*rot ((s-b)*t)
  let Z := ((A-B*(1-k):ℝ):ℂ)*rot ((a-b)*t)
  let W := ((C-B*k:ℝ):ℂ)*rot ((c-b)*t)
  calc
    _ = ‖X+Y+Z+W‖ := by
      congr 1
      unfold X Y Z W
      push_cast
      ring
    _ ≤ ‖X+Y+Z‖+‖W‖ := norm_add_le _ _
    _ ≤ ‖X‖+‖Y‖+‖Z‖+‖W‖ := by linarith [norm_add_le X Y, norm_add_le (X+Y) Z]
    _ = _ := by unfold X Y Z W; rw [n,n,n,n]

def rho (k : ℝ) := ⨆ n : ℤ, |sin (k*(n*π))|
def signal (q : Spectrum m R d) (t : ℝ) :=
    ‖amp R d m q.r q.s q.a q.b q.c t‖
def share (q : Spectrum m R d) := (q.b-q.a)/(q.b-q.a+(q.c-q.b))
def mass (q : Spectrum m R d) := 1/den m q.b (D R d q.b)

lemma rho_bdd (k : ℝ) :
    BddAbove (range (fun n : ℤ => |sin (k*(n*π))|)) := ⟨1,by
  rintro _ ⟨n,rfl⟩
  exact abs_sin_le_one _⟩

theorem maximum (hm : 2 ≤ m) (hr : 4 ≤ R) (q : Spectrum m R d) :
    |(⨆ t : ℝ, signal q t) - 2*mass q*rho (share q)| ≤ 10/R ∧
    ∀ t : ℝ, |signal q t - mass q * ‖profile (share q) ((q.c-q.a)*t/2)‖| ≤ 10/R := by
  obtain ⟨be,bp,bd⟩ := estimate hm hr q.rs q.sn q.ap q.ab q.bc q.b2 q.dw
    q.er q.es q.ea q.eb q.ec
  change 0 < mass q at bp
  have ac := q.ab.trans q.bc
  have ca := sub_pos.mpr ac
  have up := sub_pos.mpr q.ab
  have vp := sub_pos.mpr q.bc
  have kp : 0 < share q := by unfold share; positivity
  have kl : share q < 1 := by
    unfold share; rw [div_lt_iff₀ (by positivity)]; linarith
  have all (t : ℝ) :
      |signal q t - mass q * ‖profile (share q) ((q.c-q.a)*t/2)‖| ≤ 10/R := by
    unfold signal amp
    rw [be]
    exact (approx ac (show share q = _ from rfl) bp).trans bd
  have upper (t : ℝ) : signal q t ≤ 2*mass q*rho (share q)+10/R := by
    obtain ⟨n,hn⟩ := profile_peak kp kl ((q.c-q.a)*t/2)
    have hh : |sin (share q*(n*π))| ≤ rho (share q) := le_ciSup (rho_bdd _) n
    linarith [(abs_le.mp (all t)).2, mul_le_mul_of_nonneg_left hn bp.le,
      mul_le_mul_of_nonneg_left hh bp.le]
  have bdd : BddAbove (range (signal q)) := ⟨_,forall_mem_range.mpr upper⟩
  refine ⟨abs_le.mpr ⟨?_,by linarith [ciSup_le upper]⟩,all⟩
  have lo : rho (share q) ≤ ((⨆ t,signal q t)+10/R)/(2*mass q) := by
    apply ciSup_le
    intro n
    let t := 2*(n*π)/(q.c-q.a)
    have eq : (q.c-q.a)*t/2=n*π := by unfold t; field_simp
    have x := (abs_le.mp (all t)).1
    rw [eq,node_norm] at x
    rw [le_div_iff₀ (by positivity)]
    linarith [le_ciSup bdd t]
  have hx := (le_div_iff₀ (show 0 < 2*mass q by positivity)).mp lo
  linarith

end Tunnel

noncomputable section
open Real Set
namespace Tunnel

def lattice (k : ℝ) : AddSubgroup ℝ where
  carrier := {x | ∃ n j : ℤ, x = n*k+j}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨n,j,rfl⟩ ⟨n',j',rfl⟩
    exact ⟨n+n',j+j',by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨n,j,rfl⟩
    exact ⟨-n,-j,by push_cast; ring⟩

lemma lattice_bound {k x : ℝ} (hx : x ∈ lattice k) : |sin (x*π)| ≤ rho k := by
  obtain ⟨n,j,rfl⟩ := hx
  have hh : |sin (k*(n*π))| ≤ rho k := le_ciSup (rho_bdd k) n
  rw [show ((n:ℝ)*k+j)*π=k*(n*π)+j*π by ring,sin_add, sin_int_mul_pi,
    mul_zero,add_zero,abs_mul,abs_cos_int_mul_pi,mul_one]
  exact hh

lemma rho_one (k : ℝ) : rho k ≤ 1 := ciSup_le fun _ => abs_sin_le_one _

lemma full {k : ℝ} (hk : ∀ n p : ℤ, n ≠ 0 → (n:ℝ)*k ≠ p) : rho k = 1 := by
  have hd : Dense (lattice k : Set ℝ) := by
    rcases (lattice k).dense_or_cyclic with h|⟨a,h⟩
    · exact h
    have one : (1:ℝ) ∈ lattice k := ⟨0,1,by simp⟩
    have kk : k ∈ lattice k := ⟨1,0,by simp⟩
    rw [h,AddSubgroup.mem_closure_singleton] at one kk
    obtain ⟨n,en⟩ := one
    obtain ⟨p,ep⟩ := kk
    rw [zsmul_eq_mul] at en ep
    have nn : n ≠ 0 := by intro eq; rw [eq] at en; norm_num at en
    exact False.elim (hk n p nn (by linear_combination (p:ℝ)*en - (n:ℝ)*ep))
  have hcl : IsClosed {x : ℝ | |sin (x*π)| ≤ rho k} :=
    isClosed_le (by fun_prop) continuous_const
  have ht : |sin ((1/2)*π)| ≤ rho k := closure_minimal
    (show (lattice k : Set ℝ) ⊆ {x : ℝ | |sin (x*π)| ≤ rho k} from
      fun _ h => lattice_bound h) hcl (hd (1/2))
  rw [show 1/2*π=π/2 by ring,sin_pi_div_two,abs_one] at ht
  exact le_antisymm (rho_one k) ht

lemma balanced {k q : ℝ} (hq : 0 < q) (hq' : 1/q ∈ lattice k)
    (l : ℤ) (hl : q=2*l) : rho k = 1 := by
  have h := (lattice k).zsmul_mem hq' l
  rw [zsmul_eq_mul,show (l:ℝ)*(1/q) = 1/2 by field_simp; linarith] at h
  have ht := lattice_bound h
  rw [show 1/2*π=π/2 by ring,sin_pi_div_two,abs_one] at ht
  exact le_antisymm (rho_one k) ht

lemma odd_case {k q : ℝ} (hq : 0 < q) (hq' : 1/q ∈ lattice k)
    (p l : ℤ) (hl : q=2*l+1) (hp : q*k=p) :
    rho k = cos (π/(2*q)) := by
  apply le_antisymm
  · apply ciSup_le
    intro n
    let j : ℤ := ⌊(n:ℝ)*k⌋
    let y := (n:ℝ)*k-j
    have hy : 0 ≤ y := sub_nonneg.mpr (Int.floor_le _)
    have yl : y < 1 := by unfold y j; linarith [Int.lt_floor_add_one ((n:ℝ)*k)]
    have e : |sin (k*(n*π))| = cos (|y*π-π/2|) := by
      rw [show k*(n*π) = y*π+j*π by unfold y; ring,sin_add,
        sin_int_mul_pi,mul_zero,add_zero,abs_mul,abs_cos_int_mul_pi,mul_one,
        cos_abs,cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,zero_add,mul_one]
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg hy pi_pos.le) (mul_le_of_le_one_left pi_pos.le yl.le))
    rw [e]
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · have np : 0 ≤ π/2 := by positivity
      have lp : π/2 ≤ π := half_le_self pi_pos.le
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg lp).trans (by simpa only [zero_sub] using sub_le_sub_right (mul_nonneg hy pi_pos.le) (π/2))
      · exact (sub_le_self _ np).trans (mul_le_of_le_one_left pi_pos.le yl.le)
    let z : ℤ := n*p-j*(2*l+1)-l
    have ez : 2*q*(y*π-π/2)=(2*(z:ℝ)-1)*π := by
      unfold z y
      push_cast
      linear_combination 2*n*π*hp-(2*j+1)*π*hl
    have gz : 1 ≤ |2*(z:ℝ)-1| := by
      rcases le_or_gt z 0 with h|h
      · have hh : (z:ℝ) ≤ 0 := by exact_mod_cast h
        linarith [neg_le_abs (2*(z:ℝ)-1)]
      · have hh : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        linarith [le_abs_self (2*(z:ℝ)-1)]
    rw [div_le_iff₀ (by positivity),mul_comm,←abs_of_pos (show 0 < 2*q by positivity),
      ←abs_mul,ez,abs_mul,abs_of_pos pi_pos]
    exact le_mul_of_one_le_left pi_pos.le gz
  · have h := (lattice k).zsmul_mem hq' l
    rw [zsmul_eq_mul] at h
    have ht := lattice_bound h
    rw [show (l:ℝ)*(1/q)*π = π/2-π/(2*q) by
          field_simp
          linear_combination -2*q*π*hl,
      sin_sub,sin_pi_div_two,cos_pi_div_two,zero_mul,sub_zero,one_mul] at ht
    exact le_trans (le_abs_self _) ht
end Tunnel

noncomputable section
namespace Tunnel
variable {m R d b : ℝ}

def size (m R d : ℝ) := R*d^2 + (R*(R-m)*d)^2
def adjusted (m R d b : ℝ) := b*d^2 + ((b*(R-m)+1)*d)^2

lemma window_id (bp : 0 < b) (e : P m R d b = 0) :
    let E := b*D R d b
    let W := (b*(b-m))^2*D R d b
    b*d^2 = E*(1+W/4) ∧
    adjusted m R d b = (1+W/4)*(E+W*(1+E/2)^2) := by
  intro E W
  have a : d^2*b^2 = D R d b*b^2+h R b^2 := by unfold D; field_simp
  have ee := (center bp e).1
  have r : b*d^2 = E*(1+W/4) := by
    apply mul_left_cancel₀ bp.ne'
    unfold E W
    linear_combination a+(h R b/2-(b-m)*b^2*D R d b/4)*ee
  have z : b*(R-m)+1 = b*(b-m)*(1+E/2) := by
    unfold h at ee
    unfold E
    linear_combination -ee/2
  refine ⟨r,?_⟩
  unfold adjusted
  rw [z]
  unfold E W at *
  linear_combination (1+b*(b-m)^2*(1+b*D R d b/2)^2)*r

lemma squeeze {E W : ℝ} (he : 0 ≤ E) (hw : 0 ≤ W) :
    E+W ≤ (1+W/4)*(E+W*(1+E/2)^2) ∧
    (1+W/4)*(E+W*(1+E/2)^2) ≤ (1+E+W)^4 := by
  have h1 : 1 ≤ (1+E/2)^2 := by nlinarith
  constructor
  · exact le_trans (by nlinarith : E+W ≤ E+W*(1+E/2)^2)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · have p : 1 ≤ (1+E+W)^2 := by nlinarith [sq_nonneg (E+W)]
    have s : (1+E/2)^2 ≤ (1+E+W)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (1+E+W)*((1+E+W)*(1+E+W)^2) := by
        apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
        nlinarith only [p,mul_le_mul_of_nonneg_left p he,mul_le_mul_of_nonneg_left s hw]
      _ = _ := by ring

lemma compare_size (hr : 4 ≤ R) (hl : R/2 ≤ b) (hu : b ≤ 2*R) (m d : ℝ) :
    size m R d ≤ 10*adjusted m R d b ∧ adjusted m R d b ≤ 10*size m R d := by
  let x := (R-m)*d
  have ht : (R*x)^2 ≤ 4*(b*x)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show R^2 ≤ 4*b^2 by nlinarith) (sq_nonneg x)]
  have hb : (b*x)^2 ≤ 4*(R*x)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right
      (show b^2 ≤ 4*R^2 by nlinarith) (sq_nonneg x)]
  unfold size adjusted
  rw [show R*(R-m)*d=R*x by unfold x; ring,show (b*(R-m)+1)*d=b*x+d by unfold x; ring]
  constructor
  · nlinarith only [ht,sq_nonneg (b*x+2*d),sq_nonneg (b*x+d),
      mul_le_mul_of_nonneg_right (show R+8 ≤ 10*b by linarith) (sq_nonneg d)]
  · nlinarith only [hb,sq_nonneg (b*x-d),sq_nonneg (R*x),
      mul_le_mul_of_nonneg_right (show b+2 ≤ 10*R by linarith) (sq_nonneg d)]


lemma window (hr : 4 ≤ R) (hb : 2 ≤ b) (e : P m R d b = 0) (hw : 0 ≤ D R d b) :
    min R (size m R d) ≤ 10*(2*den m b (D R d b))^4 ∧
    (|d| ≤ 1 → den m b (D R d b) ≤ 3+20*size m R d) := by
  have bp : 0 < b := by linarith
  let E := b*D R d b
  let W := (b*(b-m))^2*D R d b
  have en : 0 ≤ E := mul_nonneg bp.le hw
  have wn : 0 ≤ W := mul_nonneg (sq_nonneg _) hw
  have hl : 2+E/2+W ≤ den m b (D R d b) := dpos hw hb m
  have hu : den m b (D R d b) ≤ 3+2*(E+W) := by
    have a : 2/b^2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (b-m)+(b-m)^2 ≤ b+(b*(b-m))^2 := by
      nlinarith only [hb,sq_nonneg (b-m-1/2),mul_le_mul_of_nonneg_right
        (show 2 ≤ b^2 by nlinarith) (sq_nonneg (b-m)),sq_nonneg (b-m)]
    unfold den E W
    linarith [mul_le_mul_of_nonneg_right h2 hw]
  obtain ⟨ad,ae⟩ := window_id bp e
  change adjusted m R d b = (1+W/4)*(E+W*(1+E/2)^2) at ae
  obtain ⟨s1,s2⟩ := squeeze en wn
  rw [←ae] at s1 s2
  have ub : adjusted m R d b ≤ (2*den m b (D R d b))^4 :=
    s2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have q : |d| ≤ 1 → R/2 ≤ b ∧ b ≤ 2*R := by
    intro hq
    have hh : |h R b/b| ≤ 1 := by
      unfold D at hw
      have zz := abs_le.mp hq
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_le,le_div_iff₀ bp,div_le_iff₀ bp] at hh
    unfold h at hh
    constructor
    · by_contra! h
      nlinarith [mul_pos bp (sub_pos.mpr h)]
    · by_contra! h
      nlinarith [mul_pos bp (sub_pos.mpr h)]
  constructor
  · by_cases lt : b < R/2
    · apply (min_le_left R _).trans
      have hd := small_center hr hb e hw lt
      have pp : R ≤ (2*den m b (D R d b))^4 := by
        apply le_trans (b:=2*den m b (D R d b)) (by linarith)
        exact le_self_pow₀ (by linarith) (by norm_num)
      linarith
    by_cases hd : |d| ≤ 1
    · exact (min_le_right _ _).trans ((compare_size hr (q hd).1 (q hd).2 m d).1.trans
        (by linarith))
    · have u : 1 ≤ d^2 := by nlinarith [sq_abs d]
      have h : R ≤ 2*adjusted m R d b := by
        unfold adjusted
        nlinarith [sq_nonneg ((b*(R-m)+1)*d)]
      exact (min_le_left _ _).trans (by linarith)
  · intro hd
    linarith [(compare_size hr (q hd).1 (q hd).2 m d).2]

end Tunnel
noncomputable section
open Real
namespace Tunnel

def tri (u v g j x l r z : ℝ) : Prop :=
  x*l-g*z=1 ∧ x*r-j*z=0 ∧ (x-(v-u))*z=g*l+j*r

lemma realization {u v B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (bp : 0 < B) (bu : B ≤ 1/2) :
    ∃ g j : ℝ, g^2+j^2=u*v ∧ g*j=B*u*v ∧
      ∀ x l r z, tri u v g j x l r z →
        x*(x+u)*(x-v)*r=B*u*v := by
  let p := √(u*v*(1+2*B))
  let q := √(u*v*(1-2*B))
  have pe : p^2=u*v*(1+2*B) := sq_sqrt (by positivity)
  have qe : q^2=u*v*(1-2*B) := sq_sqrt (mul_nonneg (mul_pos hu hv).le (by linarith))
  let g := (p+q)/2
  let j := (p-q)/2
  have h1 : g^2+j^2=u*v := by unfold g j; linear_combination pe/2+qe/2
  have h2 : g*j=B*u*v := by unfold g j; linear_combination pe/4-qe/4
  refine ⟨g,j,h1,h2,?_⟩
  rintro x l r z ⟨a,b,c⟩
  linear_combination g*j*a+(x*(x+u-v)-g^2)*b+x*j*c+x*r*h1+h2

lemma residues {u v B x : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h0 : x ≠ 0) (h1 : x+u ≠ 0) (h2 : x-v ≠ 0) :
    B*u*v/(x*(x+u)*(x-v)) =
    B*(1-u/(u+v))/(x+u)-B/x+B*(u/(u+v))/(x-v) := by
  have h3 : 0 < u+v := by positivity
  field_simp
  ring

lemma floor_rho {k : ℝ} (kp : 0 < k) (kl : k < 1) : 1/2 ≤ rho k := by
  let t := min k (1-k)
  have tp : 0 < t := lt_min kp (sub_pos.mpr kl)
  have tu : t ≤ 1/2 := by
    unfold t
    rcases le_total k (1-k) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  let n : ℤ := ⌊1/(2*t)+1/2⌋
  have d1 : (n:ℝ)*t ≤ 1/2+t/2 := by
    have e := mul_le_mul_of_nonneg_right (Int.floor_le (1/(2*t)+1/2)) tp.le
    rw [add_mul,div_mul_eq_mul_div,show 1*t/(2*t)=1/2 by field_simp; ring] at e
    unfold n
    linarith
  have d2 : 1/2-t/2 < (n:ℝ)*t := by
    have e := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (1/(2*t)+1/2)) tp
    rw [add_mul,div_mul_eq_mul_div,show 1*t/(2*t)=1/2 by field_simp; ring] at e
    unfold n
    linarith
  have mem : (n:ℝ)*t ∈ lattice k := by
    unfold t
    rcases le_total k (1-k) with h|h
    · rw [min_eq_left h]; exact ⟨n,0,by simp⟩
    · rw [min_eq_right h]; exact ⟨-n,n,by push_cast; ring⟩
  have hs := lattice_bound mem
  have a : |π/2-(n:ℝ)*t*π| ≤ π/3 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right
      (show (n:ℝ)*t ≤ 3/4 by linarith) pi_pos.le, mul_le_mul_of_nonneg_right
      (show 1/4 ≤ (n:ℝ)*t by linarith) pi_pos.le,pi_pos]
  have b := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) a
  rw [cos_pi_div_three,cos_abs,cos_pi_div_two_sub] at b
  exact b.trans ((le_abs_self _).trans hs)
end Tunnel

