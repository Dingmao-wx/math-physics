import CoreRect
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real Set
noncomputable section
namespace Rect

structure IntegralRatio (f g h : ℝ → ℝ) : Prop where
  f0 : f 0 = 0
  g0 : g 0 = 0
  fc : Continuous f
  gc : Continuous g
  diff : ∀ x : ℝ, 0 < x → ∃ v : ℝ, 0 < v ∧ HasDerivAt f (h x * v) x ∧ HasDerivAt g v x

namespace IntegralRatio
variable {f g h : ℝ → ℝ} (p : IntegralRatio f g h)
include p

theorem inc {a b : ℝ} (ha : 0 ≤ a) (ab : a < b) :
    ∃ t ∈ Ioo a b, f b-f a=h t*(g b-g a) ∧ g a < g b := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt g (deriv g x) x ∧
      HasDerivAt f (h x * deriv g x) x ∧ 0 < deriv g x := by
    intro x hx
    obtain ⟨v,hv,df,dg⟩ := p.diff x (ha.trans_lt hx.1)
    rw [dg.deriv]
    exact ⟨dg,df,hv⟩
  obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun z => h z*deriv g z) ab
    p.fc.continuousOn (fun x hx => (hd x hx).2.1) g (deriv g)
    p.gc.continuousOn (fun x hx => (hd x hx).1)
  obtain ⟨u,hu,eg⟩ := exists_hasDerivAt_eq_slope g (deriv g) ab
    p.gc.continuousOn (fun x hx => (hd x hx).1)
  refine ⟨t,ht,?_,?_⟩
  · apply mul_right_cancel₀ (hd t ht).2.2.ne'
    rw [← e]
    ring
  · have hp := (hd u hu).2.2
    rw [eg] at hp
    exact sub_pos.mp ((div_pos_iff.mp hp).resolve_right
      (by intro w; exact not_lt.mpr (sub_pos.mpr ab).le w.2) |>.1)

theorem value {x : ℝ} (hx : 0 < x) : ∃ t ∈ Ioo 0 x, f x/g x=h t ∧ 0 < g x := by
  obtain ⟨t,ht,e,pg⟩ := p.inc le_rfl hx
  rw [p.f0,p.g0,sub_zero,sub_zero] at e
  rw [p.g0] at pg
  exact ⟨t,ht,(div_eq_iff pg.ne').mpr e,pg⟩

theorem mono (mh : MonotoneOn h (Ioi 0)) : MonotoneOn (fun x => f x/g x) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|e
  · subst y; exact le_rfl
  obtain ⟨s,hs,r,px⟩ := p.value hx
  obtain ⟨t,ht,k,xy⟩ := p.inc (show 0 < x from hx).le e
  have b := mul_le_mul_of_nonneg_right (mh hs.1 (lt_trans hx ht.1) (hs.2.trans ht.1).le)
    (sub_nonneg.mpr xy.le)
  rw [← r,← k] at b
  change f x/g x ≤ f y/g y
  rw [le_div_iff₀ (px.trans xy)]
  rw [mul_sub,div_mul_cancel₀ _ px.ne'] at b
  linarith

theorem anti (mh : AntitoneOn h (Ioi 0)) : AntitoneOn (fun x => f x/g x) (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e|e
  · subst y; exact le_rfl
  obtain ⟨s,hs,r,px⟩ := p.value hx
  obtain ⟨t,ht,k,xy⟩ := p.inc (show 0 < x from hx).le e
  have b := mul_le_mul_of_nonneg_right (mh hs.1 (lt_trans hx ht.1) (hs.2.trans ht.1).le)
    (sub_nonneg.mpr xy.le)
  rw [← r,← k] at b
  change f y/g y ≤ f x/g x
  rw [div_le_iff₀ (px.trans xy)]
  rw [mul_sub,div_mul_cancel₀ _ px.ne'] at b
  linarith

end IntegralRatio

def sh (x : ℝ) := sinh x / x
def pa (x : ℝ) := (x*cosh x-sinh x)/x^3
def qa (x : ℝ) := (sinh x*cosh x-x)/x^3

theorem shRatio : IntegralRatio sinh (fun t => t) cosh where
  f0 := sinh_zero
  g0 := rfl
  fc := continuous_sinh
  gc := continuous_id
  diff := by
    intro x _
    exact ⟨1,one_pos,by simpa using hasDerivAt_sinh x,hasDerivAt_id' x⟩

theorem shMono : MonotoneOn sh (Ioi 0) :=
  shRatio.mono (cosh_strictMonoOn.monotoneOn.mono Ioi_subset_Ici_self)

theorem shPos {x : ℝ} (hx : 0 < x) : 0 < sh x := div_pos (sinh_pos_iff.mpr hx) hx

theorem paRatio : IntegralRatio (fun t => t*cosh t-sinh t) (fun t => t^3)
    (fun t => sh t/3) where
  f0 := by simp
  g0 := by simp
  fc := by fun_prop
  gc := by fun_prop
  diff := by
    intro x hx
    refine ⟨3*x^2,by positivity,?_,?_⟩
    · convert ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x) using 1
      unfold sh
      field_simp
      <;> ring
    · convert (hasDerivAt_id' x).pow 3 using 1
      norm_num

theorem qaRatio : IntegralRatio (fun t => sinh t*cosh t-t) (fun t => t^3)
    (fun t => 2*sh t^2/3) where
  f0 := by simp
  g0 := by simp
  fc := by fun_prop
  gc := by fun_prop
  diff := by
    intro x hx
    refine ⟨3*x^2,by positivity,?_,?_⟩
    · convert ((hasDerivAt_sinh x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_id' x) using 1
      calc
        _ = 2*sinh x^2 := by unfold sh; field_simp; ring
        _ = _ := by nlinarith [cosh_sq_sub_sinh_sq x]
    · convert (hasDerivAt_id' x).pow 3 using 1
      norm_num

theorem doubleFields {x : ℝ} (hx : 0 < x) :
    sh (2*x) = sh x * cosh x ∧ cosh (2*x) = 1+2*x^2*sh x^2 ∧
    pa (2*x) = (cosh x*pa x+sh x^2)/4 ∧
    qa (2*x) = (qa x+2*sh x^3*cosh x)/4 := by
  have hc := cosh_sq_sub_sinh_sq x
  have ds : sinh (2*x) = 2*sinh x*cosh x := by rw [two_mul,sinh_add];ring
  have dc : cosh (2*x) = 1+2*sinh x^2 := by rw [two_mul,cosh_add];nlinarith
  unfold sh pa qa
  rw [ds,dc]
  refine ⟨?_,?_,?_,?_⟩
  · field_simp;ring
  · field_simp;ring
  · field_simp
    <;> ring_nf
    <;> linear_combination -8*x^6*hc
  · field_simp;ring

theorem smallFields {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    1 ≤ sh x ∧ sh x ≤ 1/(1-x^2) ∧ 1 ≤ cosh x ∧ cosh x ≤ 1/(1-x^2) ∧
    1/3 ≤ pa x ∧ pa x ≤ sh x/3 ∧ 2/3 ≤ qa x ∧ qa x ≤ 2*sh x^2/3 := by
  have hs : ∀ y : ℝ, 0 < y → 1 ≤ sh y := fun y hy =>
    (one_le_div hy).mpr (self_le_sinh_iff.mpr hy.le)
  have ht : sh x ≤ cosh x := by
    apply (div_le_iff₀ hx).mpr
    have e : th x < x := sub_pos.mp (p_pos hx)
    rw [mul_comm]
    exact ((div_lt_iff₀ (cosh_pos x)).mp e).le
  have hc : cosh x ≤ 1/(1-x^2) := by
    have e : sinh x ≤ x*cosh x := by
      rw [mul_comm]; exact (div_le_iff₀ hx).mp ht
    have hpos : 0 < 1-x^2 := by nlinarith
    apply (le_div_iff₀ hpos).mpr
    have aux : cosh x-1 ≤ x*sinh x := by
      apply le_of_mul_le_mul_left _ (cosh_pos x)
      nlinarith [mul_le_mul_of_nonneg_right e (sinh_pos_iff.mpr hx).le,
        cosh_sq_sub_sinh_sq x,one_le_cosh x]
    nlinarith [mul_le_mul_of_nonneg_left e hx.le]
  obtain ⟨t,ht',ep,_⟩ := paRatio.value hx
  obtain ⟨u,hu',eq,_⟩ := qaRatio.value hx
  change pa x = sh t / 3 at ep
  change qa x = 2*sh u^2/3 at eq
  refine ⟨hs x hx,ht.trans hc,one_le_cosh x,hc,?_,?_,?_,?_⟩
  · linarith [hs t ht'.1]
  · linarith [shMono ht'.1 hx ht'.2.le]
  · nlinarith [hs u hu'.1]
  · nlinarith [hs u hu'.1,shMono hu'.1 hx hu'.2.le]

theorem thRatio : IntegralRatio th (fun z => z) (fun z => 1/cosh z^2) where
  f0 := by simp [th]
  g0 := rfl
  fc := continuous_sinh.div continuous_cosh (fun z => (cosh_pos z).ne')
  gc := continuous_id
  diff := fun x _ => ⟨1,one_pos,by simpa using dth x,hasDerivAt_id' x⟩

theorem thOver : AntitoneOn (fun t => th t/t) (Ioi 0) := by
  apply thRatio.anti
  intro a ha b hb h
  exact one_div_le_one_div_of_le (pow_pos (cosh_pos a) 2)
    (pow_le_pow_left₀ (cosh_pos a).le
      (cosh_strictMonoOn.monotoneOn (show 0<a from ha).le (show 0<b from hb).le h) 2)

theorem qAMono : MonotoneOn qa (Ioi 0) := by
  apply qaRatio.mono
  intro a ha b hb h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (shPos ha).le (shMono ha hb h) 2) (by norm_num)) (by norm_num)

theorem thMono : Monotone th := by
  apply StrictMono.monotone
  apply strictMono_of_deriv_pos
  intro x
  rw [(dth x).deriv]
  exact one_div_pos.mpr (pow_pos (cosh_pos _) _)

theorem tRatio : IntegralRatio T p (fun t => 2*t/(sinh t*cosh t)) where
  f0 := by simp [T,th]
  g0 := by simp [p,th]
  fc := continuous_iff_continuousAt.mpr (fun x => (dT x).continuousAt)
  gc := continuous_iff_continuousAt.mpr (fun x => (dp x).continuousAt)
  diff := by
    intro x hx
    have hc := cosh_pos x
    have hs := sinh_pos_iff.mpr hx
    have e : 1-1/cosh x^2 = th x^2 := by
      unfold th
      field_simp
      <;> nlinarith [cosh_sq_sub_sinh_sq x]
    refine ⟨th x^2,pow_pos (th_pos hx) 2,?_,e ▸ dp x⟩
    convert dT x using 1
    unfold th
    field_simp
    <;> ring

theorem invAnti : AntitoneOn (fun t => t/(sinh t*cosh t)) (Ioi 0) := by
  intro a ha b hb h
  have hp : 0 < a := ha
  have hq : 0 < b := hb
  have e (x : ℝ) (hx : 0 < x) : x/(sinh x*cosh x) = 1/(sh x * cosh x) := by
    have hc := cosh_pos x
    have hs := sinh_pos_iff.mpr hx
    unfold sh
    field_simp
  dsimp only
  rw [e a hp,e b hq]
  exact one_div_le_one_div_of_le (mul_pos (shPos hp) (cosh_pos a))
    (mul_le_mul (shMono ha hb h) (cosh_strictMonoOn.monotoneOn hp.le hq.le h)
      (cosh_pos a).le (shPos hq).le)

theorem Xanti : AntitoneOn X (Ioi 0) := by
  apply tRatio.anti
  intro a ha b hb h
  dsimp only
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (invAnti ha hb h) (by norm_num)

theorem fieldIdentities {x : ℝ} (hx : 0 < x) :
    th x = x*sh x/cosh x ∧
    T x/th x = 1-1/(sh x*cosh x) ∧
    th x^3/T x = sh x^3/(cosh x*qa x) ∧
    th x/x = sh x/cosh x ∧
    G x = 2*sh x/(cosh x*qa x) ∧
    x/(sinh x*cosh x) = 1/(sh x*cosh x) ∧
    X x = qa x/(cosh x*pa x) ∧
    p x/x^3 = pa x/cosh x := by
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have pe : p x=x^3*pa x/cosh x := by unfold pa p th;field_simp <;> ring
  have te : T x=x^3*qa x/cosh x^2 := by unfold qa T th;field_simp <;> ring
  have pp : 0 < pa x := by
    have h := p_pos hx
    rw [pe] at h
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hc).mp h) (pow_pos hx 3).le
  have qq : 0 < qa x := by
    have h := T_pos hx
    rw [te] at h
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (pow_pos hc _)).mp h) (pow_pos hx 3).le
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold th sh;field_simp
  · unfold T th sh;field_simp;ring
  · rw [te];unfold th sh;field_simp <;> ring
  · unfold th sh;ring
  · unfold G;rw [te];unfold th sh;field_simp <;> ring
  · unfold sh;field_simp
  · unfold X;rw [pe,te];field_simp <;> ring
  · rw [pe];field_simp <;> ring

end Rect
open Real Set
noncomputable section
namespace Rect

theorem qa_lower {s : ℝ} (hs : 0 < s) : 2/3 ≤ qa s := by
  obtain ⟨u,hu,e,_⟩ := qaRatio.value hs
  change qa s = 2*sh u^2/3 at e
  have h1 : 1 ≤ sh u := (one_le_div hu.1).mpr (self_le_sinh_iff.mpr hu.1.le)
  nlinarith

theorem G_eq {s : ℝ} (hs : 0 < s) : G s = 2*(th s/s)/qa s := by
  obtain ⟨_,_,_,e,h,_⟩ := fieldIdentities hs
  rw [e,h]
  ring

theorem Gpos {s : ℝ} (hs : 0 < s) : 0 < G s := by
  rw [G_eq hs]
  exact div_pos (mul_pos (by norm_num) (div_pos (th_pos hs) hs))
    (lt_of_lt_of_le (by norm_num) (qa_lower hs))

theorem Ganti : AntitoneOn G (Ioi 0) := by
  intro s hs t ht st
  rw [G_eq hs,G_eq ht]
  have ps : 0 < qa s := lt_of_lt_of_le (by norm_num) (qa_lower hs)
  rw [div_le_div_iff₀ (ps.trans_le (qAMono hs ht st)) ps]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (thOver hs ht st) (by norm_num : (0:ℝ)≤2))
    (qAMono hs ht st) ps.le (mul_nonneg (by norm_num) (div_pos (th_pos hs) hs).le)

theorem Gbound {s : ℝ} (hs : 0 < s) : G s ≤ 3 := by
  rw [G_eq hs,div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<2/3) (qa_lower hs))]
  have h := (div_lt_one hs).mpr (show th s < s from sub_pos.mp (p_pos hs))
  linarith [qa_lower hs]

theorem cubeRatio : IntegralRatio T (fun t => th t^3) (fun t => 2*t/(3*th t)) where
  f0 := by simp [T,th]
  g0 := by simp [th]
  fc := continuous_iff_continuousAt.mpr (fun t => (dT t).continuousAt)
  gc := thRatio.fc.pow 3
  diff := by
    intro t ht
    have hp := th_pos ht
    have hc := cosh_pos t
    refine ⟨3*th t^2*(1/cosh t^2),by positivity,?_,?_⟩
    · convert dT t using 1
      field_simp
      <;> ring
    · convert (dth t).pow 3 using 1
      all_goals norm_num

def beta (s : ℝ) := th s^3/T s

theorem betaAnti : AntitoneOn beta (Ioi 0) := by
  have m : MonotoneOn (fun t => 2*t/(3*th t)) (Ioi 0) := by
    intro s hs t ht st
    have h := (div_le_div_iff₀ ht hs).mp (thOver hs ht st)
    dsimp only
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (th_pos hs))
      (mul_pos (by norm_num) (th_pos ht))]
    linarith
  intro s hs t ht st
  exact (div_le_div_iff₀ (T_pos ht) (T_pos hs)).mpr (by
    have h := (div_le_div_iff₀ (pow_pos (th_pos hs) 3) (pow_pos (th_pos ht) 3)).mp
      (cubeRatio.mono m hs ht st)
    linarith)

theorem betaBounds {s : ℝ} (hs : 0 < s) : 1 ≤ beta s ∧ beta s ≤ 3/2 := by
  obtain ⟨t,ht,e,h⟩ := cubeRatio.value hs
  change T s / th s^3 = 2*t/(3*th t) at e
  have ht' := th_pos ht.1
  have hu : th t < t := sub_pos.mp (p_pos ht.1)
  have h1 := (div_le_div_iff₀ (show (0:ℝ)<3 by norm_num)
    (mul_pos (by norm_num : (0:ℝ)<3) ht')).mpr (show 2*(3*th t) ≤ 2*t*3 by linarith)
  rw [← e,le_div_iff₀ h] at h1
  unfold beta
  rw [one_le_div (T_pos hs),div_le_iff₀ (T_pos hs)]
  refine ⟨?_,by linarith⟩
  have r : th s^3 - T s = (s-th s)/cosh s^2 := by
    have hc := cosh_pos s
    unfold T th
    field_simp
    <;> ring_nf
    <;> linear_combination -sinh s*cosh s^6*(cosh_sq_sub_sinh_sq s)
  exact sub_nonneg.mp (r.symm ▸ (div_pos (p_pos hs) (pow_pos (cosh_pos _) 2)).le)

theorem uRatio : IntegralRatio p (fun t => t^3) (fun t => (th t/t)^2/3) where
  f0 := by simp [p,th]
  g0 := by simp
  fc := tRatio.gc
  gc := by fun_prop
  diff := by
    intro t ht
    obtain ⟨v,hv,_,h⟩ := tRatio.diff t ht
    have h1 : v=th t^2 := by
      rw [h.unique (dp t)]
      have hc := cosh_pos t
      unfold th
      field_simp
      <;> nlinarith [cosh_sq_sub_sinh_sq t]
    refine ⟨3*t^2, by positivity,?_,?_⟩
    · convert h using 1
      rw [h1]
      field_simp
      <;> ring_nf
      <;> simp
    · convert (hasDerivAt_id' t).pow 3 using 1
      norm_num

theorem uAnti : AntitoneOn (fun t => p t/t^3) (Ioi 0) := by
  apply uRatio.anti
  intro s hs t ht st
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_pos (th_pos ht) ht).le (thOver hs ht st) 2) (by norm_num)

end Rect

namespace Rect
namespace Cert
def base : ℕ := 10^18
theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

structure Box where
  lo : ℕ
  hi : ℕ

def point (n : ℕ) : Box := ⟨n,n⟩
def num (n : ℕ) : Box := point (n*base)
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def times (a b : Box) : Box := ⟨a.lo*b.lo/base,a.hi*b.hi/base+1⟩
def scale (n : ℕ) (a : Box) : Box := ⟨n*a.lo,n*a.hi⟩
def quot (a b : Box) : Box := ⟨a.lo*base/b.hi,a.hi*base/b.lo+1⟩
def between (a b : Box) : Box := ⟨a.lo,b.hi⟩
def sq (a : Box) : Box := times a a
def cube (a : Box) : Box := times (sq a) a
def Valid (a : Box) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x*base ∧ x*base ≤ a.hi

theorem lowerDiv (n d : ℕ) : ((n/d:ℕ):ℝ)*d ≤ n := by
  exact_mod_cast Nat.div_mul_le_self n d

theorem upperDiv (n d : ℕ) (hd : 0 < d) : (n:ℝ) ≤ ((n/d:ℕ)+1:ℝ)*d := by
  have h : n ≤ (n/d+1)*d := by
    have h1 := Nat.mod_add_div n d
    have h2 := Nat.mod_lt n hd
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d)]
    omega
  exact_mod_cast h

namespace Valid
variable {a b : Box} {x y : ℝ}
theorem nonneg (h : Valid a x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg a.lo).trans h.1) base_pos

theorem numV (n : ℕ) : Valid (num n) n := by
  simp [Valid,num,point]

theorem plusV (ha : Valid a x) (hb : Valid b y) : Valid (plus a b) (x+y) := by
  simp only [Valid,plus,Nat.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem scaleV (n : ℕ) (ha : Valid a x) : Valid (scale n a) (n*x) := by
  simp only [Valid,scale,Nat.cast_mul,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ha.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left ha.2 (Nat.cast_nonneg _)⟩

theorem minusV (ha : Valid a x) (hb : Valid b y) (h : y ≤ x) :
    Valid (minus a b) (x-y) := by
  have h1 : b.lo ≤ a.hi := by
    exact_mod_cast hb.1.trans ((mul_le_mul_of_nonneg_right h base_pos.le).trans ha.2)
  simp only [Valid,minus,Nat.cast_sub h1,sub_mul]
  refine ⟨?_,sub_le_sub ha.2 hb.1⟩
  rcases le_total b.hi a.lo with t|t
  · rw [Nat.cast_sub t]
    exact sub_le_sub ha.1 hb.2
  rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h base_pos.le)

theorem timesV (ha : Valid a x) (hb : Valid b y) : Valid (times a b) (x*y) := by
  have h1 := lowerDiv (a.lo*b.lo) base
  have h2 := upperDiv (a.hi*b.hi) base (by decide)
  rw [Nat.cast_mul] at h1 h2
  have hl := h1.trans (mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _)
    (mul_nonneg ha.nonneg base_pos.le))
  have hu := (mul_le_mul ha.2 hb.2 (mul_nonneg hb.nonneg base_pos.le)
    (Nat.cast_nonneg _)).trans h2
  simp only [Valid,times,Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_of_mul_le_mul_right _ base_pos
    convert hl using 1
    ring
  · apply le_of_mul_le_mul_right _ base_pos
    convert hu using 1
    ring

theorem sqV (ha : Valid a x) : Valid (sq a) (x^2) := by
  rw [sq, pow_two]
  exact ha.timesV ha

theorem cubeV (ha : Valid a x) : Valid (cube a) (x^3) := by
  rw [cube,pow_succ]
  exact ha.sqV.timesV ha

theorem quotV (ha : Valid a x) (hb : Valid b y) (h : 0 < b.lo) :
    Valid (quot a b) (x/y) := by
  have hy : 0 < y := pos_of_mul_pos_left
    ((Nat.cast_pos.mpr h).trans_le hb.1) base_pos.le
  have h1 := lowerDiv (a.lo*base) b.hi
  have h2 := upperDiv (a.hi*base) b.lo h
  rw [Nat.cast_mul] at h1 h2
  have hl := (mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (a.lo*base/b.hi))).trans
    (h1.trans (mul_le_mul_of_nonneg_right ha.1 base_pos.le))
  have hu := (mul_le_mul_of_nonneg_right ha.2 base_pos.le).trans
    (h2.trans (mul_le_mul_of_nonneg_left hb.1 (by positivity)))
  simp only [Valid,quot,Nat.cast_add,Nat.cast_one]
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos hy base_pos)
    convert hl using 1
    field_simp
    <;> ring
  · apply le_of_mul_le_mul_right _ (mul_pos hy base_pos)
    convert hu using 1
    field_simp
    <;> ring

theorem betweenV {t : ℝ} (ha : Valid a x) (hb : Valid b y) (h : x ≤ t) (g : t ≤ y) :
    Valid (between a b) t :=
  ⟨ha.1.trans (mul_le_mul_of_nonneg_right h base_pos.le),
    (mul_le_mul_of_nonneg_right g base_pos.le).trans hb.2⟩

theorem strictV (ha : Valid a x) (hb : Valid b y) (h : a.hi < b.lo) : x < y :=
  lt_of_mul_lt_mul_right (ha.2.trans_lt ((Nat.cast_lt.mpr h).trans_le hb.1)) base_pos.le

end Valid
end Cert
end Rect

open Real
namespace Rect.Cert

theorem oneV : Valid (num 1) 1 := by simpa using Valid.numV 1

structure Fields where
  S : Box
  C : Box
  P : Box
  Q : Box

def Encl (a : Fields) (x : ℝ) : Prop :=
  Valid a.S (sh x) ∧ Valid a.C (cosh x) ∧ Valid a.P (pa x) ∧ Valid a.Q (qa x)

def double (a : Fields) (x : Box) : Fields :=
  ⟨times a.S a.C, plus (num 1) (scale 2 (times (sq x) (sq a.S))),
   quot (plus (times a.C a.P) (sq a.S)) (num 4),
   quot (plus a.Q (scale 2 (times (cube a.S) a.C))) (num 4)⟩

theorem step {a : Fields} {u : Box} {x : ℝ} (h : Encl a x)
    (hu : Valid u x) (hx : 0 < x) : Encl (double a u) (2*x) := by
  obtain ⟨s,c,p,q⟩ := h
  obtain ⟨es,ec,ep,eq⟩ := doubleFields hx
  unfold Encl
  rw [es,ec,ep,eq]
  refine ⟨s.timesV c,?_,?_,?_⟩
  · rw [mul_assoc (2:ℝ)]
    exact oneV.plusV ((hu.sqV.timesV s.sqV).scaleV 2)
  · exact ((c.timesV p).plusV s.sqV).quotV (Valid.numV 4) (by decide)
  · rw [mul_assoc (2:ℝ)]
    exact (q.plusV ((s.cubeV.timesV c).scaleV 2)).quotV (Valid.numV 4) (by decide)

def init : Fields :=
  let e := between (num 1) (point (base+base/100000))
  ⟨e,e,quot e (num 3),quot (scale 2 (sq e)) (num 3)⟩

theorem initial {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/512) : Encl init x := by
  obtain ⟨s1,s2,c1,c2,p1,p2,q1,q2⟩ := smallFields hx (by linarith)
  have e : 1/(1-x^2) ≤ 100001/100000 := by
    apply (div_le_iff₀ (show 0 < 1-x^2 by nlinarith)).mpr
    nlinarith
  let a := between (num 1) (point (base+base/100000))
  have v : Valid a (sh x) := by
    exact oneV.betweenV
      (show Valid (point (base+base/100000)) (100001/100000) by norm_num [Valid,point,base])
      s1 (s2.trans e)
  have w : Valid a (cosh x) := by
    exact oneV.betweenV
      (show Valid (point (base+base/100000)) (100001/100000) by norm_num [Valid,point,base])
      c1 (c2.trans e)
  have pv : Valid a (3*pa x) := by
    exact oneV.betweenV
      (show Valid (point (base+base/100000)) (100001/100000) by norm_num [Valid,point,base])
      (by linarith) (by linarith [s2.trans e])
  have qv : Valid a (Real.sqrt (3*qa x/2)) := by
    have h1 : 1 ≤ Real.sqrt (3*qa x/2) := Real.one_le_sqrt.mpr (by linarith)
    have h2 : Real.sqrt (3*qa x/2) ≤ sh x :=
      (Real.sqrt_le_iff.mpr ⟨by linarith,by linarith⟩)
    exact oneV.betweenV
      (show Valid (point (base+base/100000)) (100001/100000) by norm_num [Valid,point,base])
      h1 (h2.trans (s2.trans e))
  refine ⟨v,w,?_,?_⟩
  · have hp := pv.quotV (Valid.numV 3) (by decide)
    norm_num at hp
    convert hp using 1 <;> ring
  · have hq := (qv.sqV.scaleV 2).quotV (Valid.numV 3) (by decide)
    rw [Real.sq_sqrt (by linarith : 0 ≤ 3*qa x/2)] at hq
    convert hq using 1
    norm_num
    <;> ring

def ladder (u : Box) : ℕ → Fields
  | 0 => init
  | n+1 => let v := quot u (num 2)
           double (ladder v n) v

theorem ladderEncl (n : ℕ) {u : Box} {x : ℝ} (hu : Valid u x)
    (hx : 0 < x) (h : x ≤ 2^n/512) : Encl (ladder u n) x := by
  induction n generalizing u x with
  | zero =>
    exact initial hx (by simpa using h)
  | succ n ih =>
    have hv : Valid (quot u (num 2)) (x/2) := by
      simpa using hu.quotV (Valid.numV 2) (by decide)
    rw [pow_succ] at h
    have hh := step (ih hv (by positivity) (by linarith)) hv (by positivity)
    rw [show 2*(x/2)=x by ring] at hh
    exact hh

end Rect.Cert
