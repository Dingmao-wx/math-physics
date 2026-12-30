import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.Compact

noncomputable section
namespace Bond
open Complex

def F {K : Type} [CommRing K] (d p z : K) : K :=
  z*(z-2)^2 - d*(z-1)^2 - p*z

@[ext] structure V where
  a : ℂ
  b : ℂ
  c : ℂ
  h : ℂ
  k : ℂ
  l : ℂ

def zero : V := ⟨0,0,0,0,0,0⟩

-- The six coordinates of (H - E)v. Here s is the left diagonal entry.
def T (t s E : ℂ) (v : V) : V :=
  ⟨(s-E)*v.a + v.b, v.a + v.c - E*v.b, v.b + t*v.h - E*v.c,
   t*v.c + v.k - E*v.h, v.h + v.l - E*v.k, v.k - (s+E)*v.l⟩

def Eig (t s E : ℂ) : Prop := ∃ v, v ≠ zero ∧ T t s E v = zero

def dot (u v : V) := u.a*v.a + u.b*v.b + u.c*v.c + u.h*v.h + u.k*v.k + u.l*v.l

theorem symmT (t s E : ℂ) (u v : V) :
    dot (T t s E u) v = dot u (T t s E v) := by
  simp only [T,dot]
  ring

theorem first (t s E : ℂ) (ht : t ≠ 0) (v : V)
    (hn : v ≠ zero) (hv : T t s E v = zero) : v.a ≠ 0 := by
  intro ha
  have hb := congrArg V.a hv
  simp [T,zero,ha] at hb
  have hc := congrArg V.b hv
  simp [T,zero,ha,hb] at hc
  have hh := congrArg V.c hv
  simp [T,zero,hb,hc,ht] at hh
  have hk := congrArg V.h hv
  simp [T,zero,hc,hh] at hk
  have hl := congrArg V.k hv
  simp [T,zero,hh,hk] at hl
  apply hn
  apply V.ext <;> simp [zero,ha,hb,hc,hh,hk,hl]

def shift (v : V) (f : ℂ) : V := ⟨v.a-f,v.b,v.c,v.h,v.k,v.l⟩

def W (t s E : ℂ) : V :=
  let h := E*(E+s)-1
  let c := E*h-(E+s)
  let b := E*c-t^2*h
  ⟨E*b-c,b,c,t*h,t*(E+s),t⟩

def U (t s E : ℂ) : V :=
  let h := 2*E+s
  let c := 3*E^2+2*s*E-2
  let b := 4*E^3+3*s*E^2-4*E-s-t^2*h
  ⟨E*b+(W t s E).b-c,b,c,t*h,t,0⟩

def J (t s E : ℂ) : V :=
  let c := 3*E+s
  let b := 6*E^2+3*s*E-2-t^2
  ⟨E*b+(U t s E).b-c,b,c,t,0,0⟩

def f1 (d p E : ℂ) := 2*E*(3*E^4-2*(4+d)*E^2+(4+2*d-p))
def f2 (d p E : ℂ) := 15*E^4-6*(4+d)*E^2+(4+2*d-p)

theorem wEq (t s E : ℂ) :
    T t s E (W t s E) = shift zero (F (t^2+s^2) (-(t^2*s^2)) (E^2)) := by
  apply V.ext <;> simp only [T,W,shift,zero,F] <;> ring

theorem uEq (t s E : ℂ) :
    T t s E (U t s E) = shift (W t s E) (f1 (t^2+s^2) (-(t^2*s^2)) E) := by
  apply V.ext <;> simp only [T,U,W,shift,f1] <;> ring

theorem jEq (t s E : ℂ) :
    T t s E (J t s E) = shift (U t s E) (f2 (t^2+s^2) (-(t^2*s^2)) E) := by
  apply V.ext <;> simp only [T,J,U,W,shift,f2] <;> ring

theorem compat {t s E : ℂ} {v w prev : V} {f : ℂ}
    (ha : v.a ≠ 0) (hv : T t s E v = zero)
    (hw : T t s E w = shift prev f) (h : dot prev v = 0) : f = 0 := by
  have b := symmT t s E w v
  rw [hw,hv] at b
  apply (mul_eq_zero.mp (show f*v.a = 0 by
    simp only [dot,shift,zero] at b h
    linear_combination h - b)).resolve_right ha

@[simp] theorem shift0 (v : V) : shift v 0 = v := by
  apply V.ext <;> simp [shift]

@[simp] theorem dot0 (v : V) : dot zero v = 0 := by simp [dot,zero]

theorem eig_iff {t s E : ℂ} (ht : t ≠ 0) :
    Eig t s E ↔ F (t^2+s^2) (-(t^2*s^2)) (E^2) = 0 := by
  constructor
  · rintro ⟨v,hn,hv⟩
    exact compat (first t s E ht v hn hv) hv (wEq t s E) (dot0 v)
  · intro h
    refine ⟨W t s E, fun b => ht (congrArg V.l b), ?_⟩
    rw [wEq,h,shift0]

def RealSpectrum (t g : ℝ) : Prop :=
  ∀ E : ℂ, Eig t (I*g) E → ∃ a : ℝ, E = a

theorem params (t g : ℝ) :
    (t : ℂ)^2+(I*g)^2 = ↑(t^2-g^2 : ℝ) ∧
    -((t : ℂ)^2*(I*g)^2) = ↑(t^2*g^2 : ℝ) := by
  push_cast
  rw [mul_pow, I_sq]
  constructor <;> ring

theorem eigen {t g : ℝ} (ht : 0 < t) (E : ℂ) :
    Eig t (I*g) E ↔ F (↑(t^2-g^2 : ℝ)) (↑(t^2*g^2 : ℝ)) (E^2) = 0 := by
  rw [eig_iff (Complex.ofReal_ne_zero.mpr ht.ne'), (params t g).1, (params t g).2]

end Bond
end

noncomputable section
namespace Bond
open Complex

def Three (t s E : ℂ) : Prop :=
  ∃ v w u, v ≠ zero ∧ T t s E v = zero ∧ T t s E w = v ∧ T t s E u = w
def Four (t s E : ℂ) : Prop :=
  ∃ v w u r, v ≠ zero ∧ T t s E v = zero ∧ T t s E w = v ∧ T t s E u = w ∧ T t s E r = u
def Five (t s E : ℂ) : Prop :=
  ∃ v w u r q, v ≠ zero ∧ T t s E v = zero ∧ T t s E w = v ∧ T t s E u = w ∧
    T t s E r = u ∧ T t s E q = r

theorem obstruction {t s E : ℂ} (ht : t ≠ 0) (h : Three t s E) :
    F (t^2+s^2) (-(t^2*s^2)) (E^2) = 0 ∧ f1 (t^2+s^2) (-(t^2*s^2)) E = 0 ∧
    f2 (t^2+s^2) (-(t^2*s^2)) E = 0 := by
  obtain ⟨v,w,u,hn,hv,hw,hu⟩ := h
  have ha := first t s E ht v hn hv
  have h0 := compat ha hv (wEq t s E) (dot0 v)
  have a := wEq t s E
  rw [h0,shift0] at a
  have h1 := compat ha hv (uEq t s E) (by rw [← hw, ← symmT, a, dot0])
  have b := uEq t s E
  rw [h1,shift0] at b
  exact ⟨h0,h1, compat ha hv (jEq t s E) (by
    rw [← hw, ← symmT, b, ← hu, ← symmT, a, dot0])⟩

theorem noTriple {d p : ℝ} (hp : 0 ≤ p) (E : ℂ)
    (h : F (d : ℂ) (p : ℂ) (E^2) = 0)
    (b : f1 d p E = 0) (c : f2 d p E = 0) : E = 0 := by
  by_contra ne
  unfold f1 at b
  have b' := (mul_eq_zero.mp b).resolve_left (mul_ne_zero (by norm_num) ne)
  unfold f2 at c
  have a : 3*E^2-(4+d) = 0 := by
    apply (mul_eq_zero.mp (show 4*E^2*(3*E^2-(4+d)) = 0 by
      linear_combination c - b')).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ne)
  let z := (4+d)/3
  have hz : E^2 = (z : ℂ) := by
    unfold z
    push_cast
    linear_combination a / 3
  have bb : 3*z^2-2*(4+d)*z+(4+2*d-p) = 0 := by
    rw [show E^4 = (E^2)^2 by ring,hz] at b'
    exact_mod_cast b'
  rw [hz] at h
  unfold F at h
  have hh : z*(z-2)^2-d*(z-1)^2-p*z = 0 := by exact_mod_cast h
  have aa : 3*z-(4+d) = 0 := by unfold z; ring
  have dd : z^3-d = 0 := by linear_combination hh - z*bb + z^2*aa
  have lo : -2 ≤ z := by nlinarith [sq_nonneg z, show 3*z^2 = 4+2*d-p by linear_combination 2*z*aa - bb]
  nlinarith [mul_nonneg (show 0 ≤ z+2 by linarith) (sq_nonneg (z-1))]

def K (t s : ℂ) : V := ⟨-3-t^2,s,1,0,0,0⟩
def L (s : ℂ) : V := ⟨s,1,0,0,0,0⟩

theorem kEq (t s : ℂ) : T t s 0 (K t s) = J t s 0 := by
  apply V.ext <;> simp only [K,T,J,U,W] <;> ring

theorem lEq (t s : ℂ) : T t s 0 (L s) = shift (K t s) (-(4+(t^2+s^2))) := by
  apply V.ext <;> simp only [L,K,T,shift] <;> ring

theorem exactFour {t s : ℂ} (ht : t ≠ 0) (d : t^2+s^2 = 0) (p : -(t^2*s^2) = 4) :
    Four t s 0 ∧ ¬ Five t s 0 := by
  have a := wEq t s 0
  have b := uEq t s 0
  have c := jEq t s 0
  rw [d,p] at a b c
  norm_num [F,f1,f2] at a b c
  refine ⟨⟨W t s 0,U t s 0,J t s 0,K t s,fun h => ht (congrArg V.l h),
    a,b,c,kEq t s⟩, ?_⟩
  rintro ⟨v,w,u,r,q,hn,hv,hw,hu,hr,hq⟩
  have e := compat (first t s 0 ht v hn hv) hv (lEq t s) (by
    rw [← hw, ← symmT, kEq, ← hu, ← symmT, c, ← hr, ← symmT, b, ← hq, ← symmT, a, dot0])
  norm_num [d] at e

theorem higher {t g : ℝ} (ht : 0 < t) (E : ℂ) :
    (Three t (I*g) E ↔ E = 0 ∧ t^2 = 2 ∧ g^2 = 2) ∧
    (Three t (I*g) E → Four t (I*g) E ∧ ¬ Five t (I*g) E) := by
  have nt := Complex.ofReal_ne_zero.mpr ht.ne'
  have only : Three t (I*g) E → E = 0 ∧ t^2 = 2 ∧ g^2 = 2 := by
    intro h
    obtain ⟨a,b,c⟩ := obstruction nt h
    rw [(params t g).1,(params t g).2] at a b c
    have he := noTriple (by positivity) E a b c
    subst E
    simp [F] at a
    norm_num [f2,a] at c
    have hd : t^2 = g^2 := by exact_mod_cast (sub_eq_zero.mp a).symm
    have hp : 4+2*(t^2-g^2)-t^2*g^2 = 0 := by
      exact_mod_cast c
    have h2 : g^2 = 2 := by rw [hd] at hp; nlinarith [sq_nonneg g]
    exact ⟨rfl,hd.trans h2,h2⟩
  have full : E = 0 ∧ t^2 = 2 ∧ g^2 = 2 → Four t (I*g) E ∧ ¬ Five t (I*g) E := by
    rintro ⟨rfl,a,b⟩
    apply exactFour nt
    · rw [(params t g).1,a,b]; norm_num
    · rw [(params t g).2,a,b]; norm_num
  refine ⟨⟨only,?_⟩,fun h => full (only h)⟩
  intro h
  obtain ⟨v,w,u,r,hn,hv,hw,hu,_⟩ := (full h).1
  exact ⟨v,w,u,hn,hv,hw,hu⟩
end Bond
end

noncomputable section
namespace Bond
open Complex

def Good (d p : ℝ) :=
  ∀ z : ℂ, F (d : ℂ) (p : ℂ) z = 0 → ∃ a : ℝ, 0 ≤ a ∧ z = a

theorem sqRoot (x : ℂ) : ∃ w : ℂ, w^2 = x :=
  ⟨_, Complex.cpow_nat_inv_pow x (by decide : (2 : ℕ) ≠ 0)⟩

theorem reduction {t g : ℝ} (ht : 0 < t) :
    RealSpectrum t g ↔ Good (t^2-g^2) (t^2*g^2) := by
  constructor
  · intro h z hz
    obtain ⟨w,rfl⟩ := sqRoot z
    obtain ⟨a,rfl⟩ := h w ((eigen ht w).mpr hz)
    exact ⟨a^2,sq_nonneg _,by push_cast; rfl⟩
  · intro h E e
    obtain ⟨a,ha,eq⟩ := h _ ((eigen ht E).mp e)
    have b : E^2 = (↑(Real.sqrt a) : ℂ)^2 := by
      rw [eq,← Complex.ofReal_pow,Real.sq_sqrt ha]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with h'|h'
    · exact ⟨_,h'⟩
    · exact ⟨-Real.sqrt a,by rw [h',Complex.ofReal_neg]⟩

theorem realRoot {d p z : ℝ} (h : Good d p) (hz : F d p z = 0) : 0 ≤ z := by
  obtain ⟨a,ha,e⟩ := h z (by unfold F at *; exact_mod_cast hz)
  exact (Complex.ofReal_injective e).symm ▸ ha

theorem necessary {d p : ℝ} (hp : 0 ≤ p) (h : Good d p) : 0 ≤ d := by
  by_contra! hd
  let z := d-p-5
  have hz : z < 0 := by unfold z; linarith
  have neg : F d p z ≤ 0 := by
    have he : F d p z = -(p+5)*(z-1)^2 - 2*z^2 + 3*z - p*z := by
      unfold F z; ring
    rw [he]
    nlinarith [mul_nonneg hp (sq_nonneg (z-1)),show z ≤ -p by unfold z; linarith,
      mul_nonneg (show 0 ≤ -z by linarith) (show 0 ≤ -z-p by unfold z; linarith)]
  have pos : 0 < F d p 0 := by simpa [F] using hd
  obtain ⟨w,hw,e⟩ := intermediate_value_Icc hz.le
    (show ContinuousOn (F d p) (Set.Icc z 0) by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F d p z) (F d p 0) from ⟨neg,pos.le⟩)
  rw [le_antisymm hw.2 (realRoot h e)] at e
  exact pos.ne' e

theorem bigRoot {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    ∃ r : ℝ, 2 < r ∧ d < r ∧ F d p r = 0 := by
  let z := d+p+5
  have hz : 2 ≤ z := by unfold z; linarith
  have neg : F d p 2 < 0 := by unfold F; linarith
  have pos : 0 ≤ F d p z := by
    have he : F d p z = p*((z-1)^2-z)+3*z^2-7*z+5 := by unfold F z; ring
    rw [he]
    have h5 : 5 ≤ z := by unfold z; linarith
    nlinarith [mul_nonneg hp (show 0 ≤ (z-1)^2-z by nlinarith)]
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc hz
    (show ContinuousOn (F d p) (Set.Icc 2 z) by unfold F; fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (F d p 2) (F d p z) from ⟨neg.le,pos⟩)
  have hr' : 2 < r := lt_of_le_of_ne hr.1 (by intro eq; rw [← eq] at e; exact neg.ne e)
  refine ⟨r,hr',?_,e⟩
  by_contra! le
  unfold F at e
  nlinarith [mul_le_mul_of_nonneg_right le (sq_nonneg (r-1)),mul_nonneg hp
    (show 0 ≤ r by linarith), mul_pos (show 0 < r by linarith) (show 0 < 2*r-3 by linarith)]

theorem quadratic {a b : ℝ} (ha : a < 4) (hb : 0 < b) :
    (∀ z : ℂ, z^2-a*z+b = 0 → ∃ w : ℝ, 0 ≤ w ∧ z = w) ↔
    ∃ z : ℝ, 0 < z ∧ z < 2 ∧ z^2-a*z+b ≤ 0 := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := sqRoot ((a : ℂ)^2-4*b)
    obtain ⟨w,hw,eq⟩ := h ((s+a)/2) (by linear_combination hs / 4)
    have he : w^2-a*w+b = 0 := by
      have e : (↑w : ℂ)^2-a*w+b = 0 := by rw [← eq]; linear_combination hs / 4
      exact_mod_cast e
    have ap : 0 < a := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hw]
    exact ⟨a/2,by linarith,by linarith,by nlinarith [sq_nonneg (w-a/2)]⟩
  · rintro ⟨z,hz,_,h⟩ w hw
    have ap : 0 < a := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hz.le]
    have hn : 0 ≤ a^2-4*b := by nlinarith [sq_nonneg (2*z-a)]
    let s := Real.sqrt (a^2-4*b)
    have hs : s^2 = a^2-4*b := Real.sq_sqrt hn
    have hc : (s : ℂ)^2 = (a : ℂ)^2-4*b := by exact_mod_cast hs
    have eq : (2*w-a)^2 = (s : ℂ)^2 := by linear_combination 4*hw - hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · refine ⟨(a+s)/2,by nlinarith,?_⟩
      push_cast
      linear_combination e / 2
    · refine ⟨(a-s)/2,by nlinarith,?_⟩
      push_cast
      linear_combination e / 2

theorem witness {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    Good d p ↔ ∃ z : ℝ, 0 < z ∧ z < 2 ∧ 0 ≤ F d p z := by
  obtain ⟨r,hr,hrd,e⟩ := bigRoot hd hp
  let a := 4+d-r
  let b := 4+2*d-p-r*a
  have rb : r*b = d := by unfold b a; unfold F at e; linear_combination e
  have hb : 0 < b := pos_of_mul_pos_right (rb.symm ▸ hd : 0 < r*b) (by linarith)
  have fact (z : ℝ) : F d p z = (z-r)*(z^2-a*z+b) := by
    unfold F b a; unfold F at e; linear_combination e
  have fc (z : ℂ) : F (d : ℂ) (p : ℂ) z = (z-r)*(z^2-a*z+b) := by
    have ee : F (d : ℂ) (p : ℂ) r = 0 := by unfold F; unfold F at e; exact_mod_cast e
    unfold F b a; unfold F at ee; push_cast; linear_combination ee
  have eq := quadratic (show a < 4 by unfold a; linarith) hb
  constructor
  · intro h
    obtain ⟨z,hz,h2,hn⟩ := eq.mp (fun w hw => h w (by rw [fc,hw,mul_zero]))
    exact ⟨z,hz,h2, by rw [fact]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hn⟩
  · rintro ⟨z,hz,h2,hn⟩ w hw
    rw [fact] at hn
    rw [fc] at hw
    rcases mul_eq_zero.mp hw with e'|e'
    · exact ⟨r,by linarith,sub_eq_zero.mp e'⟩
    · apply eq.mpr _ w e'
      refine ⟨z,hz,h2,?_⟩
      apply le_of_not_gt
      intro pos
      exact (not_le.mpr (mul_neg_of_neg_of_pos (show z-r < 0 by linarith) pos)) hn

theorem diagonal {x : ℝ} (hx : 0 < x) : Good 0 (x*x) ↔ x ≤ 2 := by
  constructor
  · intro h
    have e := realRoot h (show F 0 (x*x) (2-x) = 0 by unfold F; ring)
    linarith
  · intro h z hz
    have eq : z * (z-(2-x)) * (z-(2+x)) = 0 := by
      unfold F at hz
      push_cast at hz
      linear_combination hz
    rcases mul_eq_zero.mp eq with a|a
    · rcases mul_eq_zero.mp a with b|b
      · exact ⟨0,le_rfl,by simpa using b⟩
      · exact ⟨2-x,by linarith,by push_cast; exact sub_eq_zero.mp b⟩
    · exact ⟨2+x,by linarith,by push_cast; exact sub_eq_zero.mp a⟩

def Region (x y : ℝ) : Prop :=
  (x = y ∧ x ≤ 2) ∨ (y < x ∧ ∃ z : ℝ, 0 < z ∧ z < 2 ∧ 0 ≤ F (x-y) (x*y) z)

theorem domain {t g : ℝ} (ht : 0 < t) :
    RealSpectrum t g ↔ Region (t^2) (g^2) := by
  rw [reduction ht]
  have hp : 0 ≤ t^2*g^2 := by positivity
  have hx : 0 < t^2 := by positivity
  unfold Region
  rcases lt_trichotomy (g^2) (t^2) with h|h|h
  · rw [witness (sub_pos.mpr h) hp]
    simp [h,h.ne']
  · rw [h, sub_self, diagonal hx]
    simp
  · have bad : ¬ Good (t^2-g^2) (t^2*g^2) := fun a => (not_le.mpr h) (sub_nonneg.mp (necessary hp a))
    simp [bad,h.ne,not_lt.mpr h.le]
end Bond
end
noncomputable section
namespace Bond

def disc (A B d : ℝ) := A^2*B^2-4*B^3-4*A^3*d-27*d^2+18*A*B*d
def test (x y : ℝ) :=
  let d := x-y
  let B := 4+2*d-x*y
  0 ≤ d ∧ 0 ≤ B ∧ 0 ≤ disc (4+d) B d

theorem discFactor (r a b : ℝ) :
    disc (r+a) (b+r*a) (r*b) = (a^2-4*b)*(r^2-a*r+b)^2 := by
  unfold disc
  ring

theorem checkInterior {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ z : ℝ, 0 < z ∧ z < 2 ∧ 0 ≤ F d p z) ↔
      0 ≤ 4+2*d-p ∧ 0 ≤ disc (4+d) (4+2*d-p) d := by
  obtain ⟨r,hr,hrd,e⟩ := bigRoot hd hp
  let a := 4+d-r
  let b := 4+2*d-p-r*a
  have rb : r*b = d := by unfold b a; unfold F at e; linear_combination e
  have hb : 0 < b := pos_of_mul_pos_right (rb.symm ▸ hd : 0 < r*b) (by linarith)
  have hb1 : b < 1 := by nlinarith
  have ha : a < 4 := by unfold a; linarith
  have fact (z : ℝ) : F d p z = (z-r)*(z^2-a*z+b) := by
    unfold F b a; unfold F at e; linear_combination e
  have q2 : 0 < 2^2-a*2+b := by
    have h : F d p 2 < 0 := by unfold F; linarith
    rw [fact] at h
    apply lt_of_not_ge
    intro bad
    exact (not_le.mpr h) (mul_nonneg_of_nonpos_of_nonpos (by linarith) bad)
  have qr : 0 < r^2-a*r+b := by
    nlinarith [mul_pos (show 0 < r-2 by linarith) (show 0 < r+2-a by linarith)]
  have qa : 4+d = r+a := by unfold a; ring
  have qb : 4+2*d-p = b+r*a := by unfold b; ring
  have discEq : disc (4+d) (4+2*d-p) d = (a^2-4*b)*(r^2-a*r+b)^2 := by
    rw [qa,qb,← rb,discFactor]
  rw [discEq,qb]
  constructor
  · rintro ⟨z,hz,h2,hn⟩
    rw [fact] at hn
    have q : z^2-a*z+b ≤ 0 := by
      apply le_of_not_gt
      intro pos
      exact (not_le.mpr (mul_neg_of_neg_of_pos (show z-r < 0 by linarith) pos)) hn
    have ap : 0 < a := by
      apply lt_of_not_ge
      intro bad
      nlinarith [mul_nonpos_of_nonpos_of_nonneg bad hz.le]
    exact ⟨by positivity,mul_nonneg (by nlinarith [sq_nonneg (2*z-a)]) (sq_nonneg _)⟩
  · rintro ⟨hB,hD⟩
    have dis : 0 ≤ a^2-4*b := nonneg_of_mul_nonneg_left hD (sq_pos_of_pos qr)
    have ap : 0 < a := by
      apply lt_of_not_ge
      intro bad
      have h1 : -1 < a := by
        apply lt_of_not_ge
        intro neg
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r-2 by linarith)
          (show a+1 ≤ 0 by linarith)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r-2 by linarith) bad,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a+1 by linarith) bad]
    refine ⟨a/2,by linarith,by linarith,?_⟩
    rw [fact]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)

theorem regionTest {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Region x y ↔ test x y := by
  unfold Region test
  dsimp only
  rcases lt_trichotomy y x with h|h|h
  · rw [checkInterior (sub_pos.mpr h) (mul_nonneg hx.le hy)]
    simp [h,h.ne',sub_nonneg.mpr h.le]
  · subst y
    simp only [sub_self,le_refl, true_and, lt_self_iff_false,false_and,or_false]
    constructor
    · intro a
      refine ⟨by nlinarith,?_⟩
      unfold disc
      have n : 0 ≤ 4*(4-x*x)^2*x^2 := by positivity
      linear_combination n
    · rintro ⟨a,_⟩
      nlinarith
  · simp [h.ne,not_lt.mpr h.le,not_le.mpr (sub_neg.mpr h)]

theorem spectralTest {t g : ℝ} (ht : 0 < t) :
    RealSpectrum t g ↔ test (t^2) (g^2) :=
  (domain ht).trans (regionTest (by positivity) (sq_nonneg g))
end Bond
end
noncomputable section
namespace Bond

def cut : ℝ := 1 + Real.sqrt 2 / 2

lemma cutData : 3/2 < cut ∧ cut < 2 ∧ (1-cut)^2 = cut*(2-cut) := by
  unfold cut
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have p := Real.sqrt_nonneg 2
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma anchor (x y : ℝ) : F (x-y) (x*y) (2-cut) = (2-cut)*(cut-x)*(cut+y) := by
  unfold F
  linear_combination (y-x)*cutData.2.2

theorem low {x y : ℝ} (hx : x ≤ cut) (hy : 0 ≤ y) (h : y ≤ x) : Region x y := by
  obtain ⟨a,b,_⟩ := cutData
  rcases h.eq_or_lt with e|e
  · exact Or.inl ⟨e.symm,by linarith⟩
  refine Or.inr ⟨e,2-cut,by linarith,by linarith,?_⟩
  rw [anchor]
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

lemma tangent {c u D : ℝ} (hu : u = 2-c) (hd : (2*c+D)*u^2 = D)
    (hp : F D (c*(c-D)) u = 0) (hn : 0 < u) (z : ℝ) :
    F D (c*(c-D)) z = (z-u)^2*(z-(2*c+D)) := by
  apply mul_left_cancel₀ hn.ne'
  unfold F at *
  linear_combination z*hp + (u-z)*hd + 2*u*z*(z-u)*hu

theorem gap {x : ℝ} (hx : cut < x) : ∃ y, 0 < y ∧ y < x ∧ ¬ Region x y := by
  obtain ⟨a,b,_⟩ := cutData
  let u := 2-cut
  have hu : 0 < u := by unfold u; linarith
  have hs : u < 1/2 := by unfold u; linarith
  have c : 0 < cut := by linarith
  let D := 2*cut*u^2/(1-u^2)
  have small : u^2 < 1/4 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1/2+u by linarith)]
  have den : 0 < 1-u^2 := sub_pos.mpr (small.trans (by norm_num))
  have dp : 0 < D := by unfold D; positivity
  have dc : D < cut := by
    apply (div_lt_iff₀ den).mpr
    have hh : 3*u^2 < 1 := (mul_lt_mul_of_pos_left small (show (0:ℝ) < 3 by norm_num)).trans (by norm_num)
    linear_combination mul_pos c (sub_pos.mpr hh)
  have hd : (2*cut+D)*u^2 = D := by
    have eq : D*(1-u^2) = 2*cut*u^2 := div_mul_cancel₀ _ den.ne'
    linear_combination -eq
  have hp : F D (cut*(cut-D)) u = 0 := by
    have eq := anchor cut (cut-D)
    rw [show cut-(cut-D) = D by ring,sub_self,mul_zero,zero_mul] at eq
    exact eq
  refine ⟨x-D,by linarith,by linarith,?_⟩
  rintro (⟨he,_⟩|⟨_,z,hz,h2,hf⟩)
  · linarith
  · have le : F D (cut*(cut-D)) z ≤ 0 := by
      rw [tangent (show u = 2-cut from rfl) hd hp hu]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have gt := mul_pos (mul_pos (sub_pos.mpr hx) (show 0 < x+cut-D by linarith)) hz
    unfold F at le hf
    linarith only [le,hf,gt]

lemma bound {x y : ℝ} (h : Region x y) : y ≤ x :=
  h.elim (fun a => a.1.ge) (fun a => a.1.le)

lemma slope {x y z : ℝ} (lt : y < x) (h : 0 ≤ F (x-y) (x*y) z)
    {b : ℝ} (hb : b < y) (bad : ¬ Region x b) : 0 < z → z < 2 → 0 < (z-1)^2-x*z := by
  intro hz h2
  have neg : F (x-b) (x*b) z < 0 := lt_of_not_ge (fun h' =>
    bad (Or.inr ⟨by linarith,z,hz,h2,h'⟩))
  by_contra! nope
  have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.le) nope
  unfold F at neg h
  linarith only [neg,h,e]

lemma afterGap {x b y : ℝ} (hb : b < y) (bad : ¬ Region x b) (hy : Region x y)
    (lt : y < x) : x < 2 ∧ ∀ w, y ≤ w → w ≤ x → Region x w := by
  obtain ⟨z,hz,h2,h⟩ := (hy.resolve_left (fun a => lt.ne' a.1)).2
  have sp := slope lt h hb bad hz h2
  have up (w : ℝ) (hw : y ≤ w) : 0 ≤ F (x-w) (x*w) z := by
    have e := mul_nonneg (sub_nonneg.mpr hw) sp.le
    unfold F at h ⊢
    linarith only [h,e]
  have sm : x < 2 := by
    have e := up x lt.le
    unfold F at e
    by_contra! big
    have a : (z-2)^2 < x^2 := by nlinarith [mul_pos hz (show 0 < 4-z by linarith)]
    nlinarith [mul_lt_mul_of_pos_left a hz]
  refine ⟨sm,?_⟩
  intro w hw le
  rcases le.eq_or_lt with e|e
  · exact Or.inl ⟨e.symm,sm.le⟩
  · exact Or.inr ⟨e,z,hz,h2,up w hw⟩

theorem start {x : ℝ} (hx : 0 < x) : Region x 0 :=
  Or.inr ⟨hx,1,by norm_num,by norm_num,by norm_num [F]⟩

def Restores (x : ℝ) : Prop :=
  ∃ b y, 0 < b ∧ b < y ∧ ¬ Region x b ∧ Region x y

def Reenters (x : ℝ) : Prop :=
  ∃ b y, 0 < b ∧ b < y ∧ y < x ∧ ¬ Region x b ∧ Region x y

theorem recovery (x : ℝ) : Restores x ↔ cut < x ∧ x ≤ 2 := by
  constructor
  · rintro ⟨b,y,hb,by',bad,h⟩
    refine ⟨lt_of_not_ge (fun le => bad (low le hb.le (by linarith [bound h]))),?_⟩
    rcases (bound h).eq_or_lt with e|e
    · exact (h.resolve_right (fun a => a.1.ne e)).2
    · exact (afterGap by' bad h e).1.le
  · rintro ⟨a,c⟩
    obtain ⟨b,hb,lt,bad⟩ := gap a
    exact ⟨b,x,hb,lt,bad,Or.inl ⟨rfl,c⟩⟩

theorem reentry (x : ℝ) : Reenters x ↔ cut < x ∧ x < 2 := by
  constructor
  · rintro ⟨b,y,hb,by',lt,bad,h⟩
    exact ⟨lt_of_not_ge (fun le => bad (low le hb.le (by linarith))),
      (afterGap by' bad h lt).1⟩
  · rintro ⟨a,c⟩
    obtain ⟨b,hb,lt,bad⟩ := gap a
    let z := (2-x)/2
    have hz : 0 < z := by unfold z; linarith
    have h1 : z < 1 := by unfold z; linarith
    have hz2 : x^2 < (z-2)^2 := by unfold z; nlinarith
    let d := min ((x-b)/2) (z*((z-2)^2-x^2)/2)
    have dp : 0 < d := lt_min (by linarith) (by exact half_pos (mul_pos hz (sub_pos.mpr hz2)))
    have d1 : d ≤ (x-b)/2 := min_le_left _ _
    have d2 : d ≤ z*((z-2)^2-x^2)/2 := min_le_right _ _
    refine ⟨b,x-d,hb,by linarith,by linarith,bad,Or.inr ⟨by linarith,z,hz,by linarith,?_⟩⟩
    have e := mul_le_mul_of_nonneg_left (show (z-1)^2 ≤ 1 by nlinarith) dp.le
    have f := mul_pos (mul_pos (show 0 < x by linarith) dp) hz
    unfold F
    linarith only [d2,e,f,dp]

theorem singleGap {x b y w : ℝ} (by' : b < y) (yw : y < w) (lt : w ≤ x)
    (hb : ¬ Region x b) (hw : ¬ Region x w) : ¬ Region x y :=
  fun hy => hw ((afterGap by' hb hy (yw.trans_le lt)).2 w yw.le lt)

theorem bondMonotone {x y w : ℝ} (hy : 0 ≤ y) (le : y ≤ w) (wx : w ≤ x)
    (h : Region x y) : Region w y := by
  rcases h with ⟨e,hx⟩|⟨_,z,hz,h2,hf⟩
  · exact Or.inl ⟨by linarith,by linarith⟩
  have dec := mul_nonneg (sub_nonneg.mpr wx) (show 0 ≤ (z-1)^2+y*z by positivity)
  have hn : 0 ≤ F (w-y) (w*y) z := by unfold F at hf ⊢; linarith only [hf,dec]
  rcases le.eq_or_lt with eq|lt
  · refine Or.inl ⟨eq.symm,?_⟩
    subst y
    by_contra! gt
    have a : (z-2)^2 < w^2 := by nlinarith [mul_pos hz (show 0 < 4-z by linarith)]
    unfold F at hn
    nlinarith [mul_lt_mul_of_pos_left a hz]
  · exact Or.inr ⟨lt,z,hz,h2,hn⟩

end Bond
end

noncomputable section
namespace Bond

lemma compactPart (x a b : ℝ) :
    IsCompact (Set.Icc a b ∩ {y | test x y}) := by
  apply isCompact_Icc.inter_right
  unfold test disc
  change IsClosed ({y : ℝ | 0 ≤ x-y} ∩
    ({y : ℝ | 0 ≤ 4+2*(x-y)-x*y} ∩
    {y : ℝ | 0 ≤ disc (4+(x-y)) (4+2*(x-y)-x*y) (x-y)}))
  unfold disc
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_) <;>
    apply isClosed_le <;> fun_prop

theorem prefixPart {x b : ℝ} (hb : 0 < b) (lt : b < x) (bad : ¬ Region x b) :
    ∃ a, 0 < a ∧ a < b ∧ ∀ y, 0 ≤ y → y ≤ b → (Region x y ↔ y ≤ a) := by
  have hx := hb.trans lt
  let w := min (b/2) (1/x)
  have pos : 0 < w := lt_min (half_pos hb) (by positivity)
  have wb : w < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have e : x*w ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hx).mp (min_le_right _ _)
  have hw : Region x w := Or.inr ⟨wb.trans lt,1,by norm_num,by norm_num,by
    unfold F; linarith⟩
  obtain ⟨a,⟨⟨ha,ab⟩,ta⟩,maxa⟩ := (compactPart x 0 b).exists_isGreatest
    ⟨w,⟨pos.le,wb.le⟩,(regionTest hx pos.le).mp hw⟩
  have ra := (regionTest hx ha).mpr ta
  have al : a < b := lt_of_le_of_ne ab (fun eq => bad (eq ▸ ra))
  have wa : w ≤ a := maxa ⟨⟨pos.le,wb.le⟩,(regionTest hx pos.le).mp hw⟩
  refine ⟨a,pos.trans_le wa,al,?_⟩
  intro y hy yb
  constructor
  · intro ry
    exact maxa ⟨⟨hy,yb⟩,(regionTest hx hy).mp ry⟩
  · intro ya
    rcases ya.eq_or_lt with eq|yl
    · exact eq.symm ▸ ra
    · by_contra bn
      exact singleGap yl al lt.le bn bad ra

theorem twoParts {x : ℝ} (hx : cut < x) (hs : x ≤ 2) :
    ∃ a c, 0 < a ∧ a < c ∧ c ≤ x ∧ (c < x ↔ x < 2) ∧
    ∀ y, 0 ≤ y → (Region x y ↔ y ≤ a ∨ (c ≤ y ∧ y ≤ x)) := by
  have pick : ∃ b w, 0 < b ∧ b < w ∧ w ≤ x ∧ ¬ Region x b ∧ Region x w ∧
      (x < 2 → w < x) := by
    rcases hs.eq_or_lt with eq|lt
    · obtain ⟨b,hb,bl,bad⟩ := gap hx
      exact ⟨b,x,hb,bl,le_rfl,bad,Or.inl ⟨rfl,hs⟩,fun h => (h.ne eq).elim⟩
    · obtain ⟨b,w,hb,bw,wx,bad,rw⟩ := (reentry x).mpr ⟨hx,lt⟩
      exact ⟨b,w,hb,bw,wx.le,bad,rw,fun _ => wx⟩
  obtain ⟨b,w,hb,bw,wx,bad,rw,strict⟩ := pick
  have bx := bw.trans_le wx
  have xp := hb.trans bx
  obtain ⟨a,ap,ab,left⟩ := prefixPart hb bx bad
  have wp := hb.trans bw
  obtain ⟨c,⟨⟨bc,cx⟩,tc⟩,minc⟩ := (compactPart x b x).exists_isLeast
    ⟨w,⟨bw.le,wx⟩,(regionTest xp wp.le).mp rw⟩
  have rc := (regionTest xp (hb.le.trans bc)).mpr tc
  have bl := lt_of_le_of_ne bc (fun eq => bad (eq.symm ▸ rc))
  have cw : c ≤ w := minc ⟨⟨bw.le,wx⟩,(regionTest xp wp.le).mp rw⟩
  refine ⟨a,c,ap,ab.trans bl,cx,
    ⟨fun h => (afterGap bl bad rc h).1,fun h => cw.trans_lt (strict h)⟩,?_⟩
  intro y hy
  constructor
  · intro ry
    rcases le_total y b with le|le
    · exact Or.inl ((left y hy le).mp ry)
    · exact Or.inr ⟨minc ⟨⟨le,bound ry⟩,(regionTest xp hy).mp ry⟩,bound ry⟩
  · rintro (ya|⟨cy,yx⟩)
    · exact (left y hy (ya.trans ab.le)).mpr ya
    · rcases cy.eq_or_lt with eq|yl
      · exact eq ▸ rc
      · exact (afterGap bl bad rc (yl.trans_le yx)).2 y cy yx

theorem onePart {x : ℝ} (hx : 2 < x) :
    ∃ a, 0 < a ∧ a < x ∧ ∀ y, 0 ≤ y → (Region x y ↔ y ≤ a) := by
  obtain ⟨b,hb,bx,bad⟩ := gap (cutData.2.1.trans hx)
  obtain ⟨a,ap,ab,left⟩ := prefixPart hb bx bad
  refine ⟨a,ap,ab.trans bx,?_⟩
  intro y hy
  rcases le_or_gt y b with le|gt
  · exact left y hy le
  constructor
  · intro h
    have e := (recovery x).mp ⟨b,y,hb,gt,bad,h⟩
    exact ((not_le.mpr hx) e.2).elim
  · intro h
    linarith

end Bond
#print axioms Bond.spectralTest
#print axioms Bond.domain
#print axioms Bond.higher
#print axioms Bond.low
#print axioms Bond.bound
#print axioms Bond.twoParts
#print axioms Bond.onePart
#print axioms Bond.reentry
#print axioms Bond.recovery
#print axioms Bond.bondMonotone
end
