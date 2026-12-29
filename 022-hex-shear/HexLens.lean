import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

noncomputable section
namespace Hex

def T (h : ℝ) := h^2-1
def R (g h : ℝ) := T h - g*h
def B (g h : ℝ) := 1+g^2-g*h
def J (g h : ℝ) := 2*B g h*(h*T h-g*(2*h^2+1))-3*g*T h*R g h
def P (a g h : ℝ) := a^6*(T h*B g h)^3-g*R g h^2
def L (a g : ℝ) := 27*a^6*(1+g)^3
def Plus (a g h : ℝ) := 1 < h ∧ h < 2 ∧ 0 < R g h ∧ P a g h = 0
def Minus (a g h : ℝ) := -2 < h ∧ h < -1 ∧ P a g h = 0
def Good (a g h : ℝ) := Minus a g h ∨ Plus a g h

lemma bp {g h : ℝ} (hg : 0 < g) (g1 : g < 1) (h2 : h ≤ 2) : 0 < B g h := by
  unfold B
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr g1.ne)]

lemma tp {h : ℝ} (h1 : 1 < h) : 0 < T h := by unfold T; nlinarith
lemma tn {h : ℝ} (h1 : h < -1) : 0 < T h := by unfold T; nlinarith
lemma rn {g h : ℝ} (hg : 0 < g) (h1 : h < -1) : 0 < R g h :=
  sub_pos.mpr ((mul_neg_of_pos_of_neg hg (by linarith : h < 0)).trans (tn h1))

lemma rmono {g x y : ℝ} (g1 : g < 1) (hx : 1 < x) (h : x < y) : R g x < R g y := by
  unfold R T
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < y+x-g by linarith)]

lemma cubeRoot {v : ℝ} (hv : 0 < v) : ∃ x : ℝ, 0 < x ∧ x^3 = v := by
  have h : v ∈ (fun t : ℝ => t^3) '' Set.Icc 0 (v+1) := by
    apply intermediate_value_Icc (by positivity) (by fun_prop)
    exact ⟨by simpa using hv.le, by nlinarith [pow_pos hv 3]⟩
  obtain ⟨x,hx,he⟩ := h
  change x^3 = v at he
  exact ⟨x, hx.1.lt_of_ne (by rintro rfl; norm_num at he; linarith),he⟩

lemma cube_lt {x y : ℝ} (h : x^3 < y^3) : x < y := by
  by_contra! k
  have d := mul_nonneg (sub_nonneg.mpr k) (show 0 ≤ x^2+x*y+y^2 by
    nlinarith [sq_nonneg (x+y)])
  linarith

lemma cube_eq {x y : ℝ} (h : x^3 = y^3) : x = y := by
  rcases lt_trichotomy x y with l|e|r
  · exfalso
    have := mul_pos (sub_pos.mpr l) (show 0 < x^2+x*y+y^2 by
      nlinarith [sq_nonneg (x+y), sq_pos_of_ne_zero (sub_ne_zero.mpr l.ne)])
    linarith
  · exact e
  · exfalso
    have := mul_pos (sub_pos.mpr r) (show 0 < x^2+x*y+y^2 by
      nlinarith [sq_nonneg (x+y), sq_pos_of_ne_zero (sub_ne_zero.mpr r.ne)])
    linarith

end Hex
end


/-! A stationary point on the upper radial side lies below the axial threshold. -/
noncomputable section
namespace Hex

private lemma certificate {x : ℝ} (hx : 1 < x) :
    0 < 16*x^9-564*x^6+1080*x^5-330*x^3-180*x^2-22 := by
  let y := x-1
  have hy : 0 < y := sub_pos.mpr hx
  have he : 16*x^9-564*x^6+1080*x^5-330*x^3-180*x^2-22 =
      16*y^9+144*y^8+36*y^3*(4*y^2-1)^2+522*y^2*(y^2-1)^2+
        258*y^6+498*y^3+1224*y^2+810*y := by
    dsimp [y]
    ring
  rw [he]
  positivity

private lemma height {v g x : ℝ} (hg : 0 < g) (hv : 2 ≤ v) (he : v = 2*x^3)
    (hd : v-2 ≤ 5*g*v) :
    (v+1)*(1-g/2-g^2*v/3) < 3*(1+g)*x^2 := by
  rcases hv.eq_or_lt with eq|lt
  · subst v
    have hx : x = 1 := cube_eq (by linarith)
    rw [hx]
    nlinarith
  have hx : 1 < x := cube_lt (by linarith)
  have vp : 0 < v := by linarith
  let d := (v-2)/(5*v)
  have dp : 0 < d := div_pos (by linarith) (by positivity)
  have dg : d ≤ g := (div_le_iff₀ (by positivity : 0 < 5*v)).mpr (by linarith)
  have gap : (v+1)*(1-d/2-d^2*v/3) < 3*(1+d)*x^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 150*v by positivity)
    have iden : 150*v*(3*(1+d)*x^2) - 150*v*((v+1)*(1-d/2-d^2*v/3)) =
        16*x^9-564*x^6+1080*x^5-330*x^3-180*x^2-22 := by
      dsimp [d]
      rw [he]
      have xp : 0 < x := by linarith
      field_simp
      ring
    linarith only [iden, certificate hx]
  have le : 1-g/2-g^2*v/3 ≤ 1-d/2-d^2*v/3 := by
    linarith only [dg, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le dg 2) vp.le]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity))
    (lt_of_lt_of_le gap (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)))

private lemma vbound {v h g : ℝ} (hg : 0 < g) (h1 : 1 < h) (h2 : h ≤ 2)
    (hv : 2 ≤ v) (he : R g h = g*v) (hj : J g h ≤ 0) : v-2 ≤ 5*g*v := by
  have vp : 0 < v := by linarith
  have hp : 0 < h := by linarith
  by_cases big : 1/5 ≤ g
  · nlinarith
  have b : 3/5 < B g h := by unfold B; nlinarith
  have bp' : 0 < B g h := by linarith
  have t : 2*T h ≤ 3*h := by unfold T; nlinarith
  have u : h-1 ≤ g*v := by
    apply le_of_mul_le_mul_left _ (show 0 < h+1 by positivity)
    unfold R T at he
    linarith only [he, mul_le_mul_of_nonneg_left (show h ≤ v*h by nlinarith) hg.le]
  have e : J g h = g*(2*B g h*(h*(v-2)-(h-1)^2)-3*g*T h*v) := by
    unfold J
    rw [he]
    unfold R at he
    linear_combination 2*B g h*h * he
  have d : 2*B g h*(h*(v-2)-(h-1)^2) ≤ 3*g*T h*v := by
    rw [e] at hj
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hj hg)
  have s : (h-1)^2 ≤ h*(g*v) := by
    nlinarith only [mul_le_mul (show h-1 ≤ h by linarith) u (by linarith) hp.le]
  have w : 3*T h ≤ 8*B g h*h := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*B g h*h by positivity)
  linarith only [d, mul_le_mul_of_nonneg_left s bp'.le,
    mul_le_mul_of_nonneg_right w (mul_pos hg vp).le]

lemma jlow {g h : ℝ} (hg : 0 < g) (g1 : g < 1) (h1 : 1 < h) (h2 : h ≤ 2)
    (hr : 0 < R g h) (hv : R g h ≤ 2*g) : J g h < 0 := by
  have hp : 0 < h := by linarith
  have d : h*T h-g*(2*h^2+1) ≤ 0 := by
    unfold R at hv
    linarith only [mul_le_mul_of_nonneg_left hv hp.le, mul_nonneg hg.le (sq_nonneg (h-1))]
  exact sub_neg.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (by have := bp hg g1 h2; positivity) d)
    (by have := tp h1; positivity))

lemma jhigh {a g h : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1)
    (hl : L a g ≤ 4) (ph : Plus a g h) (hv' : 2*g ≤ R g h) : 0 < J g h := by
  obtain ⟨h1,h2,hr,pr⟩ := ph
  by_contra! hj
  let v := R g h / g
  have he : R g h = g*v := (mul_div_cancel₀ _ hg.ne').symm
  have hv : 2 ≤ v := by apply le_of_mul_le_mul_left _ hg; linarith
  have vp : 0 < v := by linarith
  obtain ⟨x,xp,xe⟩ := cubeRoot (show 0 < v/2 by positivity)
  have ve : v = 2*x^3 := by linarith
  have lower : g*(v+1) ≤ 3*(h-1) := by
    unfold R T at he
    nlinarith
  have upper : 2*(h-g-1) ≤ g*(v-1) := by
    have hh : (h+1)*(h-g-1) = g*(v-1) := by unfold R T at he; linarith
    have hh' : 0 < h-g-1 := pos_of_mul_pos_right (by rw [hh]; exact mul_pos hg (by linarith))
      (show 0 ≤ h+1 by linarith)
    nlinarith
  let N := (v+h)*B g h
  have eq : N = (1-g*h)*v+h-g := by
    dsimp [N,B]
    unfold R T at he
    linear_combination -g * he
  have bd : N ≤ (v+1)*(1-g/2-g^2*v/3) := by
    rw [eq]
    linarith only [upper,mul_le_mul_of_nonneg_right lower (mul_pos hg vp).le]
  have gap := bd.trans_lt (height hg hv ve (vbound hg h1 h2.le hv he hj))
  have np : 0 < N := mul_pos (by linarith) (bp hg g1 h2.le)
  have f : a^6*N^3 = v^2 := by
    have ht : T h = g*(v+h) := by unfold R at he; linarith
    unfold P at pr
    rw [ht,he] at pr
    apply mul_left_cancel₀ (pow_ne_zero 3 hg.ne')
    dsimp [N]
    linear_combination pr
  have t := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ gap np.le (by decide : 3 ≠ 0))
    (pow_pos ha 6)
  unfold L at hl
  rw [f,ve] at t
  linarith only [t,mul_le_mul_of_nonneg_right hl (pow_pos xp 6).le]

end Hex
end


noncomputable section
namespace Hex

def F (g h : ℝ) := (T h * B g h)^3 / (R g h)^2

lemma derivF {g h : ℝ} (hr : 0 < R g h) :
    HasDerivAt (F g) ((T h*B g h)^2 * J g h / R g h^3) h := by
  have dt : HasDerivAt T (2*h) h := by
    convert (((hasDerivAt_id' h).pow 2).sub_const (1:ℝ)) using 1
    norm_num
  have db : HasDerivAt (B g) (-g) h := by
    simpa [B] using (((hasDerivAt_id' h).const_mul g).const_sub (1+g^2))
  have dr : HasDerivAt (R g) (2*h-g) h := by
    simpa [R] using (dt.sub ((hasDerivAt_id' h).const_mul g))
  convert (((dt.mul db).pow 3).div (dr.pow 2) (pow_ne_zero 2 hr.ne')) using 1
  norm_num
  field_simp
  unfold J R T B
  ring

lemma rolle {a g x y : ℝ} (ha : 0 < a) (xy : x < y)
    (px : P a g x = 0) (py : P a g y = 0)
    (dom : ∀ z ∈ Set.Icc x y, 0 < R g z ∧ 0 < T z ∧ 0 < B g z) :
    ∃ z, x < z ∧ z < y ∧ J g z = 0 := by
  have val : ∀ h, P a g h = 0 → 0 < R g h → F g h = g/a^6 := by
    intro h p hr
    rw [F, div_eq_div_iff (by positivity) (by positivity)]
    unfold P at p
    linarith
  have hc : ContinuousOn (F g) (Set.Icc x y) :=
    fun z hz => (derivF (dom z hz).1).continuousAt.continuousWithinAt
  have eq := (val x px (dom x (Set.left_mem_Icc.mpr xy.le)).1).trans
    (val y py (dom y (Set.right_mem_Icc.mpr xy.le)).1).symm
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero xy hc eq
  obtain ⟨r,t,b⟩ := dom z (Set.Ioo_subset_Icc_self hz)
  rw [(derivF r).deriv, div_eq_zero_iff] at hz'
  exact ⟨z,hz.1,hz.2,(mul_eq_zero.mp (hz'.resolve_right
    (pow_ne_zero 3 r.ne'))).resolve_left (by positivity)⟩

lemma plusRolle {a g x y : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1)
    (hx : Plus a g x) (hy : Plus a g y) (xy : x < y) :
    ∃ z, x < z ∧ z < y ∧ J g z = 0 := by
  apply rolle ha xy hx.2.2.2 hy.2.2.2
  rintro z ⟨xz,zy⟩
  refine ⟨?_,tp (hx.1.trans_le xz),bp hg g1 (zy.trans hy.2.1.le)⟩
  rcases xz.eq_or_lt with rfl|l
  · exact hx.2.2.1
  exact hx.2.2.1.trans (rmono g1 hx.1 l)

lemma noTwoMinus {a g x y : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1)
    (hx : Minus a g x) (hy : Minus a g y) (xy : x < y) : False := by
  obtain ⟨z,_,zy,hz⟩ := rolle ha xy hx.2.2 hy.2.2 (by
    rintro z ⟨_,zy⟩
    have l := zy.trans_lt hy.2.1
    exact ⟨rn hg l,tn l,bp hg g1 (by linarith)⟩)
  have l := zy.trans hy.2.1
  have t := tn l
  have r := rn hg l
  have b := bp hg g1 (show z ≤ 2 by linarith)
  have n : z*T z-g*(2*z^2+1) < 0 := sub_neg.mpr
    ((mul_neg_of_neg_of_pos (by linarith) t).trans (by positivity))
  exact (sub_neg.mpr ((mul_neg_of_pos_of_neg (show 0 < 2*B g z by positivity)
    n).trans (show 0 < 3*g*T z*R g z by positivity)) : J g z < 0).ne hz

/- Strict convexity of B/T as a comparison of successive secants. -/
def W (g x : ℝ) := B g x / T x

private lemma secants {g x y z : ℝ} (hg : 0 < g) (g1 : g < 1)
    (hx : 1 < x) (hz : z < 2) (xy : x < y) (yz : y < z) :
    (z-y)*(W g x-W g y) > (y-x)*(W g y-W g z) := by
  have tx := tp hx
  have ty := tp (hx.trans xy)
  have tz := tp ((hx.trans xy).trans yz)
  have b := bp hg g1 (show y ≤ 2 by linarith)
  have xp : 0 < x := by linarith
  have yp := xp.trans xy
  have zp := yp.trans yz
  have a : 0 < y-x := sub_pos.mpr xy
  have c : 0 < z-y := sub_pos.mpr yz
  have d : 0 < z-x := sub_pos.mpr (xy.trans yz)
  have iden :
      (z-y)*(W g x-W g y)-(y-x)*(W g y-W g z) =
      (y-x)*(z-y)*(z-x)*(B g y*(x*y+x*z+y*z+1)+g*T y*(x+z)) /
        (T x*T y*T z) := by
    unfold W
    field_simp
    unfold B T
    ring
  exact sub_pos.mp (iden.symm ▸ (by positivity :
    0 < (y-x)*(z-y)*(z-x)*(B g y*(x*y+x*z+y*z+1)+g*T y*(x+z)) /
        (T x*T y*T z)))

def D (g h : ℝ) := 2*B g h*(h-2*g)-3*g*R g h-6*g*W g h

lemma DJ {g h : ℝ} (hh : 1 < h) : D g h * T h = J g h := by
  have ht := tp hh
  unfold D W
  field_simp
  unfold J T
  ring

lemma middle {g x y z : ℝ} (hg : 0 < g) (g1 : g < 1)
    (hx : 1 < x) (hz : z < 2) (xy : x < y) (yz : y < z)
    (jx : 0 ≤ J g x) (jz : 0 ≤ J g z) : 0 < J g y := by
  rw [← DJ hx] at jx
  rw [← DJ ((hx.trans xy).trans yz)] at jz
  have dx := nonneg_of_mul_nonneg_left jx (tp hx)
  have dz := nonneg_of_mul_nonneg_left jz (tp ((hx.trans xy).trans yz))
  have wt := mul_lt_mul_of_pos_left (secants hg g1 hx hz xy yz) hg
  have prod := mul_pos (mul_pos (mul_pos hg (sub_pos.mpr xy)) (sub_pos.mpr yz))
    (sub_pos.mpr (xy.trans yz))
  rw [← DJ (hx.trans xy)]
  apply mul_pos _ (tp (hx.trans xy))
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr (xy.trans yz).le)
  have left := mul_nonneg (sub_nonneg.mpr yz.le) dx
  have right := mul_nonneg (sub_nonneg.mpr xy.le) dz
  unfold D B R T at left right ⊢
  linarith only [left,right,wt,prod]

end Hex
end


noncomputable section
namespace Hex

lemma size {S : Set ℝ} (n : ℕ)
    (h : ∀ f : Fin (n+1) ↪o ℝ, (∀ i, f i ∈ S) → False) :
    S.Finite ∧ S.ncard ≤ n := by
  have bound : ∀ t : Set ℝ, t ⊆ S → ∀ ht : t.Finite, t.ncard ≤ n := by
    intro t sub ht
    rw [Set.ncard_eq_toFinset_card t ht]
    by_contra! big
    exact h (ht.toFinset.orderEmbOfCardLe big) (fun i =>
      sub ((ht.mem_toFinset).mp (ht.toFinset.orderEmbOfCardLe_mem big i)))
  have hs : S.Finite := by
    by_contra inf
    obtain ⟨t,sub,ht,eq⟩ := Set.Infinite.exists_subset_ncard_eq inf (n+1)
    have := bound t sub ht
    omega
  exact ⟨hs,bound S (Set.Subset.refl _) hs⟩

lemma angles {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1) :
    {h | Minus a g h}.Finite ∧ {h | Plus a g h}.Finite ∧
    {h | Minus a g h}.ncard ≤ 1 ∧ {h | Plus a g h}.ncard ≤ 3 ∧
    (L a g ≤ 4 → {h | Plus a g h}.ncard ≤ 2) := by
  have m := size (S := {h | Minus a g h}) 1 (fun f hf =>
    noTwoMinus ha hg g1 (hf 0) (hf 1) (f.strictMono (by decide : (0 : Fin 2) < 1)))
  have p : {h | Plus a g h}.Finite ∧ {h | Plus a g h}.ncard ≤ 3 := by
    apply size
    intro f hf
    change ∀ i, Plus a g (f i) at hf
    obtain ⟨x,xl,xr,jx⟩ := plusRolle ha hg g1 (hf 0) (hf 1) (f.strictMono (by decide))
    obtain ⟨y,yl,yr,jy⟩ := plusRolle ha hg g1 (hf 1) (hf 2) (f.strictMono (by decide))
    obtain ⟨z,zl,zr,jz⟩ := plusRolle ha hg g1 (hf 2) (hf 3) (f.strictMono (by decide))
    exact (middle hg g1 ((hf 0).1.trans xl) (zr.trans (hf 3).2.1)
      (xr.trans yl) (yr.trans zl) jx.ge jz.ge).ne' jy
  refine ⟨m.1,p.1,m.2,p.2,fun hl => (size (S := {h | Plus a g h}) 2 ?_).2⟩
  intro f hf
  change ∀ i, Plus a g (f i) at hf
  have a01 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have a12 := f.strictMono (by decide : (1 : Fin 3) < 2)
  rcases le_total (R g (f 1)) (2*g) with lo|hi
  · obtain ⟨x,xl,xr,jx⟩ := plusRolle ha hg g1 (hf 0) (hf 1) a01
    have hx := (hf 0).1.trans xl
    exact (jlow hg g1 hx (xr.trans (hf 1).2.1).le
      ((hf 0).2.2.1.trans (rmono g1 (hf 0).1 xl)) ((rmono g1 hx xr).le.trans lo)).ne jx
  · obtain ⟨x,xl,xr,jx⟩ := plusRolle ha hg g1 (hf 1) (hf 2) a12
    exact (middle hg g1 (hf 1).1 (hf 2).2.1 xl xr
      (jhigh ha hg g1 hl (hf 1) hi).le
      (jhigh ha hg g1 hl (hf 2) (hi.trans (rmono g1 (hf 1).1 a12).le)).le).ne' jx

end Hex
end


noncomputable section
open scoped ComplexConjugate
namespace Hex

/-- The logarithmic derivative form of the six equal masses at the roots of z⁶-a⁶. -/
def Images (a g : ℝ) : Set ℂ :=
  {z | z^6 ≠ (a:ℂ)^6 ∧ conj z = (g:ℂ)*z + z^5/(z^6-(a:ℂ)^6)}

def rad (z : ℂ) := z.re^2 + z.im^2
def Axis (z : ℂ) := z.re = 0 ∨ z.im = 0
def E (a g : ℝ) (z : ℂ) :=
  ((rad z : ℂ)-1)*z^5 - (g:ℂ)*z^7 + (a:ℂ)^6*((g:ℂ)*z-conj z)

lemma clear {a g : ℝ} (ha : 0 < a) (z : ℂ) : z ∈ Images a g ↔ E a g z = 0 := by
  have ht : (rad z : ℂ) = z * conj z := by
    simp only [rad,Complex.ext_iff,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    constructor <;> ring
  have he : E a g z = (conj z - (g:ℂ)*z)*(z^6-(a:ℂ)^6)-z^5 := by
    rw [E, ht]; ring
  rw [he,sub_eq_zero]
  simp only [Images,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hne,eq⟩
    rw [eq, add_sub_cancel_left, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  · intro eq
    have hne : z^6 ≠ (a:ℂ)^6 := by
      intro hz
      rw [hz, sub_self, mul_zero] at eq
      have h := (pow_eq_zero_iff (by decide : 5 ≠ 0)).mp eq.symm
      rw [h,zero_pow (by decide : 6 ≠ 0)] at hz
      exact pow_ne_zero 6 (Complex.ofReal_ne_zero.mpr ha.ne') hz.symm
    exact ⟨hne,sub_eq_iff_eq_add'.mp ((eq_div_iff (sub_ne_zero.mpr hne)).mpr eq)⟩

def C (A g t h : ℝ) := (t-1)*t^2*T h-g*t^3*(h*T h-h)+A*g
def K (A g t h : ℝ) := -(t-1)*t^2*h+g*t^3*T h-A

private lemma expansion (a g : ℝ) (z : ℂ) {h : ℝ}
    (hh : h*rad z = 2*(z.re^2-z.im^2)) :
    E a g z = (C (a^6) g (rad z) h : ℂ)*z + (K (a^6) g (rad z) h : ℂ)*conj z := by
  let t : ℂ := rad z
  have ht : z * conj z = t := by
    simp only [t,rad,Complex.ext_iff,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    constructor <;> ring
  have hu : z^2 + (conj z)^2 = (h:ℂ)*t := by
    simp only [t,Complex.ext_iff,pow_two,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    constructor
    · linarith
    · ring
  have z3 : z^3 = h*t*z-t*conj z := by
    linear_combination z*hu - conj z*ht
  have z5 : z^5 = t^2*((T h:ℂ)*z-h*conj z) := by
    simp only [T,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_one]
    linear_combination (z^2+h*t)*z3 - t*z*ht
  have z7 : z^7 = t^3*(((h:ℂ)*T h-h)*z-T h*conj z) := by
    linear_combination z^2*z5 + t^2*(T h:ℂ)*z3 - t^2*h*z*ht
  rw [E,z5,z7]
  simp only [C,K,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_neg]
  dsimp [t]; ring

lemma components {a g : ℝ} (ha : 0 < a) (z : ℂ) {h : ℝ}
    (hh : h*rad z = 2*(z.re^2-z.im^2)) :
    z ∈ Images a g ↔
      z.re*(C (a^6) g (rad z) h + K (a^6) g (rad z) h) = 0 ∧
      z.im*(C (a^6) g (rad z) h - K (a^6) g (rad z) h) = 0 := by
  rw [clear ha,expansion a g z hh,Complex.ext_iff]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    Complex.zero_re,Complex.zero_im,zero_mul,sub_zero,add_zero]
  constructor <;> rintro ⟨e,f⟩ <;> constructor <;> linarith

lemma radial {A g t h : ℝ} (hg : 0 < g) :
    C A g t h = 0 ∧ K A g t h = 0 ↔
    g*t^3 = A*R g h ∧ g*t^2 = A*(T h*B g h) := by
  unfold C K R B T
  constructor
  · rintro ⟨e,f⟩
    constructor
    · linear_combination h*e+(h^2-1)*f
    · linear_combination (h-g*(h^2-1))*e + (h^2-1-g*(h^3-2*h))*f
  · rintro ⟨e,f⟩
    constructor <;> apply mul_left_cancel₀ hg.ne'
    · linear_combination (h^2-1-g*(h^3-2*h))*e-(h^2-1)*f
    · linear_combination (g*(h^2-1)-h)*e+h*f

def radius (g h : ℝ) := R g h / (T h*B g h)
def X (g h : ℝ) := radius g h * (2+h)/4
def Y (g h : ℝ) := radius g h * (2-h)/4

lemma info {a g h : ℝ} (hg : 0 < g) (g1 : g < 1) (q : Good a g h) :
    -2 < h ∧ h < 2 ∧ 0 < radius g h ∧
    C (a^6) g (radius g h) h = 0 ∧ K (a^6) g (radius g h) h = 0 := by
  have d : -2 < h ∧ h < 2 ∧ 0 < R g h ∧ 0 < T h ∧ P a g h = 0 := by
    rcases q with ⟨l,r,p⟩|⟨l,r,e,p⟩
    · exact ⟨l,by linarith,rn hg r,tn r,p⟩
    exact ⟨by linarith,r,e,tp l,p⟩
  obtain ⟨l,r,e,t,p⟩ := d
  have b := bp hg g1 r.le
  unfold P at p
  refine ⟨l,r,div_pos e (mul_pos t b),(radial hg).mpr ?_⟩
  unfold radius
  constructor
  · field_simp
    linear_combination -R g h * p
  · field_simp
    linear_combination -p

lemma xy {a g h : ℝ} (hg : 0 < g) (g1 : g < 1) (q : Good a g h) :
    0 < X g h ∧ 0 < Y g h := by
  obtain ⟨l,r,e,_⟩ := info hg g1 q
  exact ⟨div_pos (mul_pos e (by linarith)) (by norm_num),
    div_pos (mul_pos e (by linarith)) (by norm_num)⟩

lemma coord {g h : ℝ} {z : ℂ} (u : z.re^2 = X g h) (v : z.im^2 = Y g h) :
    rad z = radius g h ∧ h*rad z = 2*(z.re^2-z.im^2) := by
  unfold rad
  rw [u,v]
  unfold X Y
  constructor <;> ring

lemma off {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1) (z : ℂ) :
    z ∈ Images a g ∧ ¬ Axis z ↔
      ∃ h, Good a g h ∧ z.re^2 = X g h ∧ z.im^2 = Y g h := by
  constructor
  · rintro ⟨hz,hn⟩
    obtain ⟨x,y⟩ := not_or.mp hn
    have xx := sq_pos_of_ne_zero x
    have yy := sq_pos_of_ne_zero y
    have rt : 0 < rad z := add_pos xx yy
    let h := 2*(z.re^2-z.im^2)/rad z
    have hh : h*rad z = 2*(z.re^2-z.im^2) := div_mul_cancel₀ _ rt.ne'
    have l : -2 < h := by
      apply lt_of_mul_lt_mul_right _ rt.le
      unfold rad at hh ⊢
      linarith only [hh,xx]
    have r : h < 2 := by
      apply lt_of_mul_lt_mul_right _ rt.le
      unfold rad at hh ⊢
      linarith only [hh,yy]
    obtain ⟨e,f⟩ := (components ha z hh).mp hz
    have c := (mul_eq_zero.mp e).resolve_left x
    have k := (mul_eq_zero.mp f).resolve_left y
    obtain ⟨u,v⟩ := (radial (A := a^6) (t := rad z) (h := h) hg).mp
      ⟨by linarith only [c,k],by linarith only [c,k]⟩
    have rp : 0 < R g h := pos_of_mul_pos_right (u ▸ (by positivity : 0 < g*rad z^3))
      (show 0 ≤ a^6 by positivity)
    have tb : 0 < T h * B g h := pos_of_mul_pos_right (v ▸ (by positivity : 0 < g*rad z^2))
      (show 0 ≤ a^6 by positivity)
    have t := pos_of_mul_pos_left tb (bp hg g1 r.le).le
    have tr : rad z * (T h*B g h) = R g h := by
      apply mul_left_cancel₀ (pow_ne_zero 6 ha.ne')
      linear_combination u - rad z * v
    have p : P a g h = 0 := by
      unfold P
      rw [← tr]
      linear_combination -(T h*B g h)^2*v
    have eq : radius g h = rad z := ((eq_div_iff tb.ne').mpr tr).symm
    refine ⟨h,?_,?_,?_⟩
    · unfold T at t
      by_cases neg : h < -1
      · exact Or.inl ⟨l,neg,p⟩
      · exact Or.inr ⟨by nlinarith,r,rp,p⟩
    · rw [X,eq]; unfold rad at hh ⊢; linarith only [hh]
    · rw [Y,eq]; unfold rad at hh ⊢; linarith only [hh]
  · rintro ⟨h,q,u,v⟩
    obtain ⟨_,_,_,c,k⟩ := info hg g1 q
    obtain ⟨xx,yy⟩ := xy hg g1 q
    obtain ⟨tr,hh⟩ := coord u v
    rw [components ha z hh,tr,c,k]
    refine ⟨by simp,?_⟩
    rintro (x|y)
    · rw [x] at u; linarith
    · rw [y] at v; linarith

lemma axes {a g : ℝ} (ha : 0 < a) (z : ℂ) :
    z ∈ Images a g ∧ Axis z ↔ z = 0 ∨
      (z.im = 0 ∧ 0 < z.re^2 ∧ (1-g)*((z.re^2)^3-a^6) = (z.re^2)^2) ∨
      (z.re = 0 ∧ 0 < z.im^2 ∧ (1+g)*((z.im^2)^3+a^6) = (z.im^2)^2) := by
  have zero : z = 0 ↔ z.re = 0 ∧ z.im = 0 := Complex.ext_iff
  rw [zero]
  unfold Axis
  by_cases x : z.re = 0
  · rw [components ha z (h := -2) (by unfold rad; rw [x]; ring)]
    have eq : C (a^6) g (rad z) (-2)-K (a^6) g (rad z) (-2) =
        (1+g)*((z.im^2)^3+a^6)-(z.im^2)^2 := by
      unfold C K rad T; rw [x]; ring
    rw [eq]
    by_cases y : z.im = 0
    · simp [x,y]
    · simp [x,y,sq_pos_of_ne_zero y,sub_eq_zero]
  by_cases y : z.im = 0
  · rw [components ha z (h := 2) (by unfold rad; rw [y]; ring)]
    have eq : C (a^6) g (rad z) 2+K (a^6) g (rad z) 2 =
        (1-g)*((z.re^2)^3-a^6)-(z.re^2)^2 := by
      unfold C K rad T; rw [y]; ring
    rw [eq]
    simp [x,y,sq_pos_of_ne_zero x,sub_eq_zero]
  simp [x,y]

end Hex
end


noncomputable section
namespace Hex

def cubic (x : ℝ) := x^2*(1-x)
def axial (b A u : ℝ) := 0 < u ∧ cubic u = b^3*A
def j (L : ℝ) : ℕ := if L < 4 then 2 else if L = 4 then 1 else 0

lemma up {x y : ℝ} (hx : 0 < x) (xy : x < y) (hy : y ≤ 2/3) :
    cubic x < cubic y := by
  have a : 0 < y+x-(y^2+x*y+x^2) := by
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr xy.ne)]
  unfold cubic
  linarith only [mul_pos a (sub_pos.mpr xy)]

lemma down {x y : ℝ} (hx : 2/3 ≤ x) (xy : x < y) :
    cubic y < cubic x := by
  have a : 0 < y^2+x*y+x^2-(y+x) := by
    nlinarith [mul_pos (sub_pos.mpr xy) (show 0 < y by linarith)]
  unfold cubic
  linarith only [mul_pos a (sub_pos.mpr xy)]

lemma cut {f : ℝ → ℝ} (hf : Continuous f) {x y c : ℝ} (xy : x < y)
    (h : (f x < c ∧ c < f y) ∨ (f y < c ∧ c < f x)) :
    ∃ u, x < u ∧ u < y ∧ f u = c := by
  have H : c ∈ f '' Set.Icc x y := by
    rcases h with h|h
    · exact intermediate_value_Icc xy.le hf.continuousOn ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' xy.le hf.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨u,⟨l,r⟩,e⟩ := H
  refine ⟨u,l.lt_of_ne ?_,r.lt_of_ne ?_,e⟩ <;>
    rintro rfl <;> rcases h with h|h <;> linarith

lemma realAxis {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s : Finset ℝ, s.card = 1 ∧ ∀ u, u ∈ s ↔ axial b (-(a^6)) u := by
  let w := b^3*a^6
  have wp : 0 < w := by dsimp [w]; positivity
  obtain ⟨x,l,_,e⟩ := cut (f := cubic) (by unfold cubic; fun_prop)
    (show 1 < 2+w by linarith) (c := -w) (Or.inr (by
      unfold cubic
      constructor <;> nlinarith [pow_pos wp 3]))
  have eq : cubic x = b^3 * -(a^6) := by rw [e]; dsimp [w]; ring
  refine ⟨{x},by simp,fun u => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl; exact ⟨by linarith,eq⟩
  rintro ⟨pos,hu⟩
  have big : 1 < u := by
    by_contra! le
    have nn : 0 ≤ cubic u := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr le)
    linarith
  rcases lt_trichotomy x u with h|h|h
  · linarith [down (by linarith) h]
  · exact h.symm
  · linarith [down (by linarith) h]

lemma imagAxis {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ s : Finset ℝ, s.card = j (27*a^6*b^3) ∧ ∀ u, u ∈ s ↔ axial b (a^6) u := by
  classical
  have hc : Continuous cubic := by unfold cubic; fun_prop
  have w := mul_pos (pow_pos hb 3) (pow_pos ha 6)
  have top : cubic (2/3) = 4/27 := by norm_num [cubic]
  rcases lt_trichotomy (27*a^6*b^3) 4 with low|mid|hi
  · obtain ⟨x,xl,xr,xe⟩ := cut hc (by norm_num : (0:ℝ)<2/3) (c := b^3*a^6)
      (Or.inl ⟨by simpa [cubic] using w,by linarith⟩)
    obtain ⟨y,yl,_,ye⟩ := cut hc (by norm_num : (2:ℝ)/3<1) (c := b^3*a^6)
      (Or.inr ⟨by simpa [cubic] using w,by linarith⟩)
    refine ⟨{x,y},by simp [j,low,(xr.trans yl).ne],fun u => ?_⟩
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨xl,xe⟩
      exact ⟨by linarith,ye⟩
    rintro ⟨pos,hu⟩
    rcases le_total u (2/3) with l|r
    · left
      rcases lt_trichotomy x u with h|h|h
      · linarith [up xl h l]
      · exact h.symm
      · linarith [up pos h xr.le]
    · right
      rcases lt_trichotomy y u with h|h|h
      · linarith [down yl.le h]
      · exact h.symm
      · linarith [down r h]
  · refine ⟨{2/3},by norm_num [j,mid],fun u => ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨by norm_num,by linarith⟩
    rintro ⟨pos,hu⟩
    rcases lt_trichotomy u (2/3) with h|h|h
    · linarith [up pos h le_rfl]
    · exact h
    · linarith [down le_rfl h]
  · refine ⟨∅,by simp [j,not_lt.mpr hi.le,hi.ne'],fun u => ?_⟩
    simp only [Finset.not_mem_empty,false_iff]
    rintro ⟨pos,hu⟩
    rcases lt_trichotomy u (2/3) with h|h|h
    · linarith [up pos h le_rfl]
    · rw [h] at hu; linarith
    · linarith [down le_rfl h]

end Hex
end


noncomputable section
namespace Hex

lemma collect {s : Finset ℝ} {n : ℕ} (U : ℝ → ℂ → Prop)
    (fib : ∀ t ∈ s, ∃ b : Finset ℂ, b.card = n ∧ ∀ z, z ∈ b ↔ U t z)
    (uniq : ∀ x ∈ s, ∀ y ∈ s, ∀ z, U x z → U y z → x = y) :
    ∃ b : Finset ℂ, b.card = s.card*n ∧ ∀ z, z ∈ b ↔ ∃ x ∈ s, U x z := by
  classical
  let f (x : ℝ) := if h : x ∈ s then (fib x h).choose else ∅
  have spec (x : ℝ) (hx : x ∈ s) : (f x).card = n ∧ ∀ z, z ∈ f x ↔ U x z := by
    rw [show f x = (fib x hx).choose by simp [f,hx]]
    exact (fib x hx).choose_spec
  have d : (s : Set ℝ).PairwiseDisjoint f := by
    intro x hx y hy h
    apply Finset.disjoint_left.mpr
    intro z u v
    exact h (uniq x hx y hy z (((spec x hx).2 z).mp u) (((spec y hy).2 z).mp v))
  refine ⟨s.biUnion f,?_,fun z => ?_⟩
  · rw [Finset.card_biUnion d]
    calc
      _ = ∑ _x ∈ s, n := Finset.sum_congr rfl fun x hx => (spec x hx).1
      _ = _ := by simp
  · rw [Finset.mem_biUnion]
    exact exists_congr fun x => and_congr_right fun hx => (spec x hx).2 z

lemma along {b A : ℝ} (hb : 0 < b) {s : Finset ℝ} (hs : ∀ u, u ∈ s ↔ axial b A u)
    (f : ℝ → ℂ) (fi : Function.Injective f) :
    ∃ d : Finset ℂ, d.card = s.card*2 ∧ ∀ z, z ∈ d ↔
      ∃ x : ℝ, z = f x ∧ 0 < x^2 ∧ b*((x^2)^3+A) = (x^2)^2 := by
  classical
  let U (u : ℝ) (z : ℂ) := ∃ x : ℝ, z = f x ∧ b*x^2 = u
  have fib : ∀ u ∈ s, ∃ d : Finset ℂ, d.card = 2 ∧ ∀ z, z ∈ d ↔ U u z := by
    intro u hu
    have up := ((hs u).mp hu).1
    let r := Real.sqrt (u/b)
    have rp : 0 < r := Real.sqrt_pos.mpr (div_pos up hb)
    have ne : f r ≠ f (-r) := fi.ne (by linarith)
    refine ⟨{f r,f (-r)},by simp [ne],fun z => ?_⟩
    have eq (x : ℝ) : b*x^2 = u ↔ x = r ∨ x = -r := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, show r^2 = u/b from Real.sq_sqrt (div_pos up hb).le,
        eq_div_iff hb.ne', mul_comm]
    rw [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨r,rfl,(eq r).mpr (Or.inl rfl)⟩
      exact ⟨-r,rfl,(eq (-r)).mpr (Or.inr rfl)⟩
    · rintro ⟨x,rfl,hx⟩
      rcases (eq x).mp hx with rfl|rfl <;> simp
  have uniq : ∀ x ∈ s, ∀ y ∈ s, ∀ z, U x z → U y z → x = y := by
    rintro _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,e,rfl⟩
    rw [fi e]
  obtain ⟨d,card,mem⟩ := collect U fib uniq
  refine ⟨d,card,fun z => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨_,hu,x,rfl,rfl⟩
    obtain ⟨pos,e⟩ := (hs _).mp hu
    refine ⟨x,rfl,pos_of_mul_pos_right pos hb.le,?_⟩
    unfold cubic at e
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    linear_combination -e
  · rintro ⟨x,rfl,pos,e⟩
    refine ⟨b*x^2,(hs _).mpr ⟨mul_pos hb pos,?_⟩,x,rfl,rfl⟩
    unfold cubic
    linear_combination -b^2*e

lemma onCount {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1) :
    ∃ b : Finset ℂ, b.card = 3+j (L a g)*2 ∧
      ∀ z, z ∈ b ↔ z ∈ Images a g ∧ Axis z := by
  classical
  have r := sub_pos.mpr g1
  have i : 0 < 1+g := by positivity
  obtain ⟨s,sc,sm⟩ := realAxis ha r
  obtain ⟨t,tc,tm⟩ := imagAxis ha i
  obtain ⟨d,dc,dm⟩ := along r sm (fun x => ⟨x,0⟩) (by
    intro x y e; exact congrArg Complex.re e)
  obtain ⟨e,ec,em⟩ := along i tm (fun y => ⟨0,y⟩) (by
    intro x y h; exact congrArg Complex.im h)
  have dis : Disjoint d e := by
    rw [Finset.disjoint_left]
    intro z u v
    obtain ⟨x,rfl,pos,_⟩ := (dm z).mp u
    obtain ⟨y,h,_⟩ := (em _).mp v
    have eq : x = 0 := congrArg Complex.re h
    simp [eq] at pos
  have nz : (0 : ℂ) ∉ d ∪ e := by
    simp [dm,em,Complex.ext_iff]
  refine ⟨insert 0 (d ∪ e),?_,fun z => ?_⟩
  · rw [Finset.card_insert_of_not_mem nz,Finset.card_union_of_disjoint dis,dc,ec,sc,tc,L]
    omega
  · rw [Finset.mem_insert, Finset.mem_union, dm, em, axes ha]
    simp [Complex.ext_iff,sub_eq_add_neg,and_assoc,and_left_comm,and_comm]

lemma offCount {a g : ℝ} (hg : 0 < g) (g1 : g < 1) :
    ∀ h, Good a g h → ∃ d : Finset ℂ, d.card = 4 ∧
      ∀ z, z ∈ d ↔ z.re^2 = X g h ∧ z.im^2 = Y g h := by
  classical
  intro h q
  obtain ⟨u,v⟩ := xy hg g1 q
  let r := Real.sqrt (X g h)
  let s := Real.sqrt (Y g h)
  have rp : 0 < r := Real.sqrt_pos.mpr u
  have sp : 0 < s := Real.sqrt_pos.mpr v
  have nr : r ≠ -r := by linarith
  have ns : s ≠ -s := by linarith
  refine ⟨{⟨r,s⟩,⟨-r,s⟩,⟨r,-s⟩,⟨-r,-s⟩},?_,fun z => ?_⟩
  · simp [Finset.card_insert_of_not_mem,Complex.ext_iff,nr,ns]
  · rw [← show r^2 = X g h from Real.sq_sqrt u.le,
        ← show s^2 = Y g h from Real.sq_sqrt v.le,
        sq_eq_sq_iff_eq_or_eq_neg,sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Finset.mem_insert, Finset.mem_singleton, Complex.ext_iff,
      or_and_right, and_or_left, or_assoc]

def m (a g : ℝ) := {h | Minus a g h}.ncard
def p (a g : ℝ) := {h | Plus a g h}.ncard
def Attains (a g : ℝ) := m a g = 1 ∧
    ((L a g < 4 ∧ p a g = 2) ∨ (4 < L a g ∧ p a g = 3))

theorem count {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1) :
    (Images a g).Finite ∧ (Images a g).ncard = 3+j (L a g)*2+(m a g+p a g)*4 := by
  classical
  obtain ⟨fm,fp,_⟩ := angles ha hg g1
  have dis : Disjoint {h | Minus a g h} {h | Plus a g h} := by
    rw [Set.disjoint_left]
    rintro h ⟨_,r,_⟩ ⟨l,_⟩
    linarith
  let s := (fm.union fp).toFinset
  have sm (h : ℝ) : h ∈ s ↔ Good a g h := by simp [s,Good]
  have sc : s.card = m a g+p a g := by
    rw [← Set.ncard_eq_toFinset_card _ (fm.union fp),Set.ncard_union_eq dis fm fp]; rfl
  let U (h : ℝ) (z : ℂ) := z.re^2 = X g h ∧ z.im^2 = Y g h
  have uniq : ∀ x ∈ s, ∀ y ∈ s, ∀ z, U x z → U y z → x = y := by
    rintro x hx y _ z ⟨u,v⟩ ⟨u',v'⟩
    obtain ⟨r,e⟩ := coord u v
    have pos : 0 < rad z := r.symm ▸ (info hg g1 ((sm x).mp hx)).2.2.1
    exact mul_right_cancel₀ pos.ne' (e.trans (coord u' v').2.symm)
  obtain ⟨d,dc,dm⟩ := collect U (fun h hx => offCount hg g1 h ((sm h).mp hx)) uniq
  have offm (z : ℂ) : z ∈ d ↔ z ∈ Images a g ∧ ¬ Axis z := by
    rw [dm,off ha hg g1]
    simp only [sm,U]
  obtain ⟨e,ec,em⟩ := onCount ha hg g1
  have de : Disjoint e d := Finset.disjoint_left.mpr fun z u v =>
    ((offm z).mp v).2 ((em z).mp u).2
  have eq : Images a g = ↑(e ∪ d : Finset ℂ) := by
    ext z
    rw [Finset.mem_coe,Finset.mem_union,em,offm]
    by_cases h : Axis z <;> simp [h]
  rw [eq,Set.ncard_coe_Finset,Finset.card_union_of_disjoint de,ec,dc,sc]
  exact ⟨Finset.finite_toSet _,rfl⟩

theorem bound {a g : ℝ} (ha : 0 < a) (hg : 0 < g) (g1 : g < 1) :
    (Images a g).Finite ∧ (Images a g).ncard ≤ 19 ∧
    ((Images a g).ncard = 19 ↔ Attains a g) := by
  obtain ⟨_,_,hm,hp,h2⟩ := angles ha hg g1
  obtain ⟨fin,c⟩ := count ha hg g1
  refine ⟨fin,?_⟩
  rw [c,Attains,m,p,j]
  rcases lt_trichotomy (L a g) 4 with l|e|r
  · have := h2 l.le
    simp only [l,not_lt.mpr l.le,if_true,true_and,false_and,or_false]
    omega
  · have := h2 e.le
    rw [e]
    norm_num
    omega
  · simp only [r,not_lt.mpr r.le,r.ne',if_false,true_and,false_and,false_or]
    omega

theorem example19 : (Images (1/2) (1/100)).ncard = 19 := by
  let a : ℝ := 1/2
  let g : ℝ := 1/100
  have ha : 0 < a := by norm_num [a]
  have hg : 0 < g := by norm_num [g]
  have g1 : g < 1 := by norm_num [g]
  have l : L a g < 4 := by norm_num [L,a,g]
  have hc : Continuous (P a g) := by unfold P R T B; fun_prop
  have f : 0 < P a g (-2) := by norm_num [P,R,T,B,a,g]
  have f' : P a g (-1) < 0 := by norm_num [P,R,T,B,a,g]
  have u : 0 < P a g (10051/10000) := by norm_num [P,R,T,B,a,g]
  have v : P a g (51/50) < 0 := by norm_num [P,R,T,B,a,g]
  have w : 0 < P a g 2 := by norm_num [P,R,T,B,a,g]
  have rr : 0 < R g (10051/10000) := by norm_num [R,T,g]
  obtain ⟨x,xl,xr,xe⟩ := cut hc (by norm_num : (-2:ℝ)< -1) (Or.inr ⟨f',f⟩)
  obtain ⟨y,yl,yr,ye⟩ := cut hc (by norm_num : (10051:ℝ)/10000<51/50) (Or.inr ⟨v,u⟩)
  obtain ⟨z,zl,zr,ze⟩ := cut hc (by norm_num : (51:ℝ)/50<2) (Or.inl ⟨v,w⟩)
  have mx : Minus a g x := ⟨xl,xr,xe⟩
  have py : Plus a g y := ⟨by linarith,by linarith,rr.trans (rmono g1 (by norm_num) yl),ye⟩
  have pz : Plus a g z := ⟨by linarith,zr,
    py.2.2.1.trans (rmono g1 py.1 (yr.trans zl)),ze⟩
  obtain ⟨fm,fp,hm,_,h2⟩ := angles ha hg g1
  apply (bound ha hg g1).2.2.mpr
  refine ⟨le_antisymm hm ?_,Or.inl ⟨l,le_antisymm (h2 l.le) ?_⟩⟩
  · have sub : {x} ⊆ {h | Minus a g h} := Set.singleton_subset_iff.mpr mx
    simpa using Set.ncard_le_ncard sub fm
  · have sub : {y,z} ⊆ {h | Plus a g h} := by
      intro t ht
      rcases ht with rfl|ht
      · exact py
      rw [Set.mem_singleton_iff] at ht
      exact ht.symm ▸ pz
    simpa [Set.ncard_pair (yr.trans zl).ne] using Set.ncard_le_ncard sub fp

theorem sharp :
    (∀ a g : ℝ, 0 < a → 0 < g → g < 1 →
      (Images a g).Finite ∧ (Images a g).ncard ≤ 19 ∧
      ((Images a g).ncard = 19 ↔ Attains a g)) ∧
    (Images (1/2) (1/100)).ncard = 19 :=
  ⟨fun _ _ ha hg g1 => bound ha hg g1, example19⟩

-- Compiler version for the build log only.
#eval Lean.versionString
#print axioms count
#print axioms sharp

end Hex
end
