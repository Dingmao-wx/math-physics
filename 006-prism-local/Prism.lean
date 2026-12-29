import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
/-!
# Aligned triangular prism

The point coordinates a,b,c are twice the three projections. Their sum is zero.
The reduced coordinates are (d,x,t) with d = h² - 1/2 and t = z².
Squared distances are divided by 3/2. Both the gradient and the Hessian
are divided by the same positive constant 2 (3/2)^(-3/2).

The main theorem is Tri.prism. The definitions Equil, Listed, Data and Block
specify the field, the local list, its signs, and the Hessian entries.
-/

noncomputable section
open Filter Topology
namespace Tri
set_option maxHeartbeats 1000000

abbrev P := ℝ × ℝ × ℝ
def D (p : P) := p.1
def X (p : P) := p.2.1
def T (p : P) := p.2.2

structure Jet (f : P → ℝ) (a : ℝ) (l : P → ℝ) : Prop where
  smooth : ContDiffAt ℝ 1 f 0
  val : f 0 = a
  lin : ∀ v, fderiv ℝ f 0 v = l v

namespace Jet
variable {f g : P → ℝ} {a b : ℝ} {l k : P → ℝ}

theorem diff (h : Jet f a l) : DifferentiableAt ℝ f 0 :=
  h.smooth.differentiableAt le_rfl

theorem norm (h : Jet f a l) (eb : a = b) (ek : ∀ v, l v = k v) : Jet f b k :=
  eb ▸ (funext ek : l = k) ▸ h

theorem changeVal (h : Jet f a l) (e : a = b) : Jet f b l := e ▸ h

theorem c (a : ℝ) : Jet (fun _ => a) a (fun _ => 0) :=
  ⟨contDiffAt_const, rfl, by simp⟩

theorem d : Jet D 0 D := ⟨contDiffAt_fst, rfl, by
  intro v
  exact DFunLike.congr_fun (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:P))).fderiv v⟩

theorem x : Jet X 0 X := ⟨contDiffAt_snd.fst, rfl, by
  intro v
  exact DFunLike.congr_fun ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0:P))).fst).fderiv v⟩

theorem t : Jet T 0 T := ⟨contDiffAt_snd.snd, rfl, by
  intro v
  exact DFunLike.congr_fun ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0:P))).snd).fderiv v⟩

theorem add (h : Jet f a l) (i : Jet g b k) :
    Jet (fun p => f p + g p) (a+b) (fun v => l v+k v) := by
  refine ⟨h.smooth.add i.smooth, by rw [h.val,i.val], fun v => ?_⟩
  rw [(h.diff.hasFDerivAt.add i.diff.hasFDerivAt).fderiv]
  simp [h.lin,i.lin]

theorem sub (h : Jet f a l) (i : Jet g b k) :
    Jet (fun p => f p - g p) (a-b) (fun v => l v-k v) := by
  refine ⟨h.smooth.sub i.smooth, by rw [h.val,i.val], fun v => ?_⟩
  rw [(h.diff.hasFDerivAt.sub i.diff.hasFDerivAt).fderiv]
  simp [h.lin,i.lin]

theorem mul (h : Jet f a l) (i : Jet g b k) :
    Jet (fun p => f p * g p) (a*b) (fun v => a*k v+b*l v) := by
  refine ⟨h.smooth.mul i.smooth, by rw [h.val,i.val], fun v => ?_⟩
  rw [(h.diff.hasFDerivAt.mul i.diff.hasFDerivAt).fderiv]
  simp [h.lin,i.lin,h.val,i.val, mul_comm]

theorem inv (h : Jet f a l) (e : a ≠ 0) :
    Jet (fun p => (f p)⁻¹) a⁻¹ (fun v => -(a⁻¹^2)*l v) := by
  have e' : f 0 ≠ 0 := h.val.symm ▸ e
  refine ⟨h.smooth.inv e', by rw [h.val], fun v => ?_⟩
  have hj := (hasDerivAt_inv e').comp_hasFDerivAt (0:P) h.diff.hasFDerivAt
  change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ f) 0 v = _
  rw [hj.fderiv]
  simp [h.lin,h.val, inv_pow]

theorem sqrt (h : Jet f 1 l) :
    Jet (fun p => Real.sqrt (f p)) 1 (fun v => (1/2)*l v) := by
  have e : f 0 ≠ 0 := by rw [h.val]; norm_num
  refine ⟨h.smooth.sqrt e, by rw [h.val,Real.sqrt_one], fun v => ?_⟩
  rw [(h.diff.hasFDerivAt.sqrt e).fderiv]
  simp [h.lin,h.val]
end Jet


-- Smooth paired weights. E denotes the square of the signed layer shift.
def H (p : P) := 1/2 + D p
def E (p : P) := 16/9 * H p * T p
def q (s : ℝ) (p : P) := 1 + 2/3 * (D p + T p + X p * X p + s * X p)
def r (s : ℝ) (p : P) := Real.sqrt (q s p * q s p - E p)
def m (s : ℝ) (p : P) := Real.sqrt ((1/2) * (q s p + r s p))
def u (s : ℝ) (p : P) := (r s p)⁻¹
def cube (a : ℝ) := a*a*a
def W (s : ℝ) (p : P) := m s p * (2*q s p - r s p) * cube (u s p)
def V (s : ℝ) (p : P) := (2*q s p + r s p) * (m s p)⁻¹ * cube (u s p)
def Z (s : ℝ) (p : P) := 2/3 * H p * V s p - W s p
def L (s : ℝ) (p : P) := u s p * u s p * (q s p * W s p + (1/2)*E p * V s p)

-- Divided differences between s=-2 and s=1, extended across X=0.
def dr (p : P) := (-2) * (q (-2) p + q 1 p) * (r (-2) p + r 1 p)⁻¹
def dm (p : P) := (1/2) * (-2 + dr p) * (m (-2) p + m 1 p)⁻¹
def du (p : P) := (-1) * dr p * u (-2) p * u 1 p
def dc (p : P) := du p * (u (-2) p*u (-2) p + u (-2) p*u 1 p + u 1 p*u 1 p)
def dw (p : P) :=
  (dm p * (2*q (-2) p - r (-2) p) + m 1 p * (-4 - dr p)) * cube (u (-2) p)
    + m 1 p * (2*q 1 p - r 1 p) * dc p
def A (p : P) := dw p - W (-2) p - 2 * W 1 p
def B (p : P) := Z (-2) p + 2 * Z 1 p
def Y (p : P) := 3*L 1 p - W (-2) p - 2 * W 1 p

open Jet

theorem jH : Jet H (1/2) D :=
  ((c (1/2)).add d).norm (by ring) (by intro v; ring)

theorem jE : Jet E 0 (fun v => 8/9*T v) :=
  (((c (16/9)).mul jH).mul t).norm (by ring) (by intro v; ring)

def dq (s : ℝ) (v : P) := 2/3 * (D v + T v + s * X v)
theorem jq (s : ℝ) : Jet (q s) 1 (dq s) :=
  ((c 1).add ((c (2/3)).mul (((d.add t).add (x.mul x)).add ((c s).mul x)))).norm
    (by ring) (by intro v; unfold dq; ring)

theorem jr (s : ℝ) : Jet (r s) 1 (fun v => dq s v - 4/9*T v) := by
  have h := ((jq s).mul (jq s)).sub jE
  apply ((h.changeVal (show 1*1-0=(1:ℝ) by ring)).sqrt).norm rfl
  intro v; ring

theorem jm (s : ℝ) : Jet (m s) 1 (fun v => dq s v/2 - 1/9*T v) := by
  have h := (c (1/2)).mul ((jq s).add (jr s))
  apply ((h.changeVal (show 1/2*(1+1)=(1:ℝ) by ring)).sqrt).norm rfl
  intro v; ring

theorem ju (s : ℝ) : Jet (u s) 1 (fun v => -dq s v + 4/9*T v) :=
  ((jr s).inv one_ne_zero).norm (by norm_num) (by intro v; simp; ring)

theorem jc (s : ℝ) : Jet (fun p => cube (u s p)) 1
    (fun v => -3*dq s v + 4/3*T v) :=
  (((ju s).mul (ju s)).mul (ju s)).norm (by ring) (by intro v; ring)

theorem jw (s : ℝ) : Jet (W s) 1 (fun v => -3/2*dq s v + 5/3*T v) :=
  (((jm s).mul (((c 2).mul (jq s)).sub (jr s))).mul (jc s)).norm
    (by ring) (by intro v; ring)

theorem jv (s : ℝ) : Jet (V s) 3 (fun v => -15/2*dq s v + 35/9*T v) :=
  (((((c 2).mul (jq s)).add (jr s)).mul ((jm s).inv one_ne_zero)).mul (jc s)).norm
    (by norm_num) (by intro v; simp; ring)

theorem jz (s : ℝ) : Jet (Z s) 0 (fun v => 2*D v - dq s v - 10/27*T v) :=
  ((((c (2/3)).mul jH).mul (jv s)).sub (jw s)).norm
    (by ring) (by intro v; ring)

theorem jl (s : ℝ) : Jet (L s) 1 (fun v => -5/2*dq s v + 35/9*T v) :=
  (((ju s).mul (ju s)).mul (((jq s).mul (jw s)).add (((c (1/2)).mul jE).mul (jv s)))).norm
    (by ring) (by intro v; ring)

theorem jB : Jet B 0 (fun v => 4*D v - 28/9*T v) :=
  ((jz (-2)).add ((c 2).mul (jz 1))).norm (by ring) (by intro v; unfold dq; ring)

theorem jY : Jet Y 0 (fun v => -2*D v - 5*X v + 14/3*T v) :=
  ((((c 3).mul (jl 1)).sub (jw (-2))).sub ((c 2).mul (jw 1))).norm
    (by ring) (by intro v; unfold dq; ring)


theorem jdr : Jet dr (-2) (fun v => -8/9*T v) :=
  (((c (-2)).mul ((jq (-2)).add (jq 1))).mul
    (((jr (-2)).add (jr 1)).inv (by norm_num))).norm
    (by norm_num) (by intro v; norm_num; ring)

theorem jdm : Jet dm (-1) (fun v => (dq (-2) v + dq 1 v)/4 - 1/3*T v) :=
  (((c (1/2)).mul ((c (-2)).add jdr)).mul
    (((jm (-2)).add (jm 1)).inv (by norm_num))).norm
    (by norm_num) (by intro v; norm_num; ring)

theorem jdu : Jet du 2 (fun v => -2*(dq (-2) v + dq 1 v) + 8/3*T v) :=
  ((((c (-1)).mul jdr).mul (ju (-2))).mul (ju 1)).norm
    (by ring) (by intro v; ring)

theorem jdc : Jet dc 6 (fun v => -12*(dq (-2) v + dq 1 v) + 40/3*T v) :=
  (jdu.mul ((((ju (-2)).mul (ju (-2))).add
    ((ju (-2)).mul (ju 1))).add ((ju 1).mul (ju 1)))).norm
    (by ring) (by intro v; ring)

theorem jA : Jet A 0 (fun v => -2*D v + 5/2*X v + 14/3*T v) := by
  have h := ((jdm.mul (((c 2).mul (jq (-2))).sub (jr (-2)))).add
    ((jm 1).mul ((c (-4)).sub jdr))).mul (jc (-2))
  have k := ((jm 1).mul (((c 2).mul (jq 1)).sub (jr 1))).mul jdc
  apply (((h.add k).sub (jw (-2))).sub ((c 2).mul (jw 1))).norm
  · ring
  · intro v; unfold dq; ring





def line (d : ℝ) : P := (d,0,0)
-- Local existence, tangent and uniqueness in the ambient reduced coordinates.
structure Graph (F G : P → ℝ) (v : P) (g : ℝ → P) : Prop where
  zero : g 0 = 0
  tangent : HasDerivAt g v 0
  root : ∀ᶠ d in 𝓝 0, D (g d) = d ∧ F (g d) = 0 ∧ G (g d) = 0
  only : ∀ᶠ p in 𝓝 0, F p = 0 → G p = 0 → p = g (D p)

theorem graph {F G f k : P → ℝ} {v : P} (a : Jet F 0 f) (b : Jet G 0 k)
    (inj : ∀ p, D p = 0 → f p = 0 → k p = 0 → p = 0)
    (dv : D v = 1) (fv : f v = 0) (kv : k v = 0) :
    ∃ g, Graph F G v g := by
  let J : P → P := fun p => (D p,F p,G p)
  have cs : ContDiffAt ℝ 1 J 0 := Jet.d.smooth.prodMk (a.smooth.prodMk b.smooth)
  have hz : J 0 = 0 := Prod.ext rfl (Prod.ext a.val b.val)
  let M := fderiv ℝ J 0
  have calcM (p : P) : M p = (D p,f p,k p) := by
    have hj := Jet.d.diff.hasFDerivAt.prodMk (a.diff.hasFDerivAt.prodMk b.diff.hasFDerivAt)
    change fderiv ℝ (fun p => (D p,F p,G p)) 0 p = _
    rw [hj.fderiv]
    simp [Jet.d.lin,a.lin,b.lin]
  have ker : LinearMap.ker M.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    change M p = 0 at hp
    rw [calcM] at hp
    exact inj p (congrArg Prod.fst hp) (congrArg (fun q : P => q.2.1) hp)
      (congrArg (fun q : P => q.2.2) hp)
  let e : P ≃L[ℝ] P := ContinuousLinearEquiv.ofBijective M ker
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp ker)
  have hs : HasStrictFDerivAt J (e : P →L[ℝ] P) 0 := cs.hasStrictFDerivAt le_rfl
  let I := hs.localInverse J e 0
  have iz : I (J 0) = 0 := hs.localInverse_apply_image
  have hd : HasStrictFDerivAt I (e.symm : P →L[ℝ] P) (J 0) := hs.to_localInverse
  have hi : ∀ᶠ y in 𝓝 (J 0), J (I y) = y := hs.eventually_right_inverse
  rw [hz] at iz hd hi
  have ld : HasDerivAt line (line 1) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) ((0,0):ℝ × ℝ))
  have leq : e.symm (line 1) = v := by
    apply e.injective
    rw [e.apply_symm_apply]
    change line 1 = M v
    rw [calcM,dv,fv,kv]; rfl
  refine ⟨I ∘ line,iz,?_,?_,?_⟩
  · rw [← leq]
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ld rfl
  · filter_upwards [ld.continuousAt.tendsto.eventually hi] with d hd'
    exact ⟨congrArg Prod.fst hd',congrArg (fun q : P => q.2.1) hd',
      congrArg (fun q : P => q.2.2) hd'⟩
  · filter_upwards [hs.eventually_left_inverse] with p hp
    intro hf hg
    have eq : J p = line (D p) := Prod.ext rfl (Prod.ext hf hg)
    rw [eq] at hp
    exact hp.symm

def vp : P := (1,4/5,0)
def va : P := (1,0,9/7)
def vm : P := (1,-8/5,9/7)

theorem gp : ∃ g, Graph A T vp g := by
  apply graph jA Jet.t
  · rintro ⟨d,x,t⟩ hd hx ht
    simp only [D,X,T] at *
    exact Prod.ext hd (Prod.ext (by change x = 0; linarith) ht)
  all_goals norm_num [vp,D,X,T]

theorem ga : ∃ g, Graph X B va g := by
  apply graph Jet.x jB
  · rintro ⟨d,x,t⟩ hd hx ht
    simp only [D,X,T] at *
    exact Prod.ext hd (Prod.ext hx (by change t = 0; linarith))
  all_goals norm_num [va,D,X,T]

theorem gm : ∃ g, Graph A B vm g := by
  apply graph jA jB
  · rintro ⟨d,x,t⟩ hd hx ht
    simp only [D,X,T] at *
    exact Prod.ext hd (Prod.ext (by change x = 0; linarith) (by change t = 0; linarith))
  all_goals norm_num [vm,D,X,T]



def w (a : ℝ) := ((Real.sqrt a)^3)⁻¹
def w5 (a : ℝ) := ((Real.sqrt a)^5)⁻¹

theorem pair {p : P} {s e : ℝ} (he : E p = e^2)
    (hp : 0 < q s p - e) (hn : 0 < q s p + e) :
    0 < r s p ∧ 0 < m s p ∧
    W s p = (w (q s p - e) + w (q s p + e))/2 ∧
    e * V s p = w (q s p - e) - w (q s p + e) ∧
    L s p = (w5 (q s p - e) + w5 (q s p + e))/2 := by
  let a := Real.sqrt (q s p - e)
  let b := Real.sqrt (q s p + e)
  have ha : 0 < a := Real.sqrt_pos.2 hp
  have hb : 0 < b := Real.sqrt_pos.2 hn
  have ea : a^2 = q s p - e := Real.sq_sqrt hp.le
  have eb : b^2 = q s p + e := Real.sq_sqrt hn.le
  have er : r s p = a*b := by
    unfold r
    rw [he,show q s p * q s p - e^2 = (a*b)^2 by rw [mul_pow,ea,eb]; ring,
        Real.sqrt_sq (by positivity)]
  have em : m s p = (a+b)/2 := by
    unfold m
    rw [er,show 1/2*(q s p+a*b) = ((a+b)/2)^2 by nlinarith [ea,eb],
        Real.sqrt_sq (by positivity)]
  have eq : q s p = (a^2+b^2)/2 := by rw [ea,eb]; ring
  have ee : e = (b^2-a^2)/2 := by rw [ea,eb]; ring
  have ew : W s p = ((a^3)⁻¹+(b^3)⁻¹)/2 := by
    unfold W cube u
    rw [em,er,eq]
    field_simp
    ring
  have ev : e * V s p = (a^3)⁻¹ - (b^3)⁻¹ := by
    unfold V cube u
    rw [em,er,eq,ee]
    have hab := add_pos ha hb
    field_simp
    ring
  refine ⟨by rw [er]; positivity, ?_, ew, ev, ?_⟩
  · rw [em]; positivity
  · change L s p = ((a^5)⁻¹ + (b^5)⁻¹)/2
    unfold L u
    rw [er,he,ew,show 1/2*e^2*V s p = (1/2)*e*(e*V s p) by ring,ev,eq,ee]
    field_simp
    ring

theorem factor {p : P} (ha : 0 < r (-2) p) (hb : 0 < r 1 p)
    (hc : 0 < m (-2) p) (hd : 0 < m 1 p) :
    X p * A p = (1-X p)*W (-2) p - (1+2*X p)*W 1 p := by
  have eq : q (-2) p - q 1 p = X p * (-2) := by unfold q; ring
  have er : r (-2) p - r 1 p = X p * dr p := by
    have hh (s : ℝ) (hs : 0 < r s p) : (r s p)^2 = q s p*q s p - E p :=
      Real.sq_sqrt (Real.sqrt_pos.mp hs).le
    unfold dr
    rw [← mul_assoc, ← mul_assoc, ← eq, ← div_eq_mul_inv, eq_div_iff (add_pos ha hb).ne']
    nlinarith only [hh (-2) ha, hh 1 hb]
  have em : m (-2) p - m 1 p = X p * dm p := by
    have hh (s : ℝ) (hs : 0 < m s p) : (m s p)^2 = 1/2*(q s p+r s p) :=
      Real.sq_sqrt (Real.sqrt_pos.mp hs).le
    unfold dm
    rw [← mul_assoc, ← div_eq_mul_inv, eq_div_iff (add_pos hc hd).ne']
    nlinarith only [hh (-2) hc, hh 1 hd,eq,er]
  have eu : u (-2) p - u 1 p = X p * du p := by
    unfold du
    rw [show X p * (-1 * dr p * u (-2) p * u 1 p) =
      -(X p * dr p) * u (-2) p * u 1 p by ring, ← er]
    unfold u
    field_simp
  have ec : cube (u (-2) p) - cube (u 1 p) = X p * dc p := by
    unfold cube dc
    rw [← mul_assoc, ← eu]
    ring
  have ew : W (-2) p - W 1 p = X p * dw p := by
    unfold W dw
    linear_combination
      (2*q (-2) p - r (-2) p)*cube (u (-2) p)*em +
      2*m 1 p*cube (u (-2) p)*eq - m 1 p*cube (u (-2) p)*er +
      m 1 p*(2*q 1 p-r 1 p)*ec
  unfold A
  linear_combination -ew




-- The divided difference of (squared distance)^(-3/2).
def secant (a b : ℝ) := (2/3)*((a^3*b)⁻¹ + (a*b^3)⁻¹ + ((a*b)^2)⁻¹) / (a+b)

def cut (k a : ℝ) := Real.sqrt (k - 2/3*a)
def gradW (k a b : ℝ) := secant (cut k a) (cut k b)
theorem divW {k a b : ℝ} (ha : 0 < k - 2/3*a) (hb : 0 < k - 2/3*b) :
    w (k-2/3*b) - w (k-2/3*a) = (b-a)*gradW k a b := by
  let r := cut k a
  let s := cut k b
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have er : r^2 = k - 2/3*a := Real.sq_sqrt ha.le
  have es : s^2 = k - 2/3*b := Real.sq_sqrt hb.le
  change (s^3)⁻¹ - (r^3)⁻¹ = (b-a)*secant r s
  rw [show b-a = 3/2*(r^2-s^2) by linarith]
  unfold secant
  have hrs := add_pos hr hs
  field_simp
  ring

theorem gradLt {k a b c : ℝ} (hc : 0 < k - 2/3*c) (ab : a < b) (bc : b < c) :
    gradW k a b < gradW k b c := by
  have hb : 0 < k - 2/3*b := by linarith
  have ha : 0 < k - 2/3*a := by linarith
  have h₁ : cut k b < cut k a := Real.sqrt_lt_sqrt hb.le (by linarith)
  have h₂ : cut k c < cut k b := Real.sqrt_lt_sqrt hc.le (by linarith)
  have h₃ : 0 < cut k c := Real.sqrt_pos.mpr hc
  have h₄ := h₃.trans h₂
  have h₅ := h₄.trans h₁
  unfold gradW secant
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_lt_div_of_pos_left (by positivity) (by positivity) (add_lt_add h₁ h₂))
  gcongr

def weight (k l a : ℝ) := (w (k-2/3*a) + w (l-2/3*a))/2
def valid (k l a : ℝ) := 0 < k - 2/3*a ∧ 0 < l - 2/3*a
def matchW (k l n a : ℝ) := valid k l a ∧ 3*weight k l a = n*(1+a)

theorem noThree {k l n a b c : ℝ} (ha : matchW k l n a) (hb : matchW k l n b)
    (hc : matchW k l n c) (ab : a < b) (bc : b < c) : False := by
  have sec {x y : ℝ} (hx : matchW k l n x) (hy : matchW k l n y) (xy : x < y) :
      3*(gradW k x y + gradW l x y) = 2*n := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hx
    obtain ⟨⟨i₁,i₂⟩,i₃⟩ := hy
    unfold weight at h₃ i₃
    apply mul_left_cancel₀ (sub_pos.mpr xy).ne'
    linear_combination -3*(divW h₁ i₁) - 3*(divW h₂ i₂) + 2*i₃ - 2*h₃
  linarith only [sec ha hb ab,sec hb hc bc,gradLt hc.1.1 ab bc,gradLt hc.1.2 ab bc]

theorem collision {k l n a b c : ℝ} (ha : matchW k l n a) (hb : matchW k l n b)
    (hc : matchW k l n c) : a = b ∨ b = c ∨ c = a := by
  rcases lt_trichotomy a b with ab|ab|ab
  · rcases lt_trichotomy b c with bc|bc|bc
    · exact (noThree ha hb hc ab bc).elim
    · exact Or.inr (Or.inl bc)
    · rcases lt_trichotomy c a with ca|ca|ca
      · exact (noThree hc ha hb ca ab).elim
      · exact Or.inr (Or.inr ca)
      · exact (noThree ha hc hb ca bc).elim
  · exact Or.inl ab
  · rcases lt_trichotomy c b with cb|cb|cb
    · exact (noThree hc hb ha cb ab).elim
    · exact Or.inr (Or.inl cb.symm)
    · rcases lt_trichotomy c a with ca|ca|ca
      · exact (noThree hb hc ha cb ca).elim
      · exact Or.inr (Or.inr ca)
      · exact (noThree hb ha hc ab ca).elim




-- Coordinates a,b,c are twice the scalar projections onto the three vertices.
def rad (a b c : ℝ) := (a*a+b*b+c*c)/6
def shift (h z : ℝ) := 4/3*h*z
def baseQ (d z a b c : ℝ) := 1+2/3*(d+z^2+rad a b c)
def vert (h z k l a : ℝ) :=
  ((h-z)*w (k-2/3*a) - (h+z)*w (l-2/3*a))/2

def balance (h z k l a b c : ℝ) : Prop :=
  let n := weight k l a + weight k l b + weight k l c
  matchW k l n a ∧ matchW k l n b ∧ matchW k l n c ∧
  vert h z k l a + vert h z k l b + vert h z k l c = 0

def Equil (d h z a b c : ℝ) : Prop :=
  a + b + c = 0 ∧ balance h z (baseQ d z a b c - shift h z)
    (baseQ d z a b c + shift h z) a b c

theorem rotate (d h z a b c : ℝ) : Equil d h z a b c ↔ Equil d h z b c a := by
  have eq : baseQ d z b c a = baseQ d z a b c := by unfold baseQ rad; ring
  unfold Equil balance
  rw [eq]
  dsimp only
  rw [show b+c+a = a+b+c by ring]
  generalize (baseQ d z a b c - shift h z) = k
  generalize (baseQ d z a b c + shift h z) = l
  rw [show weight k l b + weight k l c + weight k l a =
    weight k l a + weight k l b + weight k l c by ring]
  rw [show vert h z k l b + vert h z k l c + vert h z k l a =
    vert h z k l a + vert h z k l b + vert h z k l c by ring]
  tauto

def orbit (a b c x : ℝ) : Prop :=
  (a = 2*x ∧ b = -x ∧ c = -x) ∨ (b = 2*x ∧ c = -x ∧ a = -x) ∨
  (c = 2*x ∧ a = -x ∧ b = -x)

theorem meridian (d h z a b c : ℝ) :
    Equil d h z a b c ↔ ∃ x, orbit a b c x ∧ Equil d h z (2*x) (-x) (-x) := by
  constructor
  · intro eq
    have es := eq.1
    obtain ⟨ha,hb,hc,_⟩ := eq.2
    rcases collision ha hb hc with e|e|e
    · refine ⟨-a, Or.inr (Or.inr ⟨by linarith,by ring,by linarith⟩),?_⟩
      rw [show 2*(-a) = c by linarith,neg_neg]
      have h' := (rotate d h z c a b).mpr eq
      rwa [← e] at h'
    · refine ⟨-b, Or.inl ⟨by linarith,by ring,by linarith⟩,?_⟩
      rw [show 2*(-b) = a by linarith,neg_neg]
      rwa [← e] at eq
    · refine ⟨-c, Or.inr (Or.inl ⟨by linarith,by ring,by linarith⟩),?_⟩
      rw [show 2*(-c) = b by linarith,neg_neg]
      have h' := (rotate d h z a b c).mp eq
      rwa [← e] at h'
  · rintro ⟨x,o,e⟩
    rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact e
    · exact (rotate ..).mpr e
    · exact (rotate ..).mp e

def good (p : P) (e : ℝ) :=
  0 < q (-2) p - e ∧ 0 < q (-2) p + e ∧ 0 < q 1 p - e ∧ 0 < q 1 p + e

def Critical (p : P) := X p * A p = 0 ∧ T p * B p = 0

theorem atVertex {p : P} {s h z : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (h₁ : 0 < q s p - shift h z) (h₂ : 0 < q s p + shift h z) :
    0 < r s p ∧ 0 < m s p ∧
    W s p = (w (q s p - shift h z) + w (q s p + shift h z))/2 ∧
    z*Z s p = ((h-z)*w (q s p - shift h z) - (h+z)*w (q s p + shift h z))/2 ∧
    L s p = (w5 (q s p - shift h z) + w5 (q s p + shift h z))/2 := by
  obtain ⟨hr,hm,hw,hv,hl⟩ := pair (show E p = (shift h z)^2 by
    unfold shift E; rw [←hh,←hz]; ring) h₁ h₂
  refine ⟨hr,hm,hw,?_,hl⟩
  unfold Z
  rw [hw,← hh]
  unfold shift at *
  linear_combination h/2*hv


def regular (p : P) := ∀ s : ℝ, s = -2 ∨ s = 1 → 0 < q s p ∧ E p < (q s p)^2

theorem reg : ∀ᶠ p in 𝓝 0, regular p := by
  have hh (s : ℝ) : ∀ᶠ p in 𝓝 0, 0 < q s p ∧ E p < (q s p)^2 := by
    have hc := (jq s).smooth.continuousAt
    exact (hc.eventually (lt_mem_nhds (show 0 < q s 0 by rw [(jq s).val]; norm_num))).and
      (jE.smooth.continuousAt.eventually_lt (hc.pow 2) (by rw [jE.val,(jq s).val]; norm_num))
  filter_upwards [hh (-2),hh 1] with p ha hb
  rintro s (rfl|rfl)
  · exact ha
  · exact hb

theorem posPair {p : P} {s h z : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (hr : regular p) (hs : s = -2 ∨ s = 1) :
    0 < q s p - shift h z ∧ 0 < q s p + shift h z := by
  obtain ⟨ha,hb⟩ := hr s hs
  have he : (shift h z)^2 = E p := by unfold E shift; rw [← hh,← hz]; ring
  have hq : |shift h z| < q s p :=
    (sq_lt_sq.mp (he.trans_lt hb)).trans_eq (abs_of_pos ha)
  exact ⟨sub_pos.mpr (abs_lt.mp hq).2,by linarith [(abs_lt.mp hq).1]⟩

theorem reduction {p : P} {h z : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (hr : regular p) :
    Equil (D p) h z (2*X p) (-X p) (-X p) ↔ Critical p := by
  obtain ⟨ha,hb⟩ := posPair hh hz hr (Or.inl rfl)
  obtain ⟨hc,hd⟩ := posPair hh hz hr (Or.inr rfl)
  obtain ⟨ra,ma,wa,za,_⟩ := atVertex hh hz ha hb
  obtain ⟨rb,mb,wb,zb,_⟩ := atVertex hh hz hc hd
  have e := factor ra rb ma mb
  let k := baseQ (D p) z (2*X p) (-X p) (-X p)
  have e₁ : k - shift h z - 2/3*(2*X p) = q (-2) p - shift h z := by
    unfold k baseQ rad q; rw [hz]; ring
  have e₂ : k + shift h z - 2/3*(2*X p) = q (-2) p + shift h z := by
    unfold k baseQ rad q; rw [hz]; ring
  have e₃ : k - shift h z - 2/3*(-X p) = q 1 p - shift h z := by
    unfold k baseQ rad q; rw [hz]; ring
  have e₄ : k + shift h z - 2/3*(-X p) = q 1 p + shift h z := by
    unfold k baseQ rad q; rw [hz]; ring
  have hez : z*B p = 0 ↔ T p*B p = 0 := by
    rw [← hz,mul_eq_zero,mul_eq_zero,sq_eq_zero_iff]
  unfold Equil balance matchW valid weight vert Critical
  dsimp only [k] at e₁ e₂ e₃ e₄
  rw [← hez]
  simp only [e₁,e₂,e₃,e₄,ha,hb,hc,hd,true_and,←wa,←wb,←za,←zb,e,B]
  constructor
  · rintro ⟨_,h₁,_,_,h₂⟩
    exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨by ring,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂]


-- Entries in the orthonormal vertex, transverse, vertical frame.
def R (p : P) := 2*((X p-1)*(X p-1))*L (-2) p +
  4*((X p+1/2)*(X p+1/2))*L 1 p - W (-2) p - 2*W 1 p
def N (p : P) := 0 - R p - Y p
def U (s : ℝ) (p : P) := L s p - 2/3 * H p *
  (q s p * V s p + 2*W s p) * (u s p * u s p)
def J (p : P) := 2*(X p-1)*U (-2) p + 4*(X p+1/2)*U 1 p
def minor (p : P) := R p*N p - T p*J p^2

open Jet
theorem jR : Jet R 0 (fun v => -2*D v + 5*X v + 14/3*T v) := by
  have h := x.sub (c 1)
  have k := x.add (c (1/2))
  have l := ((c 2).mul (h.mul h)).mul (jl (-2))
  have i := ((c 4).mul (k.mul k)).mul (jl 1)
  apply (((l.add i).sub (jw (-2))).sub ((c 2).mul (jw 1))).norm
  · ring
  · intro v; unfold dq; ring

theorem jN : Jet N 0 (fun v => 4*D v - 28/3*T v) :=
  (((c 0).sub jR).sub jY).norm (by ring) (by intro v; ring)

theorem jU (s : ℝ) : ∃ f, Jet (U s) (-2/3) f := by
  have h := ((c (2/3)).mul jH).mul (((jq s).mul (jv s)).add ((c 2).mul (jw s)))
  have e := (jl s).sub (h.mul ((ju s).mul (ju s)))
  exact ⟨_,e.changeVal (by ring)⟩

theorem jJ : ∃ f, Jet J 0 f := by
  obtain ⟨_,a⟩ := jU (-2)
  obtain ⟨_,b⟩ := jU 1
  have h := (((c 2).mul (x.sub (c 1))).mul a).add (((c 4).mul (x.add (c (1/2)))).mul b)
  exact ⟨_,h.changeVal (by ring)⟩

structure Path (g : ℝ → P) (v : P) : Prop where
  zero : g 0 = 0
  tan : HasDerivAt g v 0

variable {g : ℝ → P} {v : P}

theorem Path.slope (h : Path g v) {f l : P → ℝ} (a : Jet f 0 l) :
    Tendsto (fun d => f (g d) / d) (𝓝[≠] 0) (𝓝 (l v)) := by
  have he := a.diff.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h.tan h.zero.symm
  rw [a.lin] at he
  simpa only [Function.comp_apply,zero_add,h.zero,a.val,sub_zero,smul_eq_mul,
    div_eq_mul_inv,mul_comm] using hasDerivAt_iff_tendsto_slope_zero.mp he

theorem Path.det (h : Path g v) :
    Tendsto (fun d => minor (g d) / d^2) (𝓝[≠] 0)
      (𝓝 ((-2*D v + 5*X v + 14/3*T v)*(4*D v - 28/3*T v))) := by
  obtain ⟨f,hj⟩ := jJ
  have hc : Tendsto (fun d => J (g d)) (𝓝[≠] 0) (𝓝 0) := by
    have he := (hj.diff.continuousAt.comp_of_eq h.tan.continuousAt h.zero).tendsto
    rw [Function.comp_apply,h.zero,hj.val] at he
    exact he.mono_left nhdsWithin_le_nhds
  have he := ((h.slope jR).mul (h.slope jN)).sub
    (((h.slope Jet.t).mul (h.slope hj)).mul hc)
  rw [mul_zero,sub_zero] at he
  convert he using 1
  ext d
  unfold minor
  simp only [div_eq_mul_inv,inv_pow]
  ring


-- Standard Schur-complement criterion for inertia (R, Y, minor/R).
-- A negative block determinant gives one negative direction in that block.
-- A positive one gives zero or two, according to the sign of R.
def One (p : P) : Prop :=
  (minor p < 0 ∧ 0 < Y p) ∨ (0 < minor p ∧ 0 < R p ∧ Y p < 0)
def Two (p : P) : Prop :=
  (minor p < 0 ∧ Y p < 0) ∨ (0 < minor p ∧ R p < 0 ∧ 0 < Y p)

theorem bySign {a b : ℝ} {f : ℝ → ℝ} (h : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (ha : a < b) : ∀ᶠ d in 𝓝 0, d ≠ 0 → f d < b :=
  eventually_nhdsWithin_iff.mp (h.eventually_lt_const ha)

theorem byPos {a b : ℝ} {f : ℝ → ℝ} (h : Tendsto f (𝓝[≠] 0) (𝓝 a))
    (ha : b < a) : ∀ᶠ d in 𝓝 0, d ≠ 0 → b < f d :=
  eventually_nhdsWithin_iff.mp (h.eventually_const_lt ha)

lemma negR {a b : ℝ} (h : 0 < b) : a/b < 0 ↔ a < 0 := by
  rw [div_lt_iff₀ h,zero_mul]
lemma posN {a b : ℝ} (h : b < 0) : 0 < a/b ↔ a < 0 := by
  rw [lt_div_iff_of_neg h,zero_mul]
lemma negN {a b : ℝ} (h : b < 0) : a/b < 0 ↔ 0 < a := by
  rw [div_lt_iff_of_neg h,zero_mul]

theorem Path.plane (h : Path g vp) :
    ∀ᶠ d in 𝓝 0, (0 < d → 0 < X (g d) ∧ One (g d)) ∧
      (d < 0 → X (g d) < 0 ∧ Two (g d)) := by
  filter_upwards [byPos (h.slope Jet.x) (show 0 < X vp by norm_num [X,vp]),
    byPos (h.slope jR) (b:=0) (by norm_num [vp,D,X,T]),
    bySign (h.slope jY) (b:=0) (by norm_num [vp,D,X,T]),
    byPos h.det (b:=0) (by norm_num [vp,D,X,T])] with d hx hr hy hm
  constructor
  · intro e
    have l := e.ne'
    exact ⟨(div_pos_iff_of_pos_right e).mp (hx l),Or.inr
      ⟨(div_pos_iff_of_pos_right (sq_pos_of_ne_zero l)).mp (hm l),
       (div_pos_iff_of_pos_right e).mp (hr l),(negR e).mp (hy l)⟩⟩
  · intro e
    have l := e.ne
    exact ⟨(posN e).mp (hx l),Or.inr
      ⟨(div_pos_iff_of_pos_right (sq_pos_of_ne_zero l)).mp (hm l),
       (posN e).mp (hr l),(negN e).mp (hy l)⟩⟩

theorem Path.axis (h : Path g va) :
    ∀ᶠ d in 𝓝 0, (0 < d → 0 < T (g d) ∧ One (g d)) ∧ (d < 0 → T (g d) < 0) := by
  filter_upwards [byPos (h.slope Jet.t) (b:=0) (by norm_num [va,T]),
    byPos (h.slope jY) (b:=0) (by norm_num [va,D,X,T]),
    bySign h.det (b:=0) (by norm_num [va,D,X,T])] with d ht hy hm
  constructor
  · intro e
    exact ⟨(div_pos_iff_of_pos_right e).mp (ht e.ne'),Or.inl
      ⟨(negR (sq_pos_of_ne_zero e.ne')).mp (hm e.ne'),
       (div_pos_iff_of_pos_right e).mp (hy e.ne')⟩⟩
  · exact fun e => (posN e).mp (ht e.ne)

theorem Path.mixed (h : Path g vm) :
    ∀ᶠ d in 𝓝 0, (0 < d → X (g d) < 0 ∧ 0 < T (g d) ∧ Two (g d)) ∧
      (d < 0 → T (g d) < 0) := by
  filter_upwards [bySign (h.slope Jet.x) (b:=0) (by norm_num [vm,X]),
    byPos (h.slope Jet.t) (b:=0) (by norm_num [vm,T]),
    bySign (h.slope jR) (b:=0) (by norm_num [vm,D,X,T]),
    byPos (h.slope jY) (b:=0) (by norm_num [vm,D,X,T]),
    byPos h.det (b:=0) (by norm_num [vm,D,X,T])] with d hx ht hr hy hm
  constructor
  · intro e
    have l := e.ne'
    exact ⟨(negR e).mp (hx l),(div_pos_iff_of_pos_right e).mp (ht l),
      Or.inr ⟨(div_pos_iff_of_pos_right (sq_pos_of_ne_zero l)).mp (hm l),
       (negR e).mp (hr l),(div_pos_iff_of_pos_right e).mp (hy l)⟩⟩
  · exact fun e => (posN e).mp (ht e.ne)



def strength (d : ℝ) := w5 (1+2/3*d)
theorem centerValues {d : ℝ} (hd : 0 < 1/2+d) :
    0 < strength d ∧ R (line d) = -2*d*strength d ∧
    Y (line d) = -2*d*strength d ∧ N (line d) = 4*d*strength d ∧
    minor (line d) = -8*d^2*strength d^2 := by
  let q₀ := 1 + 2/3*d
  have hq : 0 < q₀ := by unfold q₀; linarith
  have eq (s : ℝ) : q s (line d) = q₀ := by simp [q,line,D,X,T,q₀]
  have hh : E (line d) = (0:ℝ)^2 := by simp [E,line,T]
  have hq' (s : ℝ) : W s (line d) = w q₀ ∧ L s (line d) = strength d := by
    obtain ⟨_,_,hw,_,hl⟩ := pair (s:=s) hh (by rw [eq,sub_zero]; exact hq)
      (by rw [eq,add_zero]; exact hq)
    rw [eq,sub_zero,add_zero] at hw hl
    change W s (line d) = w q₀ ∧ L s (line d) = w5 q₀
    constructor <;> linarith
  have he : w q₀ = q₀*strength d := by
    change ((Real.sqrt q₀)^3)⁻¹ = q₀*((Real.sqrt q₀)^5)⁻¹
    have h := Real.sqrt_pos.mpr hq
    field_simp
    rw [show (5:ℕ) = 2+3 by decide,pow_add,Real.sq_sqrt hq.le]
  have hr : R (line d) = -2*d*strength d := by
    unfold R
    rw [(hq' (-2)).1,(hq' 1).1,(hq' (-2)).2,(hq' 1).2,he,show X (line d) = 0 by rfl]
    unfold q₀; ring
  have hy : Y (line d) = -2*d*strength d := by
    unfold Y
    rw [(hq' (-2)).1,(hq' 1).1,(hq' 1).2,he]
    unfold q₀; ring
  have hn : N (line d) = 4*d*strength d := by unfold N; rw [hr,hy]; ring
  refine ⟨?_,hr,hy,hn,?_⟩
  · change 0 < ((Real.sqrt q₀)^5)⁻¹
    positivity
  · unfold minor
    rw [hr,hn,show T (line d) = 0 by rfl]
    ring

theorem center {d : ℝ} (hd : 0 < 1/2+d) :
    (minor (line d) * Y (line d) = 0 ↔ d = 0) ∧
    (d < 0 → One (line d)) ∧ (0 < d → Two (line d)) := by
  obtain ⟨hl,_,hy,_,hm⟩ := centerValues hd
  have neg (hne : d ≠ 0) : minor (line d) < 0 := by
    rw [hm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hne))
      (by positivity)
  refine ⟨?_,?_,?_⟩
  · rw [hm,hy]
    simp [hl.ne']
  · intro e
    refine Or.inl ⟨neg e.ne,?_⟩
    rw [hy]
    exact mul_pos (mul_pos_of_neg_of_neg (by norm_num) e) hl
  · intro e
    refine Or.inl ⟨neg e.ne',?_⟩
    rw [hy]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) e) hl


def fifth (a b : ℝ) := (w5 a + w5 b)/2
def cross (h z a b : ℝ) := ((z-h)*w5 a + (z+h)*w5 b)/2

theorem oneFifth {a : ℝ} (ha : 0 < a) : a*w5 a = w a := by
  unfold w5 w
  have h := Real.sqrt_pos.mpr ha
  field_simp
  rw [show (5:ℕ) = 2+3 by decide,pow_add,Real.sq_sqrt ha.le]

theorem mixedEntry {p : P} {h z s : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (hr : regular p) (hs : s = -2 ∨ s = 1) :
    z * U s p = cross h z (q s p - shift h z) (q s p + shift h z) := by
  obtain ⟨ha,hb⟩ := posPair hh hz hr hs
  have he : E p = (shift h z)^2 := by unfold E shift; rw [←hh,←hz]; ring
  obtain ⟨hr',_,hw,hv,hl⟩ := pair he ha hb
  let a := q s p - shift h z
  let b := q s p + shift h z
  have eq : (r s p)^2 = a*b := by
    rw [show r s p ^ 2 = q s p*q s p - E p from Real.sq_sqrt (Real.sqrt_pos.mp hr').le,he]
    unfold a b; ring
  have ea : a*w5 a = w a := oneFifth ha
  have eb : b*w5 b = w b := oneFifth hb
  have ev : shift h z*(q s p * V s p + 2*W s p)*(u s p*u s p) = w5 a - w5 b := by
    rw [mul_add, mul_left_comm (shift h z) (q s p),hv,hw]
    unfold u
    rw [← mul_inv,← pow_two,eq,← div_eq_mul_inv,div_eq_iff (mul_pos ha hb).ne']
    change q s p * (w a - w b) + shift h z * (2 * ((w a + w b) / 2)) = _
    rw [←ea,←eb]
    unfold a b; ring
  unfold U cross
  rw [hl,←hh]
  unfold a b at ev
  unfold shift at *
  linear_combination -h/2*ev


-- Average over the two layers. The overall scale is positive.
def lay (f : ℝ → ℝ) (p : P) (h z s : ℝ) :=
  (f (q s p - shift h z) + f (q s p + shift h z))/2
def along (p : P) (h z s : ℝ) :=
  (z-h)^2*w5 (q s p - shift h z) + (z+h)^2*w5 (q s p + shift h z) - lay w p h z s
def radial (p : P) (h z : ℝ) :=
  2*(X p-1)^2*lay w5 p h z (-2) + 4*(X p+1/2)^2*lay w5 p h z 1 -
    lay w p h z (-2) - 2*lay w p h z 1
def angular (p : P) (h z : ℝ) := 3*lay w5 p h z 1 - lay w p h z (-2) - 2*lay w p h z 1
def axial (p : P) (h z : ℝ) := along p h z (-2) + 2*along p h z 1
def off (p : P) (h z : ℝ) :=
  2*(X p-1)*cross h z (q (-2) p - shift h z) (q (-2) p + shift h z) +
  4*(X p+1/2)*cross h z (q 1 p - shift h z) (q 1 p + shift h z)

theorem along_eq {p : P} {h z s : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (hr : regular p) (hs : s = -2 ∨ s = 1) :
    along p h z s = 2*W s p - 2*(1+X p*X p+s*X p)*L s p := by
  obtain ⟨ha,hb⟩ := posPair hh hz hr hs
  obtain ⟨_,_,hw,_,hl⟩ := atVertex hh hz ha hb
  have ea := oneFifth ha
  have eb := oneFifth hb
  have e₁ : (z-h)^2 = 3/2*(q s p-shift h z) - (1+X p*X p+s*X p) := by
    unfold q shift; unfold H at hh; nlinarith
  have e₂ : (z+h)^2 = 3/2*(q s p+shift h z) - (1+X p*X p+s*X p) := by
    unfold q shift; unfold H at hh; nlinarith
  unfold along lay
  rw [hw,hl,e₁,e₂]
  linear_combination 3/2*ea + 3/2*eb

theorem entries {p : P} {h z : ℝ} (hh : h^2 = H p) (hz : z^2 = T p)
    (hr : regular p) :
    radial p h z = R p ∧ angular p h z = Y p ∧ axial p h z = N p ∧
    off p h z = z*J p ∧ radial p h z * axial p h z - off p h z ^ 2 = minor p := by
  obtain ⟨ha,hb⟩ := posPair hh hz hr (Or.inl rfl)
  obtain ⟨hc,hd⟩ := posPair hh hz hr (Or.inr rfl)
  obtain ⟨_,_,wa,_,la⟩ := atVertex hh hz ha hb
  obtain ⟨_,_,wb,_,lb⟩ := atVertex hh hz hc hd
  have a : radial p h z = R p := by
    unfold radial lay R; rw [wa,wb,la,lb]; ring
  have b : angular p h z = Y p := by
    unfold angular lay Y; rw [wa,wb,lb]
  have c : axial p h z = N p := by
    unfold axial N R Y
    rw [along_eq hh hz hr (Or.inl rfl),along_eq hh hz hr (Or.inr rfl)]
    ring
  have e : off p h z = z*J p := by
    unfold off J
    rw [←mixedEntry hh hz hr (Or.inl rfl),←mixedEntry hh hz hr (Or.inr rfl)]
    ring
  exact ⟨a,b,c,e,by rw [a,c,e,mul_pow,hz]; rfl⟩



def Listed (f g k : ℝ → P) (p : P) :=
  p = line (D p) ∨ (D p ≠ 0 ∧ p = f (D p)) ∨
    (0 < D p ∧ (p = g (D p) ∨ p = k (D p)))

structure Family (f g k : ℝ → P) : Prop where
  plane : Graph A T vp f
  axis : Graph X B va g
  mix : Graph A B vm k

structure Data (f g k : ℝ → P) (d : ℝ) : Prop where
  pl : D (f d) = d ∧ A (f d) = 0 ∧ T (f d) = 0
  ax : D (g d) = d ∧ X (g d) = 0 ∧ B (g d) = 0
  mi : D (k d) = d ∧ A (k d) = 0 ∧ B (k d) = 0
  neg : d < 0 → X (f d) < 0 ∧ Two (f d) ∧ T (g d) < 0 ∧ T (k d) < 0
  pos : 0 < d → 0 < X (f d) ∧ One (f d) ∧ 0 < T (g d) ∧ One (g d) ∧
    X (k d) < 0 ∧ 0 < T (k d) ∧ Two (k d)

variable {f g k : ℝ → P}
theorem Family.data (a : Family f g k) : ∀ᶠ d in 𝓝 0, Data f g k d := by
  have hp : Path f vp := ⟨a.plane.zero,a.plane.tangent⟩
  have ha : Path g va := ⟨a.axis.zero,a.axis.tangent⟩
  have hm : Path k vm := ⟨a.mix.zero,a.mix.tangent⟩
  filter_upwards [a.plane.root,a.axis.root,a.mix.root,hp.plane,ha.axis,hm.mixed]
    with d hf hg hk pp aa mm
  exact ⟨hf,hg,hk,fun e => ⟨(pp.2 e).1,(pp.2 e).2,aa.2 e,mm.2 e⟩,
    fun e => ⟨(pp.1 e).1,(pp.1 e).2,(aa.1 e).1,(aa.1 e).2,mm.1 e⟩⟩

theorem Family.list (a : Family f g k) :
    ∀ᶠ p in 𝓝 0, 0 ≤ T p → (Critical p ↔ Listed f g k p) := by
  have e : Tendsto D (𝓝 0) (𝓝 0) := Jet.d.diff.continuousAt.tendsto
  filter_upwards [a.plane.only,a.axis.only,a.mix.only,e.eventually a.data] with p hp ha hm b
  intro ht
  by_cases hd : D p = 0
  · have zero : Critical p → p = 0 := by
      rintro ⟨i,j⟩
      rcases mul_eq_zero.mp i with i|i <;> rcases mul_eq_zero.mp j with j|j
      · exact Prod.ext hd (Prod.ext i j)
      · rw [ha i j,hd,a.axis.zero]
      · rw [hp i j,hd,a.plane.zero]
      · rw [hm i j,hd,a.mix.zero]
    simp only [Listed,hd,ne_eq,not_true_eq_false,lt_self_iff_false,false_and,or_false]
    exact ⟨zero,fun h => by rw [h]; exact ⟨zero_mul _,zero_mul _⟩⟩
  constructor
  · rintro ⟨i,j⟩
    rcases mul_eq_zero.mp i with i|i <;> rcases mul_eq_zero.mp j with j|j
    · exact Or.inl (Prod.ext rfl (Prod.ext i j))
    · have x := ha i j
      have hl : 0 < D p := by
        rcases lt_or_gt_of_ne hd with l|l
        · exact (not_lt_of_ge ht (by rw [x]; exact (b.neg l).2.2.1)).elim
        · exact l
      exact Or.inr (Or.inr ⟨hl,Or.inl x⟩)
    · exact Or.inr (Or.inl ⟨hd,hp i j⟩)
    · have x := hm i j
      have hl : 0 < D p := by
        rcases lt_or_gt_of_ne hd with l|l
        · exact (not_lt_of_ge ht (by rw [x]; exact (b.neg l).2.2.2)).elim
        · exact l
      exact Or.inr (Or.inr ⟨hl,Or.inr x⟩)
  · rintro (h|⟨_,h⟩|⟨_,h|h⟩) <;> rw [h] <;> unfold Critical
    · exact ⟨zero_mul _,zero_mul _⟩
    · rw [b.pl.2.1,b.pl.2.2,mul_zero,zero_mul]; exact ⟨rfl,rfl⟩
    · rw [b.ax.2.1,b.ax.2.2,mul_zero,zero_mul]; exact ⟨rfl,rfl⟩
    · rw [b.mi.2.1,b.mi.2.2,mul_zero,mul_zero]; exact ⟨rfl,rfl⟩


theorem Path.into {w : ℝ → P} {u : P} (h : Path w u) {S : Set P} (hs : S ∈ 𝓝 (0:P)) :
    ∀ᶠ d in 𝓝 0, w d ∈ S := by
  have hc := h.tan.continuousAt.tendsto
  rw [h.zero] at hc
  exact hc hs

-- The neighbourhood is in (d,x,z²); the orbit contains every orientation.
def Neighborhood (S : Set P) (d z a b c : ℝ) : Prop :=
  (d,-a,z^2) ∈ S ∧ (d,-b,z^2) ∈ S ∧ (d,-c,z^2) ∈ S

theorem inSet {S : Set P} {d z a b c x : ℝ} (h : Neighborhood S d z a b c)
    (e : orbit a b c x) : (d,x,z^2) ∈ S := by
  rcases e with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩
  · simpa using h.2.1
  · simpa using h.2.2
  · simpa using h.1

theorem allOrbits {S : Set P}
    (ok : ∀ p ∈ S, regular p ∧ (0 ≤ T p → (Critical p ↔ Listed f g k p)))
    {d h z i j l : ℝ} (hh : h^2 = 1/2+d) (nh : Neighborhood S d z i j l) :
    Equil d h z i j l ↔ ∃ x, orbit i j l x ∧ Listed f g k (d,x,z^2) := by
  rw [meridian]
  apply exists_congr
  intro x
  apply and_congr_right
  intro ho
  have e := ok _ (inSet nh ho)
  exact (reduction (p:=(d,x,z^2)) hh rfl e.1).trans (e.2 (sq_nonneg z))

def other (p : P) : P := (D p,-2*X p,T p)
def Inside (S : Set P) (p : P) := p ∈ S ∧ other p ∈ S
theorem both {w : ℝ → P} {u : P} (h : Path w u) {S : Set P} (hs : S ∈ 𝓝 (0:P)) :
    ∀ᶠ d in 𝓝 0, Inside S (w d) := by
  have hc : Continuous other := by unfold other D X T; fun_prop
  have he : Tendsto other (𝓝 0) (𝓝 0) := by
    have he := hc.tendsto 0
    rw [show other 0 = 0 by ext <;> simp [other,D,X,T]] at he
    exact he
  exact (h.into hs).and (h.into (he hs))

def Block (p : P) (h z : ℝ) :=
  radial p h z = R p ∧ angular p h z = Y p ∧ axial p h z = N p ∧
    off p h z = z*J p ∧ radial p h z * axial p h z - off p h z ^ 2 = minor p

theorem prism :
    ∃ (f g k : ℝ → P) (S : Set P), Family f g k ∧ S ∈ 𝓝 (0:P) ∧
    (∀ᶠ d in 𝓝 0, Data f g k d ∧ Inside S (line d) ∧ Inside S (f d) ∧
      Inside S (g d) ∧ Inside S (k d)) ∧
    (∀ d h z a b c : ℝ, h^2 = 1/2+d → Neighborhood S d z a b c →
      (Equil d h z a b c ↔ ∃ x, orbit a b c x ∧ Listed f g k (d,x,z^2))) ∧
    (∀ p ∈ S, ∀ h z : ℝ, h^2 = H p → z^2 = T p → Block p h z) ∧
    (∀ d : ℝ, 0 < 1/2+d → (minor (line d) * Y (line d) = 0 ↔ d = 0) ∧
      (d < 0 → One (line d)) ∧ (0 < d → Two (line d))) := by
  obtain ⟨f,hf⟩ := gp
  obtain ⟨g,hg⟩ := ga
  obtain ⟨k,hk⟩ := gm
  have a : Family f g k := ⟨hf,hg,hk⟩
  let S := {p : P | regular p ∧ (0 ≤ T p → (Critical p ↔ Listed f g k p))}
  have hs : S ∈ 𝓝 (0:P) := reg.and a.list
  have h₀ : Path line (line 1) :=
    ⟨rfl,(hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) ((0,0):ℝ × ℝ))⟩
  have h₁ : Path f vp := ⟨hf.zero,hf.tangent⟩
  have h₂ : Path g va := ⟨hg.zero,hg.tangent⟩
  have h₃ : Path k vm := ⟨hk.zero,hk.tangent⟩
  refine ⟨f,g,k,S,a,hs,?_,?_,?_,fun _ => center⟩
  · exact a.data.and ((both h₀ hs).and ((both h₁ hs).and ((both h₂ hs).and (both h₃ hs))))
  · exact fun _ _ _ _ _ _ hh nh => allOrbits (S:=S) (fun _ e => e) hh nh
  · exact fun _ hp _ _ hh hz => entries hh hz hp.1

#print axioms centerValues
#print axioms prism


theorem member {S : Set P} {p : P} (hi : Inside S p) {z : ℝ} (hz : z^2 = T p) :
    Neighborhood S (D p) z (2*X p) (-X p) (-X p) := by
  unfold Neighborhood
  rw [hz,neg_neg,←neg_mul]
  exact ⟨hi.2,hi.1,hi.1⟩

theorem heights {t z : ℝ} (ht : 0 < t) :
    z^2 = t ↔ z = Real.sqrt t ∨ z = -Real.sqrt t := by
  exact (show z^2 = t ↔ z^2 = (Real.sqrt t)^2 by rw [Real.sq_sqrt ht.le]).trans
    sq_eq_sq_iff_eq_or_eq_neg

theorem orbit_unique {a b c x y : ℝ} (hx : orbit a b c x) (hy : orbit a b c y) :
    x = y := by
  rcases hx with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩ <;>
    rcases hy with ⟨i₁,i₂,i₃⟩|⟨i₁,i₂,i₃⟩|⟨i₁,i₂,i₃⟩ <;> linarith

#print axioms member
#print axioms heights
#print axioms orbit_unique

end Tri




