import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two inverse powers at the vertices of a square

The physical coordinates are X = (u+v)/2 and Y = (u-v)/2.
The vertices are (±1,±1). The four squared distances are C ± 2u and C ± 2v.
Theorems stationary_iff, classification, onset and many concern the original
potential through its two partial derivatives. G uses the bounded parameter
a/(1+a) to retain analyticity across the endpoints of the radial interval.
-/
noncomputable section
open Real Set
namespace Square

def K (p q a z : ℝ) := z ^ (-p/2) + a * z ^ (-q/2)
def W (p q a z : ℝ) := p * z ^ (-p/2-1) + a * (q * z ^ (-q/2-1))
def C (u v : ℝ) := 2 + (u^2 + v^2)/2
def total (w : ℝ → ℝ) (c u v : ℝ) :=
  w (c-2*u) + w (c+2*u) + (w (c-2*v) + w (c+2*v))
def V (p q a u v : ℝ) := total (K p q a) (C u v) u v
def OK (u v : ℝ) := 0 < C u v - 2*|u| ∧ 0 < C u v - 2*|v|
def Stationary (p q a u v : ℝ) := OK u v ∧
  deriv (fun x => V p q a x v) u = 0 ∧ deriv (V p q a u) v = 0
def E (w : ℝ → ℝ) (c s x : ℝ) := 2*(w (c-2*x) - w (c+2*x)) - x*s
def Both (w : ℝ → ℝ) (u v : ℝ) :=
  let c := C u v
  let s := total w c u v
  OK u v ∧ E w c s u = 0 ∧ E w c s v = 0

variable {p q a u v x y z c s : ℝ}

lemma wpos (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hz : 0 < z) :
    0 < W p q a z := by unfold W; positivity

lemma kernelD {f : ℝ → ℝ} {d : ℝ} (p q a : ℝ)
    (h : HasDerivAt f d x) (hz : 0 < f x) :
    HasDerivAt (fun t => K p q a (f t)) (-d * W p q a (f x) / 2) x := by
  convert (h.rpow_const (p := -p/2) (Or.inl hz.ne')).add
    ((h.rpow_const (p := -q/2) (Or.inl hz.ne')).const_mul a) using 1
  unfold W
  ring

lemma dV (p q a : ℝ) (h : OK u v) :
    deriv (fun x => V p q a x v) u =
      E (W p q a) (C u v) (total (W p q a) (C u v) u v) u / 2 := by
  have hc : HasDerivAt (fun x => C x v) u u := by
    convert (((hasDerivAt_id' u).pow 2 |>.add_const (v^2)).div_const 2).const_add 2 using 1
    norm_num

  have hu := le_abs_self u
  have hu' := neg_le_abs u
  have hv := le_abs_self v
  have hv' := neg_le_abs v
  obtain ⟨h₁,h₂⟩ := h
  have d := (hasDerivAt_id' u).const_mul 2
  have hA := kernelD p q a (hc.sub d) (by linarith)
  have hB := kernelD p q a (hc.add d) (by linarith)
  have hC := kernelD p q a (hc.sub_const (2*v)) (by linarith)
  have hD := kernelD p q a (hc.add_const (2*v)) (by linarith)
  convert ((hA.add hB).add (hC.add hD)).deriv using 1
  unfold E total
  ring

lemma field_iff : Stationary p q a u v ↔ Both (W p q a) u v := by
  by_cases h : OK u v
  · have hc : C v u = C u v := by unfold C; ring
    have hv : OK v u := by unfold OK; rw [hc]; exact h.symm
    have he : V p q a u = fun t => V p q a t u := by
      funext t
      unfold V total
      rw [show C t u = C u t by unfold C; ring, add_comm (_ + _) (_ + _)]
    have ht : total (W p q a) (C u v) v u = total (W p q a) (C u v) u v :=
      add_comm _ _
    unfold Stationary Both
    dsimp only
    rw [dV p q a h, he, dV p q a hv, hc, ht]
    simp
  · simp [Stationary, Both, h]

def W1 (p q a z : ℝ) :=
  p * (-p/2-1) * z ^ (-p/2-1-1) + a * (q * (-q/2-1) * z ^ (-q/2-1-1))
def W2 (p q a z : ℝ) :=
  p * (-p/2-1) * (-p/2-1-1) * z ^ (-p/2-1-1-1) +
  a * (q * (-q/2-1) * (-q/2-1-1) * z ^ (-q/2-1-1-1))

lemma dw (p q a : ℝ) (h : 0 < z) : HasDerivAt (W p q a) (W1 p q a z) z := by
  convert ((hasDerivAt_rpow_const (p := -p/2-1) (Or.inl h.ne')).const_mul p).add
    (((hasDerivAt_rpow_const (p := -q/2-1) (Or.inl h.ne')).const_mul q).const_mul a) using 1
  unfold W1
  ring

lemma dw1 (p q a : ℝ) (h : 0 < z) : HasDerivAt (W1 p q a) (W2 p q a z) z := by
  convert ((hasDerivAt_rpow_const (p := -p/2-1-1) (Or.inl h.ne')).const_mul (p*(-p/2-1))).add
    (((hasDerivAt_rpow_const (p := -q/2-1-1) (Or.inl h.ne')).const_mul (q*(-q/2-1))).const_mul a) using 1
  unfold W2
  ring

lemma w2anti (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hx : 0 < x) (hy : x < y) :
    W2 p q a y < W2 p q a x := by
  have one (r : ℝ) (hr : 0 < r) :
      r * (-r/2-1) * (-r/2-1-1) * y ^ (-r/2-1-1-1) <
      r * (-r/2-1) * (-r/2-1-1) * x ^ (-r/2-1-1-1) := by
    apply mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx hy (by linarith))
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr (by linarith)) (by linarith)
  exact add_lt_add_of_lt_of_le (one p hp) (mul_le_mul_of_nonneg_left (one q hq).le ha)

def E1 (p q a c s x : ℝ) := -4*(W1 p q a (c-2*x) + W1 p q a (c+2*x)) - s
lemma de (p q a s : ℝ) (hx : 0 ≤ x) (hc : 2*x < c) :
    HasDerivAt (E (W p q a) c s) (E1 p q a c s x) x := by
  have d := (hasDerivAt_id' x).const_mul 2
  convert ((((dw p q a (show 0 < c-2*x by linarith)).comp x (d.const_sub c)).sub
    ((dw p q a (show 0 < c+2*x by linarith)).comp x (d.const_add c))).const_mul 2).sub
      ((hasDerivAt_id' x).mul_const s) using 1
  unfold E1
  ring

lemma de1 (p q a s : ℝ) (hx : 0 ≤ x) (hc : 2*x < c) :
    HasDerivAt (E1 p q a c s)
      (8*(W2 p q a (c-2*x) - W2 p q a (c+2*x))) x := by
  have d := (hasDerivAt_id' x).const_mul 2
  convert ((((dw1 p q a (show 0 < c-2*x by linarith)).comp x (d.const_sub c)).add
    ((dw1 p q a (show 0 < c+2*x by linarith)).comp x (d.const_add c))).const_mul (-4)).sub_const s using 1
  ring

lemma one_zero (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hx : 0 < x) (hxy : x < y) (hy : 2*y < c)
    (ex : E (W p q a) c s x = 0) (ey : E (W p q a) c s y = 0) : False := by
  have step {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ y)
      (eq : E (W p q a) c s l = E (W p q a) c s r) :
      ∃ b ∈ Ioo l r, E1 p q a c s b = 0 := by
    apply exists_hasDerivAt_eq_zero hlr _ eq
    · intro b hb
      exact de p q a s (hl.trans hb.1.le) (by linarith [hb.2])
    · intro b hb
      exact (de p q a s (hl.trans hb.1) (by linarith [hb.2])).continuousAt.continuousWithinAt
  obtain ⟨b,⟨hb,hb'⟩,eb⟩ := step le_rfl hx hxy.le (by rw [ex]; simp [E])
  obtain ⟨d,⟨hd,hd'⟩,ed⟩ := step hx.le hxy le_rfl (ex.trans ey.symm)
  have cont : ContinuousOn (E1 p q a c s) (Icc b d) := fun z hz =>
    (de1 p q a s (hb.le.trans hz.1) (by linarith [hz.2])).continuousAt.continuousWithinAt
  obtain ⟨z,⟨hz,hz'⟩,ez⟩ := exists_hasDerivAt_eq_zero (f' := fun z =>
    8*(W2 p q a (c-2*z) - W2 p q a (c+2*z))) (hb'.trans hd) cont
    (eb.trans ed.symm) (fun z hz => de1 p q a s (hb.le.trans hz.1.le) (by linarith [hz.2]))
  have hh := w2anti hp hq ha (show 0 < c-2*z by linarith) (show c-2*z < c+2*z by linarith)

  linarith


lemma zwanti (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hx : 0 < x) (hy : x < y) :
    y * W p q a y < x * W p q a x := by
  have eq (r : ℝ) (hr : 0 < r) :
      r * W p q a r = p * r ^ (-p/2) + a * (q * r ^ (-q/2)) := by
    unfold W
    rw [show r ^ (-p/2) = r ^ (-p/2-1) * r by
          simpa using (Real.rpow_add_one hr.ne' (-p/2-1)),
        show r ^ (-q/2) = r ^ (-q/2-1) * r by
          simpa using (Real.rpow_add_one hr.ne' (-q/2-1))]
    ring
  rw [eq y (hx.trans hy), eq x hx]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx hy (by linarith)) hp)
    (mul_le_mul_of_nonneg_left
      (mul_lt_mul_of_pos_left (rpow_lt_rpow_of_neg hx hy (by linarith)) hq).le ha)

lemma vertex (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hu : 0 < u)
    (h : Both (W p q a) u 0) : False := by
  have hc : C u 0 = 2 + u^2/2 := by unfold C; ring
  have hl := h.1.1
  rw [abs_of_pos hu] at hl
  have hm : 0 < C u 0 := by linarith
  have hr : 0 < C u 0 + 2*u := by linarith
  have e := h.2.1
  unfold E total at e
  simp only [mul_zero, sub_zero, add_zero] at e
  have L := wpos hp hq ha hl
  have R := wpos hp hq ha hr
  have M := wpos hp hq ha hm
  by_cases hu' : u < 2
  · have l := zwanti hp hq ha hl (show C u 0 - 2*u < C u 0 by linarith)
    have r := zwanti hp hq ha hm (show C u 0 < C u 0 + 2*u by linarith)
    rw [hc] at l r e
    rw [hc] at M
    have h₁ := mul_lt_mul_of_pos_left l (show 0 < 2+u by linarith)
    have h₂ := mul_lt_mul_of_pos_left r (show 0 < 2-u by linarith)
    have h₃ := congrArg (fun t : ℝ => (2-u)*(2+u)*t) e
    dsimp only at h₃
    linarith only [h₁,h₂,h₃,show 0 < u^3 * W p q a (2+u^2/2) by positivity]
  · linarith only [e, mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hu')) L.le,
      mul_pos (show 0 < 2+u by linarith) R, mul_pos hu M]

lemma swap {w : ℝ → ℝ} (h : Both w u v) : Both w v u := by
  unfold Both OK at *
  dsimp only at *
  rw [show C v u = C u v by unfold C; ring,
    show total w (C u v) v u = total w (C u v) u v from add_comm _ _]
  exact ⟨h.1.symm,h.2.2,h.2.1⟩

lemma flip {w : ℝ → ℝ} : Both w (-u) v ↔ Both w u v := by
  have ht : total w (C u v) (-u) v = total w (C u v) u v := by
    unfold total
    rw [mul_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm (w _) (w _)]
  unfold Both OK
  dsimp only
  rw [show C (-u) v = C u v by unfold C; ring, abs_neg, ht]
  have he (s : ℝ) : E w (C u v) s (-u) = -E w (C u v) s u := by
    unfold E
    rw [mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  rw [he, neg_eq_zero]

lemma mag {w : ℝ → ℝ} : Both w |u| |v| ↔ Both w u v := by
  have f (x y : ℝ) : Both w |x| y ↔ Both w x y := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,flip]
  rw [f]
  exact ⟨fun h => swap ((f v u).mp (swap h)),fun h => swap ((f v u).mpr (swap h))⟩

lemma equal_mag (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (h : Both (W p q a) u v) :
    |u| = |v| := by
  have aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (b : Both (W p q a) x y) : False := by
    rcases hx.eq_or_lt with hx|hx
    · subst x; exact vertex hp hq ha hxy (swap b)
    have hy := b.1.2
    rw [abs_of_pos (hx.trans hxy)] at hy
    exact one_zero hp hq ha hx hxy (by linarith) b.2.1 b.2.2
  exact le_antisymm (le_of_not_gt fun e => aux (abs_nonneg _) e (swap (mag.mpr h)))
    (le_of_not_gt fun e => aux (abs_nonneg _) e (mag.mpr h))

def A (x : ℝ) := 1+(1-x)^2
def B (x : ℝ) := 1+(1+x)^2
def F (p x : ℝ) := p*((1-x)*A x ^ (-p/2-1) - (1+x)*B x ^ (-p/2-1))
def Rad (p q a x : ℝ) := F p x + a * F q x
lemma ap (x : ℝ) : 0 < A x := by unfold A; positivity
lemma bp (x : ℝ) : 0 < B x := by unfold B; positivity

lemma diag (hx : 0 ≤ x) : Both (W p q a) x x ↔ Rad p q a x = 0 := by
  have h : OK x x := by
    unfold OK
    rw [abs_of_nonneg hx,show C x x - 2*x = A x by unfold C A; ring]
    exact ⟨ap x, ap x⟩
  have e : E (W p q a) (C x x) (total (W p q a) (C x x) x x) x = 2*Rad p q a x := by
    unfold E total
    rw [show C x x - 2*x = A x by unfold C A; ring,
        show C x x + 2*x = B x by unfold C B; ring]
    unfold W Rad F
    ring
  simp [Both,h,e]

theorem stationary_iff (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) :
    Stationary p q a u v ↔ |u| = |v| ∧ Rad p q a |u| = 0 := by
  rw [field_iff]
  constructor
  · intro h
    have e := equal_mag hp hq ha h
    have b := mag.mpr h
    rw [← e] at b
    exact ⟨e,(diag (abs_nonneg u)).mp b⟩
  · rintro ⟨e,h⟩
    apply mag.mp
    rw [← e]
    exact (diag (abs_nonneg u)).mpr h
end Square

noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
variable {p q a x y r : ℝ}

lemma anaPow {g : ℝ → ℝ} (h : AnalyticAt ℝ g x) (hg : ∀ z, 0 < g z) (s : ℝ) :
    AnalyticAt ℝ (fun z => g z ^ s) x := by
  have e : (fun z => g z ^ s) = fun z => exp (log (g z) * s) :=
    funext fun z => Real.rpow_def_of_pos (hg z) s
  rw [e]
  exact ((h.log (hg x)).mul analyticAt_const).rexp'

lemma anaF (p x : ℝ) : AnalyticAt ℝ (F p) x := by
  have d : AnalyticAt ℝ (fun z : ℝ => z) x := analyticAt_id
  have c : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) x := analyticAt_const
  have ha : AnalyticAt ℝ A x := c.add ((c.sub d).pow 2)
  have hb : AnalyticAt ℝ B x := c.add ((c.add d).pow 2)
  exact analyticAt_const.mul (((c.sub d).mul (anaPow ha ap _)).sub
    ((c.add d).mul (anaPow hb bp _)))

lemma cf (p : ℝ) : Continuous (F p) :=
  continuous_iff_continuousAt.mpr fun x => (anaF p x).continuousAt

def J (p x : ℝ) := (1+p/2)*(log (B x) - log (A x)) - (log (1+x) - log (1-x))
def M (p x : ℝ) := 4*(1+p/2)*((2-x^2)*(1-x^2)) - 2*(4+x^4)
def D (p x : ℝ) := M p x / ((4+x^4)*(1-x^2))

lemma Jsign (hp : 0 < p) (hx : 0 ≤ x) (h1 : x < 1) :
    (0 < F p x ↔ 0 < J p x) ∧ (F p x < 0 ↔ J p x < 0) := by
  have l : 0 < 1-x := by linarith
  have r : 0 < 1+x := by linarith
  have ha := ap x
  have hb := bp x
  have u : 0 < (1-x)*A x ^ (-p/2-1) := by positivity
  have v : 0 < (1+x)*B x ^ (-p/2-1) := by positivity
  unfold F J
  have pn (z : ℝ) : p*z < 0 ↔ z < 0 := by
    exact ⟨fun e => lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg hp.le h)) e,
      fun h => mul_neg_of_pos_of_neg hp h⟩
  rw [mul_pos_iff_of_pos_left hp, pn,sub_pos,sub_neg,
      ← log_lt_log_iff v u,← log_lt_log_iff u v,
      log_mul l.ne' (Real.rpow_pos_of_pos ha _).ne',
      log_mul r.ne' (Real.rpow_pos_of_pos hb _).ne',log_rpow ha,log_rpow hb]
  constructor <;> constructor <;> intro h <;> linarith

lemma Jder (p : ℝ) (hx : 0 ≤ x) (h1 : x < 1) : HasDerivAt (J p) (D p x) x := by
  have l : 0 < 1-x := by linarith
  have r : 0 < 1+x := by linarith
  have da := (hasDerivAt_id' x).const_sub 1
  have db := (hasDerivAt_id' x).const_add 1
  have hA := ((da.pow 2).const_add 1).log (ap x).ne'
  have hB := ((db.pow 2).const_add 1).log (bp x).ne'
  convert ((hB.sub hA).const_mul (1+p/2)).sub ((db.log r.ne').sub (da.log l.ne')) using 1
  unfold D M
  have h : 0 < 1-x^2 := by nlinarith
  have i : 0 < 4+x^4 := by positivity
  have a1 : 0 < 1+(1-x)^2 := ap x
  have b1 : 0 < 1+(1+x)^2 := bp x
  norm_num only [Nat.cast_ofNat, Nat.reduceSub,pow_one]
  field_simp
  ring

lemma Jzero (p : ℝ) : J p 0 = 0 := by simp [J,A,B]

lemma fall (hp : 0 < p) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (h : J p x ≤ 0) : J p y < 0 := by
  have con : ContinuousOn (J p) (Icc 0 y) := fun z hz =>
    (Jder p hz.1 (hz.2.trans_lt hy)).continuousAt.continuousWithinAt
  obtain ⟨u,⟨hu,hu'⟩,eu⟩ := exists_hasDerivAt_eq_slope (J p) (D p) hx
    (con.mono (Icc_subset_Icc le_rfl hxy.le))
    (fun z hz => Jder p hz.1.le (hz.2.trans (hxy.trans hy)))
  obtain ⟨v,⟨hv,hv'⟩,ev⟩ := exists_hasDerivAt_eq_slope (J p) (D p) hxy
    (con.mono (Icc_subset_Icc hx.le le_rfl))
    (fun z hz => Jder p (hx.trans hz.1).le (hz.2.trans hy))
  rw [Jzero, sub_zero,sub_zero] at eu
  have h₁ : M p u ≤ 0 := by
    have t : D p u ≤ 0 := eu ▸ div_nonpos_of_nonpos_of_nonneg h hx.le
    have a := (div_le_iff₀ (mul_pos (by positivity : 0 < 4+u^4)
      (show 0 < 1-u^2 by nlinarith [hu'.trans (hxy.trans hy)]))).mp t
    simpa only [zero_mul] using a
  have huv := hu'.trans hv
  have h₂ : M p v < M p u := by
    have uv : u^2 < v^2 := by nlinarith
    have v1 : 0 < 1-v^2 := by nlinarith [hv'.trans hy]
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (show 2-v^2 < 2-u^2 by linarith) v1)
      (show 0 < 4*(1+p/2) by positivity)
    have hmul' := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (show 1-v^2 < 1-u^2 by linarith) (show 0 < 2-u^2 by linarith))
      (show 0 < 4*(1+p/2) by positivity)
    have uv4 : u^4 < v^4 := by nlinarith [sq_nonneg u]
    unfold M
    linarith only [hmul,hmul',uv4]
  have neg : D p v < 0 := div_neg_of_neg_of_pos (h₂.trans_le h₁)
    (mul_pos (by positivity) (show 0 < 1-v^2 by nlinarith [hv'.trans hy]))
  rw [ev] at neg
  have e := (div_lt_iff₀ (sub_pos.mpr hxy)).mp neg
  rw [zero_mul] at e
  exact (sub_neg.mp e).trans_le h

lemma endneg (hp : 0 < p) (hx : 1 ≤ x) : F p x < 0 := by
  have ha := ap x
  have hb := bp x
  apply mul_neg_of_pos_of_neg hp
  apply sub_neg.mpr
  exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
    (Real.rpow_pos_of_pos ha _).le) (mul_pos (by linarith) (Real.rpow_pos_of_pos hb _))

structure Cut (p r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  zero : F p r = 0
  left : ∀ x, 0 < x → x < r → 0 < F p x
  right : ∀ x, r < x → F p x < 0

theorem pure_cut (hp : 0 < p) : ∃ r, Cut p r := by
  have d := (Jder p le_rfl zero_lt_one).tendsto_slope_zero_right
  have h0 : 0 < D p 0 := by unfold D M; norm_num; linarith
  have ev : ∀ᶠ z : ℝ in 𝓝[>] 0, z < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have ev' : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  obtain ⟨z,⟨hz,hz'⟩,ez⟩ := ((ev'.and ev).and
    (d.eventually (lt_mem_nhds h0))).exists
  change 0 < z at hz
  simp only [zero_add,Jzero,sub_zero,smul_eq_mul] at ez
  have j := (mul_pos_iff_of_pos_left (inv_pos.mpr hz)).mp ez
  obtain ⟨r,⟨hr,hr'⟩,er⟩ := intermediate_value_Ioo' hz'.le (cf p).continuousOn
    (show (0:ℝ) ∈ Ioo (F p 1) (F p z) from ⟨endneg hp le_rfl,(Jsign hp hz.le hz').1.mpr j⟩)
  have rp := hz.trans hr
  have jr := Jsign hp rp.le hr'
  have jz : J p r = 0 := le_antisymm (le_of_not_gt fun h => (jr.1.mpr h).ne' er)
    (le_of_not_gt fun h => (jr.2.mpr h).ne er)
  refine ⟨r,rp,hr',er,?_,?_⟩
  · intro x hx xr
    apply (Jsign hp hx.le (xr.trans hr')).1.mpr
    exact lt_of_not_ge fun e => (fall hp hx xr hr' e).ne jz
  · intro x rx
    rcases lt_or_ge x 1 with h|h
    · exact (Jsign hp (rp.trans rx).le h).2.mpr (fall hp rp rx h jz.le)
    exact endneg hp h

lemma cut_order {s : ℝ} (hp : 0 < p) (pq : p < q) (hr : Cut p r) (hs : Cut q s) : r < s := by
  have h := Jsign hp hr.pos.le hr.small
  have h' := Jsign (hp.trans pq) hr.pos.le hr.small
  have L : 0 < log (B r) - log (A r) := sub_pos.mpr
    (log_lt_log (ap r) (by unfold A B; linarith [hr.pos]))
  have j : 0 ≤ J p r := le_of_not_gt fun e => (h.2.mpr e).ne hr.zero
  have jq : 0 < J q r := by
    unfold J at *
    linarith [mul_pos (sub_pos.mpr pq) L]
  have g := h'.1.mpr jq
  rcases lt_trichotomy r s with e|e|e
  · exact e
  · exact False.elim (g.ne (e ▸ hs.zero).symm)
  · exact False.elim (not_lt_of_ge g.le (hs.right r e))
end Square


noncomputable section
open Set Filter
open scoped Topology
namespace Square

def Critical (g : ℝ → ℝ) (l r : ℝ) := {x | x ∈ Ioo l r ∧ deriv g x = 0}
def Band (g : ℝ → ℝ) (l r t : ℝ) :=
  ∃ i ∈ Critical g l r, ∃ j ∈ Critical g l r,
    i < j ∧ g j < g i ∧ g j ≤ t ∧ t ≤ g i
def Twin (g : ℝ → ℝ) (l r t : ℝ) :=
  ∃ x ∈ Ioo l r, ∃ y ∈ Ioo l r, x < y ∧ g x = t ∧ g y = t

structure Curve (g : ℝ → ℝ) (l r : ℝ) : Prop where
  lr : l < r
  ana : AnalyticOnNhd ℝ g (Icc l r)
  lo : g l = 0
  hi : g r = 1
  inner : ∀ x ∈ Ioo l r, g x ∈ Ioo 0 1

variable {g : ℝ → ℝ} {l r t : ℝ}

theorem Curve.finite (h : Curve g l r) : (Critical g l r).Finite := by
  have d : AnalyticOnNhd ℝ (deriv g) (Icc l r) := fun z hz => (h.ana z hz).deriv
  have ev : {x | deriv g x ≠ 0} ∈ codiscreteWithin (Icc l r) := by
    rcases d.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with z|z
    · obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope g h.lr h.ana.continuousOn
        (fun y hy => (h.ana y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt)
      have zero : deriv g x = 0 := z (Ioo_subset_Icc_self hx)
      rw [zero,h.lo,h.hi,sub_zero] at hx'
      exact False.elim ((div_pos zero_lt_one (sub_pos.mpr h.lr)).ne hx')
    exact z
  have fin : (Icc l r ∩ Critical g l r).Finite := by
    apply isCompact_Icc.induction_on (p := fun s => (s ∩ Critical g l r).Finite)
    · simp
    · intro s u hsu hu
      exact hu.subset (inter_subset_inter hsu (Subset.refl _))
    · intro s u hs hu
      rw [union_inter_distrib_right]
      exact hs.union hu
    · intro x hx
      obtain ⟨s,hs,hf⟩ := (codiscreteWithin_iff_locallyFiniteComplementWithin.mp ev) x hx
      refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,hf.subset ?_⟩
      rintro z ⟨hz,hz',ez⟩
      exact ⟨hz,Ioo_subset_Icc_self hz',fun e => e ez⟩
  exact fin.subset fun _ hx => ⟨Ioo_subset_Icc_self hx.1,hx⟩

lemma Curve.drop (h : Curve g l r) {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (xy : x < y) (yx : g y < g x) (yt : g y ≤ t) (tx : t ≤ g x) : Band g l r t := by
  obtain ⟨i,hi,mi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.1.le)
    (h.ana.continuousOn.mono (Icc_subset_Icc le_rfl hy.2.le))
  have xi : g x ≤ g i := mi (show x ∈ Icc l y from ⟨hx.1.le,xy.le⟩)
  have li : l < i := hi.1.lt_of_ne (by
    intro e
    rw [← e,h.lo] at xi
    linarith [(h.inner x hx).1])
  have iy : i < y := hi.2.lt_of_ne (by intro e; rw [e] at xi; linarith)
  have di := (mi.isLocalMax (Icc_mem_nhds li iy)).deriv_eq_zero
  obtain ⟨j,hj,mj⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (iy.trans hy.2).le)
    (h.ana.continuousOn.mono (Icc_subset_Icc li.le le_rfl))
  have jy : g j ≤ g y := mj (show y ∈ Icc i r from ⟨iy.le,hy.2.le⟩)
  have ij : i < j := hj.1.lt_of_ne (by intro e; rw [← e] at jy; linarith)
  have jr : j < r := hj.2.lt_of_ne (by intro e; rw [e,h.hi] at jy; linarith [(h.inner y hy).2])
  have dj := (mj.isLocalMin (Icc_mem_nhds ij jr)).deriv_eq_zero
  exact ⟨i,⟨⟨li,iy.trans hy.2⟩,di⟩,j,⟨⟨li.trans ij,jr⟩,dj⟩,ij,
    jy.trans_lt (yx.trans_le xi),jy.trans yt,tx.trans xi⟩

theorem Curve.test (h : Curve g l r) (ht : t ∈ Ioo 0 1) : Twin g l r t ↔ Band g l r t := by
  constructor
  · rintro ⟨x,hx,y,hy,xy,ex,ey⟩
    by_cases flat : ∀ z ∈ Ioo x y, g z = t
    · obtain ⟨b,xb,by'⟩ := exists_between xy
      have u : g =ᶠ[𝓝 b] fun _ => t := Filter.eventually_of_mem (Ioo_mem_nhds xb by') flat
      have a : AnalyticOnNhd ℝ (fun _ : ℝ => t) (Icc l r) := fun _ _ => analyticAt_const
      have e := h.ana.eqOn_of_preconnected_of_eventuallyEq a isPreconnected_Icc
        (show b ∈ Icc l r from ⟨(hx.1.trans xb).le,(by'.trans hy.2).le⟩) u
      have et : g l = t := e (left_mem_Icc.mpr h.lr.le)
      linarith [h.lo,ht.1]
    push_neg at flat
    obtain ⟨z,hz,ez⟩ := flat
    have zm : z ∈ Ioo l r := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
    rcases lt_or_gt_of_ne ez with e|e
    · exact h.drop hx zm hz.1 (e.trans_eq ex.symm) e.le ex.ge
    · exact h.drop zm hy hz.2 (ey.trans_lt e) ey.le e.le
  · rintro ⟨i,⟨hi,_⟩,j,⟨hj,_⟩,ij,_,jt,ti⟩
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc hi.1.le
      (h.ana.continuousOn.mono (Icc_subset_Icc le_rfl hi.2.le))
      (show t ∈ Icc (g l) (g i) from ⟨h.lo.trans_le ht.1.le,ti⟩)
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hj.2.le
      (h.ana.continuousOn.mono (Icc_subset_Icc hj.1.le le_rfl))
      (show t ∈ Icc (g j) (g r) from ⟨jt,ht.2.le.trans_eq h.hi.symm⟩)
    have lx := hx.1.lt_of_ne (by intro e; rw [← e,h.lo] at ex; exact ht.1.ne ex)
    have yr := hy.2.lt_of_ne (by intro e; rw [e,h.hi] at ey; exact ht.2.ne' ey)
    exact ⟨x,⟨lx,hx.2.trans_lt hi.2⟩,y,⟨hj.1.trans_le hy.1,yr⟩,
      hx.2.trans_lt (ij.trans_le hy.1),ex,ey⟩
end Square

noncomputable section
open Real Set Filter
open scoped Topology
namespace Square
variable {p q a l r x y : ℝ}

def G (p q x : ℝ) := -F p x / (F q x - F p x)

lemma curve (hl : Cut p l) (hr : Cut q r) (lr : l < r) : Curve (G p q) l r := by
  have g := hr.left l hl.pos lr
  have f := hl.right r lr
  refine ⟨lr,?_,?_,?_,?_⟩
  · intro x hx
    have d : 0 < F q x - F p x := by
      rcases hx.1.eq_or_lt with e|e
      · rw [← e,hl.zero]; linarith
      have fx := hl.right x e
      rcases hx.2.eq_or_lt with h|h
      · rw [h,hr.zero]; linarith
      exact sub_pos.mpr (fx.trans (hr.left x (hl.pos.trans e) h))
    exact (anaF p x).neg.div ((anaF q x).sub (anaF p x)) d.ne'
  · simp [G,hl.zero]
  · simp [G,hr.zero,f.ne]
  · intro x hx
    have fx := hl.right x hx.1
    have gx := hr.left x (hl.pos.trans hx.1) hx.2
    have d := sub_pos.mpr (fx.trans gx)
    exact ⟨div_pos (neg_pos.mpr fx) d,(div_lt_one d).mpr (by linarith)⟩

lemma zeros (hl : Cut p l) (hr : Cut q r) (lr : l < r) (ha : 0 < a) (hx : 0 < x) :
    Rad p q a x = 0 ↔ x ∈ Ioo l r ∧ G p q x = a/(1+a) := by
  have e (h : x ∈ Ioo l r) : G p q x = a/(1+a) ↔ Rad p q a x = 0 := by
    have d := sub_pos.mpr ((hl.right x h.1).trans (hr.left x hx h.2))
    unfold G Rad
    rw [div_eq_div_iff d.ne' (by positivity)]
    constructor <;> intro u <;> linarith
  refine ⟨fun z => ?_,fun h => (e h.1).mp h.2⟩
  have h : x ∈ Ioo l r := by
    unfold Rad at z
    constructor
    · by_contra! h
      have v := mul_pos ha (hr.left x hx (h.trans_lt lr))
      rcases h.eq_or_lt with i|i
      · rw [i] at z v; linarith [hl.zero]
      linarith [hl.left x hx i]
    · by_contra! h
      have u := hl.right x (lr.trans_le h)
      rcases h.eq_or_lt with i|i
      · rw [← i,hr.zero,mul_zero] at z; linarith [hl.right r lr]
      linarith [mul_neg_of_pos_of_neg ha (hr.right x i)]
  exact ⟨h,(e h).mpr z⟩

/-- A centre and exactly one four-point orbit, in coordinates u = X+Y, v = X-Y. -/
def Five (p q a : ℝ) := ∃ x : ℝ, 0 < x ∧ ∀ u v : ℝ,
  Stationary p q a u v ↔ (u = 0 ∧ v = 0) ∨ (|u| = x ∧ |v| = x)

lemma shape (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hx : 0 < x) (root : Rad p q a x = 0)
    (un : ∀ y, 0 < y → Rad p q a y = 0 → y = x) : Five p q a := by
  refine ⟨x,hx,fun u v => ?_⟩
  rw [stationary_iff hp hq ha]
  constructor
  · rintro ⟨eq,z⟩
    rcases (abs_nonneg u).eq_or_lt with h|h
    · exact Or.inl ⟨abs_eq_zero.mp h.symm,abs_eq_zero.mp (h.trans eq).symm⟩
    · exact Or.inr ⟨un _ h z,eq.symm.trans (un _ h z)⟩
  · rintro (⟨rfl,rfl⟩|⟨e,f⟩)
    · simp [Rad,F,A,B]
    · rw [e,f]; exact ⟨rfl,root⟩

lemma pure_five (hp : 0 < p) (hq : 0 < q) : Five p q 0 := by
  obtain ⟨x,hx⟩ := pure_cut hp
  apply shape hp hq le_rfl hx.pos (by simp [Rad,hx.zero])
  intro y hy z
  simp only [Rad,zero_mul,add_zero] at z
  rcases lt_trichotomy y x with h|h|h
  · exact False.elim ((hx.left y hy h).ne' z)
  · exact h
  exact False.elim ((hx.right y h).ne z)

lemma not_five (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hx : 0 < x) (xy : x < y) (ex : Rad p q a x = 0) (ey : Rad p q a y = 0) :
    ¬ Five p q a := by
  rintro ⟨z,_,hz⟩
  have aux (u : ℝ) (hu : 0 < u) (e : Rad p q a u = 0) : u = z := by
    have t := hz u u
    rw [stationary_iff hp hq ha,abs_of_pos hu] at t
    exact ((t.mp ⟨rfl,e⟩).resolve_left fun h => hu.ne' h.1).1
  exact xy.ne ((aux x hx ex).trans (aux y (hx.trans xy) ey).symm)

theorem classification (hp : 0 < p) (pq : p < q) :
    Five p q 0 ∧ ∃ l r, Cut p l ∧ Cut q r ∧ l < r ∧
      (Critical (G p q) l r).Finite ∧
      ∀ a : ℝ, 0 < a → (¬ Five p q a ↔ Band (G p q) l r (a/(1+a))) := by
  have hq := hp.trans pq
  obtain ⟨l,hl⟩ := pure_cut hp
  obtain ⟨r,hr⟩ := pure_cut hq
  have lr := cut_order hp pq hl hr
  have h := curve hl hr lr
  refine ⟨pure_five hp hq,l,r,hl,hr,lr,h.finite,fun a ha => ?_⟩
  have ht : a/(1+a) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity : 0 < 1+a)).mpr (by linarith)⟩
  rw [← h.test ht]
  have z := fun x (hx : 0 < x) => zeros hl hr lr ha hx
  constructor
  · intro nf
    by_contra nt
    obtain ⟨x,hx,ex⟩ := intermediate_value_Ioo lr.le h.ana.continuousOn
      (show a/(1+a) ∈ Ioo (G p q l) (G p q r) by rw [h.lo,h.hi]; exact ht)
    have xp := hl.pos.trans hx.1
    apply nf
    apply shape hp hq ha.le xp ((z x xp).mpr ⟨hx,ex⟩)
    intro y hy zy
    obtain ⟨ym,ey⟩ := (z y hy).mp zy
    rcases lt_trichotomy y x with e|e|e
    · exact False.elim (nt ⟨y,ym,x,hx,e,ey,ex⟩)
    · exact e
    · exact False.elim (nt ⟨x,hx,y,ym,e,ex,ey⟩)
  · rintro ⟨x,hx,y,hy,xy,ex,ey⟩
    have xp := hl.pos.trans hx.1
    exact not_five hp hq ha.le xp xy ((z x xp).mpr ⟨hx,ex⟩)
      ((z y (xp.trans xy)).mpr ⟨hy,ey⟩)


def weight (c y q : ℝ) := c * A y ^ (q/2+1) / q

lemma decay {b : ℝ} (hb : 0 < b) (h : b < 1) :
    Tendsto (fun q : ℝ => b ^ (q/2+1)) atTop (𝓝 0) := by
  have d : Tendsto (fun q : ℝ => q/2+1) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (2*z)] with q hq

    linarith
  exact (tendsto_rpow_atTop_of_base_lt_one b (by linarith) h).comp d

lemma expand (p c x y : ℝ) (hq : 0 < q) :
    Rad p q (weight c y q) x = F p x + c*((1-x)*(A y/A x)^(q/2+1) -
      (1+x)*(A y/B x)^(q/2+1)) := by
  unfold Rad weight
  unfold F
  rw [show -q/2-1 = -(q/2+1) by ring, Real.rpow_neg (ap x).le,
      Real.rpow_neg (bp x).le, Real.div_rpow (ap y).le (ap x).le,
      Real.div_rpow (ap y).le (bp x).le]
  rw [div_mul_eq_mul_div, mul_left_comm _ q, mul_div_cancel_left₀ _ hq.ne']
  simp only [div_eq_mul_inv]
  ring

def Three (p q a : ℝ) := ∃ u v w : ℝ, 0 < u ∧ u < v ∧ v < w ∧
    Stationary p q a u u ∧ Stationary p q a v v ∧ Stationary p q a w w

theorem many (hp : 0 < p) : ∀ᶠ q : ℝ in atTop,
    p < q ∧ ∃ a : ℝ, 0 < a ∧ ¬ Five p q a ∧ Three p q a := by
  obtain ⟨l,hl⟩ := pure_cut hp
  obtain ⟨x,lx,x1⟩ := exists_between hl.small
  obtain ⟨y,xy,y1⟩ := exists_between x1
  have xp := hl.pos.trans lx
  have yp := xp.trans xy
  have fx := hl.right x lx
  have fy := hl.right y (lx.trans xy)
  let c := (1-F p y)/(1-y)
  have cp : 0 < c := div_pos (by linarith) (by linarith)
  have ax : A y < A x := by unfold A; nlinarith
  have bx : A y < B x := ax.trans (by unfold A B; linarith)
  have by' : A y < B y := by unfold A B; linarith
  have d (b : ℝ) (hb : A y < b) :=
    decay (div_pos (ap y) ((ap y).trans hb)) ((div_lt_one ((ap y).trans hb)).mpr hb)
  have dx := ((((d _ ax).const_mul (1-x)).sub ((d _ bx).const_mul (1+x))).const_mul c).const_add (F p x)
  have dy := ((tendsto_const_nhds (x := 1-y) |>.sub
    ((d _ by').const_mul (1+y))).const_mul c).const_add (F p y)
  have cy : F p y + c*(1-y) = 1 := by
    unfold c
    rw [div_mul_cancel₀ _ (by linarith : 1-y ≠ 0)]
    ring
  simp only [mul_zero,sub_zero,add_zero,cy] at dx dy
  filter_upwards [eventually_gt_atTop p,dx.eventually (eventually_lt_nhds fx),
    dy.eventually (lt_mem_nhds zero_lt_one)] with q pq hx hy
  have hq := hp.trans pq
  let a := weight c y q
  have ha : 0 < a := div_pos (mul_pos cp (rpow_pos_of_pos (ap y) _)) hq
  have nx : Rad p q a x < 0 := by unfold a; rw [expand p c x y hq]; exact hx
  have py : 0 < Rad p q a y := by
    unfold a
    rw [expand p c y y hq,div_self (ap y).ne',Real.one_rpow,mul_one]
    exact hy
  obtain ⟨r,hr⟩ := pure_cut hq
  have pl : 0 < Rad p q a l := by
    unfold Rad
    rw [hl.zero,zero_add]
    exact mul_pos ha (hr.left l hl.pos (cut_order hp pq hl hr))
  have n1 : Rad p q a 1 < 0 := add_neg (endneg hp le_rfl)
    (mul_neg_of_pos_of_neg ha (endneg hq le_rfl))
  have ct : Continuous (Rad p q a) := (cf p).add (continuous_const.mul (cf q))
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo' lx.le ct.continuousOn
    (show (0:ℝ) ∈ Ioo (Rad p q a x) (Rad p q a l) from ⟨nx,pl⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Ioo xy.le ct.continuousOn
    (show (0:ℝ) ∈ Ioo (Rad p q a x) (Rad p q a y) from ⟨nx,py⟩)
  obtain ⟨w,hw,ew⟩ := intermediate_value_Ioo' y1.le ct.continuousOn
    (show (0:ℝ) ∈ Ioo (Rad p q a 1) (Rad p q a y) from ⟨n1,py⟩)
  have st (z : ℝ) (hz : 0 < z) (ez : Rad p q a z = 0) : Stationary p q a z z :=
    field_iff.mpr ((diag hz.le).mpr ez)
  have up := hl.pos.trans hu.1
  have uv := hu.2.trans hv.1
  exact ⟨pq,a,ha,not_five hp hq ha.le up uv eu ev,u,v,w,up,uv,hv.2.trans hw.1,
    st u up eu,st v (xp.trans hv.1) ev,st w (yp.trans hw.1) ew⟩

#print axioms classification
#print axioms many
#print axioms stationary_iff
end Square
namespace Square
open Set
variable {p q : ℝ}

def Starts (g : ℝ → ℝ) (l r : ℝ) :=
  g '' {j ∈ Critical g l r | ∃ i ∈ Critical g l r, i < j ∧ g j < g i}

theorem onset (hp : 0 < p) (pq : p < q) :
    ∃ l r, Cut p l ∧ Cut q r ∧ l < r ∧ (Starts (G p q) l r).Finite ∧
      ((Starts (G p q) l r = ∅ ∧ ∀ a, 0 < a → Five p q a) ∨
        ∃ t, IsLeast (Starts (G p q) l r) t ∧ t ∈ Ioo (0:ℝ) 1 ∧
          IsLeast {a : ℝ | 0 < a ∧ ¬ Five p q a} (t/(1-t))) := by
  obtain ⟨_,l,r,hl,hr,lr,fin,test⟩ := classification hp pq
  have fs : (Starts (G p q) l r).Finite :=
    (fin.subset (show {j ∈ Critical (G p q) l r |
      ∃ i ∈ Critical (G p q) l r, i < j ∧ G p q j < G p q i} ⊆ Critical (G p q) l r
      from fun _ hj => hj.1)).image _
  refine ⟨l,r,hl,hr,lr,fs,?_⟩
  rcases eq_empty_or_nonempty (Starts (G p q) l r) with e|ne
  · left
    refine ⟨e,fun a ha => ?_⟩
    by_contra nf
    obtain ⟨i,hi,j,hj,ij,h,_,_⟩ := (test a ha).mp nf
    have m : G p q j ∈ Starts (G p q) l r := ⟨j,⟨hj,i,hi,ij,h⟩,rfl⟩
    rw [e] at m
    exact m
  · right
    obtain ⟨t,ht⟩ := fs.isCompact.exists_isLeast ne
    obtain ⟨j,⟨hj,i,hi,ij,h⟩,ej⟩ := ht.1
    have tm := (curve hl hr lr).inner j hj.1
    rw [ej] at tm h
    have dt := sub_pos.mpr tm.2
    have w := div_pos tm.1 dt
    refine ⟨t,ht,tm,⟨w,(test _ w).mpr ?_⟩,?_⟩
    · have e : t/(1-t)/(1+t/(1-t)) = t := by
        rw [div_eq_iff (by positivity : 1+t/(1-t) ≠ 0)]
        field_simp

      rw [e]
      exact ⟨i,hi,j,hj,ij,ej.trans_lt h,ej.le,h.le⟩
    · rintro b ⟨hb,nb⟩
      obtain ⟨u,hu,v,hv,uv,e,vb,_⟩ := (test b hb).mp nb
      have m : G p q v ∈ Starts (G p q) l r := ⟨v,⟨hv,u,hu,uv,e⟩,rfl⟩
      have z := (le_div_iff₀ (by positivity : 0 < 1+b)).mp ((ht.2 m).trans vb)
      exact (div_le_iff₀ dt).mpr (by linarith)

#print axioms onset
end Square
