import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card







open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

def wt (q d : ℝ) := d ^ (-q)

lemma wt_pos {d : ℝ} (q : ℝ) (hd : 0 < d) : 0 < wt q d :=
  Real.rpow_pos_of_pos hd _

lemma wt_deriv {d : ℝ → ℝ} {x v : ℝ} (q : ℝ) (h : HasDerivAt d v x) (hd : 0 < d x) :
    HasDerivAt (fun t => wt q (d t)) (-q * v * wt q (d x) / d x) x := by
  unfold wt
  convert h.rpow_const (p := -q) (Or.inl hd.ne') using 1
  rw [Real.rpow_sub_one hd.ne']
  ring

lemma mv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t) :
    ∃ c ∈ Ioo a b, deriv f c * (b-a) = f b - f a := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt)
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

lemma posNear {f : ℝ → ℝ} {v b : ℝ} (hb : 0 < b) (hf : f 0 = 0)
    (hd : HasDerivAt f v 0) (hv : 0 < v) : ∃ c ∈ Ioo (0:ℝ) b, 0 < f c := by
  have h := hd.tendsto_slope_zero.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) from nhdsGT_le_nhdsNE _)
  obtain ⟨c, hc, hc', hs⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds |>.and
      (h.eventually (lt_mem_nhds hv)))).exists
  change 0 < c at hc
  change 0 < c⁻¹ • (f (0 + c) - f 0) at hs
  rw [smul_eq_mul, zero_add, hf, sub_zero] at hs
  exact ⟨c, ⟨hc, hc'⟩, pos_of_mul_pos_right hs (inv_nonneg.mpr hc.le)⟩



lemma wt_next (q : ℝ) {z : ℝ} (hz : 0 < z) : wt (q+1) z = wt q z / z := by
  unfold wt
  rw [show -(q+1) = -q-1 by ring, Real.rpow_sub_one hz.ne']

def G (q b u : ℝ) := wt q (b-2*u) - wt q (b+2*u)
def J (q b u : ℝ) := 2*q*(wt (q+1) (b-2*u) + wt (q+1) (b+2*u))

lemma dG {q b u : ℝ} (hu : 0 ≤ u) (hb : 2*u < b) :
    HasDerivAt (G q b) (J q b u) u := by
  have hm : 0 < b-2*u := by linarith
  have hp : 0 < b+2*u := by linarith
  have i := (hasDerivAt_id' u).const_mul 2
  convert (wt_deriv q (i.const_sub b) hm).sub (wt_deriv q (i.const_add b) hp) using 1
  unfold J
  rw [wt_next _ hm, wt_next _ hp]
  ring

lemma dJ {q b u : ℝ} (hu : 0 ≤ u) (hb : 2*u < b) :
    HasDerivAt (J q b) (4*q*(q+1)*G (q+1+1) b u) u := by
  have hm : 0 < b-2*u := by linarith
  have hp : 0 < b+2*u := by linarith
  have i := (hasDerivAt_id' u).const_mul 2
  convert ((wt_deriv (q+1) (i.const_sub b) hm).add
    (wt_deriv (q+1) (i.const_add b) hp)).const_mul (2*q) using 1
  unfold G
  rw [wt_next _ hm, wt_next _ hp]
  ring

lemma J_inc {q b u v : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (huv : u < v)
    (hb : 2*v < b) : J q b u < J q b v := by
  obtain ⟨c,hc,ec⟩ := mv huv (f := J q b) (fun t ht =>
    (dJ (hu.trans ht.1) (by linarith [ht.2])).differentiableAt)
  have cp := hu.trans_lt hc.1
  have cb : 2*c < b := by linarith [hc.2]
  have gp : 0 < G (q+1+1) b c := by
    unfold G wt
    apply sub_pos.mpr
    apply Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
  rw [(dJ cp.le cb).deriv] at ec
  apply sub_pos.mp
  rw [← ec]
  have := sub_pos.mpr huv
  positivity

lemma secant {q b u : ℝ} (hq : 0 < q) (hu : 0 < u) (hb : 2*u < b) :
    u * J q b 0 < G q b u ∧ G q b u < u * J q b u := by
  obtain ⟨c,hc,ec⟩ := mv hu (f := G q b) (fun t ht =>
    (dG ht.1 (by linarith [ht.2])).differentiableAt)
  have cb : 2*c < b := by linarith [hc.2]
  rw [(dG hc.1.le cb).deriv, show G q b 0 = 0 by simp [G], sub_zero, sub_zero, mul_comm] at ec
  rw [← ec]
  exact ⟨mul_lt_mul_of_pos_left (J_inc hq le_rfl hc.1 cb) hu,
    mul_lt_mul_of_pos_left (J_inc hq hc.1.le hc.2 hb) hu⟩

lemma secant_inc {q b u v : ℝ} (hq : 0 < q) (hu : 0 < u) (huv : u < v)
    (hb : 2*v < b) : v * G q b u < u * G q b v := by
  obtain ⟨c,hc,ec⟩ := mv huv (f := G q b) (fun t ht =>
    (dG (hu.le.trans ht.1) (by linarith [ht.2])).differentiableAt)
  have cb : 2*c < b := by linarith [hc.2]
  rw [(dG (hu.trans hc.1).le cb).deriv] at ec
  have he := (secant hq hu (show 2*u < b by linarith)).2.trans
    (mul_lt_mul_of_pos_left (J_inc hq hu.le hc.1 cb) hu)
  linarith only [mul_lt_mul_of_pos_left he (sub_pos.mpr huv), congrArg (u * ·) ec]



def D (x y z : ℝ) := (1-x)^2 + (1-y)^2 + (1-z)^2
def w (q x y z : ℝ) := wt q (D x y z)
def side (q x y z : ℝ) := w q x y z + w q x (-y) z + w q x y (-z) + w q x (-y) (-z)
def V (p x y z : ℝ) := side (p/2) x y z + side (p/2) (-x) y z
def F (q x y z : ℝ) := (1-x)*side q x y z - (1+x)*side q (-x) y z
def Regular (x y z : ℝ) := ¬ (|x| = 1 ∧ |y| = 1 ∧ |z| = 1)
def Eqm (q x y z : ℝ) := Regular x y z ∧ F q x y z = 0 ∧ F q y x z = 0 ∧ F q z x y = 0

lemma D_pos {x y z : ℝ} (h : Regular x y z) : 0 < D x y z := by
  unfold D
  by_contra! h'
  have a : (1-x)^2 = 0 := by nlinarith [sq_nonneg (1-y),sq_nonneg (1-z)]
  have b : (1-y)^2 = 0 := by nlinarith [sq_nonneg (1-x),sq_nonneg (1-z)]
  have c : (1-z)^2 = 0 := by nlinarith [sq_nonneg (1-x),sq_nonneg (1-y)]
  have hx := sq_eq_zero_iff.mp a
  have hy := sq_eq_zero_iff.mp b
  have hz := sq_eq_zero_iff.mp c
  exact h (by rw [show x=1 by linarith,show y=1 by linarith,show z=1 by linarith]; simp)

lemma side_pos {x y z : ℝ} (q : ℝ) (h : Regular x y z) : 0 < side q x y z := by
  unfold side w
  refine add_pos (add_pos (add_pos (wt_pos _ (D_pos h)) (wt_pos _ (D_pos ?_)))
    (wt_pos _ (D_pos ?_))) (wt_pos _ (D_pos ?_)) <;> simpa only [Regular,abs_neg] using h

lemma syz (q x y z : ℝ) : side q x y z = side q x z y := by
  have e : ∀ a b, w q x a b = w q x b a := by
    intro a b
    unfold w D
    rw [add_right_comm]
  unfold side
  rw [e y z,e (-y) z,e y (-z),e (-y) (-z)]
  ring

lemma fyz (q x y z : ℝ) : F q x y z = F q x z y := by
  unfold F
  rw [syz q x y z, syz q (-x) y z]

lemma fneg (q x y z : ℝ) : F q (-x) y z = -F q x y z := by
  unfold F
  rw [neg_neg]
  ring

lemma fneg2 (q x y z : ℝ) : F q x (-y) z = F q x y z := by
  unfold F side
  rw [neg_neg]
  ring

@[simp] lemma fzero (q y z : ℝ) : F q 0 y z = 0 := by simp [F]

lemma swap12 (q x y z : ℝ) : Eqm q x y z ↔ Eqm q y x z := by
  unfold Eqm Regular
  rw [fyz q z x y]
  tauto

lemma swap23 (q x y z : ℝ) : Eqm q x y z ↔ Eqm q x z y := by
  unfold Eqm Regular
  rw [fyz q x y z]
  tauto

lemma flip1 (q x y z : ℝ) : Eqm q (-x) y z ↔ Eqm q x y z := by
  simp only [Eqm,Regular,abs_neg,fneg,fneg2,neg_eq_zero]

lemma eq_abs (q x y z : ℝ) : Eqm q x y z ↔ Eqm q |x| |y| |z| := by
  have one : ∀ a b c, Eqm q a b c ↔ Eqm q |a| b c := by
    intro a b c
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha,flip1]
  rw [one x y z,swap12 q |x| y z, one y |x| z,swap12 q |y| |x| z,
    swap23 q |x| |y| z,swap12 q |x| z |y|,one z |x| |y|,
    swap12 q |z| |x| |y|,swap23 q |x| |z| |y|]

lemma interior1 {q x y z : ℝ} (h : Eqm q x y z) : x < 1 := by
  by_contra! hx
  have a := side_pos q h.1
  have b := side_pos q (show Regular (-x) y z by simpa only [Regular,abs_neg] using h.1)
  have f := h.2.1
  unfold F at f
  linarith only [f,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) a.le,
    mul_pos (show 0 < 1+x by linarith) b]

lemma V12 (p x y z : ℝ) : V p x y z = V p y x z := by
  have e : ∀ a b c, w (p/2) a b c = w (p/2) b a c := by
    intro a b c
    unfold w D
    rw [add_comm ((1-a)^2)]
  unfold V side
  rw [e x y z,e x (-y) z,e x y (-z),e x (-y) (-z),
      e (-x) y z,e (-x) (-y) z,e (-x) y (-z),e (-x) (-y) (-z)]
  ring

lemma V23 (p x y z : ℝ) : V p x y z = V p x z y := by
  unfold V
  rw [syz _ x y z,syz _ (-x) y z]

lemma dw {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => w (p/2) t y z) (p*(1-x)*w (p/2+1) x y z) x := by
  have dd : HasDerivAt (fun t => D t y z) (-2*(1-x)) x := by
    convert (((((hasDerivAt_id' x).const_sub 1).pow 2).add_const ((1-y)^2)).add_const
      ((1-z)^2)) using 1
    ring
  convert wt_deriv (p/2) dd (D_pos h) using 1
  unfold w wt
  rw [show -(p/2+1) = -(p/2)-1 by ring, Real.rpow_sub_one (D_pos h).ne']
  ring

lemma dside {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => side (p/2) t y z) (p*(1-x)*side (p/2+1) x y z) x := by
  have b := dw p (show Regular x (-y) z by simpa only [Regular,abs_neg] using h)
  have c := dw p (show Regular x y (-z) by simpa only [Regular,abs_neg] using h)
  have d := dw p (show Regular x (-y) (-z) by simpa only [Regular,abs_neg] using h)
  convert (((dw p h).add b).add c).add d using 1
  unfold side
  ring

lemma partialV {x y z : ℝ} (p : ℝ) (h : Regular x y z) :
    HasDerivAt (fun t => V p t y z) (p*F (p/2+1) x y z) x := by
  have hm := dside p (show Regular (-x) y z by simpa only [Regular,abs_neg] using h)
  convert (dside p h).add (hm.comp x (hasDerivAt_id' x).neg) using 1
  unfold F
  ring

def Stationary (p x y z : ℝ) :=
  Regular x y z ∧ deriv (fun t => V p t y z) x = 0 ∧
    deriv (fun t => V p x t z) y = 0 ∧ deriv (fun t => V p x y t) z = 0

lemma equilibrium {p : ℝ} (hp : 0 < p) (x y z : ℝ) :
    Stationary p x y z ↔ Eqm (p/2+1) x y z := by
  unfold Stationary Eqm
  apply and_congr_right
  intro h
  have h2 : Regular y x z := by unfold Regular at *; tauto
  have h3 : Regular z x y := by unfold Regular at *; tauto
  have pn : p ≠ 0 := by linarith
  rw [show (fun t => V p x t z) = (fun t => V p t x z) from funext (fun t => V12 p x t z),
      show (fun t => V p x y t) = (fun t => V p t x y) from funext
        (fun t => (V23 p x y t).trans (V12 p x t y)),
      (partialV p h).deriv, (partialV p h2).deriv, (partialV p h3).deriv]
  simp [pn]



def base (x y z : ℝ) := 3+x^2+y^2+z^2-2*z
def mass (q x y z : ℝ) := side q x y z + side q (-x) y z
def pairG (q x y z t : ℝ) := G q (base x y z) t + G q (base x y (-z)) t

lemma base_gt {x y z : ℝ} (h : Regular x y z) : 2*(x+y) < base x y z := by
  have := D_pos h
  unfold base
  unfold D at this
  linarith

lemma wpp (q x y z : ℝ) : w q x y z = wt q (base x y z - 2*(x+y)) := by
  unfold w D base
  congr 1
  ring
lemma wmm (q x y z : ℝ) : w q (-x) (-y) z = wt q (base x y z + 2*(x+y)) := by
  unfold w D base
  congr 1
  ring
lemma wpm (q x y z : ℝ) : w q x (-y) z = wt q (base x y z - 2*(x-y)) := by
  unfold w D base
  congr 1
  ring
lemma wmp (q x y z : ℝ) : w q (-x) y z = wt q (base x y z + 2*(x-y)) := by
  unfold w D base
  congr 1
  ring

lemma pair_split (q x y z : ℝ) :
    F q x y z = pairG q x y z (x+y) + pairG q x y z (x-y) - x*mass q x y z := by
  unfold pairG G mass F side
  rw [wmm q x y z,wmm q x y (-z),wpm q x y z,wpm q x y (-z),wmp q x y z,wmp q x y (-z),
      wpp q x y z,wpp q x y (-z)]
  ring

lemma w12 (q x y z : ℝ) : w q x y z = w q y x z := by
  unfold w D
  rw [add_comm ((1-x)^2)]

lemma mass12 (q x y z : ℝ) : mass q x y z = mass q y x z := by
  unfold mass side
  rw [w12 q x y z,w12 q x (-y) z,w12 q x y (-z),w12 q x (-y) (-z),
    w12 q (-x) y z,w12 q (-x) (-y) z,w12 q (-x) y (-z),w12 q (-x) (-y) (-z)]
  ring

lemma pair_split2 (q x y z : ℝ) :
    F q y x z = pairG q x y z (x+y) - pairG q x y z (x-y) - y*mass q x y z := by
  rw [pair_split q y x z,mass12 q y x z]
  have eb : ∀ c, base y x c = base x y c := by intro c; unfold base; ring
  have eg : ∀ b, G q b (y-x) = -G q b (x-y) := by
    intro b
    unfold G
    rw [show b-2*(y-x)=b+2*(x-y) by ring, show b+2*(y-x)=b-2*(x-y) by ring]
    ring
  unfold pairG
  rw [eb z,eb (-z),add_comm y x,eg,eg]
  ring

lemma impossible {q x y z : ℝ} (hq : 0 < q) (hy : 0 < y) (hyx : y < x)
    (h : Eqm q x y z) : False := by
  have h' : Regular x y (-z) := by simpa only [Regular,abs_neg] using h.1
  have k := secant_inc hq (sub_pos.mpr hyx) (by linarith : x-y < x+y) (base_gt h.1)
  have l := secant_inc hq (sub_pos.mpr hyx) (by linarith : x-y < x+y) (base_gt h')
  have f := h.2.1
  have g := h.2.2.1
  rw [pair_split] at f
  rw [pair_split2] at g
  unfold pairG at f g
  linarith only [k,l,congrArg (y * ·) f,congrArg (x * ·) g]

lemma equal_coords {q x y z : ℝ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (h : Eqm q x y z) : x = y := by
  exact le_antisymm (le_of_not_gt (fun hh => impossible hq hy hh h))
    (le_of_not_gt (fun hh => impossible hq hx hh ((swap12 _ _ _ _).mp h)))



def level (k q X : ℝ) :=
  -2*k*q^2*(1-X)*(3-k*X)^2 +
  q*(81-54*k + 45*k*X + (6*k^3-21*k^2)*X^2 - k^3*X^3) +
  162-36*k+(108*k-48*k^2)*X+(18*k^2-4*k^3)*X^2

lemma level_inc {k q x y : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (hx : 0 ≤ x) (hy : y < 1) (hxy : x < y) : level k q x < level k q y := by
  have qp : 0 < q := by linarith
  have yp : 0 < y := hx.trans_lt hxy
  have x1 : x < 1 := hxy.trans hy
  have h2 : x^2 + x*y + y^2 < 3 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr x1.le), mul_pos yp (sub_pos.mpr hy),
      mul_nonneg hx (sub_nonneg.mpr hy.le)]
  let A := 2*k*((3-k*y)^2 + k*(1-x)*(6-k*x-k*y))
  let B := 45*k + (6*k^3-21*k^2)*(x+y) - k^3*(x^2+x*y+y^2)
  let C := (108*k-48*k^2)+(18*k^2-4*k^3)*(x+y)
  have ha : 4 ≤ A := by
    unfold A
    rcases hk with rfl|rfl
    · nlinarith [mul_pos (sub_pos.mpr x1) (show 0 < 6-x-y by linarith),sq_nonneg (1-y)]
    · nlinarith [mul_pos (sub_pos.mpr x1) (show 0 < 6-2*x-2*y by linarith),sq_nonneg (1-y)]
  have hb : -6 ≤ B := by
    unfold B
    rcases hk with rfl|rfl <;> linarith
  have hc : 24 ≤ C := by
    unfold C
    rcases hk with rfl|rfl <;> linarith
  have h : 0 < q*(q*A+B)+C := by
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg q),
      mul_le_mul_of_nonneg_left hb qp.le, sq_nonneg (2*q-2)]
  apply sub_pos.mp
  convert mul_pos (sub_pos.mpr hxy) h using 1
  unfold level A B C
  ring

def a (k t : ℝ) := 3+k*t^2
def m (k t : ℝ) := a k t - 2*k*t
def n (k t : ℝ) := a k t + 2*k*t
def U (k q t : ℝ) := a k t*m k t - 2*k*q*t*(1-t)*(3-k*t^2)
def W (k q t : ℝ) := a k t*n k t + 2*k*q*t*(1+t)*(3-k*t^2)
def dU (k q t : ℝ) :=
  2*k*t*m k t+a k t*(2*k*t-2*k) -
    2*k*q*((1-2*t)*(3-k*t^2)-2*k*t^2*(1-t))
def dW (k q t : ℝ) :=
  2*k*t*n k t+a k t*(2*k*t+2*k) +
    2*k*q*((1+2*t)*(3-k*t^2)-2*k*t^2*(1+t))

lemma polynomial_certificate (k q t : ℝ) :
    (dU k q t*W k q t - U k q t*dW k q t)*m k t*n k t +
    (q+1)*U k q t*W k q t*((2*k*t+2*k)*m k t-(2*k*t-2*k)*n k t) =
    8*k^2*q*t^2*(3-k*t^2)*level k q (t^2) := by
  unfold dU dW U W m n a level
  ring




def ray (k q t : ℝ) :=
  (1-t)*wt q (m k t) - (1+t)*wt q (n k t) - 2*(k-1)*t*wt q (a k t)

def scale (k q t : ℝ) := t*wt q (a k t)
def ratio (k q t : ℝ) :=
  U k q t*wt (q+1) (m k t) / (W k q t*wt (q+1) (n k t))

lemma factors {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    0 < a k t ∧ 0 < m k t ∧ 0 < n k t ∧ 0 < 3-k*t^2 ∧ 0 < W k q t := by
  have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  have qp : 0 < q := by linarith
  have t0 := ht.1
  have ap : 0 < a k t := by unfold a; positivity
  have np : 0 < n k t := by unfold n; positivity
  have mp : 0 < m k t := by
    unfold m a
    rcases hk with rfl|rfl <;> nlinarith [sq_nonneg (t-1)]
  have dp : 0 < 3-k*t^2 := by
    rcases hk with rfl|rfl <;> nlinarith [ht.2]
  exact ⟨ap,mp,np,dp,by unfold W; positivity⟩

lemma da (k t : ℝ) : HasDerivAt (a k) (2*k*t) t := by
  unfold a
  convert (((hasDerivAt_id' t).pow 2).const_mul k).const_add 3 using 1
  norm_num
  ring

lemma dm (k t : ℝ) : HasDerivAt (m k) (2*k*t-2*k) t := by
  simpa only [mul_one] using (da k t).sub ((hasDerivAt_id' t).const_mul (2*k))

lemma dn (k t : ℝ) : HasDerivAt (n k) (2*k*t+2*k) t := by
  simpa only [mul_one] using (da k t).add ((hasDerivAt_id' t).const_mul (2*k))

lemma derU (k q t : ℝ) : HasDerivAt (U k q) (dU k q t) t := by
  have i := hasDerivAt_id' t
  convert ((da k t).mul (dm k t)).sub
    (((i.const_mul (2*k*q)).mul (i.const_sub 1)).mul (((i.pow 2).const_mul k).const_sub 3)) using 1
  unfold dU
  ring

lemma derW (k q t : ℝ) : HasDerivAt (W k q) (dW k q t) t := by
  have i := hasDerivAt_id' t
  convert ((da k t).mul (dn k t)).add
    (((i.const_mul (2*k*q)).mul (i.const_add 1)).mul (((i.pow 2).const_mul k).const_sub 3)) using 1
  unfold dW
  ring

lemma ratio_formula {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (ratio k q)
      (wt (q+1) (m k t) * wt (q+1) (n k t) * (8*k^2*q*t^2*(3-k*t^2)*level k q (t^2)) /
       (m k t * n k t * (W k q t * wt (q+1) (n k t))^2)) t := by
  obtain ⟨_,mp,np,_,wp⟩ := factors hk hq ht
  have bp := wt_pos (q+1) np
  have hd := ((derU k q t).mul (wt_deriv (q+1) (dm k t) mp)).div
    ((derW k q t).mul (wt_deriv (q+1) (dn k t) np)) (mul_pos wp bp).ne'
  convert hd using 1
  rw [← polynomial_certificate]
  field_simp
  ring

lemma ratio_sign {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (ratio k q) t ↔ 0 < level k q (t^2) := by
  have hc := Ioo_subset_Icc_self ht
  obtain ⟨_,mp,np,dp,wp⟩ := factors hk hq hc
  have bp := wt_pos (q+1) np
  have ap := wt_pos (q+1) mp
  have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  have qp : 0 < q := by linarith
  have tp := ht.1
  rw [(ratio_formula hk hq hc).deriv, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_left (by positivity), mul_pos_iff_of_pos_left (by positivity)]


def dray (k q t : ℝ) :=
  (-wt q (m k t) + (1-t)*(-q*(2*k*t-2*k)*wt q (m k t)/m k t)) -
  (wt q (n k t) + (1+t)*(-q*(2*k*t+2*k)*wt q (n k t)/n k t)) -
  (2*(k-1)*wt q (a k t) + 2*(k-1)*t*(-q*(2*k*t)*wt q (a k t)/a k t))

def dscale (k q t : ℝ) := wt q (a k t) + t*(-q*(2*k*t)*wt q (a k t)/a k t)

lemma ray_derivs {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (ray k q) (dray k q t) t ∧ HasDerivAt (scale k q) (dscale k q t) t := by
  obtain ⟨ap,mp,np,_,_⟩ := factors hk hq ht
  have i := hasDerivAt_id' t
  have A := wt_deriv q (da k t) ap
  constructor
  · convert (((i.const_sub 1).mul (wt_deriv q (dm k t) mp)).sub
      ((i.const_add 1).mul (wt_deriv q (dn k t) np))).sub
      ((i.const_mul (2*(k-1))).mul A) using 1
    unfold dray
    ring
  · convert i.mul A using 1
    unfold dscale
    ring

lemma wt_succ (q : ℝ) {z : ℝ} (hz : 0 < z) : wt (q+1) z = wt q z / z := by
  unfold wt
  rw [show -(q+1) = -q-1 by ring, Real.rpow_sub_one hz.ne']

lemma quotient_id {k q t : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
    (ht : t ∈ Icc (0:ℝ) 1) :
    dray k q t * scale k q t - ray k q t * dscale k q t =
    wt q (a k t) / a k t *
      (W k q t * wt (q+1) (n k t) - U k q t * wt (q+1) (m k t)) := by
  obtain ⟨ap,mp,np,_,_⟩ := factors hk hq ht
  rw [wt_succ _ mp, wt_succ _ np]
  unfold dray scale ray dscale W U
  field_simp
  unfold m n a
  ring



def nearD (t : ℝ) := 3*(1-t)^2
def farD (t : ℝ) := 3*(1+t)^2
def leftD (t : ℝ) := 3+3*t^2-2*t
def rightD (t : ℝ) := 3+3*t^2+2*t

def diag (q t : ℝ) :=
  (1-t)*wt q (nearD t) + (1-3*t)*wt q (leftD t) -
  (1+3*t)*wt q (rightD t) - (1+t)*wt q (farD t)
def total (q t : ℝ) :=
  wt q (nearD t) + 3*wt q (leftD t) + 3*wt q (rightD t) + wt q (farD t)
def ddiag (q t : ℝ) :=
  (2*q-1)*total q t - 16*q*(wt (q+1) (leftD t) + wt (q+1) (rightD t))

lemma diag_pos_dist {t : ℝ} (h : t < 1) (h' : 0 ≤ t) :
    0 < nearD t ∧ 0 < farD t ∧ 0 < leftD t ∧ 0 < rightD t := by
  unfold nearD farD leftD rightD
  have h1 := sub_pos.mpr h
  exact ⟨by positivity,by positivity,by nlinarith [sq_nonneg (1-t)],by positivity⟩

lemma diag_diff {q t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (diag q) (ddiag q t) t := by
  obtain ⟨hA,hD,hB,hC⟩ := diag_pos_dist ht' ht
  have i := hasDerivAt_id' t
  have d := ((i.pow 2).const_mul 3).const_add 3
  have A := (i.const_sub 1).mul (wt_deriv q (((i.const_sub 1).pow 2).const_mul 3) hA)
  have B := ((i.const_mul 3).const_sub 1).mul (wt_deriv q (d.sub (i.const_mul 2)) hB)
  have C := ((i.const_mul 3).const_add 1).mul (wt_deriv q (d.add (i.const_mul 2)) hC)
  have D := (i.const_add 1).mul (wt_deriv q (((i.const_add 1).pow 2).const_mul 3) hD)
  convert (((A.add B).sub C).sub D) using 1
  unfold ddiag total
  rw [wt_next _ hB, wt_next _ hC]
  unfold nearD farD leftD rightD at *
  have ht1 : 0 < 1-t := sub_pos.mpr ht'
  have ht2 : 0 < 1+t := by positivity
  field_simp
  ring




lemma face_ray (q t : ℝ) : F q t 0 0 = 4 * ray 1 q t := by
  have h : D t 0 0 = m 1 t := by unfold D m a; ring
  have h' : D (-t) 0 0 = n 1 t := by unfold D n a; ring
  unfold F side w ray
  simp only [neg_zero,h,h']
  ring

lemma edge_ray (q t : ℝ) : F q t t 0 = 2 * ray 2 q t := by
  have h : D t t 0 = m 2 t := by unfold D m a; ring
  have h' : D (-t) (-t) 0 = n 2 t := by unfold D n a; ring
  have g : D t (-t) 0 = a 2 t := by unfold D a; ring
  have g' : D (-t) t 0 = a 2 t := by unfold D a; ring
  unfold F side w ray
  simp only [neg_zero,h,h',g,g']
  ring

lemma body_ray (q t : ℝ) : F q t t t = diag q t := by
  have h : D t t t = nearD t := by unfold D nearD; ring
  have h' : D (-t) (-t) (-t) = farD t := by unfold D farD; ring
  have g : D t (-t) t = leftD t := by unfold D leftD; ring
  have g' : D (-t) t t = leftD t := by unfold D leftD; ring
  have g'' : D t t (-t) = leftD t := by unfold D leftD; ring
  have k : D t (-t) (-t) = rightD t := by unfold D rightD; ring
  have k' : D (-t) t (-t) = rightD t := by unfold D rightD; ring
  have k'' : D (-t) (-t) t = rightD t := by unfold D rightD; ring
  unfold F side w diag
  rw [h,h',g,g',g'',k,k',k'']
  ring


end
end Cube


open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

lemma prev_wt {x : ℝ} (q : ℝ) (hx : 0 < x) : wt (q-1) x = x * wt q x := by
  unfold wt
  rw [show -(q-1) = -q+1 by ring, Real.rpow_add hx, Real.rpow_one, mul_comm]

lemma unpack_wt {x : ℝ} (q : ℝ) (hx : 0 < x) : wt q x = x * wt (q+1) x := by
  rw [wt_next _ hx]
  field_simp

lemma radial_algebra {q t A B C D X Y : ℝ} (hq : 1 < q) (hq' : 2*q < 3)
    (ht : 0 < t) (hxy : 0 < X+Y) (hc : X+Y < A+D)
    (hb : B = (3+3*t^2-2*t)*X) (hd : C = (3+3*t^2+2*t)*Y)
    (h1 : (3+3*t^2-6*t)*A - (3+3*t^2+6*t)*D < 3*t*(2*(q-1)*(A+D)))
    (h2 : B-C < t*(2*q*(X+Y))) :
    0 < t*((2*q-1)*(A+3*B+3*C+D)-16*q*(X+Y)) -
      ((1-t)*A+(1-3*t)*B-(1+3*t)*C-(1+t)*D) := by
  have qp : 0 < q := by linarith
  have hl : 0 < A+D-(X+Y)+(6-4*q+9*t^2)*(X+Y) :=
    add_pos (sub_pos.mpr hc) (mul_pos (by nlinarith [sq_nonneg t]) hxy)
  apply pos_of_mul_pos_right _ (show 0 ≤ 1+t^2 by positivity)
  subst B C
  linarith only [h1, mul_lt_mul_of_pos_left h2 (show 0 < 1+t^2+4*q*t^2 by positivity),
    mul_pos (show 0 < 2*q*t^3 by positivity) hl]

lemma body_slope {q t : ℝ} (hq : 1 < q) (hq' : 2*q < 3) (ht : 0 < t) (ht' : t < 1) :
    0 < t * ddiag q t - diag q t := by
  obtain ⟨ha,hd,hb,hc⟩ := diag_pos_dist ht' ht.le
  let a := 3+3*t^2
  have en : a-2*(3*t) = nearD t := by unfold a nearD; ring
  have ef : a+2*(3*t) = farD t := by unfold a farD; ring
  have h3 : 2*(3*t) < a := by linarith
  have qm := sub_pos.mpr hq
  have qp : 0 < q := by linarith
  have e1 := (secant qm (show 0 < 3*t by positivity) h3).2
  have e2 := (secant qp ht (show 2*t < a by linarith)).2
  have e3 := J_inc qm ht.le (show t < 3*t by linarith) h3
  have el : a-2*t = leftD t := rfl
  have er : a+2*t = rightD t := rfl
  simp only [G,J,en,ef,el,er,sub_add_cancel] at e1 e2 e3
  rw [prev_wt _ ha,prev_wt _ hd] at e1
  have x := wt_pos (q+1) hb
  have y := wt_pos (q+1) hc
  have bl : 1 < leftD t := by unfold leftD; nlinarith [sq_nonneg (1-t)]
  have cl : 1 < rightD t := by unfold rightD; nlinarith
  have s := lt_of_mul_lt_mul_left e3 (by positivity : 0 ≤ 2*(q-1))
  apply radial_algebra hq hq' ht (add_pos x y) _ (unpack_wt q hb) (unpack_wt q hc) _ e2
  · apply lt_trans _ s
    rw [unpack_wt q hb,unpack_wt q hc]
    nlinarith only [mul_lt_mul_of_pos_right bl x,mul_lt_mul_of_pos_right cl y]
  · rw [show 3+3*t^2-6*t = nearD t by unfold nearD; ring,
        show 3+3*t^2+6*t = farD t by unfold farD; ring]
    exact e1

lemma body_positive {q : ℝ} (hq : 1 < q) : 0 < diag q (99/100) := by
  have bound : ∀ x : ℝ, 1 ≤ x → wt q x ≤ 1 := by
    intro x hx
    simpa [wt] using Real.rpow_le_rpow_of_exponent_le hx (show -q ≤ 0 by linarith)
  have hl := Real.rpow_le_rpow_of_exponent_ge
    (show 0 < nearD (99/100) by norm_num [nearD])
    (show nearD (99/100) ≤ 1 by norm_num [nearD]) (show -q ≤ -1 by linarith)
  rw [Real.rpow_neg_one] at hl
  change (nearD (99/100))⁻¹ ≤ wt q (nearD (99/100)) at hl
  rw [show nearD (99/100) = 3/10000 by norm_num [nearD]] at hl
  unfold diag
  rw [show nearD (99/100) = 3/10000 by norm_num [nearD]]
  linarith only [hl,bound (leftD (99/100)) (by norm_num [leftD]),
    bound (rightD (99/100)) (by norm_num [rightD]),
    bound (farD (99/100)) (by norm_num [farD])]

def BodyRoot (q r : ℝ) : Prop :=
  r ∈ Ioo (0:ℝ) 1 ∧ diag q r = 0 ∧ 0 < deriv (diag q) r ∧
    ∀ t ∈ Ioo (0:ℝ) 1, diag q t = 0 → t = r

lemma body_exists {q : ℝ} (hq : 1 < q) (hq' : 2*q < 3) : ∃ r, BodyRoot q r := by
  have h0 : diag q 0 = 0 := by simp [diag,nearD,farD,leftD,rightD]
  have hn : ddiag q 0 < 0 := by
    have a := wt_pos q (show (0:ℝ) < 3 by norm_num)
    unfold ddiag total
    norm_num [nearD,farD,leftD,rightD]
    rw [wt_next _ (by norm_num)]
    linarith only [mul_neg_of_neg_of_pos (show 2*q-3 < 0 by linarith) a]
  obtain ⟨c,hc,ec⟩ := posNear (show (0:ℝ) < 99/100 by norm_num)
    (f := fun t => -diag q t) (by simp [h0])
    (diag_diff (q := q) le_rfl zero_lt_one).neg (neg_pos.mpr hn)
  have he := body_positive hq
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc hc.2.le (f := diag q)
    (fun t ht => (diag_diff (q := q) (hc.1.le.trans ht.1)
      (ht.2.trans_lt (by norm_num))).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (diag q c) (diag q (99/100)) from ⟨(neg_pos.mp ec).le,he.le⟩)
  have rr : r ∈ Ioo (0:ℝ) 1 := ⟨hc.1.trans_le hr.1,hr.2.trans_lt (by norm_num)⟩
  refine ⟨r,rr,er,?_,?_⟩
  · have h := body_slope hq hq' rr.1 rr.2
    rw [er,sub_zero] at h
    rw [(diag_diff rr.1.le rr.2).deriv]
    exact pos_of_mul_pos_right h rr.1.le
  · have sm : StrictMonoOn (fun t => diag q t / t) (Ioo (0:ℝ) 1) := by
      intro x hx y hy hxy
      have diff : ∀ t ∈ Icc x y, HasDerivAt (fun u => diag q u / u)
          ((ddiag q t * t - diag q t * 1) / t^2) t := by
        intro t ht
        have tp := hx.1.trans_le ht.1
        exact (diag_diff tp.le (ht.2.trans_lt hy.2)).div (hasDerivAt_id' t) tp.ne'
      obtain ⟨u,hu,eu⟩ := mv hxy (f := fun u => diag q u / u)
        (fun t ht => (diff t ht).differentiableAt)
      have up := hx.1.trans hu.1
      rw [(diff u (Ioo_subset_Icc_self hu)).deriv,mul_one,mul_comm (ddiag q u)] at eu
      exact sub_pos.mp (eu ▸ mul_pos (div_pos (body_slope hq hq' up (hu.2.trans hy.2))
        (sq_pos_of_pos up)) (sub_pos.mpr hxy) : 0 < diag q y / y - diag q x / x)
    intro t ht et
    exact sm.injOn ht rr (by simp [et,er])

end
end Cube




open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

abbrev I := Ioo (0:ℝ) 1
abbrev K := Icc (0:ℝ) 1
def H (k q t : ℝ) := ray k q t / scale k q t

section
variable {k q : ℝ} (hk : k = 1 ∨ k = 2) (hq : 1 ≤ q)
include hk hq

lemma scale_pos {t : ℝ} (ht : t ∈ I) : 0 < scale k q t :=
  mul_pos ht.1 (wt_pos q (factors hk hq (Ioo_subset_Icc_self ht)).1)

lemma ray_end : ray k q 1 < 0 := by
  obtain ⟨ap,_,np,_,_⟩ := factors hk hq (show (1:ℝ) ∈ K from ⟨zero_le_one,le_rfl⟩)
  have kl : 0 ≤ k - 1 := by rcases hk with rfl|rfl <;> norm_num
  have b := wt_pos q np
  have c := wt_pos q ap
  unfold ray
  linarith [mul_nonneg kl c.le]

omit hq in
lemma ray_start (h : 2*q < 3) : dray k q 0 < 0 := by
  have b := wt_pos q (show (0:ℝ) < 3 by norm_num)
  have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
  unfold dray m n a
  convert mul_neg_of_pos_of_neg (mul_pos kp b) (show 4*q/3-2 < 0 by linarith) using 1
  norm_num
  ring

lemma neg_near (h : 2*q < 3) {b : ℝ} (hb : 0 < b) : ∃ u ∈ Ioo (0:ℝ) b, ray k q u < 0 := by
  have h0 : (0:ℝ) ∈ K := ⟨le_rfl,zero_le_one⟩
  simpa only [neg_pos] using posNear hb (f := fun t => -ray k q t) (by simp [ray,m,n])
    (ray_derivs hk hq h0).1.neg (neg_pos.mpr (ray_start hk h))

omit hk hq in
lemma ratio_zero : ratio k q 0 = 1 := by
  have b := wt_pos (q+1) (show (0:ℝ) < 3 by norm_num)
  unfold ratio W U m n a
  norm_num
  field_simp

lemma H_diff {t : ℝ} (ht : t ∈ I) : DifferentiableAt ℝ (H k q) t := by
  obtain ⟨df,dg⟩ := ray_derivs hk hq (Ioo_subset_Icc_self ht)
  exact (df.div dg (scale_pos hk hq ht).ne').differentiableAt

lemma H_deriv {t : ℝ} (ht : t ∈ I) :
    ∃ c : ℝ, 0 < c ∧ deriv (H k q) t = c * (1-ratio k q t) := by
  have hc := Ioo_subset_Icc_self ht
  obtain ⟨ap,_,np,_,wp⟩ := factors hk hq hc
  obtain ⟨df,dg⟩ := ray_derivs hk hq hc
  have sa := scale_pos hk hq ht
  have ba := wt_pos q ap
  have bn := wt_pos (q+1) np
  refine ⟨wt q (a k t) / a k t * (W k q t * wt (q+1) (n k t)) / (scale k q t)^2,
    by positivity,?_⟩
  change deriv (fun u => ray k q u / scale k q u) t = _
  rw [(df.div dg sa.ne').deriv, quotient_id hk hq hc]
  unfold ratio
  field_simp
  ring

lemma no_ray (h : 2*q < 3) (h0 : 0 ≤ level k q 0) {t : ℝ} (ht : t ∈ I) :
    ray k q t < 0 := by
  have rd : ∀ u ∈ I, 1 < ratio k q u := by
    intro u hu
    obtain ⟨v,hv,ev⟩ := mv hu.1 (f := ratio k q) (fun v hv =>
      (ratio_formula hk hq ⟨hv.1,hv.2.trans hu.2.le⟩).differentiableAt)
    have hi : v ∈ I := ⟨hv.1,hv.2.trans hu.2⟩
    have gr := (ratio_sign hk hq hi).mpr (h0.trans_lt
      (level_inc hk hq le_rfl (by nlinarith [hi.1,hi.2]) (sq_pos_of_pos hi.1)))
    rw [ratio_zero (k := k) (q := q),sub_zero] at ev
    exact sub_pos.mp (ev ▸ mul_pos gr hu.1 : 0 < ratio k q u - 1)
  obtain ⟨u,hu,eu⟩ := neg_near hk hq h ht.1
  obtain ⟨c,hc,ec⟩ := mv hu.2 (f := H k q) (fun c hc =>
    H_diff hk hq ⟨hu.1.trans_le hc.1,hc.2.trans_lt ht.2⟩)
  have ci : c ∈ I := ⟨hu.1.trans hc.1,hc.2.trans ht.2⟩
  obtain ⟨d,hd,ed⟩ := H_deriv hk hq ci
  rw [ed] at ec
  have a := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd (sub_neg.mpr (rd c ci)))
    (sub_pos.mpr hu.2)
  rw [ec] at a
  have b : H k q u < 0 := div_neg_of_neg_of_pos eu (scale_pos hk hq ⟨hu.1,hu.2.trans ht.2⟩)
  exact neg_of_div_neg_left ((sub_neg.mp a).trans b : ray k q t / scale k q t < 0)
    (scale_pos hk hq ht).le

lemma ratio_stationary {u : ℝ} (hu : u ∈ I) (du : deriv (H k q) u = 0) :
    ratio k q u = 1 := by
  obtain ⟨c,hc,ec⟩ := H_deriv hk hq hu
  rw [du,eq_comm,mul_eq_zero] at ec
  exact (sub_eq_zero.mp (ec.resolve_left hc.ne')).symm

lemma only_peak {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I)
    (du : deriv (H k q) u = 0) (dv : deriv (H k q) v = 0) (h : u < v) : False := by
  have eu := ratio_stationary hk hq hu du
  have ev := ratio_stationary hk hq hv dv
  obtain ⟨x,hx,ex⟩ := mv hu.1 (f := ratio k q) (fun x hx =>
    (ratio_formula hk hq ⟨hx.1,hx.2.trans hu.2.le⟩).differentiableAt)
  obtain ⟨y,hy,ey⟩ := mv h (f := ratio k q) (fun y hy =>
    (ratio_formula hk hq ⟨hu.1.le.trans hy.1,hy.2.trans hv.2.le⟩).differentiableAt)
  rw [eu,ratio_zero (k := k) (q := q),sub_self] at ex
  rw [eu,ev,sub_self] at ey
  have dx := (mul_eq_zero.mp ex).resolve_right (sub_pos.mpr hu.1).ne'
  have dy := (mul_eq_zero.mp ey).resolve_right (sub_pos.mpr h).ne'
  have zero : ∀ z ∈ I, deriv (ratio k q) z = 0 → level k q (z^2) = 0 := by
    intro z hz ez
    have zi := Ioo_subset_Icc_self hz
    obtain ⟨_,mp,np,dp,wp⟩ := factors hk hq zi
    have bp := wt_pos (q+1) np
    have ap := wt_pos (q+1) mp
    have kp : 0 < k := by rcases hk with rfl|rfl <;> norm_num
    have qp : 0 < q := by linarith
    have zp := hz.1
    rw [(ratio_formula hk hq zi).deriv,div_eq_zero_iff] at ez
    have e := ez.resolve_right (by positivity)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))).resolve_left
      (by positivity)
  have xi : x ∈ I := ⟨hx.1,hx.2.trans hu.2⟩
  have yi : y ∈ I := ⟨hu.1.trans hy.1,hy.2.trans hv.2⟩
  have gl := level_inc hk hq (sq_nonneg x) (show y^2 < 1 by nlinarith [yi.1,yi.2])
    (by nlinarith [xi.1,hx.2.trans hy.1])
  rw [zero x xi dx,zero y yi dy] at gl
  exact lt_irrefl _ gl

lemma between_roots {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I)
    (eu : ray k q u = 0) (ev : ray k q v = 0) (h : u < v) :
    ∃ x ∈ Ioo u v, deriv (H k q) x = 0 := by
  obtain ⟨x,hx,ex⟩ := mv h (f := H k q) (fun x hx =>
    H_diff hk hq ⟨hu.1.trans_le hx.1,hx.2.trans_lt hv.2⟩)
  rw [show H k q v = 0 by simp [H,ev],show H k q u = 0 by simp [H,eu],sub_self] at ex
  exact ⟨x,hx,(mul_eq_zero.mp ex).resolve_right (sub_pos.mpr h).ne'⟩

lemma no_three {u v w : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hw : w ∈ I)
    (eu : ray k q u = 0) (ev : ray k q v = 0) (ew : ray k q w = 0)
    (h : u < v) (h' : v < w) : False := by
  obtain ⟨x,hx,dx⟩ := between_roots hk hq hu hv eu ev h
  obtain ⟨y,hy,dy⟩ := between_roots hk hq hv hw ev ew h'
  exact only_peak hk hq ⟨hu.1.trans hx.1,hx.2.trans hv.2⟩
    ⟨hv.1.trans hy.1,hy.2.trans hw.2⟩ dx dy (hx.2.trans hy.1)
end

lemma face_negative {q t : ℝ} (hq : 1 ≤ q) (h : 2*q < 3) (ht : t ∈ I) :
    ray 1 q t < 0 := by
  apply no_ray (.inl rfl) hq h _ ht
  unfold level
  nlinarith [mul_nonneg (show 0 ≤ 3-2*q by linarith) (show 0 ≤ 3+2*q by linarith)]

end
end Cube





open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

lemma wt32 {x : ℝ} (hx : 0 < x) : wt (3/2) x ^ 2 = (x^3)⁻¹ := by
  unfold wt
  rw [← Real.rpow_mul_natCast hx.le, show -(3/2:ℝ) * ((2:ℕ):ℝ) = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg hx.le, Real.rpow_natCast]

lemma upper_test : 0 < ray 2 (3/2) (1/2) := by
  have x : 544/1000 < wt (3/2) (3/2) := by
    have b := wt32 (show (0:ℝ) < 3/2 by norm_num)
    nlinarith [wt_pos (3/2) (show (0:ℝ) < 3/2 by norm_num)]
  have y : wt (3/2) (11/2) < 78/1000 := by
    nlinarith [wt32 (show (0:ℝ) < 11/2 by norm_num)]
  have z : wt (3/2) (7/2) < 153/1000 := by
    nlinarith [wt32 (show (0:ℝ) < 7/2 by norm_num)]
  unfold ray
  rw [show m 2 (1/2) = 3/2 by norm_num [m,a],show n 2 (1/2) = 11/2 by norm_num [n,a],
    show a 2 (1/2) = 7/2 by norm_num [a]]
  linarith

lemma edge_pos (t : ℝ) : 0 < a 2 t ∧ 0 < m 2 t ∧ 0 < n 2 t := by
  unfold m n a
  constructor
  · positivity
  constructor <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]

lemma normalized (q : ℝ) {t : ℝ} (ht : t ∈ I) :
    H 2 q t = ((1-t)*(m 2 t / a 2 t)^(-q) - (1+t)*(n 2 t / a 2 t)^(-q) - 2*t)/t := by
  obtain ⟨ap,mp,np⟩ := edge_pos t
  have tp := ht.1
  have s := Real.rpow_pos_of_pos ap (-q)
  unfold H scale ray wt
  rw [Real.div_rpow mp.le ap.le,Real.div_rpow np.le ap.le]
  field_simp
  ring

lemma edge_inc {p q t : ℝ} (ht : t ∈ I) (h : p < q) : H 2 p t < H 2 q t := by
  rw [normalized p ht,normalized q ht]
  obtain ⟨ap,mp,np⟩ := edge_pos t
  have tp := ht.1
  have s : m 2 t / a 2 t < 1 := (div_lt_one ap).mpr (by unfold m; linarith)
  have r : 1 < n 2 t / a 2 t := (one_lt_div ap).mpr (by unfold n; linarith)
  have i := Real.rpow_lt_rpow_of_exponent_gt (div_pos mp ap) s (neg_lt_neg h)
  have j := Real.rpow_lt_rpow_of_exponent_lt r (neg_lt_neg h)
  apply div_lt_div_of_pos_right _ tp
  linarith only [mul_lt_mul_of_pos_left i (sub_pos.mpr ht.2),
    mul_lt_mul_of_pos_left j (show 0 < 1+t by positivity)]

def Safe : Set ℝ := {q | ∀ t ∈ K, ray 2 q t < 0 ∨ dray 2 q t < 0}
def Above : Set ℝ := {q | ∃ t ∈ I, 0 < ray 2 q t}

lemma joint_cont : Continuous (fun z : ℝ × ℝ => ray 2 z.1 z.2) ∧
    Continuous (fun z : ℝ × ℝ => dray 2 z.1 z.2) := by
  have ca : Continuous (fun z : ℝ × ℝ => a 2 z.2) := by unfold a; fun_prop
  have cm : Continuous (fun z : ℝ × ℝ => m 2 z.2) := by unfold m a; fun_prop
  have cn : Continuous (fun z : ℝ × ℝ => n 2 z.2) := by unfold n a; fun_prop
  have na : ∀ z : ℝ × ℝ, a 2 z.2 ≠ 0 := fun z => (edge_pos z.2).1.ne'
  have nm : ∀ z : ℝ × ℝ, m 2 z.2 ≠ 0 := fun z => (edge_pos z.2).2.1.ne'
  have nn : ∀ z : ℝ × ℝ, n 2 z.2 ≠ 0 := fun z => (edge_pos z.2).2.2.ne'
  have wa : Continuous (fun z : ℝ × ℝ => wt z.1 (a 2 z.2)) :=
    ca.rpow continuous_fst.neg (fun z => .inl (na z))
  have wm : Continuous (fun z : ℝ × ℝ => wt z.1 (m 2 z.2)) :=
    cm.rpow continuous_fst.neg (fun z => .inl (nm z))
  have wn : Continuous (fun z : ℝ × ℝ => wt z.1 (n 2 z.2)) :=
    cn.rpow continuous_fst.neg (fun z => .inl (nn z))
  constructor
  · unfold ray
    fun_prop
  · unfold dray
    fun_prop (disch := first | exact na _ | exact nm _ | exact nn _ | exact na | exact nm | exact nn)

lemma open_safe : IsOpen Safe := by
  let N := {z : ℝ × ℝ | ray 2 z.1 z.2 < 0 ∨ dray 2 z.1 z.2 < 0}
  have ho : IsOpen N := (isOpen_lt joint_cont.1 continuous_const).union
    (isOpen_lt joint_cont.2 continuous_const)
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have sub : ({q} : Set ℝ) ×ˢ K ⊆ N := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    change p = q at hp
    subst p
    exact hq t ht
  obtain ⟨u,v,hu,_,qu,kv,e⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho sub
  exact Filter.mem_of_superset (hu.mem_nhds (qu (mem_singleton q)))
    (fun p hp t ht => e (show (p,t) ∈ u ×ˢ v from ⟨hp,kv ht⟩))

lemma open_above : IsOpen Above := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨t,ht,et⟩
  have h : Continuous (fun p => ray 2 p t) :=
    joint_cont.1.comp (continuous_id.prodMk continuous_const)
  exact Filter.mem_of_superset ((isOpen_lt continuous_const h).mem_nhds et)
    (fun p hp => ⟨t,ht,hp⟩)

lemma low_safe : (1:ℝ) ∈ Safe := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    exact Or.inr (ray_start (.inr rfl) (by norm_num))
  left
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    exact ray_end (.inr rfl) le_rfl
  exact no_ray (.inr rfl) le_rfl (by norm_num) (by norm_num [level]) ⟨h,h'⟩

lemma disjoint_phases {q : ℝ} (hq : 1 ≤ q) (hs : q ∈ Safe) (hp : q ∈ Above) : False := by
  obtain ⟨t,ht,et⟩ := hp
  have df := fun u (hu : u ∈ K) => (ray_derivs (k := 2) (.inr rfl) hq hu).1
  obtain ⟨x,hx,ex⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (f := ray 2 q) (fun u hu => (df u hu).continuousAt.continuousWithinAt)
  have xp : 0 < ray 2 q x := et.trans_le (ex (Ioo_subset_Icc_self ht))
  have xi : x ∈ I := by
    constructor
    · exact lt_of_le_of_ne hx.1 (by rintro rfl; simp [ray,m,n] at xp)
    · exact lt_of_le_of_ne hx.2 (by rintro rfl; exact not_le_of_gt (ray_end (.inr rfl) hq) xp.le)
  have ez := (ex.isLocalMax (Icc_mem_nhds xi.1 xi.2)).hasDerivAt_eq_zero (df x hx)
  exact (hs x hx).elim (fun e => not_le_of_gt e xp.le) (fun e => e.ne ez)

def Touch (q : ℝ) : Prop :=
  (∀ t ∈ I, ray 2 q t ≤ 0) ∧ ∃ t ∈ I, ray 2 q t = 0

lemma transition : ∃ q ∈ Ioo (1:ℝ) (3/2), Touch q := by
  have hi : (3/2:ℝ) ∈ Above := ⟨1/2,by constructor <;> norm_num,upper_test⟩
  have gap : ¬ Icc (1:ℝ) (3/2) ⊆ Safe ∪ Above := by
    intro h
    obtain ⟨x,hx,a,b⟩ := isPreconnected_Icc Safe Above open_safe open_above h
      ⟨1,⟨le_rfl,by norm_num⟩,low_safe⟩ ⟨3/2,⟨by norm_num,le_rfl⟩,hi⟩
    exact disjoint_phases hx.1 a b
  obtain ⟨q,hq,h⟩ := Set.not_subset.mp gap
  have hs : q ∉ Safe := fun e => h (.inl e)
  have ha : q ∉ Above := fun e => h (.inr e)
  have q1 := lt_of_le_of_ne hq.1 (by intro e; exact hs (e ▸ low_safe))
  have q2 := lt_of_le_of_ne hq.2 (by intro e; exact ha (e.symm ▸ hi))
  have nh : ∀ t ∈ I, ray 2 q t ≤ 0 :=
    fun t ht => le_of_not_gt (fun e => ha ⟨t,ht,e⟩)
  refine ⟨q,⟨q1,q2⟩,nh,?_⟩
  by_contra hn
  apply hs
  intro t ht
  rcases ht.1.eq_or_lt with h0|h0
  · subst t
    exact Or.inr (ray_start (.inr rfl) (by linarith))
  left
  rcases ht.2.eq_or_lt with h1|h1
  · subst t
    exact ray_end (.inr rfl) q1.le
  exact lt_of_le_of_ne (nh t ⟨h0,h1⟩) (fun e => hn ⟨t,⟨h0,h1⟩,e⟩)

end
end Cube


open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

def EdgeRoot (q t : ℝ) := t ∈ I ∧ ray 2 q t = 0

lemma before {q r : ℝ} (hr : 1 ≤ r) (h : Touch r) (e : q < r) :
    ∀ t, ¬ EdgeRoot q t := by
  rintro t ⟨ht,et⟩
  have z := edge_inc ht e
  rw [show H 2 q t = 0 by simp [H,et]] at z
  exact not_le_of_gt z (div_nonpos_of_nonpos_of_nonneg (h.1 t ht) (scale_pos (.inr rfl) hr ht).le)

lemma at_touch {q : ℝ} (hq : 1 ≤ q) (h : Touch q) :
    ∃ t, EdgeRoot q t ∧ deriv (ray 2 q) t = 0 ∧ ∀ u, EdgeRoot q u → u = t := by
  obtain ⟨t,ht,et⟩ := h.2
  have peak : ∀ x, EdgeRoot q x → deriv (H 2 q) x = 0 := by
    rintro x ⟨hx,ex⟩
    have m : IsMaxOn (H 2 q) I x := by
      intro u hu
      change H 2 q u ≤ H 2 q x
      rw [show H 2 q x = 0 by simp [H,ex]]
      exact div_nonpos_of_nonpos_of_nonneg (h.1 u hu) (scale_pos (.inr rfl) hq hu).le
    exact (m.isLocalMax (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero
  have m : IsMaxOn (ray 2 q) I t := by
    intro u hu
    change ray 2 q u ≤ ray 2 q t
    rw [et]
    exact h.1 u hu
  refine ⟨t,⟨ht,et⟩,(m.isLocalMax (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero,?_⟩
  intro u hu
  have dt := peak t ⟨ht,et⟩
  have du := peak u hu
  exact le_antisymm (le_of_not_gt (only_peak (.inr rfl) hq ht hu.1 dt du))
    (le_of_not_gt (only_peak (.inr rfl) hq hu.1 ht du dt))

lemma after {q r : ℝ} (hq : 1 ≤ q) (hq' : 2*q < 3) (h : Touch r) (e : r < q) :
    ∃ u v, EdgeRoot q u ∧ EdgeRoot q v ∧ u < v ∧
      ∀ w, EdgeRoot q w → w = u ∨ w = v := by
  obtain ⟨t,ht,et⟩ := h.2
  have z := edge_inc ht e
  rw [show H 2 r t = 0 by simp [H,et]] at z
  have zp : 0 < ray 2 q t :=
    (div_pos_iff_of_pos_right (scale_pos (.inr rfl) hq ht)).mp z
  obtain ⟨c,hc,ec⟩ := neg_near (.inr rfl) hq hq' ht.1
  have en := ray_end (.inr rfl) hq
  have df := fun u (hu : u ∈ K) => (ray_derivs (k := 2) (.inr rfl) hq hu).1
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc hc.2.le (f := ray 2 q)
    (fun x hx => (df x ⟨hc.1.le.trans hx.1,hx.2.trans ht.2.le⟩).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (ray 2 q c) (ray 2 q t) from ⟨ec.le,zp.le⟩)
  obtain ⟨v,hv,ev⟩ := intermediate_value_Icc' ht.2.le (f := ray 2 q)
    (fun x hx => (df x ⟨ht.1.le.trans hx.1,hx.2⟩).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (ray 2 q 1) (ray 2 q t) from ⟨en.le,zp.le⟩)
  have ui : u ∈ I := ⟨hc.1.trans_le hu.1,hu.2.trans_lt ht.2⟩
  have vi : v ∈ I := ⟨ht.1.trans_le hv.1,lt_of_le_of_ne hv.2 (by intro a; rw [a] at ev; linarith)⟩
  have uv : u < v := (lt_of_le_of_ne hu.2 (by intro a; rw [a] at eu; linarith)).trans_le hv.1
  refine ⟨u,v,⟨ui,eu⟩,⟨vi,ev⟩,uv,?_⟩
  rintro w ⟨wi,ew⟩
  rcases lt_trichotomy w u with wu|wu|wu
  · exact False.elim (no_three (.inr rfl) hq wi ui vi ew eu ev wu uv)
  · exact .inl wu
  rcases lt_trichotomy w v with wv|wv|wv
  · exact False.elim (no_three (.inr rfl) hq ui wi vi eu ew ev wu wv)
  · exact .inr wv
  exact False.elim (no_three (.inr rfl) hq ui vi wi eu ev ew uv wv)

end
end Cube




open Set Filter Topology
namespace Cube
noncomputable section
set_option maxHeartbeats 800000

def Shape (q b x y z : ℝ) : Prop :=
  ((x=0 ∧ y=0 ∧ z=0) ∨ (x=b ∧ y=b ∧ z=b)) ∨
  ∃ v, EdgeRoot q v ∧ ((x=v ∧ y=v ∧ z=0) ∨ (x=v ∧ y=0 ∧ z=v) ∨ (x=0 ∧ y=v ∧ z=v))

lemma shapes {q x y z b : ℝ} (hq : 1 < q) (hl : 2*q < 3) (hb : BodyRoot q b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Eqm q x y z ↔ Shape q b x y z := by
  have qp : 0 < q := by linarith
  have ax : ∀ {t}, 0 < t → Eqm q t 0 0 → False := by
    intro t ht e
    have g := e.2.1
    rw [face_ray] at g
    linarith only [g,face_negative hq.le hl ⟨ht,interior1 e⟩]
  have pl : ∀ {t u}, 0 < t → 0 < u → Eqm q t u 0 → EdgeRoot q t ∧ t = u := by
    intro t u ht hu e
    obtain rfl := equal_coords qp ht hu e
    have g := e.2.1
    rw [edge_ray] at g
    exact ⟨⟨⟨ht,interior1 e⟩,by linarith⟩,rfl⟩
  constructor
  · intro h
    have xy := (swap12 _ _ _ _).mp h
    have xz := (swap23 _ _ _ _).mp h
    have yz := (swap23 _ _ _ _).mp xy
    have zx := (swap12 _ _ _ _).mp xz
    rcases hx.eq_or_lt with h1|h1
    · subst x
      rcases hy.eq_or_lt with h2|h2
      · subst y
        rcases hz.eq_or_lt with h3|h3
        · exact .inl (.inl ⟨rfl,rfl,h3.symm⟩)
        · exact False.elim (ax h3 zx)
      rcases hz.eq_or_lt with h3|h3
      · subst z
        exact False.elim (ax h2 xy)
      obtain ⟨e,f⟩ := pl h2 h3 yz
      exact .inr ⟨y,e,.inr (.inr ⟨rfl,rfl,f.symm⟩)⟩
    rcases hy.eq_or_lt with h2|h2
    · subst y
      rcases hz.eq_or_lt with h3|h3
      · subst z
        exact False.elim (ax h1 h)
      obtain ⟨e,f⟩ := pl h1 h3 xz
      exact .inr ⟨x,e,.inr (.inl ⟨rfl,rfl,f.symm⟩)⟩
    rcases hz.eq_or_lt with h3|h3
    · subst z
      obtain ⟨e,f⟩ := pl h1 h2 h
      exact .inr ⟨x,e,.inl ⟨rfl,f.symm,rfl⟩⟩
    have e := equal_coords qp h1 h2 h
    have f := equal_coords qp h1 h3 xz
    subst y
    subst z
    have g := h.2.1
    rw [body_ray] at g
    have r := hb.2.2.2 x ⟨h1,interior1 h⟩ g
    exact .inl (.inr ⟨r,r,r⟩)
  · rintro ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|⟨v,hv,he⟩)
    · simp [Eqm,Regular]
    · simp [Eqm,Regular,body_ray,hb.2.1,abs_of_pos hb.1.1,hb.1.2.ne]
    · have ee : Eqm q v v 0 := by simp [Eqm,Regular,edge_ray,hv.2]
      have ee' := (swap23 _ _ _ _).mp ee
      rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact ee
      · exact ee'
      · exact (swap12 _ _ _ _).mp ee'
open scoped Classical
abbrev Point := ℝ × ℝ × ℝ
def signs (x : ℝ) : Finset ℝ := {x,-x}
def cell (x y z : ℝ) : Finset Point := signs x ×ˢ (signs y ×ˢ signs z)

def edges (v : ℝ) := cell v v 0 ∪ cell v 0 v ∪ cell 0 v v


lemma cell_mem (x y z u v w : ℝ) :
    (x,y,z) ∈ cell u v w ↔ |x| = |u| ∧ |y| = |v| ∧ |z| = |w| := by
  simp only [cell,Finset.mem_product,signs,Finset.mem_insert,Finset.mem_singleton,abs_eq_abs]

lemma cell_sep {x y z r s t : ℝ} (h : |x| ≠ |r| ∨ |y| ≠ |s| ∨ |z| ≠ |t|) :
    Disjoint (cell x y z) (cell r s t) := by
  rw [Finset.disjoint_left]
  rintro ⟨a,b,c⟩ h1 h2
  rw [cell_mem] at h1 h2
  rcases h with hx|hy|hz
  · exact hx (h1.1.symm.trans h2.1)
  · exact hy (h1.2.1.symm.trans h2.2.1)
  · exact hz (h1.2.2.symm.trans h2.2.2)

lemma signs_zero : (signs 0).card = 1 := by simp [signs]
lemma signs_pos {x : ℝ} (hx : 0 < x) : (signs x).card = 2 := by
  have hn : x ≠ -x := by linarith
  simp [signs,hn]



def basic (b : ℝ) := cell 0 0 0 ∪ cell b b b
def criticalSet (p : ℝ) : Set Point := {x | Stationary p x.1 x.2.1 x.2.2}

lemma basic_count {b : ℝ} (hb : 0 < b) : (basic b).card = 9 := by
  unfold basic
  rw [Finset.card_union_of_disjoint]
  · simp [cell,signs_zero,signs_pos hb]
  apply cell_sep
  simp [abs_of_pos hb,hb.ne,hb.ne']

lemma edge_count {v : ℝ} (hv : 0 < v) : (edges v).card = 12 := by
  unfold edges
  rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
  · simp [cell,signs_zero,signs_pos hv]
  all_goals try simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
  all_goals repeat' apply And.intro
  all_goals apply cell_sep
  all_goals simp [hv.ne',hv.ne]

lemma sep_basic {b v : ℝ} (hb : 0 < b) (hv : 0 < v) : Disjoint (basic b) (edges v) := by
  simp only [basic,edges,Finset.disjoint_union_left,Finset.disjoint_union_right]
  repeat' apply And.intro
  all_goals apply cell_sep
  all_goals simp [abs_of_pos hb,abs_of_pos hv,hb.ne',hb.ne,hv.ne',hv.ne]

lemma sep_edges {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u < v) :
    Disjoint (edges u) (edges v) := by
  simp only [edges,Finset.disjoint_union_left,Finset.disjoint_union_right]
  repeat' apply And.intro
  all_goals apply cell_sep
  all_goals simp [abs_of_pos hu,abs_of_pos hv,hu.ne',hu.ne,hv.ne',hv.ne,h.ne]

lemma all_points {p b : ℝ} (hp : 0 < p) (hl : p < 1) (hb : BodyRoot (p/2+1) b) (w : Point) :
    w ∈ criticalSet p ↔ w ∈ basic b ∨ ∃ v, EdgeRoot (p/2+1) v ∧ w ∈ edges v := by
  obtain ⟨x,y,z⟩ := w
  change Stationary p x y z ↔ _
  rw [equilibrium hp,eq_abs,shapes (by linarith) (by linarith) hb
    (abs_nonneg x) (abs_nonneg y) (abs_nonneg z)]
  unfold Shape
  apply or_congr
  · simp only [basic,Finset.mem_union,cell_mem,abs_zero,abs_of_pos hb.1.1]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp only [edges,Finset.mem_union,cell_mem,abs_zero,abs_of_pos hv.1.1,or_assoc]

def Phase (p c : ℝ) : Prop :=
  ∃ b, BodyRoot (p/2+1) b ∧
    (p < c → criticalSet p = ↑(basic b) ∧ (criticalSet p).ncard = 9) ∧
    (p = c → ∃ u, EdgeRoot (p/2+1) u ∧ deriv (ray 2 (p/2+1)) u = 0 ∧
      criticalSet p = ↑(basic b ∪ edges u) ∧ (criticalSet p).ncard = 21) ∧
    (c < p → ∃ u v, EdgeRoot (p/2+1) u ∧ EdgeRoot (p/2+1) v ∧ u < v ∧
      criticalSet p = ↑(basic b ∪ edges u ∪ edges v) ∧ (criticalSet p).ncard = 33)

lemma phase {c p : ℝ} (hc : c ∈ I) (h : Touch (c/2+1)) (hp : p ∈ I) : Phase p c := by
  have qp : 1 < p/2+1 := by linarith [hp.1]
  have ql : 2*(p/2+1) < 3 := by linarith [hp.2]
  obtain ⟨b,hb⟩ := body_exists qp ql
  have allp := all_points hp.1 hp.2 hb
  have bp := hb.1.1
  refine ⟨b,hb,?_,?_,?_⟩
  · intro e
    have no := before (by linarith [hc.1]) h (show p/2+1 < c/2+1 by linarith)
    have eq : criticalSet p = ↑(basic b) := by
      ext w
      rw [allp]
      simp [no]
    exact ⟨eq,by rw [eq]; simpa using basic_count bp⟩
  · intro ep
    subst c
    obtain ⟨u,hu,du,un⟩ := at_touch qp.le h
    have eq : criticalSet p = ↑(basic b ∪ edges u) := by
      ext w
      rw [allp,Finset.mem_coe,Finset.mem_union]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨v,hv,ev⟩
        exact un v hv ▸ ev
      · exact fun e => ⟨u,hu,e⟩
    refine ⟨u,hu,du,eq,?_⟩
    rw [eq,Set.ncard_coe_Finset,Finset.card_union_of_disjoint (sep_basic bp hu.1.1),
      basic_count bp,edge_count hu.1.1]
  · intro e
    obtain ⟨u,v,hu,hv,uv,un⟩ := after qp.le ql h (by linarith)
    have eq : criticalSet p = ↑(basic b ∪ edges u ∪ edges v) := by
      ext w
      rw [allp,Finset.mem_coe,Finset.mem_union,Finset.mem_union,or_assoc]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨x,hx,ex⟩
        rcases un x hx with rfl|rfl
        · exact .inl ex
        · exact .inr ex
      · exact fun a => a.elim (fun b => ⟨u,hu,b⟩) (fun b => ⟨v,hv,b⟩)
    refine ⟨u,v,hu,hv,uv,eq,?_⟩
    have sep := Finset.disjoint_union_left.mpr
      ⟨sep_basic bp hv.1.1,sep_edges hu.1.1 hv.1.1 uv⟩
    rw [eq,Set.ncard_coe_Finset,Finset.card_union_of_disjoint sep,
      Finset.card_union_of_disjoint (sep_basic bp hu.1.1),
      basic_count bp,edge_count hu.1.1,edge_count hv.1.1]

theorem classification : ∃! c : ℝ, c ∈ I ∧ ∀ p ∈ I, Phase p c := by
  obtain ⟨q,hq,ht⟩ := transition
  let c := 2*(q-1)
  have hc : c ∈ I := by unfold c; constructor <;> linarith [hq.1,hq.2]
  have h : Touch (c/2+1) := by rwa [show c/2+1=q by unfold c; ring]
  refine ⟨c,⟨hc,fun p hp => phase hc h hp⟩,?_⟩
  rintro d ⟨hd,ad⟩
  obtain ⟨_,_,_,ec,_⟩ := phase hc h hc
  obtain ⟨_,_,_,_,nc⟩ := ec rfl
  obtain ⟨_,_,lo,_,hi⟩ := ad c hc
  rcases lt_trichotomy d c with e|e|e
  · obtain ⟨_,_,_,_,_,_,n⟩ := hi e
    omega
  · exact e
  · have n := (lo e).2
    omega

#print axioms classification
end
end Cube




