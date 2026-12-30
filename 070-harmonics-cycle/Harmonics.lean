import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

lemma cos_two_mul_eq_one_sub (z : ℝ) : cos (2*z) = 1-2*sin z^2 := by
  rw [cos_two_mul',cos_sq']
  ring

def H (z : ℝ) := cos z * cos (2*z) + 2 * sin z * sin (2*z)
def V (z : ℝ) := sin z * cos (2*z)
def T (z : ℝ) := V z / H z

lemma cosP {z : ℝ} (h : z ∈ Icc 0 (π/4)) : 0 < cos z :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos], by linarith [h.2,pi_pos]⟩

lemma Hform (z : ℝ) : H z = cos z * (1+2*sin z^2) := by
  unfold H
  rw [sin_two_mul,cos_two_mul_eq_one_sub]
  ring

lemma HP {z : ℝ} (h : z ∈ Icc 0 (π/4)) : 0 < H z := by
  rw [Hform]
  have := cosP h
  positivity

lemma CP {z : ℝ} (h : z ∈ Ioo 0 (π/4)) : 0 < cos (2*z) :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos], by linarith [h.2]⟩

lemma SP {z : ℝ} (h : z ∈ Ioo 0 (π/4)) : 0 < sin z :=
  sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])

lemma TP {z : ℝ} (h : z ∈ Ioo 0 (π/4)) : 0 < T z :=
  div_pos (mul_pos (SP h) (CP h)) (HP (Ioo_subset_Icc_self h))

lemma Td {z : ℝ} (h : z ∈ Icc 0 (π/4)) :
    HasDerivAt T ((1-8*sin z^2+4*(sin z^2)^2)/H z^2) z := by
  have hc := (Real.hasDerivAt_cos (2*z)).comp z ((hasDerivAt_id' z).const_mul (2:ℝ))
  have hv : HasDerivAt V (cos z*(1-6*sin z^2)) z := by
    convert (Real.hasDerivAt_sin z).mul hc using 1
    simp only [Function.comp_apply, sin_two_mul, cos_two_mul_eq_one_sub]
    ring
  have hh : HasDerivAt H (3*sin z*cos (2*z)) z := by
    rw [show H = fun u => cos u * (1+2*sin u^2) from funext Hform]
    convert (Real.hasDerivAt_cos z).mul ((((Real.hasDerivAt_sin z).pow 2).const_mul 2).const_add 1) using 1
    rw [cos_two_mul_eq_one_sub]
    linear_combination -4 * sin z * (sin_sq_add_cos_sq z)
  convert hv.div hh (HP h).ne' using 1
  congr 1
  rw [Hform,V,cos_two_mul_eq_one_sub]
  linear_combination -(1-6*sin z^2)*(1+2*sin z^2)*(sin_sq_add_cos_sq z)

lemma slopes {z : ℝ} (h : z ∈ Ioo 0 (π/4)) :
    -1 < deriv T z ∧ deriv T z < 1 := by
  have h' := Ioo_subset_Icc_self h
  have hp := sq_pos_of_pos (HP h')
  have hs := sq_pos_of_pos (SP h)
  have hc := CP h
  rw [cos_two_mul_eq_one_sub] at hc
  have he : H z^2 = (1-sin z^2)*(1+2*sin z^2)^2 := by
    rw [Hform,mul_pow,cos_sq']
  rw [(Td h').deriv,lt_div_iff₀ hp,div_lt_iff₀ hp,he]
  constructor
  · linarith only [mul_pos hc (show 0 < 2-sin z^2+2*(sin z^2)^2 by
      linarith [sq_nonneg (sin z^2)])]
  · linarith only [mul_pos hs (show 0 < 11-4*sin z^2-4*(sin z^2)^2 by
      nlinarith [mul_pos hs hc])]

lemma Tzero : T 0 = 0 := by simp [T,V]
lemma Tquarter : T (π/4) = 0 := by
  simp [T,V,show 2*(π/4) = π/2 by ring]

lemma tent {z : ℝ} (h : z ∈ Ioo 0 (π/4)) : T z < z ∧ T z < π/4-z := by
  have ht : ContinuousOn T (Icc 0 (π/4)) := fun _ hx => (Td hx).continuousAt.continuousWithinAt
  have f : StrictMonoOn (fun x => x - T x) (Icc 0 (π/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (continuousOn_id.sub ht)
    rw [interior_Icc]
    intro x hx
    simp only [id_eq]
    rw [((hasDerivAt_id' x).sub (Td (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt).deriv]
    linarith [(slopes hx).2]
  have g : StrictMonoOn (fun x => x + T x) (Icc 0 (π/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (continuousOn_id.add ht)
    rw [interior_Icc]
    intro x hx
    simp only [id_eq]
    rw [((hasDerivAt_id' x).add (Td (Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt).deriv]
    linarith [(slopes hx).1]
  have e := f (left_mem_Icc.mpr (by positivity)) (Ioo_subset_Icc_self h) h.1
  have u := g (Ioo_subset_Icc_self h) (right_mem_Icc.mpr (by positivity)) h.2
  simp only [Tzero,Tquarter] at e u
  constructor <;> linarith
end RingLock
end

noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

def Z (v r d : ℝ) := v+r*d
def gap (v r c d : ℝ) := T (Z v r d) - c*tan d
def rate (v r d : ℝ) := sin d * cos (2*Z v r d) / sin (Z v r d)

structure Window (v r c L : ℝ) : Prop where
  start : v ∈ Ioo 0 (π/4)
  len : L ∈ Ioo 0 (π/2)
  cp : 0 < c
  lower : -c ≤ r
  upper : r ≤ c
  fin : Z v r L = 0 ∨ Z v r L = π/4

variable {v r c L d : ℝ}

lemma lowWindow (h : v ∈ Ioo 0 (π/4)) (hr : 1/2 ≤ r) :
    Window v r r ((π/4-v)/r) := by
  have rp : 0 < r := by linarith
  refine ⟨h, ⟨div_pos (sub_pos.mpr h.2) rp, (div_lt_iff₀ rp).mpr ?_⟩,rp,by linarith,le_rfl,Or.inr ?_⟩
  · nlinarith [h.1,pi_pos]
  · unfold Z
    rw [mul_div_cancel₀ _ rp.ne']
    ring

lemma highWindow (h : v ∈ Ioo 0 (π/4)) (hr : 1/2 ≤ r) (hr' : r < 1) :
    Window v (-r) 1 (v/r) := by
  have rp : 0 < r := by linarith
  refine ⟨h, ⟨div_pos h.1 rp, (div_lt_iff₀ rp).mpr ?_⟩,one_pos,by linarith,by linarith,Or.inl ?_⟩
  · nlinarith [h.2,pi_pos]
  · unfold Z
    rw [neg_mul,mul_div_cancel₀ _ rp.ne']
    ring

lemma Window.zi (w : Window v r c L) (hd : d ∈ Ico 0 L) : Z v r d ∈ Ioo 0 (π/4) := by
  have h := w.start
  have e : Z v r L ∈ Icc 0 (π/4) := by
    rcases w.fin with he|he <;> rw [he] <;> constructor <;> first | exact le_rfl | positivity
  have eq : L*Z v r d = (L-d)*v + d*Z v r L := by unfold Z; ring
  constructor
  · apply pos_of_mul_pos_right _ w.len.1.le
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hd.2) h.1) (mul_nonneg hd.1 e.1)
  · apply lt_of_mul_lt_mul_left _ w.len.1.le
    linarith only [eq,mul_pos (sub_pos.mpr hd.2) (sub_pos.mpr h.2),
      mul_nonneg hd.1 (sub_nonneg.mpr e.2)]

lemma Window.zc (w : Window v r c L) (hd : d ∈ Icc 0 L) : Z v r d ∈ Icc 0 (π/4) := by
  rcases hd.2.eq_or_lt with e|e
  · subst d
    rcases w.fin with he|he <;> rw [he] <;> constructor <;> first | exact le_rfl | positivity
  exact Ioo_subset_Icc_self (w.zi ⟨hd.1,e⟩)

lemma zd (v r d : ℝ) : HasDerivAt (Z v r) r d := by
  simpa only [mul_one] using ((hasDerivAt_id' d).const_mul r).const_add v

lemma cosD (hd : d ∈ Ico 0 (π/2)) : 0 < cos d :=
  cos_pos_of_mem_Ioo ⟨by linarith [hd.1,pi_pos],hd.2⟩

lemma Window.dc (w : Window v r c L) (hd : d ∈ Icc 0 L) : 0 < cos d :=
  cosD ⟨hd.1,hd.2.trans_lt w.len.2⟩

lemma gd (hz : Z v r d ∈ Icc 0 (π/4)) (hd : 0 < cos d) (c : ℝ) :
    HasDerivAt (gap v r c) (deriv T (Z v r d)*r - c*(1/cos d^2)) d :=
  ((Td hz).differentiableAt.hasDerivAt.comp d (zd v r d)).sub
    ((Real.hasDerivAt_tan hd.ne').const_mul c)

lemma Window.neg (w : Window v r c L) (h : d ∈ Ioo 0 L) : deriv (gap v r c) d < 0 := by
  have he := Ioo_subset_Icc_self h
  rw [(gd (w.zc he) (w.dc he) c).deriv]
  have a := slopes (w.zi ⟨h.1.le,h.2⟩)
  have t : 1 ≤ 1/cos d^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (w.dc he)),one_mul]
    exact cos_sq_le_one d
  have hc := mul_le_mul_of_nonneg_left t w.cp.le
  rcases lt_trichotomy r 0 with hr|hr|hr
  · linarith only [w.lower,hc,mul_lt_mul_of_neg_right a.1 hr]
  · rw [hr,mul_zero]; linarith [w.cp]
  · linarith only [w.upper,hc,mul_lt_mul_of_pos_right a.2 hr]

lemma Window.cont (w : Window v r c L) : ContinuousOn (gap v r c) (Icc 0 L) :=
  fun _ h => (gd (w.zc h) (w.dc h) c).continuousAt.continuousWithinAt

lemma Window.anti (w : Window v r c L) : StrictAntiOn (gap v r c) (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) w.cont
  rw [interior_Icc]
  exact fun _ => w.neg

lemma Window.root (w : Window v r c L) :
    ∃! e, e ∈ Ioo 0 L ∧ gap v r c e = 0 := by
  have h0 : 0 < gap v r c 0 := by simpa [gap,Z] using TP w.start
  have hL : gap v r c L < 0 := by
    have te : T (Z v r L) = 0 := w.fin.elim (fun e => e.symm ▸ Tzero) (fun e => e.symm ▸ Tquarter)
    unfold gap
    rw [te]
    exact sub_neg.mpr (mul_pos w.cp (w.len.1.trans (lt_tan w.len.1 w.len.2)))
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc' w.len.1.le w.cont (show (0:ℝ) ∈ _ from ⟨hL.le,h0.le⟩)
  have hx' : x ∈ Ioo 0 L := by
    constructor
    · exact hx.1.lt_of_ne (fun e => by subst x; linarith)
    · exact hx.2.lt_of_ne (fun e => by subst x; linarith)
  exact ⟨x,⟨hx',ex⟩,fun y hy => w.anti.injOn (Ioo_subset_Icc_self hy.1) hx (hy.2.trans ex.symm)⟩

def scale (v r d : ℝ) := cos d * H (Z v r d) / sin (Z v r d)^2

lemma rateD (hz : Z v r d ∈ Ioo 0 (π/4)) (hd : 0 < cos d) :
    HasDerivAt (rate v r) (scale v r d * gap v r r d) d := by
  have h1 := (Real.hasDerivAt_cos _).comp d ((zd v r d).const_mul 2)
  have h2 := (Real.hasDerivAt_sin _).comp d (zd v r d)
  have hH := (HP (Ioo_subset_Icc_self hz)).ne'
  have hs := (SP hz).ne'
  convert ((Real.hasDerivAt_sin d).mul h1).div h2 hs using 1
  simp only [Function.comp_apply, scale,gap,T,V,tan_eq_sin_div_cos]
  field_simp [hd.ne']
  unfold H
  ring

lemma scaleP (hz : Z v r d ∈ Ioo 0 (π/4)) (hd : 0 < cos d) :
    0 < scale v r d :=
  div_pos (mul_pos hd (HP (Ioo_subset_Icc_self hz))) (sq_pos_of_pos (SP hz))

variable {e : ℝ}
lemma Window.sign (w : Window v r c L) (he : e ∈ Ioo 0 L)
    (eq : gap v r c e = 0) (hd : d ∈ Icc 0 L) :
    0 < gap v r c d ↔ d < e := by
  rw [← eq]
  exact w.anti.lt_iff_lt (Ioo_subset_Icc_self he) hd

lemma Window.inc (w : Window v r c L) (he : e ∈ Ioo 0 L) (eq : gap v r c e = 0) :
    ContinuousOn (rate v r) (Icc 0 e) ∧ StrictMonoOn (rate v r) (Icc 0 e) := by
  have zi : ∀ {x}, x ∈ Icc 0 e → Z v r x ∈ Ioo 0 (π/4) :=
    fun {_} h => w.zi ⟨h.1,h.2.trans_lt he.2⟩
  have dc : ∀ {x}, x ∈ Icc 0 e → 0 < cos x :=
    fun {_} h => w.dc ⟨h.1,h.2.trans he.2.le⟩
  have cont : ContinuousOn (rate v r) (Icc 0 e) :=
    fun _ h => (rateD (zi h) (dc h)).continuousAt.continuousWithinAt
  refine ⟨cont,strictMonoOn_of_deriv_pos (convex_Icc ..) cont ?_⟩
  rw [interior_Icc]
  intro x hx
  have h := Ioo_subset_Icc_self hx
  have hi : x ∈ Icc 0 L := ⟨h.1,h.2.trans he.2.le⟩
  have ht := hx.1.trans (lt_tan hx.1 (hi.2.trans_lt w.len.2))
  rw [(rateD (zi h) (dc h)).deriv]
  apply mul_pos (scaleP (zi h) (dc h))
  have g := (w.sign he eq hi).mpr hx.2
  unfold gap at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_right w.upper ht.le]

lemma rateP (hz : Z v r d ∈ Ioo 0 (π/4)) (hd : d ∈ Ioo 0 (π/2)) :
    0 < rate v r d :=
  div_pos (mul_pos (sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])) (CP hz)) (SP hz)

theorem domain (w : Window v r c L) (he : e ∈ Ioo 0 L) (eq : gap v r c e = 0)
    {a : ℝ} (ha : 0 < a) :
    1/(2*rate v r e) < a ↔
      ∃! x, x ∈ Ioo 0 L ∧ 0 < gap v r c x ∧ 2*a*rate v r x = 1 := by
  obtain ⟨hc,hm⟩ := w.inc he eq
  have p := rateP (w.zi ⟨he.1.le,he.2⟩) ⟨he.1,he.2.trans w.len.2⟩
  have h2 : 0 < 2*a := by positivity
  have hz : rate v r 0 = 0 := by simp [rate]
  rw [div_lt_iff₀ (show 0 < 2*rate v r e by positivity)]
  constructor
  · intro g
    have k : 1/(2*a) < rate v r e := (div_lt_iff₀ h2).mpr (by linarith)
    have l : rate v r 0 < 1/(2*a) := by rw [hz]; positivity
    obtain ⟨x,hx,ex⟩ := intermediate_value_Icc he.1.le hc (show 1/(2*a) ∈ Icc _ _ from ⟨l.le,k.le⟩)
    have x0 := hx.1.lt_of_ne (fun h => by rw [h] at l; exact l.ne ex)
    have xe := hx.2.lt_of_ne (fun h => by rw [← h] at k; exact k.ne ex.symm)
    have xi : x ∈ Ioo 0 L := ⟨x0,xe.trans he.2⟩
    have mx := (eq_div_iff h2.ne').mp ex
    refine ⟨x,⟨xi,(w.sign he eq (Ioo_subset_Icc_self xi)).mpr xe,by linarith⟩,?_⟩
    rintro y ⟨hy,gy,ry⟩
    have ye := (w.sign he eq (Ioo_subset_Icc_self hy)).mp gy
    apply hm.injOn ⟨hy.1.le,ye.le⟩ hx
    exact mul_left_cancel₀ h2.ne' (by linarith)
  · rintro ⟨x,⟨hx,gx,rx⟩,_⟩
    have xe := (w.sign he eq (Ioo_subset_Icc_self hx)).mp gx
    have lt := hm ⟨hx.1.le,xe.le⟩ (right_mem_Icc.mpr he.1.le) xe
    linarith only [rx,mul_lt_mul_of_pos_left lt h2]

end RingLock
end

noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

def flow (a x : ℝ) := sin x + a*sin (2*x)
def weight (a x : ℝ) := cos x + 2*a*cos (2*x)
def P (a b d : ℝ) := weight a (b-d)
def Q (a b d : ℝ) := weight a (b+d-π)
def D (m a b d : ℝ) := P a b d + m*Q a b d
def lock (a b d : ℝ) := flow a (b-d) = flow a (b+d-π)
def stable (m a b d : ℝ) := lock a b d ∧ 0 < P a b d ∧ 0 < D m a b d

lemma flowD (a x : ℝ) : HasDerivAt (flow a) (weight a x) x := by
  convert (Real.hasDerivAt_sin x).add (((Real.hasDerivAt_sin _).comp x
    ((hasDerivAt_id' x).const_mul 2)).const_mul a) using 1
  simp only [weight,Function.comp_apply]
  ring

lemma residual (a b d : ℝ) :
    flow a (b-d) - flow a (b+d-π) = 2*cos d*(sin b - 2*a*sin d*cos (2*b)) := by
  unfold flow
  rw [sin_sub_pi, show 2*(b+d-π) = 2*b+2*d-π-π by ring,
    sin_sub_pi,sin_sub_pi,show 2*(b-d) = 2*b-2*d by ring,
    sin_sub,sin_add,sin_sub,sin_add, sin_two_mul d]
  ring

variable {m a b d r v : ℝ}
lemma locked (h : cos d ≠ 0) : lock a b d ↔ sin b = 2*a*sin d*cos (2*b) := by
  unfold lock
  rw [← sub_eq_zero,residual,mul_eq_zero]
  simp [h,sub_eq_zero]

lemma weights (hl : sin b = 2*a*sin d*cos (2*b)) :
    P a b d + Q a b d = 4*a*cos d^2*cos (2*b) ∧
    P a b d - Q a b d = 2*cos d*(cos b + 4*a*sin d*sin (2*b)) := by
  unfold P Q weight
  rw [cos_sub_pi, show 2*(b+d-π) = 2*b+2*d-π-π by ring,
    cos_sub_pi,cos_sub_pi,show 2*(b-d) = 2*b-2*d by ring,
    cos_sub,cos_add,cos_sub,cos_add,sin_two_mul d,cos_two_mul' d]
  constructor
  · linear_combination 2*sin d * hl
  · ring

lemma scaled (hl : sin b = 2*a*sin d*cos (2*b)) (hd : cos d ≠ 0)
    (hr : (m+1)*r=m-1) :
    P a b d * (sin d*cos (2*b)) = cos d^2*(V b + H b*tan d) ∧
    D m a b d * (sin d*cos (2*b)) = (m+1)*cos d^2*(V b - r*H b*tan d) := by
  obtain ⟨h1,h2⟩ := weights hl
  have h3 : (P a b d + Q a b d)*(sin d*cos (2*b)) = 2*cos d^2*V b := by
    rw [h1,V,hl]
    ring
  have h4 : (P a b d - Q a b d)*(sin d*cos (2*b)) = 2*cos d^2*H b*tan d := by
    rw [h2,H,hl,tan_eq_sin_div_cos]
    field_simp
    ring
  constructor
  · linear_combination h3/2 + h4/2
  · unfold D
    linear_combination (m+1)/2*h3 + (1-m)/2*h4 + cos d^2*H b*tan d*hr

lemma reflect (z : ℝ) :
    sin (π-z) = sin z ∧ cos (2*(π-z)) = cos (2*z) ∧
    V (π-z) = V z ∧ H (π-z) = -H z := by
  have e : cos (2*(π-z)) = cos (2*z) := by
    rw [cos_two_mul_eq_one_sub,cos_two_mul_eq_one_sub,sin_pi_sub]
  simp [V,Hform,e,sin_pi_sub,cos_pi_sub]

lemma lcrit (hz : b ∈ Ioo 0 (π/4)) (hd : d ∈ Ioo 0 (π/2))
    (hr : (m+1)*r=m-1) (_hm : 1 < m) (hl : lock a b d) :
    0 < P a b d ∧
    (D m a b d * (sin d*cos (2*b)) = (m+1)*cos d^2 * H b * (T b-r*tan d)) := by
  have cp := cosD (show d ∈ Ico 0 (π/2) from ⟨hd.1.le,hd.2⟩)
  have hp := HP (Ioo_subset_Icc_self hz)
  have vp := mul_pos (SP hz) (CP hz)
  have sp := sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  have tp := hd.1.trans (lt_tan hd.1 hd.2)
  obtain ⟨h1,h2⟩ := scaled ((locked cp.ne').mp hl) cp.ne' hr
  constructor
  · apply pos_of_mul_pos_left _ (mul_pos sp (CP hz)).le
    rw [h1,V]
    exact mul_pos (sq_pos_of_pos cp) (add_pos vp (mul_pos hp tp))
  · rw [h2,T]
    field_simp [hp.ne']
    ring

lemma hcrit (hz : b ∈ Ioo 0 (π/4)) (_hd : d ∈ Ioo 0 π) (hc : cos d ≠ 0)
    (hr : (m+1)*r=m-1) (hl : lock a (π-b) d) :
    P a (π-b) d * (sin d*cos (2*b)) = cos d^2 * H b * (T b-tan d) ∧
    D m a (π-b) d * (sin d*cos (2*b)) = (m+1)*cos d^2 * H b * (T b+r*tan d) := by
  have hp := HP (Ioo_subset_Icc_self hz)
  obtain ⟨h1,h2⟩ := scaled ((locked hc).mp hl) hc hr
  obtain ⟨_,cc,vv,hh⟩ := reflect b
  rw [cc,vv,hh] at h1 h2
  rw [h1,h2,T]
  constructor <;> field_simp [hp.ne'] <;> ring


lemma wedge (hm : 1 < m) (ha : 0 < a) (hb : b ∈ Ico 0 π)
    (hx : b-d ∈ Ioo 0 π) (hd : cos d ≠ 0) (s : stable m a b d) :
    0 < d ∧ (b ∈ Ioo 0 (π/4) ∨ π-b ∈ Ioo 0 (π/4)) := by
  have hl := (locked hd).mp s.1
  have co : 0 < cos (2*b) := by
    have hD := s.2.2
    unfold D at hD
    have t : 0 < P a b d + Q a b d := by
      apply pos_of_mul_pos_right _ (show 0 ≤ m by linarith)
      linarith only [hD,mul_pos (sub_pos.mpr hm) s.2.1]
    rw [(weights hl).1] at t
    exact pos_of_mul_pos_right t (by positivity)
  have sp : 0 ≤ sin b := sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2.le
  have dp : 0 < d := by
    rcases lt_trichotomy d 0 with h|h|h
    · have hn := sin_neg_of_neg_of_neg_pi_lt h (by linarith [hb.1,hx.2])
      exact False.elim (not_le_of_gt (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (show 0 < 2*a by positivity) hn) co) (hl ▸ sp))
    · subst d
      simp only [sin_zero,mul_zero,zero_mul] at hl
      exact False.elim ((sin_pos_of_pos_of_lt_pi (by linarith [hx.1] : 0 < b) hb.2).ne' hl)
    · exact h
  refine ⟨dp,?_⟩
  by_cases h : b < π/4
  · exact Or.inl ⟨by linarith [hx.1],h⟩
  right
  refine ⟨by linarith [hb.2],?_⟩
  by_contra! he
  exact not_le_of_gt co (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))

lemma rear (hm : 1 < m) (hr : (m+1)*r=m-1) (rp : 0 < r)
    (hz : b ∈ Ioo 0 (π/4)) (hx : π-b-d ∈ Ioo 0 π) (hd : π/2 < d)
    (hc : cos d ≠ 0) (grid : 2*b < (m-1)*(π-b-d)) (s : stable m a (π-b) d) :
    False := by
  have h : d ∈ Ioo 0 π := ⟨by linarith [pi_pos],by linarith [hx.1,hz.1]⟩
  have g : 0 < T b + r*tan d := by
    have u := mul_pos s.2.2 (mul_pos (sin_pos_of_mem_Ioo h) (CP hz))
    rw [(hcrit hz h hc hr s.1).2] at u
    have hH := HP (Ioo_subset_Icc_self hz)
    exact pos_of_mul_pos_right u (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hH.le)
  have l : b < r*(π-d) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ m+1 by linarith)
    linarith only [grid,congrArg (fun t => t*(π-d)) hr]
  have ht := lt_tan (show 0 < π-d by linarith [h.2]) (by linarith)
  rw [tan_pi_sub] at ht
  linarith only [g,l,(tent hz).1,mul_lt_mul_of_pos_left ht rp]


lemma lockRate {z : ℝ} (hz : z ∈ Ioo 0 (π/4)) (hd : d ∈ Ioo 0 (π/2)) :
    lock a z d ↔ 2*a*(sin d*cos (2*z)/sin z) = 1 := by
  rw [locked (cosD ⟨hd.1.le,hd.2⟩).ne',← mul_div_assoc,div_eq_iff (SP hz).ne',one_mul]
  constructor <;> intro h <;> linarith

lemma lowIff (hz : Z v r d ∈ Ioo 0 (π/4)) (hd : d ∈ Ioo 0 (π/2))
    (hr : (m+1)*r=m-1) (hm : 1 < m) :
    stable m a (Z v r d) d ↔ 0 < gap v r r d ∧ 2*a*rate v r d = 1 := by
  have cp := cosD (show d ∈ Ico 0 (π/2) from ⟨hd.1.le,hd.2⟩)
  have hp := HP (Ioo_subset_Icc_self hz)
  have mp : 0 < m+1 := by linarith
  have sp := sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  have h : lock a (Z v r d) d ↔ 2*a*rate v r d = 1 := lockRate hz hd
  rw [← h,and_comm]
  unfold stable
  apply and_congr_right
  intro hl
  obtain ⟨pp,eq⟩ := lcrit hz hd hr hm hl
  rw [and_iff_right pp,← mul_pos_iff_of_pos_right (mul_pos sp (CP hz)),eq,
    mul_pos_iff_of_pos_left (mul_pos (mul_pos mp (sq_pos_of_pos cp)) hp)]
  rfl

lemma highIff (hz : Z v (-r) d ∈ Ioo 0 (π/4)) (hd : d ∈ Ioo 0 (π/2))
    (hr : (m+1)*r=m-1) (hm : 1 < m) (rp : 0 < r) :
    stable m a (π-Z v (-r) d) d ↔ 0 < gap v (-r) 1 d ∧ 2*a*rate v (-r) d = 1 := by
  have cp := cosD (show d ∈ Ico 0 (π/2) from ⟨hd.1.le,hd.2⟩)
  have hp := HP (Ioo_subset_Icc_self hz)
  have mp : 0 < m+1 := by linarith
  have hπ : d ∈ Ioo 0 π := ⟨hd.1,by linarith [hd.2,pi_pos]⟩
  have sp := mul_pos (sin_pos_of_mem_Ioo hπ) (CP hz)
  have h : lock a (π-Z v (-r) d) d ↔ 2*a*rate v (-r) d = 1 := by
    rw [locked cp.ne',sin_pi_sub,(reflect _).2.1,← locked cp.ne']
    exact lockRate hz hd
  rw [← h,and_comm]
  unfold stable
  apply and_congr_right
  intro hl
  obtain ⟨eq,eq'⟩ := hcrit hz hπ cp.ne' hr hl
  have pd : 0 < D m a (π-Z v (-r) d) d := by
    rw [← mul_pos_iff_of_pos_right sp,eq']
    exact mul_pos (mul_pos (mul_pos mp (sq_pos_of_pos cp)) hp)
      (add_pos (TP hz) (mul_pos rp (hd.1.trans (lt_tan hd.1 hd.2))))
  rw [and_iff_left pd,← mul_pos_iff_of_pos_right sp,eq,
    mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_pos cp) hp)]
  simp [gap]

/-- The chart uses an odd index j, n = m+1 and r=(m-1)/(m+1). -/
structure Grid (m r v : ℝ) : Prop where
  m2 : 2 ≤ m
  ratio : (m+1)*r = m-1
  index : ∃ j : ℕ, Odd j ∧ (j:ℝ) < m+1 ∧ (m+1)*v=j*π

theorem exhaustive (h : Grid m r v) (ha : 0 < a) (hb : Z v r d ∈ Ico 0 π)
    (hx : Z v r d - d ∈ Ioo 0 π) (hc : cos d ≠ 0) :
    stable m a (Z v r d) d ↔
    (d ∈ Ioo 0 (π/2) ∧
      ((v ∈ Ioo 0 (π/4) ∧ Z v r d ∈ Ioo 0 (π/4) ∧
        0 < gap v r r d ∧ 2*a*rate v r d = 1) ∨
      (π-v ∈ Ioo 0 (π/4) ∧ Z (π-v) (-r) d ∈ Ioo 0 (π/4) ∧
        0 < gap (π-v) (-r) 1 d ∧ 2*a*rate (π-v) (-r) d = 1))) := by
  have hm : 1 < m := by linarith [h.m2]
  have hr := h.ratio
  have mp : 0 < m+1 := by linarith
  have rp : 0 < r := pos_of_mul_pos_right (hr.symm ▸ (show 0 < m-1 by linarith)) mp.le
  have rl : r < 1 := lt_of_mul_lt_mul_left (by linarith : (m+1)*r < (m+1)*1) mp.le
  obtain ⟨j,⟨k,hk⟩,hj,eq⟩ := h.index
  have eg : (m+1)*Z v r d = (j:ℝ)*π+(m-1)*d := by
    unfold Z
    rw [mul_add,eq,← mul_assoc,hr]
  have ej : (j:ℝ)=2*(k:ℝ)+1 := by rw [hk]; push_cast; ring
  have vp : 0 < v := by
    apply pos_of_mul_pos_right _ mp.le
    rw [eq,ej]
    positivity
  have vl : v < π := lt_of_mul_lt_mul_left (eq.trans_lt (mul_lt_mul_of_pos_right hj pi_pos)) mp.le
  have mirror : π-Z (π-v) (-r) d = Z v r d := by unfold Z; ring
  constructor
  · intro s
    obtain ⟨dp,hs⟩ := wedge hm ha hb hx hc s
    rcases hs with hz|hz
    · have hd : d ∈ Ioo 0 (π/2) := ⟨dp,by linarith [hx.1,hz.2,pi_pos]⟩
      have vu : v < π/4 := by unfold Z at hz; linarith [hz.2,mul_pos rp dp]
      exact ⟨hd,Or.inl ⟨⟨vp,vu⟩,hz,(lowIff hz hd hr hm).mp s⟩⟩
    · have hz' : Z (π-v) (-r) d ∈ Ioo 0 (π/4) := by
        rw [show Z (π-v) (-r) d = π-Z v r d by linarith]; exact hz
      have hd : d ∈ Ioo 0 (π/2) := by
        refine ⟨dp,?_⟩
        by_contra! hh
        have hd' := hh.lt_of_ne (by intro e; rw [← e,cos_pi_div_two] at hc; contradiction)
        have j2 : 2 < (j:ℝ) := by
          by_cases h0 : k = 0
          · rw [h0,Nat.cast_zero] at ej
            have h1 : (j:ℝ)=1 := by linarith
            rw [h1] at eg
            nlinarith [mul_pos (sub_pos.mpr hm) hx.1,hz.2,pi_pos]
          have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
          linarith
        apply rear hm hr rp hz' _ hd' hc _ (by rw [mirror];exact s)
        · rw [mirror]; exact hx
        · rw [mirror]
          linarith only [mirror,eg,mul_lt_mul_of_pos_right j2 pi_pos]
      rw [← mirror] at s
      have gs := (highIff hz' hd hr hm rp).mp s
      have vu : π-v < π/4 := by
        have u := (tent hz').2
        have g := gs.1
        unfold gap at g
        unfold Z at g u
        linarith [lt_tan hd.1 hd.2,mul_lt_mul_of_pos_right rl dp]
      exact ⟨hd,Or.inr ⟨⟨sub_pos.mpr vl,vu⟩,hz',gs⟩⟩
  · rintro ⟨hd,⟨_,hz,gs⟩|⟨_,hz,gs⟩⟩
    · exact (lowIff hz hd hr hm).mpr gs
    · rw [← mirror]
      exact (highIff hz hd hr hm rp).mpr gs

end RingLock
end

noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

open Finset
def positive (m : ℕ) (p q : ℝ) : Prop :=
  ∀ w : Fin m → ℝ, (∃ i, w i ≠ 0) → 0 < p*(∑ i, (w i)^2) + q*(∑ i,w i)^2

theorem modes {m : ℕ} (hm : 2 ≤ m) (p q : ℝ) :
    positive m p q ↔ 0 < p ∧ 0 < p+m*q := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  constructor
  · intro h
    have c := h (fun _ => 1) ⟨i,one_ne_zero⟩
    simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at c
    refine ⟨?_,pos_of_mul_pos_left (by linarith only [c] : 0 < (p+m*q)*m) mp.le⟩
    let w := fun k : Fin m => (if k = i then (1:ℝ) else 0) - (if k = j then 1 else 0)
    have z : ∑ k,w k = 0 := by simp [w,sum_sub_distrib]
    have e : w i ≠ 0 := by simp [w,ij]
    have t := h w ⟨i,e⟩
    rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at t
    exact pos_of_mul_pos_left t (sum_nonneg fun _ _ => sq_nonneg _)
  rintro ⟨hp,hd⟩ w ⟨k,hk⟩
  have ss : 0 < ∑ i,(w i)^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨k,mem_univ k,sq_pos_of_ne_zero hk⟩
  let s := ∑ i,w i
  have v : 0 ≤ ∑ i,(m*w i-s)^2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,← mul_sum,
    ← sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  have e : 0 ≤ (m:ℝ)*(∑ i,(w i)^2)-s^2 := by
    apply nonneg_of_mul_nonneg_right _ mp
    unfold s at *
    linarith only [v]
  change 0 < p*_ + q*s^2
  by_cases z : s = 0
  · simpa [z] using mul_pos hp ss
  apply pos_of_mul_pos_right _ mp.le
  linarith only [mul_nonneg hp.le e,mul_pos hd (sq_pos_of_ne_zero z)]

theorem stability {m : ℕ} (hm : 2 ≤ m) (a b d : ℝ) :
    (lock a b d ∧ positive m (P a b d) (Q a b d)) ↔ stable m a b d := by
  rw [modes hm]; rfl

theorem binary {m a : ℝ} (hm : 1 < m) (ha : 0 < a) :
    (flow a π = flow a 0 ∧ 0 < weight a π ∧ 0 < weight a π + m*weight a 0) ↔
      1/2 < a := by
  simp [flow,weight,Real.sin_two_pi,Real.cos_two_pi]
  constructor
  · intro h; linarith [h.1]
  · intro h; constructor <;> nlinarith

end RingLock
end


noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

variable {v r e m c a L : ℝ}

lemma Window.bound (w : Window v r c L) (he : e ∈ Ioo 0 L) (eq : gap v r c e = 0)
    {x : ℝ} (hx : x ∈ Ioo 0 L) (gx : 0 < gap v r c x) (rx : 2*a*rate v r x = 1)
    (ha : 0 < a) : 1/(2*rate v r e) < a := by
  have xe := (w.sign he eq (Ioo_subset_Icc_self hx)).mp gx
  have lt := (w.inc he eq).2 ⟨hx.1.le,xe.le⟩ (right_mem_Icc.mpr he.1.le) xe
  have p := rateP (w.zi ⟨he.1.le,he.2⟩) ⟨he.1,he.2.trans w.len.2⟩
  rw [div_lt_iff₀ (show 0 < 2*rate v r e by positivity)]
  linarith only [rx,mul_lt_mul_of_pos_left lt (show 0 < 2*a by positivity)]

lemma Window.endpoint (w : Window v r c L) (he : e ∈ Ioo 0 L) :
    2*(1/(2*rate v r e))*rate v r e = 1 := by
  have p := rateP (w.zi ⟨he.1.le,he.2⟩) ⟨he.1,he.2.trans w.len.2⟩
  field_simp

theorem fold (w : Window v r r L) (he : e ∈ Ioo 0 L) (eq : gap v r r e = 0)
    (hm : 1 < m) (hr : (m+1)*r=m-1) (param : a = 1/(2*rate v r e)) :
    lock a (Z v r e) e ∧ 0 < P a (Z v r e) e ∧ D m a (Z v r e) e = 0 ∧
      deriv (rate v r) e = 0 ∧ deriv (deriv (rate v r)) e < 0 := by
  have hz := w.zi (show e ∈ Ico 0 L from ⟨he.1.le,he.2⟩)
  have hd : e ∈ Ioo 0 (π/2) := ⟨he.1,he.2.trans w.len.2⟩
  have cp := w.dc (Ioo_subset_Icc_self he)
  have hl : lock a (Z v r e) e := (lockRate hz hd).mpr (by rw [param]; exact w.endpoint he)
  obtain ⟨hp,hs⟩ := lcrit hz hd hr hm hl
  have sp := SP hz
  have se := sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  refine ⟨hl,hp,?_,?_,?_⟩
  · apply mul_right_cancel₀ (mul_pos se (CP hz)).ne'
    change _ = _ * gap v r r e at hs
    rw [hs,eq,mul_zero,zero_mul]
  · rw [(rateD hz cp).deriv,eq,mul_zero]
  · have ds : DifferentiableAt ℝ (scale v r) e := by
      have ns : sin (v+r*e)^2 ≠ 0 := (sq_pos_of_pos sp).ne'
      unfold scale H Z
      refine DifferentiableAt.div ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · exact ns
    have dg := (gd (Ioo_subset_Icc_self hz) cp r).differentiableAt.hasDerivAt
    have hh := ds.hasDerivAt.mul dg
    have h2 : HasDerivAt (deriv (rate v r))
        (deriv (scale v r) e * gap v r r e + scale v r e * deriv (gap v r r) e) e := by
      apply hh.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds he.1 he.2] with d h
      exact (rateD (w.zi ⟨h.1.le,h.2⟩) (w.dc (Ioo_subset_Icc_self h))).deriv
    rw [h2.deriv,eq,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (scaleP hz cp) (w.neg he)

theorem split (w : Window v (-r) 1 L) (he : e ∈ Ioo 0 L) (eq : gap v (-r) 1 e = 0)
    (hm : 1 < m) (hr : (m+1)*r=m-1) (rp : 0 < r)
    (param : a = 1/(2*rate v (-r) e)) :
    lock a (π-Z v (-r) e) e ∧ P a (π-Z v (-r) e) e = 0 ∧
    0 < D m a (π-Z v (-r) e) e ∧ 0 < deriv (rate v (-r)) e ∧
    deriv (gap v (-r) 1) e < 0 ∧ cos (π-Z v (-r) e-e) < 0 := by
  have hz := w.zi (show e ∈ Ico 0 L from ⟨he.1.le,he.2⟩)
  have hd : e ∈ Ioo 0 (π/2) := ⟨he.1,he.2.trans w.len.2⟩
  have cp := w.dc (Ioo_subset_Icc_self he)
  have hl : lock a (π-Z v (-r) e) e := by
    rw [locked cp.ne',sin_pi_sub,(reflect _).2.1,← locked cp.ne']
    apply (lockRate hz hd).mpr
    rw [param]
    exact w.endpoint he
  have ep : e ∈ Ioo 0 π := ⟨hd.1,by linarith [hd.2,pi_pos]⟩
  obtain ⟨hs,ht⟩ := hcrit hz ep cp.ne' hr hl
  have hp := HP (Ioo_subset_Icc_self hz)
  have mp : 0 < m+1 := by linarith
  have sp := mul_pos (sin_pos_of_mem_Ioo ep) (CP hz)
  have te := lt_tan hd.1 hd.2
  have tp := hd.1.trans te
  unfold gap at eq
  rw [one_mul] at eq
  refine ⟨hl,?_,?_,?_,w.neg he,?_⟩
  · apply mul_right_cancel₀ sp.ne'
    rw [hs,eq,mul_zero,zero_mul]
  · rw [← mul_pos_iff_of_pos_right sp,ht]
    exact mul_pos (mul_pos (mul_pos mp (sq_pos_of_pos cp)) hp)
      (add_pos (TP hz) (mul_pos rp tp))
  · rw [(rateD hz cp).deriv]
    apply mul_pos (scaleP hz cp)
    unfold gap
    linarith only [TP hz,mul_pos rp tp]
  · apply cos_neg_of_pi_div_two_lt_of_lt
    · linarith [hz.2,(tent hz).2,pi_pos]
    · linarith [hz.1,hd.1,pi_pos]

end RingLock
end

noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

variable {m r v d b x a : ℝ}

lemma canonical (hm : 2 ≤ m) (hr : (m+1)*r=m-1) (hx : x ∈ Ioo 0 π) :
    ∃ v d, Grid m r v ∧ Z v r d ∈ Ico 0 π ∧ Z v r d - d = x := by
  let u := ((m-1)*x-π)/(2*π)
  let k := ⌈u⌉₊
  have lo : u ≤ (k:ℝ) := Nat.le_ceil _
  have hi : (k:ℝ) < u+1 := by
    by_cases h : 0 ≤ u
    · exact Nat.ceil_lt_add_one h
    have e : k = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge h)
    rw [e,Nat.cast_zero]
    have h1 : -1 < u := (lt_div_iff₀ (by positivity : 0 < 2*π)).mpr
      (by nlinarith [hx.1,pi_pos])
    linarith
  let j := 2*k+1
  let v := (j:ℝ)*π/(m+1)
  let d := ((j:ℝ)*π-(m+1)*x)/2
  have mp : 0 < m+1 := by linarith
  have ej : (j:ℝ) = 2*(k:ℝ)+1 := by simp [j]
  have ev : (m+1)*v=(j:ℝ)*π := mul_div_cancel₀ _ mp.ne'
  have ed : 2*d=(j:ℝ)*π-(m+1)*x := by unfold d; ring
  have ez : Z v r d - d = x := by
    apply mul_left_cancel₀ mp.ne'
    unfold Z
    linarith only [ev,ed,congrArg (fun t => t*d) hr]
  have eb : 2*Z v r d=(j:ℝ)*π-(m-1)*x := by linarith only [ez,ed]
  have hb : Z v r d ∈ Ico 0 π := by
    rw [ej] at eb
    have l := (div_le_iff₀ (by positivity : 0 < 2*π)).mp lo
    have g := (lt_div_iff₀ (by positivity : 0 < 2*π)).mp
      (show (k:ℝ)-1 < ((m-1)*x-π)/(2*π) by change (k:ℝ)-1 < u; linarith)
    constructor <;> linarith only [l,g,eb]
  have hj : (j:ℝ) < m+1 := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith only [eb,hb.2,mul_lt_mul_of_pos_left hx.2 (show 0 < m-1 by linarith)]
  exact ⟨v,d,⟨hm,hr,j,⟨k,rfl⟩,hj,ev⟩,hb,ez⟩

lemma closure (h : Grid m r v) (d : ℝ) :
    ∃ k : ℕ, Z v r d+d-π = -m*(Z v r d-d)+k*(2*π) := by
  obtain ⟨j,⟨k,hk⟩,_,eq⟩ := h.index
  rw [hk] at eq
  push_cast at eq
  refine ⟨k,?_⟩
  unfold Z
  linarith only [eq,congrArg (fun t => t*d) h.ratio]

lemma periodic (k : ℕ) (a y : ℝ) :
    flow a (y+k*(2*π))=flow a y ∧ weight a (y+k*(2*π))=weight a y := by
  have e : 2*(y+k*(2*π)) = 2*y+((2*k:ℕ):ℝ)*(2*π) := by push_cast; ring
  simp only [flow,weight,e,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,and_self]

def Physical (n : ℕ) (a x : ℝ) : Prop :=
  cos (x - (-(n:ℝ)*x)) ≠ 1 ∧ flow a x = flow a (-n*x) ∧
    positive n (weight a x) (weight a (-n*x))

lemma conversion {n : ℕ} (h : Grid n r v) :
    Physical n a (Z v r d-d) ↔ cos d ≠ 0 ∧ stable n a (Z v r d) d := by
  obtain ⟨k,ek⟩ := closure h d
  have hn : 2 ≤ n := by exact_mod_cast h.m2
  have e : cos ((Z v r d-d) - (-(n:ℝ)*(Z v r d-d))) = 1 - 2*cos d^2 := by
    rw [show (Z v r d-d) - (-(n:ℝ)*(Z v r d-d)) = π-2*d+k*(2*π) by linarith only [ek],
      cos_add_nat_mul_two_pi,cos_pi_sub,cos_two_mul]
    ring
  have cc : 1-2*cos d^2 ≠ 1 ↔ cos d ≠ 0 := by
    constructor
    · intro he z; rw [z] at he; norm_num at he
    · intro he; nlinarith [sq_pos_of_ne_zero he]
  unfold Physical
  rw [e,cc,← stability hn]
  unfold lock P Q
  rw [ek,(periodic _ _ _).1,(periodic _ _ _).2]

end RingLock
end


noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

variable {v r e m c a L d x : ℝ} {n : ℕ}

lemma Grid.bounds (h : Grid n r v) :
    1 < (n:ℝ) ∧ 0 < r ∧ r < 1 ∧ π ≤ (n+1:ℝ)*v ∧ π ≤ (n+1:ℝ)*(π-v) := by
  have hm := h.m2
  have hr := h.ratio
  have mp : 0 < (n:ℝ)+1 := by linarith
  obtain ⟨j,⟨k,hk⟩,hj,eq⟩ := h.index
  have h1 : 1 ≤ (j:ℝ) := by rw [hk]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 : (j:ℝ) ≤ n := by
    have : j < n+1 := by exact_mod_cast hj
    exact_mod_cast Nat.le_of_lt_succ this
  refine ⟨by linarith,pos_of_mul_pos_right (by linarith) mp.le,
    lt_of_mul_lt_mul_left (by linarith) mp.le,?_,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_right h1 pi_pos.le]
  · linarith only [eq,mul_le_mul_of_nonneg_right h2 pi_pos.le]

lemma Grid.half (h : Grid n r v) (hv : v < π/4 ∨ π-v < π/4) : 1/2 ≤ r := by
  obtain ⟨hm,_,_,h1,h2⟩ := h.bounds
  have mp : 0 < (n:ℝ)+1 := by linarith
  have hn : 4 < (n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    rcases hv with h3|h3 <;> linarith only [h1,h2,mul_lt_mul_of_pos_left h3 mp]
  apply le_of_mul_le_mul_left _ mp
  linarith [h.ratio]

lemma Grid.interior (h : Grid n r v) (hd : d ∈ Ioo 0 (π/2)) :
    Z v r d - d ∈ Ioo 0 π := by
  obtain ⟨hm,hp,hr,h1,h2⟩ := h.bounds
  have mp : 0 < (n:ℝ)+1 := by linarith
  have hx : 0 < Z v r d-d := by
    apply pos_of_mul_pos_right _ mp.le
    unfold Z
    linarith only [h1,hd.2,congrArg (fun t => t*d) h.ratio]
  -- The high-angle cell can reach b = π before d = π/2.
  have hu : Z v r d-d < π := by
    unfold Z
    have vl : v < π := by
      apply lt_of_mul_lt_mul_left _ mp.le
      linarith only [h2,pi_pos]
    linarith [mul_lt_mul_of_pos_right hr hd.1]
  exact ⟨hx,hu⟩


def Candidates (v r a d : ℝ) : Prop :=
    (v ∈ Ioo 0 (π/4) ∧ d ∈ Ioo 0 ((π/4-v)/r) ∧
      0 < gap v r r d ∧ 2*a*rate v r d = 1) ∨
    (π-v ∈ Ioo 0 (π/4) ∧ d ∈ Ioo 0 ((π-v)/r) ∧
      0 < gap (π-v) (-r) 1 d ∧ 2*a*rate (π-v) (-r) d = 1)

theorem realization (h : Grid n r v) (hcan : Candidates v r a d) :
    Z v r d ∈ Ico 0 π ∧ Z v r d-d ∈ Ioo 0 π ∧ Physical n a (Z v r d-d) := by
  obtain ⟨hm,hp,hr,_,_⟩ := h.bounds
  rw [conversion h]
  rcases hcan with ⟨hv,hd,g⟩|⟨hv,hd,g⟩
  · have w := lowWindow hv (h.half (Or.inl hv.2))
    have hz := w.zi (show d ∈ Ico 0 _ from ⟨hd.1.le,hd.2⟩)
    have e : d ∈ Ioo 0 (π/2) := ⟨hd.1,hd.2.trans w.len.2⟩
    exact ⟨⟨hz.1.le,by linarith [hz.2,pi_pos]⟩,h.interior e,
      (w.dc (Ioo_subset_Icc_self hd)).ne',(lowIff hz e h.ratio hm).mpr g⟩
  · have w := highWindow hv (h.half (Or.inr hv.2)) hr
    have hz := w.zi (show d ∈ Ico 0 _ from ⟨hd.1.le,hd.2⟩)
    have e : d ∈ Ioo 0 (π/2) := ⟨hd.1,hd.2.trans w.len.2⟩
    have eq : π-Z (π-v) (-r) d = Z v r d := by unfold Z;ring
    refine ⟨⟨by linarith [hz.2,pi_pos],by linarith [hz.1]⟩,h.interior e,
      (w.dc (Ioo_subset_Icc_self hd)).ne',?_⟩
    rw [← eq]
    exact (highIff hz e h.ratio hm hp).mpr g

theorem classification (hn : 2 ≤ n) (ha : 0 < a) (hx : x ∈ Ioo 0 π)
    (hr : (n+1:ℝ)*r=n-1) :
    Physical n a x ↔ ∃ u d, Grid n r u ∧ Z u r d-d=x ∧ Candidates u r a d := by
  obtain ⟨v,y,h,hb,eq⟩ := canonical (by exact_mod_cast hn : (2:ℝ) ≤ n) hr hx
  constructor
  · intro s
    rw [← eq,conversion h] at s
    obtain ⟨hd,g⟩ := (exhaustive h ha hb (eq.symm ▸ hx) s.1).mp s.2
    have rp := h.bounds.2.1
    refine ⟨v,y,h,eq,?_⟩
    rcases g with ⟨hv,hz,t⟩|⟨hv,hz,t⟩
    · refine Or.inl ⟨hv,⟨hd.1,(lt_div_iff₀ rp).mpr ?_⟩,t⟩
      unfold Z at hz
      linarith [hz.2]
    · refine Or.inr ⟨hv,⟨hd.1,(lt_div_iff₀ rp).mpr ?_⟩,t⟩
      unfold Z at hz
      linarith [hz.1]
  · rintro ⟨u,d,hu,he,g⟩
    rw [← he]
    exact (realization hu g).2.2

theorem threshold (w : Window v r c L) :
    ∃ e, e ∈ Ioo 0 L ∧ gap v r c e = 0 ∧
      (∀ y ∈ Ioo 0 L, gap v r c y = 0 → y = e) ∧
      ∀ a : ℝ, 0 < a →
        ((1/(2*rate v r e) < a ↔
          ∃! y, y ∈ Ioo 0 L ∧ 0 < gap v r c y ∧ 2*a*rate v r y = 1) ∧
        (a ≤ 1/(2*rate v r e) → ¬ ∃ y, y ∈ Ioo 0 L ∧ 0 < gap v r c y ∧
          2*a*rate v r y = 1)) := by
  obtain ⟨e,⟨he,eq⟩,hu⟩ := w.root
  refine ⟨e,he,eq,fun y hy g => hu y ⟨hy,g⟩,fun a ha => ⟨domain w he eq ha,?_⟩⟩
  rintro hl ⟨y,hy,g,ry⟩
  exact (not_lt_of_ge hl) (w.bound he eq hy g ry ha)

end RingLock
end


noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

variable {a x m q : ℝ}

def bend (a x : ℝ) := -sin x - 4*a*sin (2*x)
def divided (a x h : ℝ) := cos x + 2*a*cos (2*x)*cos h
def average (a x h : ℝ) := sin x*cos h + a*sin (2*x)*cos (2*h)

lemma twoGroups (a x h : ℝ) :
    flow a (x+h) - flow a (x-h) = 2*sin h*divided a x h ∧
    flow a (x+h) + flow a (x-h) = 2*average a x h := by
  unfold flow divided average
  rw [show 2*(x+h)=2*x+2*h by ring,show 2*(x-h)=2*x-2*h by ring,
    sin_add,sin_add,sin_sub,sin_sub,sin_two_mul h]
  constructor <;> ring

lemma bendD (a x : ℝ) : HasDerivAt (weight a) (bend a x) x := by
  convert (Real.hasDerivAt_cos x).add (((Real.hasDerivAt_cos _).comp x
    ((hasDerivAt_id' x).const_mul 2)).const_mul (2*a)) using 1
  simp only [bend,Function.comp_apply]
  ring

lemma groupJets (a x : ℝ) (hw : weight a x = 0) :
    divided a x 0 = 0 ∧ deriv (divided a x) 0 = 0 ∧
    deriv (deriv (divided a x)) 0 = cos x ∧
    deriv (average a x) 0 = 0 ∧ deriv (deriv (average a x)) 0 = bend a x := by
  have bd : deriv (divided a x) = fun h => 2*a*cos (2*x)* -sin h := by
    funext h
    exact (((Real.hasDerivAt_cos h).const_mul (2*a*cos (2*x))).const_add (cos x)).deriv
  have ad : deriv (average a x) =
      fun h => sin x* -sin h + a*sin (2*x)*(-sin (2*h)*2) := by
    funext h
    have c := (Real.hasDerivAt_cos _).comp h ((hasDerivAt_id' h).const_mul 2)
    simpa only [one_mul,mul_one,Function.comp_def,average] using
      (((Real.hasDerivAt_cos h).const_mul (sin x)).add (c.const_mul (a*sin (2*x)))).deriv
  have c := (Real.hasDerivAt_sin _).comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul 2)
  have d2 := (((Real.hasDerivAt_sin (0:ℝ)).neg.const_mul (sin x)).add
    ((c.neg.mul_const 2).const_mul (a*sin (2*x)))).deriv
  simp only [Function.comp_def] at d2
  rw [bd,ad,(((Real.hasDerivAt_sin (0:ℝ)).neg).const_mul (2*a*cos (2*x))).deriv,d2]
  unfold weight at hw
  simp only [divided,bend,sin_zero,cos_zero,mul_zero,neg_zero,zero_add,mul_one]
  refine ⟨hw,by ring,by linarith,by ring,by ring⟩

/-- The h and h^2 coefficients after solving the mean equation. -/
theorem transverseJets (hm : 1 < m) (hq : 0 < q) (hx : x ∈ Ioo 0 π)
    (hc : cos x < 0) (hw : weight a x = 0) :
    bend a x ≠ 0 ∧
    (∀ t : ℝ, t ≠ 0 → bend a x * (-(t*q)/(m*q)) ≠ 0) ∧
    deriv (deriv (divided a x)) 0 / 2 -
      bend a x * deriv (deriv (average a x)) 0 / (2*m*q) < 0 := by
  have mp : 0 < m := by linarith
  have hb : bend a x ≠ 0 := by
    have hs := sin_pos_of_mem_Ioo hx
    have he : bend a x = -sin x*(1+8*a*cos x) := by
      rw [bend,sin_two_mul]; ring
    intro h
    rw [he] at h
    have hh := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hs.ne')
    rw [weight,cos_two_mul] at hw
    have h1 : 2*cos x^2+1=0 := by
      linear_combination 4*cos x*hw - (2*cos x^2-1)*hh
    nlinarith [sq_nonneg (cos x)]
  obtain ⟨_,_,e,_,f⟩ := groupJets a x hw
  rw [e,f,← sq]
  exact ⟨hb,fun t ht => mul_ne_zero hb
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht hq.ne')) (mul_pos mp hq).ne'),
    sub_neg.mpr (lt_of_lt_of_le (by linarith : cos x / 2 < 0) (by positivity))⟩

def potential (a x : ℝ) := -cos x - a/2*cos (2*x)

lemma binaryJets (a t : ℝ) :
    weight a π = 2*a-1 ∧
    flow a (π+t) = sin t * (2*a*cos t - 1) ∧
    potential (1/2) (π+t) - potential (1/2) π = -(1-cos t)^2/2 := by
  unfold weight flow potential
  rw [show 2*(π+t) = 2*t+2*π by ring,sin_add_two_pi,cos_add_two_pi,
    sin_two_mul t,cos_two_mul t,cos_two_pi,cos_pi,sin_add,cos_add,sin_pi,cos_pi]
  exact ⟨by ring,by ring,by ring⟩

theorem binaryPhysical {n : ℕ} (hn : 2 ≤ n) (ha : 0 < a) :
    Physical n a π ↔ Even n ∧ 1/2 < a := by
  have hm : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,hk⟩ := he
    have e : -(n:ℝ)*π = 0 - k*(2*π) := by rw [hk]; push_cast;ring
    have v := periodic k a (-(n:ℝ)*π)
    rw [show -(n:ℝ)*π+k*(2*π) = 0 by linarith] at v
    unfold Physical
    rw [modes hn,← v.1,← v.2,show π - -(n:ℝ)*π=π+k*(2*π) by linarith,
      cos_add_nat_mul_two_pi,cos_pi,binary hm ha,and_iff_right (by norm_num : (-1:ℝ) ≠ 1),
      and_iff_right (show Even n from ⟨k,hk⟩)]
  · have hne := Nat.not_even_iff_odd.mpr ho
    obtain ⟨k,hk⟩ := ho
    have e : π - -(n:ℝ)*π = 0 + ((k+1:ℕ):ℝ)*(2*π) := by rw [hk]; push_cast;ring
    unfold Physical
    rw [e,cos_add_nat_mul_two_pi,cos_zero]
    simp [hne]

end RingLock
end

noncomputable section
open Real Set
namespace RingLock
set_option maxHeartbeats 800000

variable {m r v d L a : ℝ}

/-- At high-angle endpoints the same strictly decreasing gap is the
transverse weight times a strictly positive analytic factor. -/
theorem transverseFactor (w : Window v (-r) 1 L) (hd : d ∈ Ioo 0 L)
    (hr : (m+1)*r=m-1) (param : a = 1/(2*rate v (-r) d)) :
    0 < sin d*cos (2*Z v (-r) d) ∧ 0 < cos d^2*H (Z v (-r) d) ∧
    P a (π-Z v (-r) d) d * (sin d*cos (2*Z v (-r) d)) =
      cos d^2*H (Z v (-r) d)*gap v (-r) 1 d := by
  have hz := w.zi (show d ∈ Ico 0 L from ⟨hd.1.le,hd.2⟩)
  have cp := w.dc (Ioo_subset_Icc_self hd)
  have he : d ∈ Ioo 0 (π/2) := ⟨hd.1,hd.2.trans w.len.2⟩
  have ep : d ∈ Ioo 0 π := ⟨hd.1,by linarith [he.2,pi_pos]⟩
  have hl : lock a (π-Z v (-r) d) d := by
    rw [locked cp.ne',sin_pi_sub,(reflect _).2.1,← locked cp.ne']
    apply (lockRate hz he).mpr
    rw [param]
    exact w.endpoint hd
  refine ⟨mul_pos (sin_pos_of_mem_Ioo ep) (CP hz),
    mul_pos (sq_pos_of_pos cp) (HP (Ioo_subset_Icc_self hz)),?_⟩
  simpa only [gap,one_mul] using (hcrit hz ep cp.ne' hr hl).1

lemma uniqueCell {u e : ℝ} (h : Grid m r v) (g : Grid m r u)
    (hd : d ∈ Ioo 0 (π/2)) (he : e ∈ Ioo 0 (π/2))
    (eq : Z v r d-d=Z u r e-e) : v = u ∧ d = e := by
  obtain ⟨i,⟨k,ik⟩,_,iv⟩ := h.index
  obtain ⟨j,⟨l,jl⟩,_,ju⟩ := g.index
  rw [ik] at iv
  rw [jl] at ju
  push_cast at iv ju
  have key : (k:ℝ)*π+e=(l:ℝ)*π+d := by
    unfold Z at eq
    linarith only [iv,ju,congrArg (fun t => (m+1)*t) eq,congrArg (fun t => t*(d-e)) h.ratio]
  have ke : k=l := by
    rcases lt_trichotomy k l with a|a|a
    · have h1 : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      linarith [mul_le_mul_of_nonneg_right h1 pi_pos.le,hd.1,he.2,pi_pos]
    · exact a
    · have h1 : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      linarith [mul_le_mul_of_nonneg_right h1 pi_pos.le,he.1,hd.2,pi_pos]
  subst l
  exact ⟨mul_left_cancel₀ (by linarith [h.m2] : m+1 ≠ 0) (iv.trans ju.symm),by linarith⟩
end RingLock
end

#print axioms RingLock.flowD
#print axioms RingLock.classification
#print axioms RingLock.uniqueCell
#print axioms RingLock.Grid.half
#print axioms RingLock.lowWindow
#print axioms RingLock.highWindow
#print axioms RingLock.threshold
#print axioms RingLock.fold
#print axioms RingLock.split
#print axioms RingLock.transverseFactor
#print axioms RingLock.twoGroups
#print axioms RingLock.groupJets
#print axioms RingLock.bendD
#print axioms RingLock.transverseJets
#print axioms RingLock.binaryPhysical
#print axioms RingLock.binaryJets


