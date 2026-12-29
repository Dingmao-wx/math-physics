import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Octa
open Real
def c : ℝ := log 2 / 2
def x (p : ℝ) := exp (-c * p)
def w (p : ℝ) := 4 + x p
def a (p q : ℝ) := (p+2) / w p - (q+2) / w q
def b (p q : ℝ) := 1 / w p - 1 / w q
def axial (p q : ℝ) := p-q-3*a p q
def low (p q : ℝ) := a p q-6*b p q
def high (p q : ℝ) := 3*a p q-6*b p q

theorem cp : 0 < c := half_pos (log_pos (by norm_num))
theorem ch : c < 1/2 := by
  unfold c
  linarith [log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]
theorem xp (p : ℝ) : 0 < x p := exp_pos _
theorem wp (p : ℝ) : 0 < w p := by unfold w; linarith [xp p]
theorem xanti : StrictAnti x := by
  intro u v h
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr cp))
theorem x1 {p : ℝ} (hp : 0 < p) : x p < 1 := by
  simpa [x] using xanti hp

theorem bbounds {p q : ℝ} (hq : 0 < q) (h : q < p) :
    0 < b p q ∧ b p q < (p-q)/32 ∧ (q+2)*b p q < (p-q)/16 := by
  have hd := sub_pos.mpr h
  have hu := wp p
  have hv := wp q
  have hy := xp q
  have hx := xp p
  have hc := cp
  have hl : 16 < w p * w q := by
    unfold w
    nlinarith [mul_pos hx hy]
  have he : x p = x q * exp (-(c*(p-q))) := by
    unfold x
    rw [← exp_add]
    congr 1
    ring
  have ht : x q - x p ≤ (p-q)*(c*x q) := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(c*(p-q)))) hy.le]
  have hcy : c*x q < 1/2 := by
    nlinarith [ch, mul_lt_mul_of_pos_left (x1 hq) hc]
  have hqc : (q+2)*(c*x q) < 1 := by
    have hh : (q+2)*c < exp (c*q) := by linarith [ch, add_one_le_exp (c*q)]
    have hi : exp (c*q) * x q = 1 := by
      unfold x
      rw [← exp_add, show c*q + -c*q = 0 by ring, exp_zero]
    nlinarith [mul_lt_mul_of_pos_right hh hy]
  have hb : b p q = (x q - x p)/(w p*w q) := by
    unfold b
    field_simp
    unfold w
    ring
  rw [hb]
  refine ⟨div_pos (sub_pos.mpr (xanti h)) (mul_pos hu hv), ?_, ?_⟩
  · rw [div_lt_iff₀ (mul_pos hu hv)]
    linarith [mul_lt_mul_of_pos_left hcy hd, mul_lt_mul_of_pos_left hl hd]
  · rw [← mul_div_assoc, div_lt_iff₀ (mul_pos hu hv)]
    linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ q+2 by linarith),
      mul_lt_mul_of_pos_left hqc hd, mul_lt_mul_of_pos_left hl hd]

theorem bounds {p q : ℝ} (hq : 0 < q) (h : q < p) :
    (p-q)/16 < axial p q ∧ (p-q)/16 < low p q ∧ axial p q < 2*a p q ∧
    low p q < 2*a p q ∧ 2*a p q < high p q ∧ high p q < p-q := by
  obtain ⟨h1,h2,h3⟩ := bbounds hq h
  have h4 : 4 < w p := by unfold w; linarith [xp p]
  have h5 : w p < 5 := by unfold w; linarith [x1 (hq.trans h)]
  have hw := wp p
  have e : a p q = (p-q)/w p + (q+2)*b p q := by
    unfold a b
    ring
  have l : (p-q)/5 < (p-q)/w p := by
    rw [lt_div_iff₀ hw]
    linarith [mul_lt_mul_of_pos_left h5 (sub_pos.mpr h)]
  have r : (p-q)/w p < (p-q)/4 := by
    rw [div_lt_iff₀ hw]
    linarith [mul_lt_mul_of_pos_left h4 (sub_pos.mpr h)]
  have hb := mul_pos hq h1
  unfold axial low high
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def u0 (p q : ℝ) := log (p*w p/(q*w q)) / (p-q)
def mass (p u : ℝ) := p * exp (-p*u) * w p / 2
theorem mass_pos {p : ℝ} (hp : 0 < p) (u : ℝ) : 0 < mass p u :=
  half_pos (mul_pos (mul_pos hp (exp_pos _)) (wp _))

theorem balance {p q : ℝ} (hq : 0 < q) (h : q < p) (u : ℝ) :
    mass p u = mass q u ↔ u = u0 p q := by
  have hp := hq.trans h
  have hv := mul_pos hq (wp q)
  have ht := div_pos (mul_pos hp (wp p)) hv
  have hd := sub_pos.mpr h
  unfold u0
  have ee : u*(p-q) = log (p*w p/(q*w q)) ↔
      exp (u*(p-q)) = exp (log (p*w p/(q*w q))) := exp_injective.eq_iff.symm
  rw [eq_div_iff hd.ne', ee, exp_log ht,
      show u*(p-q) = -q*u - -p*u by ring, exp_sub, div_eq_div_iff (exp_pos _).ne' hv.ne']
  unfold mass
  constructor <;> intro hh <;> linarith
end Octa
end

noncomputable section
namespace Octa
open Real Filter
open scoped Topology

/-- First and second derivatives at zero, with a local first derivative. -/
def J (f : ℝ → ℝ) (v r : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g 0 = v ∧ HasDerivAt g r 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t

theorem J.read {f v r} (h : J f v r) :
    deriv f 0 = v ∧ deriv (deriv f) 0 = r := by
  obtain ⟨g,hg,hr,hf⟩ := h
  have he : deriv f =ᶠ[𝓝 0] g := hf.mono fun _ ht => ht.deriv
  exact ⟨he.eq_of_nhds.trans hg, (hr.congr_of_eventuallyEq he).deriv⟩

theorem J.add {f v r g t s} (h : J f v r) (k : J g t s) :
    J (f+g) (v+t) (r+s) := by
  obtain ⟨u,hu,h1,h2⟩ := h
  obtain ⟨w,hw,k1,k2⟩ := k
  refine ⟨u+w, by simp [hu,hw], h1.add k1, ?_⟩
  exact (h2.and k2).mono fun _ ht => ht.1.add ht.2

theorem J.sub {f v r g t s} (h : J f v r) (k : J g t s) :
    J (f-g) (v-t) (r-s) := by
  obtain ⟨u,hu,h1,h2⟩ := h
  obtain ⟨w,hw,k1,k2⟩ := k
  refine ⟨u-w, by simp [hu,hw], h1.sub k1, ?_⟩
  exact (h2.and k2).mono fun _ ht => ht.1.sub ht.2

def dist (z l r t : ℝ) := z+l*t+r*t^2/2
def term (p u z l r t : ℝ) := exp (-p*u) * exp ((-p/2)*log (dist z l r t))
def bond (p q u z l r : ℝ) := term p u z l r - term q u z l r

/-- The ordinary inverse power of the physical distance. -/
theorem radial (p u z l r t : ℝ) (h : 0 < dist z l r t) :
    term p u z l r t = (exp u * sqrt (dist z l r t)) ^ (-p) := by
  rw [Real.rpow_def_of_pos (mul_pos (exp_pos u) (Real.sqrt_pos.2 h)),
    log_mul (exp_pos u).ne' (Real.sqrt_pos.2 h).ne', log_exp, log_sqrt h.le]
  unfold term
  rw [← exp_add]
  congr 1
  ring

theorem distD (z l r t : ℝ) :
    HasDerivAt (dist z l r) (l+r*t) t := by
  have h := (hasDerivAt_id' t)
  convert ((h.const_mul l).const_add z).add ((((h.pow 2).const_mul r).div_const 2)) using 1
  ring

def fac (p u z : ℝ) := exp (-p*u)*exp ((-p/2)*log z) * (-p/2) / z

theorem termJ (p u z l r : ℝ) (hz : 0 < z) :
    J (term p u z l r) (fac p u z*l)
      (fac p u z*(r-(p+2)/(2*z)*l^2)) := by
  have h0 : dist z l r 0 = z := by simp [dist]
  have hd : ∀ t, dist z l r t ≠ 0 →
      HasDerivAt (term p u z l r)
        (term p u z l r t * (-p/2)* (l+r*t) / dist z l r t) t := by
    intro t ht
    convert ((((distD z l r t).log ht).const_mul (-p/2)).exp.const_mul
      (exp (-p*u))) using 1
    unfold term
    ring
  have hn : dist z l r 0 ≠ 0 := by rw [h0]; exact hz.ne' -- use the value at zero
  refine ⟨fun t => term p u z l r t * (-p/2)*(l+r*t) / dist z l r t, ?_, ?_, ?_⟩
  · simp only [fac,term,h0]
    ring
  · have h := (((hd 0 hn).mul_const (-p/2)).mul
        (((hasDerivAt_id' (0:ℝ)).const_mul r).const_add l)).div (distD z l r 0) hn
    convert h using 1
    unfold term fac
    rw [h0]
    field_simp
    ring
  · exact ((distD z l r 0).continuousAt.eventually_ne hn).mono hd

def fst (t l _r : ℝ) := t*l
def snd (t k l r : ℝ) := t*r+k*l^2
theorem edgeJ (p q u l r : ℝ) :
    J (bond p q u 1 l r)
      (fst (-mass p u/w p + mass q u/w q) l r)
      (snd (-mass p u/w p + mass q u/w q)
        (((p+2)*mass p u/w p - (q+2)*mass q u/w q) / 2) l r) := by
  have hp := wp p
  have hq := wp q
  convert (termJ p u 1 l r one_pos).sub (termJ q u 1 l r one_pos) using 1 <;>
    simp [fst,snd,fac,mass] <;> field_simp <;> ring

theorem diamJ (p q u l r : ℝ) :
    J (bond p q u 2 l r)
      (fst (-mass p u*x p/(2*w p) + mass q u*x q/(2*w q)) l r)
      (snd (-mass p u*x p/(2*w p) + mass q u*x q/(2*w q))
        (((p+2)*mass p u*x p/(2*w p) - (q+2)*mass q u*x q/(2*w q))/4) l r) := by
  have hp := wp p
  have hq := wp q
  have he (s : ℝ) : exp (-s/2*log 2) = x s := by
    unfold x c
    congr 1
    ring
  convert (termJ p u 2 l r (by norm_num)).sub (termJ q u 2 l r (by norm_num)) using 1 <;>
    simp only [fst,snd,fac,mass,he] <;> field_simp <;> ring
end Octa
end

noncomputable section
namespace Octa
open Real Set Filter
open scoped Topology

def F (t : ℝ) := (2-t*x t)/w t
def G (t : ℝ) := 4*c*t-4+2*c-x t

theorem gap (p q : ℝ) : low p q - axial p q = F p - F q := by
  have hp := wp p
  have hq := wp q
  unfold low axial a b F
  field_simp
  unfold w
  ring

theorem xd (t : ℝ) : HasDerivAt x (x t * -c) t := by
  unfold x
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-c)).exp

theorem fd (t : ℝ) : HasDerivAt F (x t * G t / (w t)^2) t := by
  have h := ((hasDerivAt_id' t).mul (xd t)).const_sub 2
  convert h.div ((xd t).const_add 4) (wp t).ne' using 1
  unfold G w
  ring

theorem valley : ∃ m : ℝ, 0 < m ∧ StrictAntiOn F (Iic m) ∧ StrictMonoOn F (Ici m) := by
  have hc := cp
  have gcont : Continuous G := by
    have hx : Continuous x := continuous_iff_continuousAt.mpr fun t => (xd t).continuousAt
    unfold G
    fun_prop
  have gm : StrictMono G := by
    intro s t h
    unfold G
    linarith [mul_lt_mul_of_pos_left h hc, xanti h]
  have h0 : G 0 < 0 := by unfold G; linarith [ch, xp 0]
  have h2 : 0 < 2/c := by positivity
  have h3 : 0 < G (2/c) := by
    unfold G
    rw [show 4*c*(2/c) = 8 by field_simp; ring]
    linarith [x1 h2]
  obtain ⟨m,_,hm⟩ := intermediate_value_Icc h2.le gcont.continuousOn ⟨h0.le,h3.le⟩
  have hfc : Continuous F := continuous_iff_continuousAt.mpr fun t => (fd t).continuousAt
  refine ⟨m,gm.lt_iff_lt.mp (by rw [hm]; exact h0),?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Iic m) hfc.continuousOn
    intro t ht
    rw [interior_Iic,mem_Iio] at ht
    rw [(fd t).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (xp t) ((gm ht).trans_eq hm))
      (pow_pos (wp _) _)
  · apply strictMonoOn_of_deriv_pos (convex_Ici m) hfc.continuousOn
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    rw [(fd t).deriv]
    exact div_pos (mul_pos (xp t) (hm ▸ gm ht : 0 < G t)) (pow_pos (wp _) _)

theorem topF : Tendsto F atTop (𝓝 (1/2)) := by
  have hc := cp
  have h : Tendsto (fun t : ℝ => c*t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h1 : Tendsto x atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp h).congr fun t => ?_
    simp only [Function.comp_apply,x,neg_mul]
  have h2 : Tendsto (fun t : ℝ => t*x t) atTop (𝓝 0) := by
    have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h).div_const c
    rw [zero_div] at he
    refine he.congr fun t => ?_
    simp only [Function.comp_apply,pow_one,x,neg_mul]
    field_simp
    ring
  have H := ((tendsto_const_nhds (x := (2:ℝ))).sub h2).div
    ((tendsto_const_nhds (x := (4:ℝ))).add h1) (by norm_num)
  norm_num at H
  exact H

theorem crossing :
    ∃ m : ℝ, 0 < m ∧
      (∀ q : ℝ, 0 < q → q < m → ∃! p : ℝ, q < p ∧ low p q = axial p q) ∧
      (∀ p q : ℝ, m ≤ q → q < p → axial p q < low p q) ∧
      (∀ p q r s : ℝ, q < p → s < r → q < s →
        low p q = axial p q → low r s = axial r s → r < p) := by
  obtain ⟨m,hm,hl,hr⟩ := valley
  have right (p q : ℝ) (h : q < p) (e : F p = F q) : m < p := by
    by_contra! h'
    exact (hl (h.le.trans h') h' h).ne e
  have left (p q : ℝ) (h : q < p) (e : F p = F q) : q < m := by
    by_contra! h'
    exact (hr h' (h'.trans h.le) h).ne e.symm
  have eq (p q : ℝ) : low p q = axial p q ↔ F p = F q := by
    rw [← sub_eq_zero, gap, sub_eq_zero]
  refine ⟨m,hm,?_,?_,?_⟩
  · intro q hq hqm
    have hlq : F q < 1/2 := by
      unfold F
      rw [div_lt_iff₀ (wp q)]
      unfold w
      linarith [mul_pos hq (xp q),xp q]
    obtain ⟨t,hmt,ht⟩ := ((eventually_gt_atTop m).and (topF.eventually (lt_mem_nhds hlq))).exists
    have hcont : Continuous F := continuous_iff_continuousAt.mpr fun z => (fd z).continuousAt
    obtain ⟨p,hp,he⟩ := intermediate_value_Icc hmt.le hcont.continuousOn
      (show F q ∈ Icc (F m) (F t) from ⟨(hl hqm.le (show m ∈ Iic m from le_refl m) hqm).le,ht.le⟩)
    refine ⟨p,⟨hqm.trans_le hp.1,(eq p q).mpr he⟩,?_⟩
    rintro r ⟨hqr,er⟩
    have hfr := (eq r q).mp er
    exact hr.injOn (right r q hqr hfr).le hp.1 (hfr.trans he.symm)
  · intro p q h h'
    rw [← sub_pos,gap,sub_pos]
    exact hr h (h.trans h'.le) h'
  · intro p q r s hp hr' hqs he he'
    have e := (eq p q).mp he
    have e' := (eq r s).mp he'
    apply (hr.lt_iff_lt (right r s hr' e').le (right p q hp e).le).mp
    rw [e,e']
    exact hl (left p q hp e).le (left r s hr' e').le hqs
end Octa
end
noncomputable section
namespace Octa

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def sq (v : V) := v.x^2 + v.y^2 + v.z^2
def dot (u v : V) := u.x*v.x+u.y*v.y+u.z*v.z
def dif (u v : V) : V := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def plus (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def ex : V := ⟨1,0,0⟩
def ey : V := ⟨0,1,0⟩
def ez : V := ⟨0,0,1⟩

/-- Three midpoints and three half-differences of displacements. -/
structure State where
  i : V
  j : V
  k : V
  u : V
  v : V
  w : V

def norm (s : State) := sq (plus s.i s.u) + sq (dif s.i s.u) +
  sq (plus s.j s.v) + sq (dif s.j s.v) + sq (plus s.k s.w) + sq (dif s.k s.w)

theorem splitPair (u v : V) :
    ∃ i j : V, plus i j = u ∧ dif i j = v := by
  refine ⟨⟨(u.x+v.x)/2,(u.y+v.y)/2,(u.z+v.z)/2⟩,
    ⟨(u.x-v.x)/2,(u.y-v.y)/2,(u.z-v.z)/2⟩,?_⟩
  cases u; cases v
  simp only [plus,dif,V.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> ring

/-- z + t l + t² r/2 is half the squared separation in radius units. -/
theorem separation (n h : V) (t : ℝ) :
    dist (sq n / 2) (dot n h) (sq h) t =
      sq ⟨n.x+t*h.x,n.y+t*h.y,n.z+t*h.z⟩/2 := by
  simp only [dist,dot,sq]
  ring

def link {A : Type} (f : ℝ → ℝ → A) (n h : V) := f (dot n h) (sq h)
def four {A : Type} [Add A] (f : ℝ → ℝ → A) (e g i j u v : V) :=
  link f (dif e g) (dif (plus i u) (plus j v)) +
  link f (plus e g) (dif (plus i u) (dif j v)) +
  link f (plus e g) (dif (plus j v) (dif i u)) +
  link f (dif e g) (dif (dif j v) (dif i u))

def net {A : Type} [Add A] (s : State) (f g : ℝ → ℝ → A) :=
  four f ex ey s.i s.j s.u s.v +
  four f ex ez s.i s.k s.u s.w +
  four f ey ez s.j s.k s.v s.w +
  link g (plus ex ex) (plus s.u s.u) +
  link g (plus ey ey) (plus s.v s.v) +
  link g (plus ez ez) (plus s.w s.w)

def energy (p q t : ℝ) (s : State) := net s (bond p q t 1) (bond p q t 2)

theorem netJ (s : State) {f g : ℝ → ℝ → ℝ → ℝ} {a b c d : ℝ → ℝ → ℝ}
    (e : ∀ l r, J (f l r) (a l r) (b l r))
    (o : ∀ l r, J (g l r) (c l r) (d l r)) :
    J (net s f g) (net s a c) (net s b d) := by
  unfold net four link
  repeat' first | apply J.add | exact e _ _ | exact o _ _

theorem firstNet (s : State) (t T : ℝ) :
    net s (fst t) (fst T) = (8*t+4*T)*(s.u.x+s.v.y+s.w.z) := by
  simp only [net,four,link,fst,dot,dif,plus,ex,ey,ez]
  ring

def block (t k : ℝ) (e g i j u v : V) :=
  4*t*(sq (dif i j)+sq u+sq v) +
    4*k*((dot e (dif i j))^2+(dot g (dif i j))^2+
      (dot e u+dot g v)^2+(dot e v+dot g u)^2)

theorem dotP (u v w : V) : dot (plus u v) w = dot u w + dot v w := by
  simp only [dot,plus]; ring
theorem dotD (u v w : V) : dot (dif u v) w = dot u w - dot v w := by
  simp only [dot,dif]; ring
theorem dotP' (u v w : V) : dot u (plus v w) = dot u v + dot u w := by
  simp only [dot,plus]; ring
theorem dotD' (u v w : V) : dot u (dif v w) = dot u v - dot u w := by
  simp only [dot,dif]; ring

set_option maxHeartbeats 1000000 in
theorem fourQ (t k : ℝ) (e g i j u v : V) :
    four (snd t k) e g i j u v = block t k e g i j u v := by
  simp only [four,link,snd,block,dotP,dotD,dotP',dotD']
  simp only [sq,dif,plus]
  ring


/-- The 18 independent coordinates, in seven blocks of sizes 3,3,1,2,3,3,3. -/
structure Modes where
  tr : V
  rot : V
  br : ℝ
  d : ℝ
  e : ℝ
  sh : V
  l : V
  h : V

def make (m : Modes) : State :=
  ⟨⟨m.tr.x+2*m.h.x,m.tr.y-m.h.y-m.l.y,m.tr.z-m.h.z+m.l.z⟩,
   ⟨m.tr.x-m.h.x+m.l.x,m.tr.y+2*m.h.y,m.tr.z-m.h.z-m.l.z⟩,
   ⟨m.tr.x-m.h.x-m.l.x,m.tr.y-m.h.y+m.l.y,m.tr.z+2*m.h.z⟩,
   ⟨m.br+2*m.d,m.sh.x+m.rot.x,m.sh.y+m.rot.y⟩,
   ⟨m.sh.x-m.rot.x,m.br-m.d+m.e,m.sh.z+m.rot.z⟩,
   ⟨m.sh.y-m.rot.y,m.sh.z-m.rot.z,m.br-m.d-m.e⟩⟩

def read (s : State) : Modes :=
  ⟨⟨(s.i.x+s.j.x+s.k.x)/3,(s.i.y+s.j.y+s.k.y)/3,(s.i.z+s.j.z+s.k.z)/3⟩,
   ⟨(s.u.y-s.v.x)/2,(s.u.z-s.w.x)/2,(s.v.z-s.w.y)/2⟩,
   (s.u.x+s.v.y+s.w.z)/3,(2*s.u.x-s.v.y-s.w.z)/6,(s.v.y-s.w.z)/2,
   ⟨(s.u.y+s.v.x)/2,(s.u.z+s.w.x)/2,(s.v.z+s.w.y)/2⟩,
   ⟨(s.j.x-s.k.x)/2,(s.k.y-s.i.y)/2,(s.i.z-s.j.z)/2⟩,
   ⟨(2*s.i.x-s.j.x-s.k.x)/6,(2*s.j.y-s.k.y-s.i.y)/6,(2*s.k.z-s.i.z-s.j.z)/6⟩⟩

theorem make_read (s : State) : make (read s) = s := by
  rcases s with ⟨⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
  simp only [read,make,V.mk.injEq,State.mk.injEq]
  repeat' first | constructor | ring1

theorem read_make (m : Modes) : read (make m) = m := by
  rcases m with ⟨⟨_,_,_⟩,⟨_,_,_⟩,_,_,_,⟨_,_,_⟩,⟨_,_,_⟩,⟨_,_,_⟩⟩
  simp only [read,make,V.mk.injEq,Modes.mk.injEq]
  repeat' first | constructor | ring1

def diag (m : Modes) (r a b c d e : ℝ) :=
  r*(6*sq m.tr+4*sq m.rot)+a*(6*m.br^2)+b*(12*m.d^2+4*m.e^2)+
    c*(4*sq m.sh)+d*(4*sq m.l)+e*(12*sq m.h)

set_option maxHeartbeats 600000 in
theorem metric (m : Modes) : norm (make m) = diag m 1 1 1 1 1 1 := by
  simp only [norm,diag,make,sq,dif,plus]
  ring

set_option maxHeartbeats 1200000 in
theorem modesQ (m : Modes) (t k T K : ℝ) :
    net (make m) (snd t k) (snd T K) =
      diag m 0 (4*t+2*T+8*k+8*K) (4*t+2*T+2*k+8*K)
        (4*t+2*T+4*k) (6*t+2*k) (6*t+6*k) + (4*t+2*T)*(4*sq m.rot) := by
  simp only [net,fourQ,block,diag,link,snd,ex,ey,ez,dot,make,sq,dif,plus,
    zero_mul,one_mul,add_zero,zero_add]
  ring
end Octa
end
noncomputable section
namespace Octa
open Real

def te (p q u : ℝ) := -mass p u/w p + mass q u/w q
def toP (p q u : ℝ) := -mass p u*x p/(2*w p) + mass q u*x q/(2*w q)
def ke (p q u : ℝ) := ((p+2)*mass p u/w p - (q+2)*mass q u/w q)/2
def ko (p q u : ℝ) := ((p+2)*mass p u*x p/(2*w p) - (q+2)*mass q u*x q/(2*w q))/4

theorem jets (s : State) (p q u : ℝ) :
    J (energy p q u s)
      (net s (fst (te p q u)) (fst (toP p q u)))
      (net s (snd (te p q u) (ke p q u)) (snd (toP p q u) (ko p q u))) :=
  netJ s (edgeJ p q u) (diamJ p q u)

theorem force (p q u : ℝ) : 8*te p q u+4*toP p q u = 2*(mass q u-mass p u) := by
  have hp := wp p
  have hq := wp q
  unfold te toP
  field_simp
  unfold w
  ring

theorem stationary {p q : ℝ} (hq : 0 < q) (h : q < p) (u : ℝ) :
    (∀ s, deriv (energy p q u s) 0 = 0) ↔ u = u0 p q := by
  rw [← balance hq h u]
  constructor
  · intro hh
    specialize hh ⟨ex,ey,ez,ex,ey,ez⟩
    rw [(jets _ _ _ _).read.1,firstNet,force] at hh
    simp only [ex,ey,ez] at hh
    linarith
  · intro he s
    rw [(jets _ _ _ _).read.1,firstNet,force,he]
    ring

theorem coeff {p q u : ℝ} (h : mass p u = mass q u) :
    te p q u = -mass p u*b p q ∧ toP p q u = 2*mass p u*b p q ∧
    ke p q u = mass p u*a p q/2 ∧ ko p q u = mass p u*(p-q-4*a p q)/8 := by
  have hp := wp p
  have hq := wp q
  unfold te toP ke ko a b
  rw [← h]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> unfold w <;> ring

def R2 (p q : ℝ) := exp (u0 p q)^2/2
def mult (p q : ℝ) := mass p (u0 p q) / R2 p q

theorem mult_pos {p q : ℝ} (hq : 0 < q) (h : q < p) : 0 < mult p q :=
  div_pos (mass_pos (hq.trans h) _) (half_pos (pow_pos (exp_pos _) _))

theorem spectralIdentity (m : Modes) (M a b d : ℝ) :
    net (make m) (snd (-M*b) (M*a/2)) (snd (2*M*b) (M*(d-4*a)/8)) =
      M*diag m 0 d (d-3*a) (2*a) (a-6*b) (3*a-6*b) := by
  rw [modesQ]
  unfold diag
  ring

/-- Simultaneous diagonalization, in displacement units of the equilibrium radius. -/
theorem spectrum {p q : ℝ} (hq : 0 < q) (h : q < p) (m : Modes) :
    norm (make m) = diag m 1 1 1 1 1 1 ∧
    deriv (energy p q (u0 p q) (make m)) 0 = 0 ∧
    deriv (deriv (energy p q (u0 p q) (make m))) 0 =
      R2 p q * mult p q * diag m 0 (p-q) (axial p q) (2*a p q) (low p q) (high p q) := by
  refine ⟨metric m,(stationary hq h _).mpr rfl _,?_⟩
  obtain ⟨e,o,k,r⟩ := coeff ((balance hq h (u0 p q)).mpr rfl)
  have hr : 0 < R2 p q := half_pos (pow_pos (exp_pos _) _)
  rw [(jets _ _ _ _).read.2,e,o,k,r, mult, mul_div_cancel₀ _ hr.ne']
  unfold axial low high
  exact spectralIdentity m _ _ _ _

theorem stability {p q : ℝ} (hq : 0 < q) (h : q < p) :
    0 < mult p q * ((p-q)/16) ∧
    ∀ z ∈ [p-q, axial p q, 2*a p q, low p q, high p q],
      mult p q * ((p-q)/16) < mult p q * z ∧ mult p q * z ≤ mult p q * (p-q) := by
  have hm := mult_pos hq h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := bounds hq h
  refine ⟨mul_pos hm (by linarith),?_⟩
  intro z hz
  suffices hv : (p-q)/16 < z ∧ z ≤ p-q from
    ⟨mul_lt_mul_of_pos_left hv.1 hm,mul_le_mul_of_nonneg_left hv.2 hm.le⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> constructor <;> linarith

theorem shells :
    sq (dif ex ey)/2 = 1 ∧ sq (plus ex ey)/2 = 1 ∧
    sq (dif ex ez)/2 = 1 ∧ sq (plus ex ez)/2 = 1 ∧
    sq (dif ey ez)/2 = 1 ∧ sq (plus ey ez)/2 = 1 ∧
    sq (plus ex ex)/2 = 2 ∧ sq (plus ey ey)/2 = 2 ∧ sq (plus ez ez)/2 = 2 := by
  norm_num [sq,dif,plus,ex,ey,ez]

#print axioms shells
#print axioms bounds
#print axioms mult_pos
#print axioms radial
#print axioms separation
#print axioms splitPair
#print axioms make_read
#print axioms read_make
#print axioms stationary
#print axioms spectrum
#print axioms stability
#print axioms gap
#print axioms valley
#print axioms crossing
end Octa
end
