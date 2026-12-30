import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Robust spectral decay with one viscous link

The physical stiffnesses are 1 and 1 + 2h. The characteristic polynomial is P,
and DP denotes its explicit formal derivative. Hits uses a closed half-plane.
The results solve, optimal, corners and one_critical are at the end of the file
or in the indicated sections. All design parameters are real.
-/
noncomputable section
namespace Link

def P (h c : ℝ) (z : ℂ) :=
  (z^2 + 1)*(z^2+1+2*h) + 2*c*z*(1+h+z^2)

def DP (h c : ℝ) (z : ℂ) :=
  4*z*(z^2+1+h) + 2*c*(1+h+3*z^2)

def Hits (h c r : ℝ) := ∀ z : ℂ, P h c z = 0 → z.re ≤ -r
def Double (h c : ℝ) := ∃ z : ℂ, P h c z = 0 ∧ DP h c z = 0

def Q (a u : ℝ) (z : ℂ) := (z+a)^2+u

lemma parts {a u : ℝ} {z : ℂ} (e : Q a u z = 0) :
    (z.re+a)^2 - z.im^2 + u = 0 ∧ (z.re+a)*z.im = 0 := by
  have p := congrArg Complex.re e
  have q := congrArg Complex.im e
  simp [Q, pow_two] at p q
  constructor <;> linarith

lemma axis {a u : ℝ} {z : ℂ} (u0 : 0 < u) (e : Q a u z = 0) :
    z.re = -a ∧ z.im ≠ 0 := by
  obtain ⟨p,q⟩ := parts e
  have t : z.im ≠ 0 := by intro t; rw [t] at p; nlinarith [sq_nonneg (z.re+a)]
  exact ⟨by linarith [ (mul_eq_zero.mp q).resolve_right t ], t⟩

lemma vertex {a u : ℝ} (hu : 0 ≤ u) :
    Q a u ⟨-a, Real.sqrt u⟩ = 0 := by
  apply Complex.ext <;> simp [Q, pow_two, Real.mul_self_sqrt hu]

lemma quad {a u r : ℝ} (hr : r < a) :
    (∀ z, Q a u z = 0 → z.re ≤ -r) ↔ 0 ≤ (a-r)^2+u := by
  constructor
  · intro f
    by_contra! e
    have q : 0 ≤ -u := by nlinarith [sq_nonneg (a-r)]
    have p := f ⟨-a + Real.sqrt (-u), 0⟩ (by
      apply Complex.ext <;> simp [Q, pow_two, Real.mul_self_sqrt q])
    change -a + Real.sqrt (-u) ≤ -r at p
    nlinarith [Real.sq_sqrt q, Real.sqrt_nonneg (-u)]
  · intro h z e
    obtain ⟨p,q⟩ := parts e
    rcases mul_eq_zero.mp q with q|q
    · linarith
    · rw [q] at p
      by_contra! t
      nlinarith [mul_pos (show 0 < z.re+r by linarith) (show 0 < z.re+2*a-r by linarith)]

structure Pair (h c a b t : ℝ) : Prop where
  ha : 0 < a
  hab : a < b
  sum : c = a+b
  gap : t*(b-a) = 4*(a*b)
  eqn : h^2 = 4*(a*b)*(1+h) + t^2*(a*b)

def U (h a t : ℝ) := 1+h+t*a-a^2
def V (h b t : ℝ) := 1+h-t*b-b^2
def G (h c r : ℝ) := (1+r^2)*(1+2*h+r^2)-2*c*r*(1+h+r^2)

variable {h c a b t r : ℝ}

lemma Pair.up (p : Pair h c a b t) (hh : 0 < h) : 0 < U h a t := by
  have pa := p.ha
  have e : a < t := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr p.hab.le)
    rw [p.gap]
    nlinarith [mul_pos pa (pa.trans p.hab)]
  unfold U
  nlinarith [mul_lt_mul_of_pos_right e pa]

lemma Pair.fac (p : Pair h c a b t) (z : ℂ) :
    P h c z = Q a (U h a t) z * Q b (V h b t) z := by
  have g : (t:ℂ)*(b-a) = 4*(a*b) := by exact_mod_cast p.gap
  have e : (h:ℂ)^2 = 4*(a*b)*(1+h) + t^2*(a*b) := by exact_mod_cast p.eqn
  rw [p.sum]
  unfold P Q U V
  push_cast
  linear_combination (z^2+1+(h:ℂ))*g - e

lemma Pair.dfac (p : Pair h c a b t) (z : ℂ) :
    DP h c z = 2*(z+a)*Q b (V h b t) z + 2*(z+b)*Q a (U h a t) z := by
  have g : (t:ℂ)*(b-a) = 4*(a*b) := by exact_mod_cast p.gap
  rw [p.sum]
  unfold DP Q U V
  push_cast
  linear_combination 2*z*g

lemma Pair.real (p : Pair h c a b t) (r : ℝ) :
    G h c r = ((a-r)^2+U h a t)*((b-r)^2+V h b t) := by
  rw [p.sum]
  unfold G U V
  linear_combination (r^2+1+h)*p.gap - p.eqn

lemma Pair.hits (p : Pair h c a b t) (hh : 0 < h) :
    Hits h c r ↔ r ≤ a ∧ 0 ≤ G h c r := by
  have u := p.up hh
  have pos : 0 < (a-r)^2 + U h a t := by positivity
  rw [p.real, mul_nonneg_iff_of_pos_left pos]
  constructor
  · intro f
    have q := f _ (by rw [p.fac, vertex u.le, zero_mul] : P h c ⟨-a,Real.sqrt (U h a t)⟩ = 0)
    change -a ≤ -r at q
    exact ⟨by linarith, (quad (show r < b by linarith [p.hab])).mp
      (fun z e => f z (by rw [p.fac,e,mul_zero]))⟩
  · rintro ⟨hr,g⟩ z e
    rw [p.fac, mul_eq_zero] at e
    rcases e with e|e
    · rw [(axis u e).1]; linarith
    · exact (quad (hr.trans_lt p.hab)).mpr g z e

lemma Pair.double (p : Pair h c a b t) (hh : 0 < h) :
    Double h c ↔ V h b t = 0 := by
  have u := p.up hh
  constructor
  · rintro ⟨z,e,d⟩
    rw [p.fac, mul_eq_zero] at e
    rw [p.dfac] at d
    have dis : Q a (U h a t) z = 0 → Q b (V h b t) z ≠ 0 := by
      intro q v
      obtain ⟨s,i⟩ := axis u q
      linarith [(mul_eq_zero.mp (parts v).2).resolve_right i,p.hab]
    rcases e with q|v
    · rw [q,mul_zero,add_zero] at d
      have l := (mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (dis q))).resolve_left
        (by norm_num)
      exact False.elim ((axis u q).2 (by simpa using congrArg Complex.im l))
    · rw [v,mul_zero,zero_add] at d
      have l := (mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_right
        (fun q => dis q v))).resolve_left (by norm_num)
      unfold Q at v
      simpa [l] using v
  · intro v
    exact ⟨-(b:ℂ), by rw [p.fac]; simp [Q,v], by rw [p.dfac]; simp [Q,v]⟩

end Link
end

noncomputable section
namespace Link
/-! ## Target-rate feasibility -/

open Set

def F (h c r : ℝ) := 4*(r*(c-r))*(1+h)+16*(r*(c-r))^3/(c-2*r)^2

variable {h c a b t r s : ℝ}

lemma factor (hh : 0 < h) (hc : 0 < c) : ∃ a b t, Pair h c a b t := by
  let w := fun x : ℝ => (4*(x*(c-x))*(1+h)-h^2)*(c-2*x)^2+16*(x*(c-x))^3
  have l : w 0 < 0 := by
    rw [show w 0 = -(h^2*c^2) by unfold w; ring]
    exact neg_neg_of_pos (by positivity)
  have u : 0 < w (c/2) := by
    unfold w
    rw [show c-2*(c/2)=0 by ring, show c-c/2=c/2 by ring]
    simp
    positivity
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ c/2 by positivity)
    (show ContinuousOn w (Icc 0 (c/2)) by unfold w; fun_prop)
    (show (0:ℝ) ∈ Icc (w 0) (w (c/2)) from ⟨l.le,u.le⟩)
  have pa := ha.1.lt_of_ne (by intro q; rw [← q] at e; linarith)
  have m := ha.2.lt_of_ne (by intro q; rw [q] at e; linarith)
  have d : 0 < c-2*a := by linarith
  refine ⟨a,c-a,4*(a*(c-a))/(c-2*a),pa,by linarith,by ring,?_,?_⟩
  · rw [show c-a-a=c-2*a by ring, div_mul_cancel₀ _ d.ne']
  · unfold w at e
    field_simp
    linear_combination -e

lemma Pair.level (p : Pair h c a b t) : F h c a = h^2 := by
  unfold F
  rw [p.sum,show a+b-a=b by ring, show a+b-2*a=b-a by ring,p.eqn]
  have d := sub_pos.mpr p.hab
  field_simp
  linear_combination -(t*(b-a)+4*(a*b))*(a*b)*p.gap

lemma rise (hh : 0 < h) (hr : 0 < r) (e : r < s) (d : 2*s < c) :
    F h c r < F h c s := by
  have a : 0 < r*(c-r) := mul_pos hr (by linarith)
  have b : r*(c-r) < s*(c-s) := by
    nlinarith [mul_pos (sub_pos.mpr e) (show 0 < c-s-r by linarith)]
  have g : (c-2*s)^2 < (c-2*r)^2 := by
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  unfold F
  exact add_lt_add (mul_lt_mul_of_pos_right (by linarith) (by linarith))
    (div_lt_div₀ (by gcongr) g.le (by have := a.trans b; positivity)
      (by have := sub_pos.mpr d; positivity))

theorem region (hh : 0 < h) (hc : 0 ≤ c) (hr : 0 < r) :
    Hits h c r ↔ 2*r < c ∧ F h c r ≤ h^2 ∧ 0 ≤ G h c r := by
  rcases hc.eq_or_lt with e|e
  · subst c
    have bad : ¬ Hits h 0 r := by
      intro f
      have t := f Complex.I (by simp [P,Complex.I_sq])
      simp at t
      linarith
    simp [bad,show ¬2*r < (0:ℝ) by linarith]
  obtain ⟨a,b,t,p⟩ := factor hh e
  have d : 2*a < c := by linarith [p.sum,p.hab]
  rw [p.hits hh]
  constructor
  · rintro ⟨q,g⟩
    refine ⟨by linarith,?_,g⟩
    rcases q.eq_or_lt with q|q
    · rw [q,p.level]
    · exact ((rise hh hr q d).trans_eq p.level).le
  · rintro ⟨m,n,g⟩
    exact ⟨le_of_not_gt (fun q => not_le_of_gt (rise hh p.ha q m)
      (n.trans_eq p.level.symm)),g⟩

lemma stiff {H : ℝ} (hh : 0 < h) (hr : 0 < r) (hc : 0 ≤ c)
    (le : h ≤ H) (hit : Hits h c r) : Hits H c r := by
  obtain ⟨d,f,g⟩ := (region hh hc hr).mp hit
  apply (region (hh.trans_le le) hc hr).mpr
  refine ⟨d,?_,?_⟩
  · have pc : 0 < c-r := by linarith
    have q : 4*(r*(c-r))*(1+h) ≤ h^2 := le_trans
      (le_add_of_nonneg_right (by have := sub_pos.mpr d; positivity)) f
    have m : 4*(r*(c-r)) < h := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+h by linarith)
      nlinarith
    unfold F at *
    linarith [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ H+h-4*(r*(c-r)) by linarith)]
  · unfold G at *
    have q : 0 < 1+r^2-c*r := by
      apply pos_of_mul_pos_left _ (show 0 ≤ 2*(1+h+r^2) by positivity)
      nlinarith only [g,show 0 < (1+r^2)^2 by positivity]
    linarith [mul_nonneg (sub_nonneg.mpr le) q.le]

lemma tight (hh : 0 < h) (hr : 0 < r) (d : 2*r < c) (f : F h c r = h^2) :
    ∃ b t, Pair h c r b t := by
  obtain ⟨a,b,t,p⟩ := factor hh (show 0 < c by linarith)
  have m : 2*a < c := by linarith [p.sum,p.hab]
  rcases lt_trichotomy a r with l|l|l
  · linarith [rise hh p.ha l d,p.level]
  · exact ⟨b,t,l ▸ p⟩
  · linarith [rise hh hr l m,p.level]

end Link
end

noncomputable section
namespace Link
/-! ## Uncertainty boxes and the sufficient design rule -/


def D (r x : ℝ) := r*(x+2)
def B (h r x y : ℝ) :=
  1+h+4*r^2*(1-3/(x*y)-1/(x^2*y)-1/(x*y^2))

def Box (h H R s r : ℝ) :=
  ∀ l c, h ≤ l → l ≤ H → s ≤ c → c ≤ R*s → Hits l c r

variable {h H R s r x y z : ℝ}

lemma orderD (hr : 0 < r) : StrictMono (D r) := by
  intro a b l
  exact mul_lt_mul_of_pos_left (by linarith) hr

lemma above (hr : 0 < r) (hx : 0 < x) : 2*r < D r x := by
  unfold D; nlinarith

lemma coords (hr : 0 < r) (e : 2*r < s) : ∃ x, 0 < x ∧ s = D r x := by
  refine ⟨s/r-2,sub_pos.mpr ((lt_div_iff₀ hr).mpr e),?_⟩
  unfold D; field_simp; ring

lemma diff (h : ℝ) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    F h (D r y) r - F h (D r x) r = 4*r^2*(y-x)*B h r x y := by
  unfold F D B
  rw [show r*(x+2)-2*r = r*x by ring,show r*(y+2)-2*r=r*y by ring]
  field_simp
  ring

lemma stepB (h : ℝ) (hr : 0 < r) (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (xz : x < z) : B h r x y < B h r y z := by
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  have a : 3/(y*z) < (3:ℝ)/(x*y) := by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    rw [mul_comm x]; exact mul_lt_mul_of_pos_left xz hy
  have b : 1/(y^2*z) ≤ (1:ℝ)/(x^2*y) := by gcongr
  have c : 1/(y*z^2) ≤ (1:ℝ)/(x*y^2) := by gcongr
  unfold B
  have n : 1-3/(x*y)-1/(x^2*y)-1/(x*y^2) < 1-3/(y*z)-1/(y^2*z)-1/(y*z^2) := by linarith
  linarith only [mul_lt_mul_of_pos_left n (by positivity : 0 < 4*r^2)]

lemma downG (hh : 0 < h) (hr : 0 < r) {u v : ℝ} (l : u < v) :
    G h v r < G h u r := by
  unfold G
  linarith [mul_pos (sub_pos.mpr l) (show 0 < 2*r*(1+h+r^2) by positivity)]

lemma between (hh : 0 < h) (hr : 0 < r) {u v : ℝ} (hu : 0 ≤ u)
    (l : u ≤ s) (m : s ≤ v) (a : Hits h u r) (b : Hits h v r) : Hits h s r := by
  rcases l.eq_or_lt with e|e
  · rwa [← e]
  rcases m.eq_or_lt with q|q
  · rwa [q]
  obtain ⟨du,fu,_⟩ := (region hh hu hr).mp a
  obtain ⟨dv,fv,g⟩ := (region hh (hu.trans (l.trans m)) hr).mp b
  refine (region hh (hu.trans l) hr).mpr ⟨du.trans e,?_,g.trans (downG hh hr q).le⟩
  obtain ⟨x,hx,ex⟩ := coords hr du
  obtain ⟨y,hy,ey⟩ := coords hr (du.trans e)
  obtain ⟨z,hz,ez⟩ := coords hr dv
  subst u s v
  have xy := (orderD hr).lt_iff_lt.mp e
  have yz := (orderD hr).lt_iff_lt.mp q
  by_cases n : B h r x y ≤ 0
  · linarith [diff h hr hx hy, mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 4*r^2*(y-x) by have := sub_pos.mpr xy; positivity) n]
  · have t := (lt_of_not_ge n).trans (stepB h hr hx xy.le yz.le (xy.trans yz))
    linarith [diff h hr hy hz, mul_pos
      (show 0 < 4*r^2*(z-y) by have := sub_pos.mpr yz; positivity) t]

theorem corners (hh : 0 < h) (hl : h ≤ H) (hR : 1 ≤ R) (hs : 0 ≤ s) (hr : 0 < r) :
    Box h H R s r ↔ Hits h s r ∧ Hits h (R*s) r := by
  have l := le_mul_of_one_le_left hs hR
  exact ⟨fun f => ⟨f h s le_rfl hl le_rfl l,f h _ le_rfl hl l le_rfl⟩,
    fun p _ _ a _ b c => stiff hh hr (hs.trans b) a (between hh hr hs b c p.1 p.2)⟩

structure Rule (h R r x y : ℝ) : Prop where
  pos : 0 < r
  left : 0 < x
  ord : x ≤ y
  scale : R*D r x = D r y
  level : F h (D r x) r = h^2
  slope : B h r x y ≤ 0
  real : 0 ≤ G h (D r y) r
  active : B h r x y = 0 ∨ G h (D r y) r = 0

/-- The attained positive guarantee excludes any distinct design with this
rate or a larger one, as well as any larger rate at the same design. -/
def Best (h H R s r : ℝ) :=
  0 < s ∧ 0 < r ∧ Box h H R s r ∧
  ∀ u v, 0 ≤ u → r ≤ v → Box h H R u v → u = s ∧ v = r

lemma Rule.best (p : Rule h R r x y) (hh : 0 < h) (hl : h ≤ H) (hR : 1 ≤ R) :
    Best h H R (D r x) r := by
  have hr := p.pos
  have hx := p.left
  have xy := p.ord
  have hy := hx.trans_le xy
  have dx := above hr hx
  have dy := above hr hy
  have sx : 0 < D r x := by linarith
  have sy : 0 < D r y := by linarith
  have d := diff h hr hx hy
  have f := p.level
  have fy : F h (D r y) r ≤ h^2 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by positivity : 0 ≤ 4*r^2) (sub_nonneg.mpr xy)) p.slope]
  obtain ⟨b,t,w⟩ := tight hh hr dx f
  refine ⟨sx,hr,?_,?_⟩
  · rw [corners hh hl hR sx.le hr,p.scale]
    refine ⟨(region hh sx.le hr).mpr ⟨dx,f.le,?_⟩,
      (region hh sy.le hr).mpr ⟨dy,fy,p.real⟩⟩
    rcases xy.eq_or_lt with e|e
    · rw [e]; exact p.real
    · exact p.real.trans (downG hh hr (orderD hr e)).le
  intro u v hu hv hvb
  have q : Box h H R u r := fun l c i j k m z e =>
    (hvb l c i j k m z e).trans (neg_le_neg hv)
  obtain ⟨a,g⟩ := (corners hh hl hR hu hr).mp q
  obtain ⟨du,fu,_⟩ := (region hh hu hr).mp a
  have rp : 0 < R := by linarith
  obtain ⟨dv,fv,gv⟩ := (region hh (mul_nonneg rp.le hu) hr).mp g
  rcases lt_trichotomy u (D r x) with l|l|l
  · obtain ⟨z,hz,ez⟩ := coords hr du
    rw [ez] at l fu
    have zx := (orderD hr).lt_iff_lt.mp l
    have n := (stepB h hr hz zx.le xy (zx.trans_le xy)).trans_le p.slope
    linarith [diff h hr hz hx,mul_neg_of_pos_of_neg
      (show 0 < 4*r^2*(x-z) by have := sub_pos.mpr zx; positivity) n]
  · subst u
    have m := hvb h _ le_rfl hl le_rfl (le_mul_of_one_le_left sx.le hR)
    exact ⟨rfl,le_antisymm (((w.hits hh).mp m).1) hv⟩
  · have m := mul_lt_mul_of_pos_left l rp
    rw [p.scale] at m
    rcases p.active with e|e
    · obtain ⟨z,hz,ez⟩ := coords hr dv
      rw [ez] at m fv
      have yz := (orderD hr).lt_iff_lt.mp m
      have n := stepB h hr hx xy yz.le (xy.trans_lt yz)
      rw [e] at n d
      linarith [diff h hr hy hz,mul_pos
        (show 0 < 4*r^2*(z-y) by have := sub_pos.mpr yz; positivity) n]
    · linarith [downG hh hr m]

end Link
end

noncomputable section
namespace Link
/-! ## Existence via a continuous scalar equation -/

open Set

def Y (R x : ℝ) := R*(x+2)-2
def M (h x : ℝ) :=
  (Real.sqrt (((1+h)*x*(1+x))^2 + 4*(1+x)^3*h^2) - (1+h)*x*(1+x))/(2*(1+x)^3)
def rate (h x : ℝ) := Real.sqrt (x*M h x)/2

variable {h R x r y : ℝ}

lemma mSpec (hh : 0 < h) (hx : 0 ≤ x) :
    0 < M h x ∧ (1+x)^3*(M h x)^2+(1+h)*x*(1+x)*M h x=h^2 := by
  let a := (1+h)*x*(1+x)
  let b := (1+x)^3
  have pb : 0 < b := by unfold b; positivity
  have d := Real.sq_sqrt (show 0 ≤ a^2+4*b*h^2 by positivity)
  change 0 < (Real.sqrt (a^2+4*b*h^2)-a)/(2*b) ∧
    b*((Real.sqrt (a^2+4*b*h^2)-a)/(2*b))^2+
    a*((Real.sqrt (a^2+4*b*h^2)-a)/(2*b))=h^2
  constructor
  · apply div_pos _ (by positivity)
    nlinarith [Real.sqrt_nonneg (a^2+4*b*h^2),show 0 < 4*b*h^2 by positivity]
  · field_simp
    linear_combination 2*b^2*d

lemma yge (hR : 1 ≤ R) (hx : 0 ≤ x) : x ≤ Y R x := by
  unfold Y
  linarith [le_mul_of_one_le_left (show 0 ≤ x+2 by linarith) hR]

lemma rateSpec (hh : 0 < h) (hx : 0 < x) :
    0 < rate h x ∧ 4*(rate h x)^2=x*M h x ∧ F h (D (rate h x) x) (rate h x)=h^2 := by
  obtain ⟨p,m⟩ := mSpec hh hx.le
  have q : 0 < rate h x := by unfold rate; positivity
  have a : 4*(rate h x)^2=x*M h x := by
    unfold rate; linarith [Real.sq_sqrt (show 0 ≤ x*M h x by positivity)]
  refine ⟨q,a,?_⟩
  let v := rate h x
  change F h (D v x) v = h^2
  have pv : 0 < v := q
  have av : 4*v^2=x*M h x := a
  have e : 4*(v*(D v x-v)) = x*M h x*(1+x) := by
    unfold D; linear_combination (1+x)*av
  have l : 16*(v*(D v x-v))^3/(D v x-2*v)^2 = (1+x)^3*(M h x)^2 := by
    unfold D
    rw [show v*(x+2)-2*v=v*x by ring]
    field_simp
    linear_combination v^2*(1+x)^3*(4*v^2+x*M h x)*av
  unfold F
  rw [l,e]
  linarith

def test (h R x : ℝ) :=
  if R = 1 then (1+h)*x^2+M h x*(x^3-3*x-2)
  else (1+h)*x*(Y R x)^2 + M h x*(x^2*(Y R x)^2-3*x*Y R x-x-Y R x)

lemma scaled (hh : 0 < h) (hR : 1 ≤ R) (hx : 0 < x) :
    ∃ w : ℝ, 0 < w ∧ test h R x = w*B h (rate h x) x (Y R x) := by
  have e := (rateSpec hh hx).2.1
  unfold test B
  rw [e]
  split
  · rename_i q
    rw [q,show Y 1 x = x by unfold Y;ring]
    exact ⟨x^2, by positivity, by field_simp; ring⟩
  · have p := hx.trans_le (yge hR hx.le)
    exact ⟨x*(Y R x)^2, by positivity, by field_simp; ring⟩


def boundary (h R x : ℝ) :=
  max (test h R x) (-G h (D (rate h x) (Y R x)) (rate h x))

lemma boundaryCont (h R : ℝ) : ContinuousOn (boundary h R) (Icc 0 2) := by
  have m : ContinuousOn (M h) (Icc 0 2) := by
    unfold M
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  have v : ContinuousOn (rate h) (Icc 0 2) := by unfold rate; fun_prop
  have q : ContinuousOn (test h R) (Icc 0 2) := by
    unfold test
    by_cases e : R = 1
    · simp only [if_pos e]; fun_prop
    · simp only [if_neg e]; unfold Y; fun_prop
  unfold boundary G D Y
  fun_prop

lemma start (hh : 0 < h) (hR : 1 ≤ R) : boundary h R 0 < 0 := by
  have m := (mSpec hh (le_refl 0)).1
  unfold boundary
  apply max_lt
  · unfold test
    split
    · simp; linarith
    · rename_i n
      have p : 0 < Y R 0 := by unfold Y; linarith [hR.lt_of_ne (Ne.symm n)]
      simp
      nlinarith
  · simp [G,D,rate]; linarith

lemma finish (hh : 0 < h) (hR : 1 ≤ R) : 0 < boundary h R 2 := by
  obtain ⟨w,p,q⟩ := scaled hh hR (show (0:ℝ) < 2 by norm_num)
  apply lt_of_lt_of_le _ (le_max_left _ _)
  rw [q]
  apply mul_pos p
  have l : 0 < B h (rate h 2) 2 2 := by
    unfold B; ring_nf; linarith
  rcases (yge hR (show (0:ℝ) ≤ 2 by norm_num)).eq_or_lt with e|e
  · rwa [← e]
  · exact l.trans (stepB h (rateSpec hh (by norm_num : (0:ℝ)<2)).1
      (by norm_num) le_rfl e.le e)

theorem design (hh : 0 < h) (hR : 1 ≤ R) :
    ∃ x ∈ Ioo (0:ℝ) 2, Rule h R (rate h x) x (Y R x) := by
  have a := start hh hR
  have b := finish hh hR
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    (boundaryCont h R) (show (0:ℝ) ∈ Icc (boundary h R 0) (boundary h R 2) from ⟨a.le,b.le⟩)
  have px := hx.1.lt_of_ne (by intro t; rw [← t] at e; linarith)
  have qx := hx.2.lt_of_ne (by intro t; rw [t] at e; linarith)
  obtain ⟨w,p,q⟩ := scaled hh hR px
  obtain ⟨r,_,f⟩ := rateSpec hh px
  unfold boundary at e
  rw [q] at e
  have l := max_le_iff.mp e.le
  refine ⟨x,⟨px,qx⟩,r,px,yge hR px.le,by unfold D Y;ring,f,
    nonpos_of_mul_nonpos_right l.1 p,neg_nonpos.mp l.2,?_⟩
  rcases le_max_iff.mp e.ge with t|t
  · exact Or.inl ((mul_eq_zero.mp (le_antisymm l.1 t)).resolve_left p.ne')
  · exact Or.inr (by linarith [l.2])

theorem optimal {H : ℝ} (hh : 0 < h) (hl : h ≤ H) (hR : 1 ≤ R) :
    ∃ x ∈ Ioo (0:ℝ) 2, Rule h R (rate h x) x (Y R x) ∧
      Best h H R (D (rate h x) x) (rate h x) := by
  obtain ⟨x,l,p⟩ := design hh hR
  exact ⟨x,l,p,p.best hh hl hR⟩

end Link
end

noncomputable section
namespace Link
/-! ## Collision tests -/

variable {h R r x y b t : ℝ}

def C (h r x : ℝ) := (1+h)*x-r^2*(1+x)^2*(x+4)

lemma pairC (hr : 0 < r) (p : Pair h (D r x) r b t) :
    V h b t*x = C h r x := by
  have q : b = r*(1+x) := by have := p.sum; unfold D at this; linarith
  have g := p.gap
  rw [q] at g
  have e : t*x = 4*r*(1+x) := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination g
  rw [q]
  unfold V C
  linear_combination -r*(1+x)*e

theorem Rule.collision (p : Rule h R r x y) (hh : 0 < h) :
    Double h (D r x) ↔ C h r x = 0 := by
  obtain ⟨b,t,a⟩ := tight hh p.pos (above p.pos p.left) p.level
  rw [a.double hh,← pairC p.pos a,mul_eq_zero,or_iff_left p.left.ne']

lemma diag (hx : 0 < x) (e : C h r x = 0) :
    B h r x x*x^3 = r^2*(1+x)^2*(x*(x+2)^2-8) := by
  unfold C at e
  calc
    _ = (1+h)*x^3 + 4*r^2*(1+x)^2*(x-2) := by unfold B; field_simp; ring
    _ = _ := by linear_combination x^2*e

def Critical (h : ℝ) := ∃ x : ℝ, 0 < x ∧ x*(x+2)^2=8 ∧
  h^2*(1+x)*(x+4)^2=4*(1+h)^2*(x+2)^2

lemma elimC (hr : 0 < r) (hx : 0 < x) (e : C h r x = 0) :
    F h (D r x) r = h^2 ↔ h^2*(1+x)*(x+4)^2=4*(1+h)^2*(x+2)^2 := by
  have u : 1+h = r^2*(1+x)^2*(x+4)/x := by
    rw [eq_div_iff hx.ne']; exact sub_eq_zero.mp e
  have v : F h (D r x) r * ((1+x)*(x+4)^2) = 4*(1+h)^2*(x+2)^2 := by
    unfold F D
    rw [u,show r*(x+2)-2*r=r*x by ring]
    field_simp
    ring
  rw [← v, mul_assoc (h^2), mul_left_inj' (show (1+x)*(x+4)^2 ≠ 0 by positivity)]
  exact eq_comm

lemma positiveG (hh : 0 < h) (hr : 0 < r) (hx : 0 < x)
    (f : F h (D r x) r = h^2) (e : C h r x = 0) : 0 < G h (D r x) r := by
  obtain ⟨b,t,p⟩ := tight hh hr (above hr hx) f
  have v := (mul_eq_zero.mp ((pairC hr p).trans e)).resolve_right hx.ne'
  have a := p.up hh
  have b0 := sub_pos.mpr p.hab
  rw [p.real,v]
  positivity

theorem nominal (hh : 0 < h) (p : Rule h 1 r x x) :
    Double h (D r x) ↔ Critical h := by
  constructor
  · intro l
    have e := (p.collision hh).mp l
    have q := p.active.resolve_right (positiveG hh p.pos p.left p.level e).ne'
    have d := diag p.left e
    rw [q,zero_mul] at d
    have := p.left
    have := p.pos
    exact ⟨x,p.left,sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left
      (by positivity)),(elimC p.pos p.left e).mp p.level⟩
  · rintro ⟨z,hz,eq,k⟩
    let u := Real.sqrt ((1+h)*z/((1+z)^2*(z+4)))
    have pu : 0 < u := by unfold u; positivity
    have e : C h u z = 0 := by
      unfold C u
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have f := (elimC pu hz e).mpr k
    have a : B h u z z = 0 := by
      have q := diag hz e
      rw [eq,sub_self,mul_zero] at q
      exact (mul_eq_zero.mp q).resolve_right (by positivity)
    have w : Rule h 1 u z z := ⟨pu,hz,le_rfl,one_mul _,f,a.le,
      (positiveG hh pu hz f e).le,Or.inl a⟩
    have m := w.best hh le_rfl le_rfl
    have n := p.best hh le_rfl le_rfl
    have l : D r x = D u z := by
      rcases le_total r u with q|q
      · exact (n.2.2.2 _ _ m.1.le q m.2.2.1).1.symm
      · exact (m.2.2.2 _ _ n.1.le q n.2.2.1).1
    rw [l]
    exact (w.collision hh).mpr e

theorem solve (hh : 0 < h) :
    ∃ x ∈ Set.Ioo (0:ℝ) 2, Rule h 1 (rate h x) x x ∧
      Best h h 1 (D (rate h x) x) (rate h x) ∧
      (Double h (D (rate h x) x) ↔ Critical h) := by
  obtain ⟨x,l,p⟩ := design hh le_rfl
  rw [show Y 1 x=x by unfold Y;ring] at p
  exact ⟨x,l,p,p.best hh le_rfl le_rfl,nominal hh p⟩

lemma cubic_unique {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (a : u*(u+2)^2 = 8) (b : v*(v+2)^2 = 8) : u = v := by
  have m : ∀ x y : ℝ, 0 < x → x < y → x*(x+2)^2 < y*(y+2)^2 := by
    intro x y hx l
    have := hx.trans l
    gcongr
  rcases lt_trichotomy u v with l|l|l
  · linarith [m u v hu l]
  · exact l
  · linarith [m v u hv l]

lemma critical_unique {l : ℝ} (hh : 0 < h) (hl : 0 < l)
    (a : Critical h) (b : Critical l) : h = l := by
  obtain ⟨x,p,e,f⟩ := a
  obtain ⟨z,t,q,g⟩ := b
  have s := cubic_unique p t e q
  subst z
  have d : (h-l)*(h*(1+l)+l*(1+h))*((1+x)*(x+4)^2) = 0 := by
    linear_combination (1+l)^2*f - (1+h)^2*g
  have w : 0 < h*(1+l)+l*(1+h) := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_right
    (by positivity))).resolve_right w.ne')

theorem one_critical : ∃! h : ℝ, 0 < h ∧ Critical h := by
  obtain ⟨x,p,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn (fun x : ℝ => x*(x+2)^2) (Set.Icc 0 2) by fun_prop)
    (show (8:ℝ) ∈ Set.Icc ((0:ℝ)*(0+2)^2) (2*(2+2)^2) by constructor <;> norm_num)
  change x*(x+2)^2 = 8 at e
  have px := p.1.lt_of_ne (by intro s; rw [← s] at e; norm_num at e)
  let t := Real.sqrt ((1+x)*(x+4)^2)
  have u : t^2 = (1+x)*(x+4)^2 := Real.sq_sqrt (by positivity)
  have v : 2*(x+2) < t := by
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith only [u,ht,px,show 0 < x^3+5*x^2+8*x by positivity,
      show 0 < t+2*(x+2) by positivity]
  let a := 2*(x+2)/(t-2*(x+2))
  have m := sub_pos.mpr v
  have pa : 0 < a := by unfold a; positivity
  have q : Critical a := by
    refine ⟨x,px,e,?_⟩
    rw [mul_assoc (a^2),← u]
    unfold a
    field_simp
    ring
  exact ⟨a,⟨pa,q⟩,fun _ l => critical_unique l.1 pa l.2 q⟩

theorem Rule.right_collision (p : Rule h R r x y) (hh : 0 < h) :
    Double h (D r y) ↔ B h r x y = 0 ∧ C h r y = 0 := by
  have hr := p.pos
  have hy := p.left.trans_le p.ord
  have dy := above hr hy
  have l : B h r x y = 0 → F h (D r y) r = h^2 := by
    intro e
    have q := diff h hr p.left hy
    rw [e,mul_zero] at q
    exact (sub_eq_zero.mp q).trans p.level
  have m : B h r x y = 0 → (Double h (D r y) ↔ C h r y = 0) := by
    intro e
    obtain ⟨b,t,a⟩ := tight hh hr dy (l e)
    rw [a.double hh,← pairC hr a,mul_eq_zero,or_iff_left hy.ne']
  constructor
  · intro q
    have e : B h r x y = 0 := by
      rcases p.active with e|e
      · exact e
      obtain ⟨a,b,t,w⟩ := factor hh (show 0 < D r y by linarith)
      have hba : r < b := by linarith [w.sum,w.hab]
      have s := sub_pos.mpr hba
      have u := w.up hh
      rw [w.real,(w.double hh).mp q] at e
      exfalso
      exact (ne_of_gt (show 0 < ((a-r)^2+U h a t)*((b-r)^2+0) by positivity)) e
    exact ⟨e,(m e).mp q⟩
  · rintro ⟨e,c⟩
    exact (m e).mpr c

#print axioms Rule.right_collision
theorem subordinate {c : ℝ} (hh : 0 < h) (hc : 0 < c) {z : ℂ}
    (e : P h c z = 0) (d : DP h c z = 0) :
    z.im = 0 ∧ ∃ w : ℂ, P h c w = 0 ∧ z.re < w.re := by
  obtain ⟨a,b,t,p⟩ := factor hh hc
  have v := (p.double hh).mp ⟨z,e,d⟩
  have u := p.up hh
  have q : z+(b:ℂ) = 0 := by
    rw [p.fac,mul_eq_zero] at e
    rcases e with l|l
    · rw [p.dfac,l,mul_zero,add_zero] at d
      obtain ⟨_,i⟩ := axis u l
      have n : z+(a:ℂ) ≠ 0 := fun g => i (by simpa using congrArg Complex.im g)
      have g := (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) n)
      simpa [Q,v] using g
    · simpa [Q,v] using l
  rw [eq_neg_of_add_eq_zero_left q]
  refine ⟨by simp,⟨-a,Real.sqrt (U h a t)⟩,by rw [p.fac,vertex u.le,zero_mul],?_⟩
  simpa using p.hab

#print axioms subordinate
#print axioms one_critical
#print axioms region
#print axioms Rule.best
#print axioms solve
#print axioms optimal
#print axioms corners
#print axioms Rule.collision
end Link
end
