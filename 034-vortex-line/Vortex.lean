import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace LineVortex
open Set

def D (x : ℝ) := 1 + 14*x + x^2
def E (x : ℝ) := 4*(1+x)^2 / D x
def O (x : ℝ) := 3*E x - 3
def Q (x : ℝ) := x*(5-x)/(1-5*x)
def scale (x : ℝ) := D x / ((1-5*x)*(1-x))
def Shape (q x : ℝ) := 0 < x ∧ x < 1/5 ∧ q*(1-5*x) = x*(5-x)
def Balance (q x A : ℝ) := 0 < x ∧ x < 1 ∧ 0 < A ∧
  A = 1 + 4*q/(1-x) ∧ A = q/x - 4/(1-x)

variable {x y q p A : ℝ}

lemma dpos (h : 0 ≤ x) : 0 < D x := by unfold D; positivity

lemma Shape.eqQ (h : Shape q x) : q = Q x := by
  exact (eq_div_iff (show 1-5*x ≠ 0 by linarith [h.2.1])).2 h.2.2

lemma Shape.pos (h : Shape q x) : 0 < q := by
  rw [h.eqQ]
  exact div_pos (mul_pos h.1 (by linarith [h.2.1])) (by linarith [h.2.1])

lemma shapeQ (hx : x ∈ Ioo (0:ℝ) (1/5)) : Shape (Q x) x :=
  ⟨hx.1, hx.2, div_mul_cancel₀ _ (by linarith [hx.2])⟩

lemma shape_ex (hq : 0 < q) : ∃ x, Shape q x := by
  let F := fun x : ℝ => x*(5-x) - q*(1-5*x)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/5 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (F 0) (F (1/5)) by
      unfold F; constructor <;> linarith)
  change x*(5-x) - q*(1-5*x) = 0 at he
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, by linarith⟩
  · intro e; rw [← e] at he; linarith
  · intro e; rw [e] at he; linarith

lemma shape_order (hp : Shape p x) (hq : Shape q y) (hlt : x < y) : p < q := by
  rw [hp.eqQ, hq.eqQ]
  apply (div_lt_div_iff₀ (by linarith [hp.2.1] : 0 < 1-5*x)
    (by linarith [hq.2.1] : 0 < 1-5*y)).2
  linarith only [mul_pos (sub_pos.mpr hlt)
    (show 0 < 5-x-y+5*x*y by nlinarith [hp.2.1,hq.2.1,mul_pos hp.1 hq.1])]

lemma shape_unique (h : Shape q x) (k : Shape q y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact (lt_irrefl q (shape_order h k l)).elim
  · exact l
  · exact (lt_irrefl q (shape_order k h l)).elim

def X (q : ℝ) := if h : 0 < q then (shape_ex h).choose else 0

lemma spec (h : 0 < q) : Shape q (X q) := by
  rw [X, dif_pos h]; exact (shape_ex h).choose_spec

lemma xmono (hp : 0 < p) (h : p < q) : X p < X q := by
  have a := spec hp
  have b := spec (hp.trans h)
  rcases lt_trichotomy (X p) (X q) with l | l | l
  · exact l
  · exact (ne_of_lt h (a.eqQ.trans ((congrArg Q l).trans b.eqQ.symm))).elim
  · exact (not_lt_of_ge h.le (shape_order b a l)).elim

lemma equilibrium (hq : 0 < q) :
    Balance q x A ↔ Shape q x ∧ A = scale x := by
  constructor
  · rintro ⟨hx, ht, _, u, v⟩
    have w := u.symm.trans v
    have h1 : 0 < 1-x := by linarith
    field_simp at w
    have eq : q*(1-5*x) = x*(5-x) := by
      apply mul_right_cancel₀ h1.ne'
      linarith only [w]
    have h5 : 0 < 1-5*x := pos_of_mul_pos_right
      (eq.symm ▸ mul_pos hx (show 0 < 5-x by linarith) : 0 < q*(1-5*x)) hq.le
    have s : Shape q x := ⟨hx, by linarith, eq⟩
    refine ⟨s, ?_⟩
    rw [u, s.eqQ]; unfold Q scale D; field_simp; ring
  · rintro ⟨s, rfl⟩
    have h := s.1
    have h1 : 0 < 1-x := by linarith [s.2.1]
    have h5 : 0 < 1-5*x := by linarith [s.2.1]
    refine ⟨h, by linarith, div_pos (dpos h.le) (mul_pos h5 h1), ?_, ?_⟩ <;>
      rw [s.eqQ] <;> unfold scale D Q <;> field_simp <;> ring

theorem unique_balance (hq : 0 < q) :
    Balance q x A ↔ x = X q ∧ A = scale (X q) := by
  rw [equilibrium hq]
  constructor
  · rintro ⟨h, rfl⟩
    rw [shape_unique h (spec hq)]; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl', h⟩
    rw [rfl']; exact ⟨spec hq, h⟩

end LineVortex
end


noncomputable section
namespace LineVortex
open Set

def f (u : ℝ) := Real.sqrt (u^2-1)
def slow (x : ℝ) := f (E x)
def fast (x : ℝ) := f (O x)
def gap (x : ℝ) := fast x - slow x

variable {x y u v : ℝ}

lemma fsq (h : 3/2 ≤ u) : (f u)^2 = u^2-1 :=
  Real.sq_sqrt (by nlinarith)

lemma fbounds (h : 3/2 ≤ u) : u < 2*f u ∧ f u < u := by
  have hn : 0 ≤ f u := Real.sqrt_nonneg _
  constructor <;> nlinarith [fsq h]

lemma fpos (h : 3/2 ≤ u) : 0 < f u := by linarith [(fbounds h).1]

lemma slopes (h : 3/2 ≤ u) (k : u < v) :
    v-u < f v - f u ∧ f v - f u < 2*(v-u) := by
  have t := h.trans k.le
  have hp := add_pos (fpos t) (fpos h)
  obtain ⟨a,b⟩ := fbounds h
  obtain ⟨c,d⟩ := fbounds t
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [fsq t, fsq h, mul_lt_mul_of_pos_left (add_lt_add d b) (sub_pos.mpr k)]
  · apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [fsq t, fsq h, mul_lt_mul_of_pos_left (add_lt_add c a) (sub_pos.mpr k)]

abbrev I := Icc (0:ℝ) (1/5)

lemma Ez : E 0 = 4 := by norm_num [E,D]
lemma Et : E (1/5) = 3/2 := by norm_num [E,D]

lemma antiE : StrictAntiOn E I := by
  intro x hx y hy h
  unfold E
  apply (div_lt_div_iff₀ (dpos hy.1) (dpos hx.1)).2
  unfold D
  have ha : 0 < 1-x*y := by
    nlinarith [mul_le_mul hx.2 hy.2 hy.1 (by norm_num)]
  linarith only [mul_pos (sub_pos.mpr h) ha]

lemma bounds (h : x ∈ I) : 3/2 ≤ E x ∧ E x ≤ O x := by
  have a : 3/2 ≤ E x := by
    rw [← Et]
    exact antiE.antitoneOn h (right_mem_Icc.mpr (by norm_num)) h.2
  exact ⟨a, by unfold O; linarith⟩

lemma strict_rates : StrictAntiOn slow I ∧ StrictAntiOn fast I ∧ StrictAntiOn gap I := by
  have key : ∀ {x y}, x ∈ I → y ∈ I → x < y →
      slow y < slow x ∧ fast y < fast x ∧ gap y < gap x := by
    intro x y hx hy h
    have e := antiE hx hy h
    have o : O y < O x := by unfold O; linarith
    have b := bounds hy
    have s := slopes b.1 e
    have l := slopes (b.1.trans b.2) o
    unfold gap slow fast
    unfold O at *
    refine ⟨?_,?_,?_⟩ <;> linarith [s.1,s.2,l.1]
  exact ⟨fun _ a _ b c => (key a b c).1, fun _ a _ b c => (key a b c).2.1,
    fun _ a _ b c => (key a b c).2.2⟩

lemma contE : ContinuousOn E I := by
  unfold E
  apply ContinuousOn.div (by fun_prop) (by unfold D; fun_prop)
  exact fun _ h => (dpos h.1).ne'

lemma cont_rates : ContinuousOn slow I ∧ ContinuousOn fast I ∧ ContinuousOn gap I := by
  have a : ContinuousOn slow I := ((contE.pow 2).sub continuousOn_const).sqrt
  have b : ContinuousOn fast I :=
    ((((continuousOn_const.mul contE).sub continuousOn_const).pow 2).sub continuousOn_const).sqrt
  exact ⟨a,b,b.sub a⟩

lemma extremal {g : ℝ → ℝ} (ha : StrictAntiOn g I) (hc : ContinuousOn g I) :
    StrictAntiOn (g ∘ X) (Ioi 0) ∧ (g ∘ X) '' Ioi 0 = Ioo (g (1/5)) (g 0) := by
  have inI : ∀ {q}, 0 < q → X q ∈ I :=
    fun h => ⟨(spec h).1.le, (spec h).2.1.le⟩
  refine ⟨fun _ a _ b c => ha (inI a) (inI b) (xmono a c), ?_⟩
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨ha (inI hq) (right_mem_Icc.mpr (by norm_num)) (spec hq).2.1,
      ha (left_mem_Icc.mpr (by norm_num)) (inI hq) (spec hq).1⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/5 by norm_num) hc
      (show z ∈ Icc (g (1/5)) (g 0) from ⟨hz.1.le,hz.2.le⟩)
    have h : x ∈ Ioo (0:ℝ) (1/5) := by
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩
      · intro e; exact hz.2.ne (congrArg g e.symm)
      · intro e; exact hz.1.ne (congrArg g e.symm)
    exact ⟨Q x, (shapeQ h).pos, congrArg g (shape_unique (spec (shapeQ h).pos) (shapeQ h))⟩

def RangeLaw (g : ℝ → ℝ) (lo hi : ℝ) :=
  StrictAntiOn (g ∘ X) (Ioi 0) ∧ (g ∘ X) '' Ioi 0 = Ioo lo hi

theorem extrema :
    RangeLaw slow (Real.sqrt 5/2) (Real.sqrt 15) ∧
    RangeLaw fast (Real.sqrt 5/2) (4*Real.sqrt 5) ∧
    RangeLaw gap 0 (4*Real.sqrt 5-Real.sqrt 15) := by
  have h : f (3/2) = Real.sqrt 5/2 := by
    have a := fpos (show (3:ℝ)/2 ≤ 3/2 by norm_num)
    nlinarith [fsq (show (3:ℝ)/2 ≤ 3/2 by norm_num), Real.sqrt_nonneg 5,
      Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have k : f 9 = 4*Real.sqrt 5 := by
    have a := fpos (show (3:ℝ)/2 ≤ 9 by norm_num)
    nlinarith [fsq (show (3:ℝ)/2 ≤ 9 by norm_num), Real.sqrt_nonneg 5,
      Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have a : slow (1/5) = Real.sqrt 5/2 := by rw [slow,Et,h]
  have b : fast (1/5) = Real.sqrt 5/2 := by
    rw [fast,O,Et,show (3:ℝ)*(3/2)-3=3/2 by norm_num,h]
  have c : slow 0 = Real.sqrt 15 := by rw [slow,Ez,f]; norm_num
  have d : fast 0 = 4*Real.sqrt 5 := by rw [fast,O,Ez,show (3:ℝ)*4-3=9 by norm_num,k]
  have e : gap (1/5) = 0 := by rw [gap,a,b,sub_self]
  have g : gap 0 = 4*Real.sqrt 5-Real.sqrt 15 := by rw [gap,c,d]
  obtain ⟨s,t,u⟩ := strict_rates
  obtain ⟨cs,ct,cu⟩ := cont_rates
  exact ⟨by simpa only [RangeLaw,a,c] using extremal s cs,
    by simpa only [RangeLaw,b,d] using extremal t ct,
    by simpa only [RangeLaw,e,g] using extremal u cu⟩

end LineVortex
end


noncomputable section
namespace LineVortex

/- Positive outer/inner coordinates in the even and odd subspaces.
   A = 2 a², x = r², where r = b/a. -/
def C (A x : ℝ) := 4*(1+x)/(A*(1-x)^2)
def K (A x : ℝ) := 8/(A*(1-x)^2)

variable {q x A r : ℝ}

theorem distances (ha : 0 < A) (hr : 0 < r) (ht : r < 1) :
    C A (r^2) = 2/(A*(1-r)^2) + 2/(A*(1+r)^2) ∧
    r*K A (r^2) = 2/(A*(1-r)^2) - 2/(A*(1+r)^2) := by
  have hm : 0 < 1-r := by linarith
  have hp : 0 < 1+r := by linarith
  unfold C K
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  constructor <;> field_simp <;> ring

lemma coeffs (hq : 0 < q) (b : Balance q x A) :
    (1+q)*C A x = E x ∧ C A x + q/(x*A) + q*x*K A x = O x ∧
    K A x + q*C A x + 1/A = O x := by
  have s := ((equilibrium hq).mp b).1
  have a := ((equilibrium hq).mp b).2
  have hx := s.1
  have h5 : 0 < 1-5*x := by linarith [s.2.1]
  have h1 : 0 < 1-x := by linarith
  have hd := dpos hx.le
  rw [a, s.eqQ]
  unfold O E C K scale Q
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp only [D] <;> ring

abbrev Pair := ℝ × ℝ
abbrev Four := Pair × Pair

def L (q A r : ℝ) (w : Four) : Four :=
  let x := r^2
  let c := C A x
  let h := r*K A x
  ((q*c*(w.1.1-w.1.2), c*(w.1.2-w.1.1)),
   ((q*c+1/A)*w.2.1-q*h*w.2.2, (c+q/(x*A))*w.2.2-h*w.2.1))

def project (r : ℝ) (w : Four) : Pair :=
  (w.1.1-w.1.2, w.2.2-r*w.2.1)

theorem onto (r : ℝ) : Function.Surjective (project r) := by
  intro w
  exact ⟨((w.1,0),(0,w.2)), by simp [project]⟩

theorem kernel (r : ℝ) (w : Four) :
    project r w = (0,0) ↔ w.1.1 = w.1.2 ∧ w.2.2 = r*w.2.1 := by
  simp [project, sub_eq_zero]

theorem diagonal (hq : 0 < q) (b : Balance q (r^2) A) (w : Four) :
    project r (L q A r w) =
      (E (r^2)*(project r w).1, O (r^2)*(project r w).2) := by
  obtain ⟨a,c,d⟩ := coeffs hq b
  apply Prod.ext
  · simp only [project,L]
    rw [← a]; ring
  · simp only [project,L]
    linarith only [congrArg (fun z : ℝ => z*w.2.2) c,
      congrArg (fun z : ℝ => z*r*w.2.1) d]

/- Equations on the quotient for horizontal and vertical perturbations. -/
def Mode (m t u v : ℝ) : Prop := t*u = (1-m)*v ∧ t*v = -(1+m)*u

def Growth (q A r t : ℝ) : Prop :=
  0 < t ∧ ∃ u v : Four, (project r u ≠ (0,0) ∨ project r v ≠ (0,0)) ∧
    t*(project r u).1 = (project r v).1 - (project r (L q A r v)).1 ∧
    t*(project r u).2 = (project r v).2 - (project r (L q A r v)).2 ∧
    t*(project r v).1 = -(project r u).1 - (project r (L q A r u)).1 ∧
    t*(project r v).2 = -(project r u).2 - (project r (L q A r u)).2

lemma mode_root {m t u v : ℝ} (hm : 3/2 ≤ m) (ht : 0 < t)
    (h : Mode m t u v) (nz : u ≠ 0 ∨ v ≠ 0) : t = f m := by
  obtain ⟨a,b⟩ := h
  have hu : u ≠ 0 := by
    intro e
    rw [e, mul_zero] at b
    exact (nz.resolve_left (not_not.mpr e)) ((mul_eq_zero.mp b).resolve_left ht.ne')
  have eq : t^2 = m^2-1 := by
    apply mul_right_cancel₀ hu
    linarith only [congrArg (fun z : ℝ => t*z) a, congrArg (fun z : ℝ => (1-m)*z) b]
  nlinarith [fsq hm, fpos hm]

theorem growth_iff (hq : 0 < q) (b : Balance q (r^2) A) (t : ℝ) :
    Growth q A r t ↔ t = slow (X q) ∨ t = fast (X q) := by
  rw [← ((unique_balance hq).mp b).1]
  have s := ((equilibrium hq).mp b).1
  have e := bounds (x := r^2) ⟨s.1.le,s.2.1.le⟩
  have o := e.1.trans e.2
  constructor
  · rintro ⟨ht,u,v,nz,a,c,d,g⟩
    simp only [diagonal hq b] at a c d g
    have me : Mode (E (r^2)) t (project r u).1 (project r v).1 :=
      ⟨by simpa only [sub_mul,one_mul] using a, by simp only [neg_mul,add_mul,one_mul]; linarith only [d]⟩
    have mo : Mode (O (r^2)) t (project r u).2 (project r v).2 :=
      ⟨by simpa only [sub_mul,one_mul] using c, by simp only [neg_mul,add_mul,one_mul]; linarith only [g]⟩
    by_cases h : (project r u).1 ≠ 0 ∨ (project r v).1 ≠ 0
    · exact Or.inl (mode_root e.1 ht me h)
    right
    apply mode_root o ht mo
    by_contra k
    push_neg at h k
    exact nz.elim (fun n => n (Prod.ext h.1 k.1)) (fun n => n (Prod.ext h.2 k.2))
  · rintro (rfl | rfl)
    · have ht := fpos e.1
      obtain ⟨u,hu⟩ := onto r (f (E (r^2)),0)
      obtain ⟨v,hv⟩ := onto r (-(1+E (r^2)),0)
      refine ⟨ht,u,v,Or.inl ?_,?_⟩
      · rw [hu]; exact fun k => ht.ne' (congrArg Prod.fst k)
      · simp only [diagonal hq b,hu,hv,slow]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith [fsq e.1]
    · have ht := fpos o
      obtain ⟨u,hu⟩ := onto r (0,f (O (r^2)))
      obtain ⟨v,hv⟩ := onto r (0,-(1+O (r^2)))
      refine ⟨ht,u,v,Or.inl ?_,?_⟩
      · rw [hu]; exact fun k => ht.ne' (congrArg Prod.snd k)
      · simp only [diagonal hq b,hu,hv,fast]
        refine ⟨?_,?_,?_,?_⟩ <;> linarith [fsq o]

end LineVortex
end


noncomputable section
namespace LineVortex
open Filter Set Topology

theorem X_top : Tendsto X atTop (𝓝 (1/5)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : 0 < a
    · have s := shapeQ (x := a) ⟨h,ha⟩
      filter_upwards [eventually_gt_atTop (Q a)] with q hq
      rw [shape_unique s (spec s.pos)]
      exact xmono s.pos hq
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
      exact (not_lt.mp h).trans_lt (spec hq).1
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact (spec hq).2.1.trans ha

theorem X_zero : Tendsto X (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ha.trans (spec hq).1
  · intro a ha
    by_cases h : a < 1/5
    · have s := shapeQ (x := a) ⟨ha,h⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds s.pos)] with q hq hlt
      rw [shape_unique s (spec s.pos)]
      exact xmono hq hlt
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (spec hq).2.1.trans_le (not_lt.mp h)

def W (x : ℝ) := x*(5-x)^2 / D x * ((O x + E x)/(fast x + slow x))

lemma gap_identity {q x : ℝ} (h : Shape q x) : q * gap x = W x := by
  have b := bounds (x := x) ⟨h.1.le,h.2.1.le⟩
  have hs : 0 < fast x + slow x := add_pos (fpos (b.1.trans b.2)) (fpos b.1)
  have a : gap x * (fast x + slow x) = (O x-E x)*(O x+E x) := by
    unfold gap fast slow
    linarith only [fsq b.1, fsq (b.1.trans b.2)]
  have c : q*(O x-E x) = x*(5-x)^2/D x := by
    have d := dpos h.1.le
    unfold O E
    field_simp
    unfold D
    linarith only [congrArg (fun z : ℝ => z*(5-x)) h.2.2]
  unfold W
  rw [← c, ← mul_div_assoc, eq_div_iff hs.ne', mul_assoc, a]
  ring

theorem coalescence :
    Tendsto (fun q => q * gap (X q)) atTop (𝓝 (18/(5*Real.sqrt 5))) := by
  have h : f (3/2) = Real.sqrt 5/2 := by
    have a := fpos (show (3:ℝ)/2 ≤ 3/2 by norm_num)
    nlinarith [fsq (show (3:ℝ)/2 ≤ 3/2 by norm_num), Real.sqrt_nonneg 5,
      Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have o : O (1/5) = 3/2 := by rw [O,Et]; norm_num
  have s : 0 < fast (1/5) + slow (1/5) := by
    rw [fast,slow,o,Et,h]; positivity
  have c : ContinuousAt W (1/5) := by
    have hd := (dpos (show (0:ℝ) ≤ 1/5 by norm_num)).ne'
    have ce : ContinuousAt E (1/5) := by
      unfold E; exact ContinuousAt.div (by fun_prop) (by unfold D; fun_prop) hd
    have co : ContinuousAt O (1/5) := (continuousAt_const.mul ce).sub continuousAt_const
    have cf : Continuous f := by unfold f; fun_prop
    apply ContinuousAt.mul
    · exact ContinuousAt.div (by fun_prop) (by unfold D; fun_prop) hd
    · exact (co.add ce).div ((cf.continuousAt.comp co).add (cf.continuousAt.comp ce)) s.ne'
  have w : W (1/5) = 18/(5*Real.sqrt 5) := by
    rw [W,fast,slow,o,Et,h]
    unfold D
    have hp : 0 < Real.sqrt 5 := by positivity
    field_simp
    ring
  rw [← w]
  apply (c.tendsto.comp X_top).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (gap_identity (spec hq)).symm

end LineVortex
end

open LineVortex
#print axioms unique_balance
#print axioms distances
#print axioms diagonal
#print axioms kernel
#print axioms onto
#print axioms growth_iff
#print axioms extrema
#print axioms X_zero
#print axioms X_top
#print axioms coalescence
namespace LineVortex
noncomputable section

/- The two rows on the positive half-line, in units of the outer radius. -/
def ForceBalance (q A r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < A ∧
  A = 1 + 2*q/(1-r) + 2*q/(1+r) ∧
  A*r = q/r + 2/(r-1) + 2/(r+1)

theorem force_iff {q A r : ℝ} :
    ForceBalance q A r ↔ 0 < r ∧ Balance q (r^2) A := by
  have aux (hr : 0 < r) (ht : r < 1) :
      1+2*q/(1-r)+2*q/(1+r) = 1+4*q/(1-r^2) ∧
      q/r+2/(r-1)+2/(r+1) = (q/r^2-4/(1-r^2))*r := by
    have a : 0 < 1-r := by linarith
    have b : r-1 ≠ 0 := by linarith
    rw [show 1-r^2 = (1-r)*(1+r) by ring]
    constructor <;> field_simp <;> ring
  constructor
  · rintro ⟨hr,ht,hA,h,k⟩
    obtain ⟨u,v⟩ := aux hr ht
    exact ⟨hr,by positivity,by nlinarith,hA,h.trans u,mul_right_cancel₀ hr.ne' (k.trans v)⟩
  · rintro ⟨hr,_,hs,hA,h,k⟩
    have ht : r < 1 := by nlinarith
    obtain ⟨u,v⟩ := aux hr ht
    exact ⟨hr,ht,hA,h.trans u.symm,by rw [v,k]⟩

theorem physical_rates {q : ℝ} (hq : 0 < q) :
    (∃ r A, ForceBalance q A r) ∧
    slow (X q) < fast (X q) ∧
    ∀ r A, ForceBalance q A r → ∀ t,
      Growth q A r t ↔ t = slow (X q) ∨ t = fast (X q) := by
  have h := spec hq
  refine ⟨?_,?_,fun r A hb => growth_iff hq (force_iff.mp hb).2⟩
  · refine ⟨Real.sqrt (X q),scale (X q),force_iff.mpr ⟨Real.sqrt_pos.2 h.1,?_⟩⟩
    rw [Real.sq_sqrt h.1.le]
    exact (unique_balance hq).mpr ⟨rfl,rfl⟩
  · have hg : gap (X q) ∈ Set.Ioo 0 (4*Real.sqrt 5-Real.sqrt 15) := by
      rw [← extrema.2.2.2]
      exact ⟨q,hq,rfl⟩
    exact sub_pos.mp hg.1

end
end LineVortex
#print axioms LineVortex.physical_rates
#print axioms LineVortex.force_iff
namespace LineVortex
noncomputable section

/- The entries are ordered +a,+b,-a,-b, grouped into two pairs. -/
def assemble (w : Four) : Four :=
  ((w.1.1+w.2.1,w.1.2+w.2.2),(w.1.1-w.2.1,w.1.2-w.2.2))

def splitParity (u : Four) : Four :=
  (((u.1.1+u.2.1)/2,(u.1.2+u.2.2)/2),((u.1.1-u.2.1)/2,(u.1.2-u.2.2)/2))

theorem coordinates : Function.LeftInverse splitParity assemble ∧
    Function.RightInverse splitParity assemble := by
  constructor <;> intro w <;> apply Prod.ext <;> apply Prod.ext <;>
    simp only [assemble,splitParity] <;> ring

def rows (q A r : ℝ) (u v : Pair) : Pair :=
  let n := 2/(A*(1-r)^2)
  let m := 2/(A*(1+r)^2)
  (q*n*(u.1-u.2)+q*m*(u.1-v.2)+(1/A)*(u.1-v.1)/2,
   n*(u.2-u.1)+m*(u.2-v.1)+(q/(r^2*A))*(u.2-v.2)/2)

def fullL (q A r : ℝ) (u : Four) : Four :=
  (rows q A r u.1 u.2, rows q A r u.2 u.1)

theorem parity {q A r : ℝ} (h : ForceBalance q A r) (w : Four) :
    fullL q A r (assemble w) = assemble (L q A r w) := by
  obtain ⟨c,k⟩ := distances h.2.2.1 h.1 h.2.1
  simp only [fullL,rows,assemble,L,c,k,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ring

end
end LineVortex
#print axioms LineVortex.coordinates
#print axioms LineVortex.parity
namespace LineVortex
noncomputable section
open Filter Topology

def block (m : ℝ) (w : Pair) : Pair := ((1-m)*w.2,-(1+m)*w.1)
def reduced (x : ℝ) (w : Four) : Four :=
  (block (E x) w.1,block (O x) w.2)

theorem endpoint_square (w : Four) :
    reduced (1/5) (reduced (1/5) w) =
      (((5/4)*w.1.1,(5/4)*w.1.2),((5/4)*w.2.1,(5/4)*w.2.2)) := by
  simp only [reduced,block,O,Et,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> ring

lemma at_endpoint {g : ℝ → ℝ} (c : ContinuousOn g I) :
    Tendsto (g ∘ X) (𝓝[>] 0) (𝓝 (g 0)) ∧
    Tendsto (g ∘ X) atTop (𝓝 (g (1/5))) := by
  constructor
  · apply (c 0 (Set.left_mem_Icc.mpr (by norm_num))).tendsto.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within X X_zero
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact ⟨(spec hq).1.le,(spec hq).2.1.le⟩
  · apply (c (1/5) (Set.right_mem_Icc.mpr (by norm_num))).tendsto.comp
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within X X_top
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    exact ⟨(spec hq).1.le,(spec hq).2.1.le⟩

theorem ends :
    (Tendsto (slow ∘ X) (𝓝[>] 0) (𝓝 (slow 0)) ∧
     Tendsto (slow ∘ X) atTop (𝓝 (slow (1/5)))) ∧
    (Tendsto (fast ∘ X) (𝓝[>] 0) (𝓝 (fast 0)) ∧
     Tendsto (fast ∘ X) atTop (𝓝 (fast (1/5)))) ∧
    (Tendsto (gap ∘ X) (𝓝[>] 0) (𝓝 (gap 0)) ∧
     Tendsto (gap ∘ X) atTop (𝓝 (gap (1/5)))) :=
  ⟨at_endpoint cont_rates.1,at_endpoint cont_rates.2.1,at_endpoint cont_rates.2.2⟩

end
end LineVortex
#print axioms LineVortex.endpoint_square
#print axioms LineVortex.ends

namespace LineVortex
noncomputable section

/- Positive exponents of the linearized equations modulo the four trivial
   directions. The arguments of fullL are in physical point order +a,+b,-a,-b. -/
def P (r : ℝ) (w : Four) := project r (splitParity w)

def RawGrowth (q A r t : ℝ) : Prop :=
  0 < t ∧ ∃ u v : Four, (P r u ≠ (0,0) ∨ P r v ≠ (0,0)) ∧
    t*(P r u).1 = (P r v).1 - (P r (fullL q A r v)).1 ∧
    t*(P r u).2 = (P r v).2 - (P r (fullL q A r v)).2 ∧
    t*(P r v).1 = -(P r u).1 - (P r (fullL q A r u)).1 ∧
    t*(P r v).2 = -(P r u).2 - (P r (fullL q A r u)).2

lemma change_basis {q A r t : ℝ} (h : ForceBalance q A r) :
    RawGrowth q A r t ↔ Growth q A r t := by
  have inv : ∀ u, splitParity (assemble u) = u := coordinates.1
  have rev : ∀ u, assemble (splitParity u) = u := coordinates.2
  constructor
  · rintro ⟨ht,u,v,k⟩
    refine ⟨ht,splitParity u,splitParity v,?_⟩
    have row (w : Four) : splitParity (fullL q A r w) = L q A r (splitParity w) := by
      have a := parity h (splitParity w)
      rw [rev] at a
      rw [a,inv]
    simpa only [P,row] using k
  · rintro ⟨ht,u,v,k⟩
    refine ⟨ht,assemble u,assemble v,?_⟩
    simpa only [P,parity h,inv] using k

theorem classification {q : ℝ} (hq : 0 < q) :
    (∃ r A, ForceBalance q A r) ∧
    slow (X q) < fast (X q) ∧
    ∀ r A, ForceBalance q A r → ∀ t,
      RawGrowth q A r t ↔ t = slow (X q) ∨ t = fast (X q) := by
  obtain ⟨ex,lt,eq⟩ := physical_rates hq
  exact ⟨ex,lt,fun r A h t => (change_basis h).trans (eq r A h t)⟩

end
end LineVortex
#print axioms LineVortex.classification
