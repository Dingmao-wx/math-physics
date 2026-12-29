import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Tauto

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 800000

def a : ℝ := (Real.sqrt 7 - 1)/3
def b : ℝ := (1-a)/(1+a)
def f (h : ℝ) := 1/2 - h^2/(2*(2+h))
def A (h : ℝ) := (2+h)/(Real.sqrt (1+h)*h^3)
def L (h k : ℝ) := 2*(f h + f k)-1
def G (h k : ℝ) := h^2+k^2-1-(L h k)^2
def I := Icc a 1
def Q := A a / A 1
def J := Icc (1/Q) Q
variable {h k t u q : ℝ}

theorem aPos : 0 < a := by
  unfold a
  nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]
theorem aLt : a < 1 := by
  unfold a
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]
lemma leftI : a ∈ I := ⟨le_rfl,aLt.le⟩
lemma rightI : (1:ℝ) ∈ I := ⟨aLt.le,le_rfl⟩
lemma ip (hh : h ∈ I) : 0 < h := aPos.trans_le hh.1
lemma bp : 0 < b := div_pos (sub_pos.mpr aLt) (by linarith [aPos])
theorem bvalue : b = 2*Real.sqrt 7 - 5 := by
  rw [b,div_eq_iff (by linarith [aPos] : 1+a ≠ 0)]
  unfold a
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]

lemma fdec (hh : 0 < h) (ht : h ≤ t) : f t ≤ f h := by
  have hp := hh.trans_le ht
  unfold f
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_pos hh hp).le (sub_nonneg.mpr ht)]
lemma Lpos (hh : 0 < h) (hk : 0 < k) (hu : h ≤ 1) (hv : k ≤ 1) : 0 < L h k := by
  unfold L
  linarith [fdec hh hu,fdec hk hv,show f 1 = 1/3 by norm_num [f]]
lemma symmG (h k : ℝ) : G h k = G k h := by unfold G L; ring
lemma ginc (hh : 0 < h) (ht : h < t) (ht' : t ≤ 1) (hk : 0 < k) (hk' : k ≤ 1) :
    G h k < G t k := by
  have p := Lpos (hh.trans ht) hk ht' hk'
  have d : L t k ≤ L h k := by unfold L; linarith [fdec hh ht.le]
  unfold G
  nlinarith [sq_le_sq₀ p.le (p.le.trans d) |>.mpr d]
lemma gend : G a 1 = 0 := by
  have qa : 3*a^2+2*a-2=0 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]
  have e : L a 1 = a := by
    unfold L f
    have := aPos
    field_simp
    nlinarith
  rw [G,e]; ring
lemma glower (hh : 0 < h) (hk : 0 < k) (hu : k ≤ 1) (hg : G h k = 0) : a ≤ h := by
  by_contra! bad
  have s := ginc hh bad aLt.le hk hu
  rcases hu.eq_or_lt with e|e
  · rw [hg,e,gend] at s; exact lt_irrefl _ s
  · have v := ginc hk e le_rfl aPos aLt.le
    rw [symmG k, symmG 1,gend] at v
    linarith

lemma Ap (hh : 0 < h) : 0 < A h := by unfold A; positivity
lemma Adec (hh : 0 < h) (ht : h < t) : A t < A h := by
  have hp := hh.trans ht
  have d : (2+t)*h^3 < (2+h)*t^3 := by
    have c : h^2 < t^2 := by gcongr
    have c' : h^3 < t^3 := by gcongr
    nlinarith [mul_lt_mul_of_pos_left c (mul_pos hh hp)]
  unfold A
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = Real.sqrt (1+h)*((2+t)*h^3) := by ring
    _ < Real.sqrt (1+t)*((2+h)*t^3) := by gcongr
    _ = _ := by ring

-- A compact graph with singleton vertical sections defines a continuous function.
lemma graph {S T : Set ℝ} (hs : IsCompact S) (ht : IsCompact T)
    (F : ℝ × ℝ → ℝ) (hc : ContinuousOn F (S ×ˢ T))
    (hu : ∀ x ∈ S, ∃! y, y ∈ T ∧ F (x,y) = 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g S ∧ ∀ x ∈ S, g x ∈ T ∧ F (x,g x) = 0 := by
  classical
  let g : ℝ → ℝ := fun x => if h : x ∈ S then (hu x h).exists.choose else 0
  have spec (x : ℝ) (hx : x ∈ S) : g x ∈ T ∧ F (x,g x) = 0 := by
    simpa [g,hx] using (hu x hx).exists.choose_spec
  refine ⟨g,continuousOn_iff_isClosed.mpr ?_,spec⟩
  intro C hC
  obtain ⟨U,hU,e⟩ := continuousOn_iff_isClosed.mp hc {0} isClosed_singleton
  have compact : IsCompact (F ⁻¹' {0} ∩ (S ×ˢ T)) := by
    rw [e]; exact (hs.prod ht).inter_left hU
  refine ⟨Prod.fst '' ((F ⁻¹' {0} ∩ (S ×ˢ T)) ∩ Prod.snd ⁻¹' C),
    ((compact.inter_right (hC.preimage continuous_snd)).image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hxg,hx⟩
    exact ⟨⟨(x,g x),⟨⟨(spec x hx).2,hx,(spec x hx).1⟩,hxg⟩,rfl⟩,hx⟩
  · rintro ⟨⟨⟨x,y⟩,⟨⟨he,hm⟩,hc'⟩,rfl⟩,hx⟩
    have ey : g x = y := (hu x hx).unique (spec x hx) ⟨hm.2,he⟩
    exact ⟨show g x ∈ C by rw [ey]; exact hc',hx⟩

lemma contf : ContinuousOn f I := by
  unfold f
  apply continuousOn_const.sub
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have := ip hx
  positivity
lemma contA : ContinuousOn A I := by
  unfold A
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have := ip hx
  positivity
lemma contG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (I ×ˢ I) := by
  have c := contf.comp continuousOn_fst (show MapsTo Prod.fst (I ×ˢ I) I from fun _ z => z.1)
  have d := contf.comp continuousOn_snd (show MapsTo Prod.snd (I ×ˢ I) I from fun _ z => z.2)
  simp only [Function.comp_def] at c d
  unfold G L
  fun_prop
lemma uniqueG (hh : h ∈ I) : ∃! k, k ∈ I ∧ G h k = 0 := by
  have c : ContinuousOn (fun k => G h k) I :=
    contG.comp (continuousOn_const.prodMk continuousOn_id) (fun _ z => ⟨hh,z⟩)
  have e : G h a ≤ 0 := by
    rw [symmG]
    rcases hh.2.eq_or_lt with he|hl
    · rw [he,gend]
    · rw [symmG]
      exact (ginc (ip hh) hl le_rfl aPos aLt.le).le.trans_eq ((symmG 1 a).trans gend)
  have d : 0 ≤ G h 1 := by
    rcases hh.1.eq_or_lt with he|hl
    · rw [← he,gend]
    · exact gend.ge.trans (ginc aPos hl hh.2 one_pos le_rfl).le
  obtain ⟨k,hk,hg⟩ := intermediate_value_Icc aLt.le c (show (0:ℝ) ∈ Icc (G h a) (G h 1) from ⟨e,d⟩)
  change G h k = 0 at hg
  refine ⟨k,⟨hk,hg⟩,?_⟩
  rintro t ⟨ht,hz⟩
  rw [symmG] at hg hz
  rcases lt_trichotomy t k with l|l|l
  · linarith [ginc (ip ht) l hk.2 (ip hh) hh.2]
  · exact l
  · linarith [ginc (ip hk) l ht.2 (ip hh) hh.2]
lemma hasK : ∃ g : ℝ → ℝ, ContinuousOn g I ∧ ∀ h ∈ I, g h ∈ I ∧ G h (g h) = 0 :=
  graph isCompact_Icc isCompact_Icc _ contG (fun _ hx => uniqueG hx)
def K := hasK.choose
lemma contK : ContinuousOn K I := hasK.choose_spec.1
lemma Kspec (hh : h ∈ I) : K h ∈ I ∧ G h (K h) = 0 := hasK.choose_spec.2 h hh
lemma Keq (hh : h ∈ I) (hk : k ∈ I) (hg : G h k = 0) : K h = k :=
  (uniqueG hh).unique (Kspec hh) ⟨hk,hg⟩
lemma Ka : K a = 1 := Keq leftI rightI gend
lemma K1 : K 1 = a := Keq rightI leftI ((symmG 1 a).trans gend)

end Square
end

noncomputable section
open Set
namespace Square
variable {h k t q : ℝ}
lemma Kdec (hh : h ∈ I) (ht : t ∈ I) (l : h < t) : K t < K h := by
  obtain ⟨h1,e1⟩ := Kspec hh
  obtain ⟨h2,e2⟩ := Kspec ht
  have d := ginc (ip hh) l ht.2 (ip h1) h1.2
  by_contra! bad
  rcases bad.eq_or_lt with he|he
  · rw [e1,he,e2] at d
    exact lt_irrefl _ d
  · have r := ginc (ip h1) he h2.2 (ip ht) ht.2
    rw [symmG (K h),symmG (K t)] at r
    linarith
def R (h : ℝ) := A h / A (K h)
lemma Rdec (hh : h ∈ I) (ht : t ∈ I) (l : h < t) : R t < R h := by
  have p := Ap (ip (Kspec hh).1)
  have v := Ap (ip (Kspec ht).1)
  unfold R
  rw [div_lt_div_iff₀ v p]
  exact mul_lt_mul_of_pos_right (Adec (ip hh) l) p |>.trans
    (mul_lt_mul_of_pos_left (Adec (ip (Kspec ht).1) (Kdec hh ht l)) (Ap (ip hh)))
lemma contR : ContinuousOn R I :=
  contA.div (contA.comp contK (fun _ z => (Kspec z).1))
    (fun _ z => (Ap (ip (Kspec z).1)).ne')
lemma Ra : R a = Q := by rw [R,Ka,Q]
lemma R1 : R 1 = 1/Q := by rw [R,K1,Q,one_div,inv_div]
lemma Qp : 0 < Q := div_pos (Ap aPos) (Ap one_pos)
lemma Qord : 1/Q < Q := by rw [← R1,← Ra]; exact Rdec leftI rightI aLt
lemma jl : 1/Q ∈ J := ⟨le_rfl,Qord.le⟩
lemma jr : Q ∈ J := ⟨Qord.le,le_rfl⟩
lemma jp (hq : q ∈ J) : 0 < q := (one_div_pos.mpr Qp).trans_le hq.1
lemma Rmem (hh : h ∈ I) : R h ∈ J := by
  constructor
  · rw [← R1]
    rcases hh.2.eq_or_lt with e|e
    · rw [e]
    · exact (Rdec hh rightI e).le
  · rw [← Ra]
    rcases hh.1.eq_or_lt with e|e
    · rw [e]
    · exact (Rdec leftI hh e).le
lemma Rinj (hh : h ∈ I) (ht : t ∈ I) (e : R h = R t) : h = t := by
  rcases lt_trichotomy h t with l|l|l
  · exact ((Rdec hh ht l).ne e.symm).elim
  · exact l
  · exact ((Rdec ht hh l).ne e).elim
lemma hasH : ∃ g : ℝ → ℝ, ContinuousOn g J ∧ ∀ q ∈ J, g q ∈ I ∧ R (g q) - q = 0 := by
  apply graph (S:=J) (T:=I) isCompact_Icc isCompact_Icc (fun p => R p.2 - p.1)
  · exact (contR.comp continuousOn_snd (fun _ z => z.2)).sub continuousOn_fst
  intro q hq
  have v : q ∈ Icc (R 1) (R a) := by rw [R1,Ra]; exact hq
  obtain ⟨h,hh,eq⟩ := intermediate_value_Icc' aLt.le contR v
  refine ⟨h,⟨hh,sub_eq_zero.mpr eq⟩,?_⟩
  rintro t ⟨ht,he⟩
  exact Rinj ht hh ((sub_eq_zero.mp he).trans eq.symm)
def H := hasH.choose
lemma contH : ContinuousOn H J := hasH.choose_spec.1
lemma Hmem (hq : q ∈ J) : H q ∈ I := (hasH.choose_spec.2 q hq).1
lemma RH (hq : q ∈ J) : R (H q) = q := sub_eq_zero.mp (hasH.choose_spec.2 q hq).2
lemma HR (hh : h ∈ I) : H (R h) = h := Rinj (Hmem (Rmem hh)) hh (RH (Rmem hh))
lemma HQ : H Q = a := by rw [← Ra,HR leftI]
lemma Hlo : H (1/Q) = 1 := by rw [← R1,HR rightI]
lemma interior (hq : q ∈ Ioo (1/Q) Q) : H q < 1 ∧ K (H q) < 1 := by
  have hj : q ∈ J := ⟨hq.1.le,hq.2.le⟩
  have hh := Hmem hj
  have e := RH hj
  constructor
  · refine lt_of_le_of_ne hh.2 ?_
    intro he
    rw [he,R1] at e
    exact hq.1.ne e
  · have l : a < H q := by
      refine lt_of_le_of_ne hh.1 ?_
      intro he
      rw [← he,Ra] at e
      exact hq.2.ne e.symm
    exact (Kdec leftI hh l).trans_eq Ka
end Square
end

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 800000

def d (m x : ℝ) := Real.sqrt (m-2*x)
def Reg (m x : ℝ) := 0 < d m x ∧ 0 < d m (-x)
def W (m x : ℝ) := 1/(d m x)^3 + 1/(d m (-x))^3
def P (m x : ℝ) := 1/(d m x)^3 - 1/(d m (-x))^3
def M (q m x y : ℝ) := W m x + q*W m y
def Zero (q x y z : ℝ) : Prop :=
  let m := 1+x^2+y^2+z^2
  Reg m x ∧ Reg m y ∧ x*M q m x y = P m x ∧
    y*M q m x y = q*P m y ∧ z*M q m x y = 0
def t (m x : ℝ) := d m x * d m (-x) / m
def scale (m : ℝ) := 4/(Real.sqrt (2*m)*m^2)
def T (m x : ℝ) := scale m * A (t m x)

variable {m x y q z h k : ℝ}

lemma Reg.sq (r : Reg m x) :
    d m x ^ 2 = m-2*x ∧ d m (-x) ^ 2 = m+2*x := by
  obtain ⟨u,v⟩ := r
  unfold d at *
  constructor
  · exact Real.sq_sqrt (Real.sqrt_pos.mp u).le
  · rw [Real.sq_sqrt (Real.sqrt_pos.mp v).le]; ring
lemma Reg.wp (r : Reg m x) : 0 < W m x := by
  obtain ⟨u,v⟩ := r
  unfold W; positivity
lemma Zero.plane (hq : 0 < q) (e : Zero q x y z) : z = 0 := by
  obtain ⟨rx,ry,_,_,eq⟩ := e
  exact (mul_eq_zero.mp eq).resolve_right (add_pos rx.wp (mul_pos hq ry.wp)).ne'
lemma plane_iff : Zero q x y 0 ↔
    Reg (1+x^2+y^2) x ∧ Reg (1+x^2+y^2) y ∧
    x*M q (1+x^2+y^2) x y = P (1+x^2+y^2) x ∧
    y*M q (1+x^2+y^2) x y = q*P (1+x^2+y^2) y := by simp [Zero]
lemma Reg.tp (r : Reg m x) (hm : 0 < m) : 0 < t m x :=
  div_pos (mul_pos r.1 r.2) hm
lemma Reg.geom (r : Reg m x) (hm : 0 < m) :
    4*x^2 = m^2*(1-t m x ^2) := by
  unfold t
  field_simp
  rw [mul_pow,r.sq.1,r.sq.2]
  ring
lemma Reg.lt (r : Reg m x) (hm : 0 < m) (hx : x ≠ 0) : t m x < 1 := by
  by_contra! l
  have : 1-t m x ^ 2 ≤ 0 := by nlinarith
  nlinarith only [r.geom hm,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) this,sq_pos_of_ne_zero hx]
lemma sp (hm : 0 < m) : 0 < scale m := by unfold scale; positivity
lemma Reg.Tp (r : Reg m x) (hm : 0 < m) : 0 < T m x := mul_pos (sp hm) (Ap (r.tp hm))

lemma Reg.factor (r : Reg m x) (hm : 0 < m) :
    T m x = 4*(2*m+d m x*d m (-x)) /
      ((d m x+d m (-x))*(d m x*d m (-x))^3) := by
  have u := r.1
  have v := r.2
  have p := r.tp hm
  have s : d m x + d m (-x) = Real.sqrt (2*m) * Real.sqrt (1+t m x) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (add_pos u v).le]
    congr 1
    unfold t
    have e : (d m x + d m (-x))^2 = 2*m+2*(d m x*d m (-x)) := by
      nlinarith only [r.sq.1,r.sq.2]
    rw [e]
    field_simp
    ring
  rw [T,scale,A,s]
  have w : 0 < Real.sqrt (1+t m x) := by positivity
  generalize Real.sqrt (1+t m x) = j at w ⊢
  unfold t
  field_simp
  ring

lemma Reg.pull (r : Reg m x) (hm : 0 < m) : P m x = x*T m x := by
  have u := r.1
  have v := r.2
  have c : d m (-x) - d m x = 4*x/(d m x + d m (-x)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith only [r.sq.1,r.sq.2]
  have e : d m (-x)^3 - d m x^3 = (d m (-x)-d m x)*(2*m+d m x*d m (-x)) := by
    linear_combination (d m (-x)-d m x)*r.sq.1 + (d m (-x)-d m x)*r.sq.2
  rw [P,r.factor hm,div_sub_div _ _ (by positivity) (by positivity),one_mul,mul_one,e,c]
  field_simp
  ring

lemma Reg.weight (r : Reg m x) (hm : 0 < m) : W m x = m*f (t m x)*T m x := by
  have u := r.1
  have v := r.2
  have e : d m (-x)^3 + d m x^3 = (d m x+d m (-x))*(2*m-d m x*d m (-x)) := by
    linear_combination (d m x+d m (-x))*r.sq.1 + (d m x+d m (-x))*r.sq.2
  have s : (d m x+d m (-x))^2 = 2*(m+d m x*d m (-x)) := by
    nlinarith only [r.sq.1,r.sq.2]
  rw [W,r.factor hm,div_add_div _ _ (by positivity) (by positivity),one_mul,mul_one,e]
  rw [← mul_pow]
  have z := mul_pos u v
  have a1 := add_pos u v
  unfold f t
  generalize d m x*d m (-x) = w at z s ⊢
  generalize d m x+d m (-x) = j at a1 s ⊢
  have fe : 1/2 - (w/m)^2/(2*(2+w/m)) =
      (m+w)*(2*m-w)/(2*m*(2*m+w)) := by
    field_simp
    ring
  rw [fe,show m+w=j^2/2 by linarith only [s]]
  field_simp
  ring
end Square
end

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 800000
variable {x y s u q : ℝ}
lemma swap (hq : 0 < q) : Zero q x y 0 ↔ Zero (1/q) y x 0 := by
  rw [plane_iff,plane_iff,add_right_comm 1 (y^2) (x^2)]
  have e : M (1/q) (1+x^2+y^2) y x = M q (1+x^2+y^2) x y / q := by
    unfold M; field_simp; ring
  rw [e]
  constructor
  · rintro ⟨rx,ry,ex,ey⟩
    refine ⟨ry,rx,?_,?_⟩
    · rw [← mul_div_assoc,ey]; field_simp
    · rw [← mul_div_assoc,ex]; ring
  · rintro ⟨ry,rx,ey,ex⟩
    rw [← mul_div_assoc,div_eq_iff hq.ne'] at ey ex
    refine ⟨rx,ry,?_,?_⟩
    · rw [ex]; field_simp
    · rw [ey,mul_comm]
lemma rz (hs : 0 < s) : Reg s 0 := by simp [Reg,d,Real.sqrt_pos.2 hs]
lemma pz (s : ℝ) : P s 0 = 0 := by simp [P]
lemma wz (s : ℝ) : W s 0 = 2 / Real.sqrt s ^3 := by simp [W,d]; ring
lemma origin (q : ℝ) : Zero q 0 0 0 := by simp [plane_iff,pz,rz one_pos]

def B (q s : ℝ) := q*(1-s)^2 - 2*Real.sqrt (1+s)^3
lemma coord (hq : 0 < q) (e : Zero q x 0 0) : x^2 < 1 := by
  rw [plane_iff] at e
  obtain ⟨r,w,eq,_⟩ := e
  have p := mul_pos hq w.wp
  have up : 0 < M q (1+x^2+0^2) x 0 := add_pos r.wp p
  have u := r.1
  have v := r.2
  have low : - W (1+x^2+0^2) x < P (1+x^2+0^2) x := by
    unfold W P; linarith [show 0 < 1/d (1+x^2+0^2) x ^3 by positivity]
  have high : P (1+x^2+0^2) x < W (1+x^2+0^2) x := by
    unfold W P; linarith [show 0 < 1/d (1+x^2+0^2) (-x) ^3 by positivity]
  have l : -1 < x := by
    apply lt_of_mul_lt_mul_right _ up.le
    rw [eq]; unfold M; linarith
  have h : x < 1 := by
    apply lt_of_mul_lt_mul_right _ up.le
    rw [eq]; unfold M; linarith
  nlinarith
lemma axial (hx : x ≠ 0) (hl : x^2 < 1) : Zero q x 0 0 ↔ B q (x^2) = 0 := by
  have p : 0 < 1-x := by nlinarith
  have v : 0 < 1+x := by nlinarith
  have w : 0 < 1-x^2 := by linarith
  have m : 0 < 1+x^2 := by positivity
  have d1 : d (1+x^2) x = 1-x := by
    rw [d,show 1+x^2-2*x=(1-x)^2 by ring,Real.sqrt_sq p.le]
  have d2 : d (1+x^2) (-x) = 1+x := by
    rw [d,show 1+x^2-2*(-x)=(1+x)^2 by ring,Real.sqrt_sq v.le]
  have r : Reg (1+x^2) x := by rw [Reg,d1,d2]; exact ⟨p,v⟩
  have iden : x*W (1+x^2) x - P (1+x^2) x = -4*x/(1-x^2)^2 := by
    rw [W,P,d1,d2]
    field_simp
    ring
  rw [plane_iff]
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,r,rz m,zero_mul,pz,mul_zero,true_and,and_true]
  rw [M,wz,← sub_eq_zero,mul_add,add_sub_right_comm,iden]
  have factor : -4*x/(1-x^2)^2+x*(q*(2/Real.sqrt (1+x^2)^3)) =
      (2*x/((1-x^2)^2*Real.sqrt (1+x^2)^3))*B q (x^2) := by
    unfold B; field_simp; ring
  rw [factor,mul_eq_zero,or_iff_right (by exact div_ne_zero (mul_ne_zero (by norm_num) hx) (by positivity))]
theorem axis (hq : 0 < q) (hx : x ≠ 0) :
    Zero q x 0 0 ↔ x^2 < 1 ∧ B q (x^2) = 0 := by
  constructor
  · intro e
    exact ⟨coord hq e,(axial hx (coord hq e)).mp e⟩
  · rintro ⟨l,e⟩
    exact (axial hx l).mpr e
lemma Bdec (hq : 0 < q) (hs : 0 ≤ s) (l : s < u) (hu : u ≤ 1) : B q u < B q s := by
  unfold B
  have e : (1-u)^2 < (1-s)^2 := by nlinarith
  have d : Real.sqrt (1+s)^3 ≤ Real.sqrt (1+u)^3 := by gcongr
  linarith [mul_lt_mul_of_pos_left e hq]
lemma B0 (q : ℝ) : B q 0 = q-2 := by simp [B]
lemma Breq (hq : 0 < q) (hs : 0 < s) (hl : s < 1) (he : B q s = 0) : 2 < q := by
  linarith [Bdec hq le_rfl hs hl.le,B0 q]
lemma Broot (hq : 2 < q) : ∃! s, s ∈ Ioo (0:ℝ) 1 ∧ B q s = 0 := by
  have p : 0 < q := by linarith
  have c : ContinuousOn (B q) (Icc 0 1) := by unfold B; fun_prop
  have l : B q 1 < 0 := by
    simp only [B,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,neg_lt_zero]
    positivity
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' zero_le_one c
    (show (0:ℝ) ∈ Icc (B q 1) (B q 0) from ⟨l.le,by rw [B0]; linarith⟩)
  have v : s ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
    · intro h; rw [← h,B0] at he; linarith
    · intro h; rw [h] at he; linarith
  refine ⟨s,⟨v,he⟩,?_⟩
  rintro u ⟨hu,hu'⟩
  rcases lt_trichotomy u s with e|e|e
  · linarith [Bdec p hu.1.le e v.2.le]
  · exact e
  · linarith [Bdec p v.1.le e hu.2.le]
def U (q : ℝ) := if h : 2 < q then Real.sqrt (Broot h).exists.choose else 0
lemma Uspec (hq : 2 < q) : 0 < U q ∧ Zero q (U q) 0 0 := by
  obtain ⟨hs,he⟩ := (Broot hq).exists.choose_spec
  rw [U,dif_pos hq]
  have l := Real.sqrt_pos.mpr hs.1
  refine ⟨l,(axis (by linarith) l.ne').mpr ?_⟩
  rw [Real.sq_sqrt hs.1.le]
  exact ⟨hs.2,he⟩
lemma axisAbs (hq : 0 < q) (hx : x ≠ 0) :
    Zero q x 0 0 ↔ 2 < q ∧ |x| = U q := by
  rw [axis hq hx]
  constructor
  · rintro ⟨l,e⟩
    have h := Breq hq (sq_pos_of_ne_zero hx) l e
    have d := (Broot h).unique ⟨⟨sq_pos_of_ne_zero hx,l⟩,e⟩ (Broot h).exists.choose_spec
    exact ⟨h,by rw [U,dif_pos h,← d,Real.sqrt_sq_eq_abs]⟩
  · rintro ⟨h,e⟩
    obtain ⟨p,z⟩ := Uspec h
    have w := (axis hq p.ne').mp z
    rw [← e,sq_abs] at w
    exact w
end Square
end

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 800000
variable {q m x y h k : ℝ}
def size (h k : ℝ) := 2/(1+L h k)
def C (h k : ℝ) := size h k * Real.sqrt (1-h^2)/2
def X (q : ℝ) := C (H q) (K (H q))
def Y (q : ℝ) := C (K (H q)) (H q)
lemma symSize (h k : ℝ) : size k h = size h k := by unfold size L; rw [add_comm (f k)]
lemma sizep (hh : h ∈ I) (hk : k ∈ I) : 0 < size h k := by
  have := Lpos (ip hh) (ip hk) hh.2 hk.2
  unfold size; positivity
lemma sz (hh : h ∈ I) (hk : k ∈ I) : size h k * (f h + f k) = 1 := by
  have p := Lpos (ip hh) (ip hk) hh.2 hk.2
  unfold size
  rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
  unfold L; ring
lemma geomC (hh : h ∈ I) (_hk : k ∈ I) : 4*C h k ^ 2 = size h k ^ 2 * (1-h^2) := by
  have := ip hh
  have l := hh.2
  unfold C
  rw [div_pow,mul_pow,Real.sq_sqrt (by nlinarith : 0 ≤ 1-h^2)]
  ring
lemma rad (hh : h ∈ I) (hk : k ∈ I) (g : G h k = 0) :
    1+C h k ^ 2+C k h ^ 2 = size h k := by
  have v := geomC hk hh
  rw [symSize] at v
  have u := sz hh hk
  have r : size h k * L h k = 2-size h k := by unfold L; linarith
  unfold G at g
  linear_combination geomC hh hk / 4 + v / 4 - (size h k)^2 * g / 4 -
    (size h k * L h k + (2-size h k)) * r / 4
lemma recover (hp : 0 < h) (hm : 0 < m) (e : 4*x^2=m^2*(1-h^2)) :
    Reg m x ∧ t m x = h := by
  have a : 4*x^2 < m^2 := by nlinarith [mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hp)]
  have l : 0 < m-2*x := by nlinarith
  have v : 0 < m-2*(-x) := by nlinarith
  have reg : Reg m x := ⟨Real.sqrt_pos.mpr l,Real.sqrt_pos.mpr v⟩
  refine ⟨reg,?_⟩
  have eq : t m x ^ 2 = h^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
    linarith only [reg.geom hm,e]
  nlinarith [reg.tp hm]
lemma balance (_hq : 0 < q) (hm : 0 < m) (r : Reg m x) (s : Reg m y)
    (e : A (t m x) = q*A (t m y)) (u : m*(f (t m x)+f (t m y))=1) :
    x*M q m x y = P m x ∧ y*M q m x y = q*P m y := by
  have v : T m x = q*T m y := by unfold T; rw [e]; ring
  have l : M q m x y = T m x := by
    rw [M,r.weight hm,s.weight hm]
    linear_combination T m x * u - m*f (t m y)*v
  rw [l,r.pull hm,s.pull hm,v]; constructor <;> ring
lemma restore (hq : 0 < q) (hh : h ∈ I) (hk : k ∈ I) (g : G h k = 0)
    (e : A h = q*A k) (ex : |x| = C h k) (ey : |y| = C k h) : Zero q x y 0 := by
  have l : x^2 = C h k ^2 := by rw [← ex,sq_abs]
  have v : y^2 = C k h ^2 := by rw [← ey,sq_abs]
  have u := geomC hh hk
  have w := geomC hk hh
  rw [← l] at u
  rw [← v,symSize] at w
  have p := sizep hh hk
  obtain ⟨rx,tx⟩ := recover (ip hh) p u
  obtain ⟨ry,ty⟩ := recover (ip hk) p w
  rw [plane_iff,l,v,rad hh hk g]
  exact ⟨rx,ry,balance hq p rx ry (by rw [tx,ty,e]) (by rw [tx,ty]; exact sz hh hk)⟩

lemma Cnn (hh : h ∈ I) (hk : k ∈ I) : 0 ≤ C h k :=
  div_nonneg (mul_nonneg (sizep hh hk).le (Real.sqrt_nonneg _)) (by norm_num)
lemma Cp (hh : h ∈ I) (hk : k ∈ I) (hl : h < 1) : 0 < C h k := by
  have := ip hh
  exact div_pos (mul_pos (sizep hh hk) (Real.sqrt_pos.mpr (by nlinarith))) (by norm_num)
lemma C1 (k : ℝ) : C 1 k = 0 := by simp [C]
theorem XYpos (hq : q ∈ Ioo (1/Q) Q) : 0 < X q ∧ 0 < Y q := by
  have hh := Hmem (q:=q) ⟨hq.1.le,hq.2.le⟩
  have hk := (Kspec hh).1
  exact ⟨Cp hh hk (interior hq).1,Cp hk hh (interior hq).2⟩
theorem signed (hq : q ∈ J) (ex : |x| = X q) (ey : |y| = Y q) : Zero q x y 0 := by
  have hh := Hmem hq
  have hk := (Kspec hh).1
  exact restore (jp hq) hh hk (Kspec hh).2 ((div_eq_iff (Ap (ip hk)).ne').mp (RH hq)) ex ey
theorem branch (hq : q ∈ J) : Zero q (X q) (Y q) 0 := by
  have hh := Hmem hq
  have hk := (Kspec hh).1
  exact signed hq (abs_of_nonneg (Cnn hh hk)) (abs_of_nonneg (Cnn hk hh))
lemma Ca : C a 1 = Real.sqrt b := by
  have e : L a 1 = a := by
    have g := gend
    unfold G at g
    nlinarith [aPos,Lpos aPos one_pos aLt.le le_rfl]
  have v := geomC leftI rightI
  rw [size,e] at v
  have w : C a 1 ^ 2 = b := by
    have p := aPos
    rw [b,eq_div_iff (by positivity)]
    field_simp at v
    apply mul_left_cancel₀ (show 1+a ≠ 0 by positivity)
    nlinarith only [v]
  rw [← w,Real.sqrt_sq (Cnn leftI rightI)]
theorem ends : X Q = Real.sqrt b ∧ Y Q = 0 ∧ X (1/Q) = 0 ∧ Y (1/Q) = Real.sqrt b := by
  simp only [X,Y,HQ,Hlo,Ka,K1,C1,Ca,and_self]
end Square
end

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 800000
variable {q m x y h k : ℝ}
lemma reduce (hm : 0 < m) (r : Reg m x) (s : Reg m y) (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : x*M q m x y = P m x) (ey : y*M q m x y = q*P m y) :
    A (t m x) = q*A (t m y) ∧ m*(f (t m x)+f (t m y))=1 := by
  rw [r.pull hm] at ex
  rw [s.pull hm,mul_left_comm] at ey
  have u := mul_left_cancel₀ hx ex
  have v := mul_left_cancel₀ hy ey
  have eq := u.symm.trans v
  constructor
  · unfold T at eq
    rw [mul_left_comm q] at eq
    exact mul_left_cancel₀ (sp hm).ne' eq
  · apply mul_right_cancel₀ (r.Tp hm).ne'
    rw [M,r.weight hm,s.weight hm] at u
    linear_combination u + m*f (t m y)*eq
lemma eliminate (hm : 0 < m) (e : m*(f h+f k)=1)
    (r : 1+x^2+y^2=m) (u : 4*x^2=m^2*(1-h^2)) (v : 4*y^2=m^2*(1-k^2)) :
    G h k = 0 ∧ size h k = m := by
  have l : m*L h k = 2-m := by unfold L; linarith
  constructor
  · apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
    unfold G
    linear_combination u + v - 4*r - (m*L h k + (2-m))*l
  · rw [size,div_eq_iff (by nlinarith : 1+L h k ≠ 0)]
    linarith
lemma readC (hh : h ∈ I) (hk : k ∈ I) (e : 4*x^2=size h k ^ 2*(1-h^2)) : |x| = C h k := by
  have s : |x|^2 = C h k ^2 := by rw [sq_abs]; linarith [geomC hh hk]
  nlinarith [abs_nonneg x,Cnn hh hk]

theorem off (hx : x ≠ 0) (hy : y ≠ 0) :
    Zero q x y 0 ↔ q ∈ Ioo (1/Q) Q ∧ |x| = X q ∧ |y| = Y q := by
  constructor
  · intro w
    obtain ⟨r,s,ex,ey⟩ := plane_iff.mp w
    let m := 1+x^2+y^2
    have hm : 0 < m := by unfold m; positivity
    obtain ⟨eq,u⟩ := reduce hm r s hx hy ex ey
    obtain ⟨g,l⟩ := eliminate hm u rfl (r.geom hm) (s.geom hm)
    have hp := r.tp hm
    have kp := s.tp hm
    have hl := r.lt hm hx
    have kl := s.lt hm hy
    have hh : t m x ∈ I := ⟨glower hp kp kl.le g,hl.le⟩
    have hk : t m y ∈ I := ⟨glower kp hp hl.le ((symmG _ _).trans g),kl.le⟩
    have ek := Keq hh hk g
    have er : R (t m x) = q := by rw [R,ek,div_eq_iff (Ap kp).ne']; exact eq
    have eh : H q = t m x := by rw [← er,HR hh]
    have hj : q ∈ J := er ▸ Rmem hh
    refine ⟨⟨lt_of_le_of_ne hj.1 ?_,lt_of_le_of_ne hj.2 ?_⟩,?_,?_⟩
    · intro d; rw [← d,Hlo] at eh; exact hl.ne eh.symm
    · intro d; rw [d,HQ] at eh; rw [← eh,Ka] at ek; exact kl.ne ek.symm
    · rw [X,eh,ek]
      exact readC hh hk (by rw [l]; exact r.geom hm)
    · rw [Y,eh,ek]
      exact readC hk hh (by rw [symSize,l]; exact s.geom hm)
  · rintro ⟨p,u,v⟩
    exact signed ⟨p.1.le,p.2.le⟩ u v

lemma contPair {u v : ℝ → ℝ} (cu : ContinuousOn u J) (cv : ContinuousOn v J)
    (hu : MapsTo u J I) (hv : MapsTo v J I) : ContinuousOn (fun q => C (u q) (v q)) J := by
  have fu : ContinuousOn (fun q => f (u q)) J := contf.comp cu hu
  have fv : ContinuousOn (fun q => f (v q)) J := contf.comp cv hv
  have cs : ContinuousOn (fun q => size (u q) (v q)) J := by
    unfold size
    refine continuousOn_const.div ?_ ?_
    · unfold L; fun_prop
    · intro q hq
      exact (add_pos one_pos (Lpos (ip (hu hq)) (ip (hv hq)) (hu hq).2 (hv hq).2)).ne'
  unfold C
  fun_prop
theorem XYcont : ContinuousOn X J ∧ ContinuousOn Y J := by
  have c : ContinuousOn (fun q => K (H q)) J := contK.comp contH (fun _ z => Hmem z)
  have hu : MapsTo H J I := fun _ z => Hmem z
  have hv : MapsTo (fun q => K (H q)) J I := fun _ z => (Kspec (Hmem z)).1
  exact ⟨contPair contH c hu hv,contPair c contH hv hu⟩
end Square
end

noncomputable section
open Set
namespace Square
set_option maxHeartbeats 1200000
variable {q x y z : ℝ}
theorem merge : 2 < Q ∧ U Q = Real.sqrt b ∧
    Q = 2*Real.sqrt (1+b)^3 / (1-b)^2 := by
  have e := branch jr
  rw [ends.1,ends.2.1] at e
  have p := Real.sqrt_pos.mpr bp
  obtain ⟨l,v⟩ := (axisAbs Qp p.ne').mp e
  rw [abs_of_pos p] at v
  obtain ⟨s,t⟩ := (axis Qp p.ne').mp e
  rw [Real.sq_sqrt bp.le] at s t
  exact ⟨l,v.symm,(eq_div_iff (pow_ne_zero 2 (sub_pos.mpr s).ne')).mpr (sub_eq_zero.mp t)⟩

lemma inv2 (hq : 0 < q) : 2 < 1/q ↔ q < 1/2 := by
  rw [lt_div_iff₀ hq,lt_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
lemma signs {v : ℝ} (p : 0 < v) : |x| = v ↔ x = v ∨ x = -v := by
  exact (show |x| = v ↔ |x| = |v| by rw [abs_of_pos p]).trans abs_eq_abs
theorem classification (hq : 0 < q) : Zero q x y z ↔ z = 0 ∧
    (x = 0 ∧ y = 0 ∨
    2 < q ∧ (x = U q ∨ x = -U q) ∧ y = 0 ∨
    q < 1/2 ∧ x = 0 ∧ (y = U (1/q) ∨ y = -U (1/q)) ∨
    q ∈ Ioo (1/Q) Q ∧ (x = X q ∨ x = -X q) ∧ (y = Y q ∨ y = -Y q)) := by
  constructor
  · intro e
    have l := e.plane hq
    subst z
    refine ⟨rfl,?_⟩
    by_cases hx : x = 0
    · subst x
      by_cases hy : y = 0
      · exact Or.inl ⟨rfl,hy⟩
      obtain ⟨v,w⟩ := (axisAbs (one_div_pos.mpr hq) hy).mp ((swap hq).mp e)
      exact Or.inr (Or.inr (Or.inl ⟨(inv2 hq).mp v,rfl,(signs (Uspec v).1).mp w⟩))
    by_cases hy : y = 0
    · subst y
      obtain ⟨v,w⟩ := (axisAbs hq hx).mp e
      exact Or.inr (Or.inl ⟨v,(signs (Uspec v).1).mp w,rfl⟩)
    obtain ⟨p,u,v⟩ := (off hx hy).mp e
    exact Or.inr (Or.inr (Or.inr ⟨p,(signs (XYpos p).1).mp u,(signs (XYpos p).2).mp v⟩))
  · rintro ⟨rfl,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨l,u,rfl⟩|⟨l,rfl,v⟩|⟨l,u,v⟩
    · exact origin q
    · have e := (signs (Uspec l).1).mpr u
      exact (axisAbs hq (abs_pos.mp (e.symm ▸ (Uspec l).1))).mpr ⟨l,e⟩
    · have t := (inv2 hq).mpr l
      have e := (signs (Uspec t).1).mpr v
      apply (swap hq).mpr
      exact (axisAbs (one_div_pos.mpr hq) (abs_pos.mp (e.symm ▸ (Uspec t).1))).mpr ⟨t,e⟩
    · exact signed ⟨l.1.le,l.2.le⟩ ((signs (XYpos l).1).mpr u) ((signs (XYpos l).2).mpr v)

def zeros (q : ℝ) := {p : ℝ × ℝ × ℝ | Zero q p.1 p.2.1 p.2.2}
def axes (q : ℝ) : Set (ℝ × ℝ × ℝ) :=
  if 2 < q then {(U q,0,0),(-U q,0,0),(0,0,0)} else
  if q < 1/2 then {(0,U (1/q),0),(0,-U (1/q),0),(0,0,0)} else {(0,0,0)}
lemma axesMem : (x,y,z) ∈ axes q ↔ z = 0 ∧ (x = 0 ∧ y = 0 ∨
    2 < q ∧ (x = U q ∨ x = -U q) ∧ y = 0 ∨
    q < 1/2 ∧ x = 0 ∧ (y = U (1/q) ∨ y = -U (1/q))) := by
  by_cases l : 2 < q
  · have v : ¬q < 1/2 := by linarith
    simp [axes,l,v,-one_div]; tauto
  · by_cases v : q < 1/2 <;> simp [axes,l,v,-one_div] <;> tauto
lemma acount (hq : 0 < q) :
    (axes q).encard = if 2 < q ∨ q < 1/2 then 3 else 1 := by
  by_cases l : 2 < q
  · rw [axes,if_pos l,if_pos (Or.inl l)]
    have p := (Uspec l).1
    have e : U q ≠ -U q := by linarith
    rw [encard_insert_of_not_mem,encard_insert_of_not_mem,encard_singleton]
    all_goals norm_num [p.ne',e,-one_div]
  by_cases v : q < 1/2
  · rw [axes,if_neg l,if_pos v,if_pos (Or.inr v)]
    have p := (Uspec ((inv2 hq).mpr v)).1
    have e : U (1/q) ≠ -U (1/q) := by linarith
    rw [encard_insert_of_not_mem,encard_insert_of_not_mem,encard_singleton]
    all_goals norm_num [p.ne',e,-one_div]
  simp [axes,l,v,-one_div]
lemma not_axes (hx : x ≠ 0) (hy : y ≠ 0) : (x,y,0) ∉ axes q := by simp [axesMem,hx,hy]
theorem count (hq : 0 < q) : (zeros q).encard =
    if q ∈ Ioo (1/Q) Q then (if 2 < q ∨ q < 1/2 then 7 else 5) else 3 := by
  by_cases h : q ∈ Ioo (1/Q) Q
  · have e : zeros q = insert (X q,Y q,0) (insert (X q,-Y q,0)
        (insert (-X q,Y q,0) (insert (-X q,-Y q,0) (axes q)))) := by
      ext ⟨x,y,z⟩
      simp only [zeros,mem_setOf_eq,classification hq,mem_insert_iff,Prod.mk.injEq,axesMem,h]
      tauto
    obtain ⟨p,v⟩ := XYpos h
    have u : X q ≠ -X q := by linarith
    have w : Y q ≠ -Y q := by linarith
    have a1 := p.ne'
    have a2 := v.ne'
    have a3 := neg_ne_zero.mpr a1
    have a4 := neg_ne_zero.mpr a2
    rw [if_pos h,e,encard_insert_of_not_mem,encard_insert_of_not_mem,encard_insert_of_not_mem,
      encard_insert_of_not_mem,acount hq]
    · split <;> norm_num
    all_goals simp [u,w,not_axes a1 a2,not_axes a1 a4,not_axes a3 a2,not_axes a3 a4]
  have eq : zeros q = axes q := by
    ext ⟨x,y,z⟩
    simp only [zeros,mem_setOf_eq,classification hq,axesMem,h]
    tauto
  have l : 2 < q ∨ q < 1/2 := by
    have v := merge.1
    by_contra! g
    apply h
    exact ⟨lt_of_lt_of_le (by rw [div_lt_div_iff₀ Qp (by norm_num : (0:ℝ)<2)]; linarith) g.2,
      lt_of_le_of_lt g.1 v⟩
  rw [if_neg h,eq,acount hq,if_pos l]
end Square

end
noncomputable section
open Set
namespace Square
theorem diagram (q : ℝ) (hq : 0 < q) :
    (∀ x y z, Zero q x y z ↔ z = 0 ∧
      (x = 0 ∧ y = 0 ∨
      2 < q ∧ (x = U q ∨ x = -U q) ∧ y = 0 ∨
      q < 1/2 ∧ x = 0 ∧ (y = U (1/q) ∨ y = -U (1/q)) ∨
      q ∈ Ioo (1/Q) Q ∧ (x = X q ∨ x = -X q) ∧ (y = Y q ∨ y = -Y q))) ∧
    (zeros q).encard = (if q ∈ Ioo (1/Q) Q then
      (if 2 < q ∨ q < 1/2 then 7 else 5) else 3) ∧
    (2 < q → 0 < U q ∧ Zero q (U q) 0 0) ∧
    (q ∈ Ioo (1/Q) Q → 0 < X q ∧ 0 < Y q) ∧
    (ContinuousOn X J ∧ ContinuousOn Y J) ∧
    (q ∈ J → Zero q (X q) (Y q) 0) ∧
    (X Q = Real.sqrt b ∧ Y Q = 0 ∧ X (1/Q) = 0 ∧ Y (1/Q) = Real.sqrt b) ∧
    (2 < Q ∧ U Q = Real.sqrt b ∧ Q = 2*Real.sqrt (1+b)^3 / (1-b)^2) ∧
    b = 2*Real.sqrt 7 - 5 :=
  ⟨fun _ _ _ => classification hq,count hq,Uspec,XYpos,XYcont,branch,ends,merge,bvalue⟩
#print axioms diagram
#print axioms classification
#print axioms count
#print axioms off
#print axioms axis
#print axioms Broot
#print axioms XYcont
#print axioms ends
#print axioms merge
end Square
end

