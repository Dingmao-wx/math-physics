
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace Tri
set_option maxHeartbeats 4000000
def J (s w : ℝ) := 4*s^3+4*s*w-1
def K (s w : ℝ) := 6*s^4+8*s^2*w+2*w^2-s^2+w-2*s
def P (s w : ℝ) := s^2+w+s*(s^2-w)+(s^2-w)^2-12*s^3*w-4*s*w^2
def F (s w : ℝ) := 4*(1+2*s)*(4*s^3+12*s*w-1-4*w*(3*s^2+w)^2)-3*(s^2-w)*(1+2*s^2+2*w)^2
def Js (s w : ℝ) := 12*s^2+4*w
def Jw (s : ℝ) := 4*s
def Ks (s w : ℝ) := 24*s^3+16*s*w-2*s-2
def Kw (s w : ℝ) := 8*s^2+4*w+1
def Ps (s w : ℝ) := 2*s+(s^2-w)+2*s^2+4*s*(s^2-w)-36*s^2*w-4*w^2
def Pw (s w : ℝ) := 1-s-2*(s^2-w)-12*s^3-8*s*w
def Fs (s w : ℝ) := 8*(4*s^3+12*s*w-1-4*w*(3*s^2+w)^2)+
  4*(1+2*s)*(12*s^2+12*w-48*s*w*(3*s^2+w))-6*s*(1+2*s^2+2*w)^2-24*s*(s^2-w)*(1+2*s^2+2*w)
def Fw (s w : ℝ) := 4*(1+2*s)*(12*s-4*(3*s^2+w)^2-8*w*(3*s^2+w))+
  3*(1+2*s^2+2*w)^2-12*(s^2-w)*(1+2*s^2+2*w)
def M (s w : ℝ) := K s w * J s w + 2*w*(Kw s w * J s w - K s w * Jw s)
def L (s w : ℝ) := 2*w*(Ks s w * J s w - K s w * Js s w)
def V (s : ℝ) := 16*s^3-12*s^2-1
def H (s w : ℝ) := (s-1)^2-w
def coef (s w : ℝ) :=
  9216*s^9-35328*s^8+67072*s^7-80640*s^6+63712*s^5-33568*s^4+12496*s^3-3280*s^2+474*s-28 -
  (1000*(2*s-1)^5*s^2+2000*(2*s-1)^5*w+500*(2*s-1)^3*w^2)*H s w

variable {s w : ℝ}
lemma jp (hs : 1 ≤ s) (hw : 0 ≤ w) : 0 < J s w := by
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  rw [show J s w = 3+12*a+12*a^2+4*a^3+4*(1+a)*w by unfold J a; ring]
  positivity
lemma kb (hs : 1 ≤ s) (hw : 0 ≤ w) : 3*s^4 ≤ K s w := by
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  rw [← sub_nonneg, show K s w - 3*s^4 = 8*a+17*a^2+12*a^3+3*a^4+(9+16*a+8*a^2)*w+2*w^2 by unfold K a; ring]
  positivity
lemma kp (hs : 1 ≤ s) (hw : 0 ≤ w) : 0 < K s w :=
  lt_of_lt_of_le (by have : 0 < s := by linarith
                     positivity) (kb hs hw)
lemma vp (hs : 1 ≤ s) : 0 < V s := by
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  rw [show V s = 3+24*a+36*a^2+16*a^3 by unfold V a; ring]
  positivity
lemma mp (hs : 1 ≤ s) (hw : 0 ≤ w) : 0 < M s w := by
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  rw [show M s w =
    9+96*a+381*a^2+744*a^3+806*a^4+500*a^5+168*a^6+24*a^7+
    (69+376*a+752*a^2+736*a^3+360*a^4+72*a^5)*w+
    (66+220*a+216*a^2+72*a^3)*w^2+(24+24*a)*w^3 by unfold M K J Kw Jw a; ring]
  positivity

lemma jac (s w : ℝ) :
    (Ps s w*J s w-P s w*Js s w)*M s w-(Pw s w*J s w-P s w*Jw s)*L s w =
    -(s^2-w)*(2*s^2+2*w+1)*J s w*F s w := by
  unfold Ps Pw P M L Js Jw Ks Kw K J F
  ring

lemma Fedge (s : ℝ) : F s ((s-1)^2) =
    -(2*s-1)*(2*(2*s-1)^3+3*(2*s-1)^2-2)*(2*(2*s-1)^3+(2*s-1)^2-6) := by
  unfold F; ring
lemma Fzero (s : ℝ) : F s 0 = -(2*s^3-3*s-2)*(6*s^3-s-2) := by
  unfold F; ring
lemma Fbound (hs : 1 ≤ s) (hw : 0 ≤ w) : F s w ≤ F s 0 := by
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  rw [← sub_nonneg, show F s 0 - F s w =
    (297+1824*a+3720*a^2+3504*a^3+1596*a^4+288*a^5)*w+
    (264+744*a+660*a^2+192*a^3)*w^2+(36+32*a)*w^3 by unfold F a; ring]
  positivity
end Tri
noncomputable section
namespace Tri
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

def U (a w : ℝ) :=
  30636+418260*a+2373756*a^2+7708404*a^3+17374432*a^4+32451936*a^5+
  55182688*a^6+80656912*a^7+91126784*a^8+74126976*a^9+41416128*a^10+
  15031808*a^11+3191040*a^12+301056*a^13+
  (13212+380172*a+7752360*a^2+64757952*a^3+286785824*a^4+779237648*a^5+
   1398028064*a^6+1714382976*a^7+1450293184*a^8+835135744*a^9+313526016*a^10+
   69405696*a^11+6893568*a^12)*w+
  (393060+6600480*a+53069004*a^2+242905464*a^3+686564720*a^4+1255619712*a^5+
   1515016368*a^6+1198916128*a^7+599433792*a^8+172132224*a^9+21700608*a^10)*w^2+
  (430836+5402216*a+31914480*a^2+106293920*a^3+212355248*a^4+259588000*a^5+
   190049088*a^6+76430208*a^7+12989440*a^8)*w^3+
  (121344+1058272*a+4632592*a^2+10954720*a^3+14056128*a^4+9246848*a^5+2447360*a^6)*w^4+
  (10512+57184*a+166848*a^2+213120*a^3+91136*a^4)*w^5

lemma up {s w : ℝ} (hs : 1 ≤ s) (hw : 0 ≤ w) : 0 < U (s-1) w := by
  have ha : 0 ≤ s-1 := sub_nonneg.mpr hs
  unfold U
  positivity

theorem certificate (s w : ℝ) :
    coef s w * F s w - V s * (Fs s w * M s w - Fw s w * L s w) =
      H s w * U (s-1) w := by
  unfold coef V H Fs Fw M L Ks Kw Js Jw F K J U
  ring
end Tri
noncomputable section
namespace Tri
open Set Filter Topology
set_option maxHeartbeats 1500000
def ratio (s d : ℝ) := d*K s (d^2)/J s (d^2)
variable {s D : ℝ}
lemma rc (hs : 1 ≤ s) : Continuous (ratio s) := by
  unfold ratio
  apply Continuous.div
  · unfold K; fun_prop
  · unfold J; fun_prop
  · exact fun d => (jp hs (sq_nonneg d)).ne'

lemma rm (hs : 1 ≤ s) : StrictMono (ratio s) := by
  apply strictMono_of_deriv_pos
  intro d
  have h := hasDerivAt_pow 2 d
  have k : HasDerivAt (fun t => K s (t^2)) (2*d*Kw s (d^2)) d := by
    unfold K Kw
    convert ((((((h.const_mul (8*s^2)).const_add (6*s^4)).add
      ((h.pow 2).const_mul 2)).sub_const (s^2)).add h).sub_const (2*s)) using 1
    norm_num; ring
  have j : HasDerivAt (fun t => J s (t^2)) (2*d*Jw s) d := by
    unfold J Jw
    convert (((h.const_mul (4*s)).const_add (4*s^3)).sub_const 1) using 1
    norm_num; ring
  have hJ := jp hs (sq_nonneg d)
  have hh : HasDerivAt (ratio s) (M s (d^2)/J s (d^2)^2) d := by
    unfold ratio M
    convert (((hasDerivAt_id' d).mul k).div j hJ.ne') using 1
    ring
  rw [hh.deriv]
  exact div_pos (mp hs (sq_nonneg d)) (sq_pos_of_pos hJ)

lemma r0 (s : ℝ) : ratio s 0 = 0 := by simp [ratio]

lemma rbound (hs : 1 ≤ s) {d : ℝ} (hd : 0 ≤ d) : d*s ≤ 2*ratio s d := by
  have h := jp hs (sq_nonneg d)
  have hs' : 0 < s := by linarith
  unfold ratio
  rw [← mul_div_assoc, le_div_iff₀ h]
  set a := s-1
  have ha : 0 ≤ a := sub_nonneg.mpr hs
  have he : 2*K s (d^2)-s*J s (d^2) =
      2*s^4+s+2*(8*a+17*a^2+12*a^3+3*a^4)+(12*s^2+2)*d^2+4*d^4 := by
    unfold K J a
    ring
  have hp : 0 ≤ 2*K s (d^2)-s*J s (d^2) := by rw [he]; positivity
  linarith only [mul_nonneg hd hp]

lemma rex (hD : 0 ≤ D) (hs : 1 ≤ s) : ∃ t, ratio s t = D := by
  have h2 : 0 ≤ 2*D := by positivity
  have hx := rbound hs h2
  have hy : D ∈ Icc (ratio s 0) (ratio s (2*D)) :=
    ⟨by rwa [r0], by nlinarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc h2 (rc hs).continuousOn hy
  exact ⟨t,ht⟩

open Classical in
def gap (D s : ℝ) := if h : ∃ t, ratio s t = D then h.choose else 0
lemma gap_eq (hD : 0 ≤ D) (hs : 1 ≤ s) : ratio s (gap D s) = D := by
  unfold gap
  rw [dif_pos (rex hD hs)]
  exact (rex hD hs).choose_spec
lemma gap_nn (hD : 0 ≤ D) (hs : 1 ≤ s) : 0 ≤ gap D s := by
  rw [← (rm hs).le_iff_le, r0, gap_eq hD hs]
  exact hD
lemma gap_rel (hD : 0 ≤ D) (hs : 1 ≤ s) : gap D s*K s (gap D s^2)=D*J s (gap D s^2) :=
  (div_eq_iff (jp hs (sq_nonneg _)).ne').mp (gap_eq hD hs)

lemma gap_cont (hD : 0 ≤ D) : ContinuousOn (gap D) (Ici 1) := by
  intro s hs
  have hr (d : ℝ) : ContinuousAt (fun t => ratio t d) s := by
    unfold ratio
    apply ContinuousAt.div
    · unfold K; fun_prop
    · unfold J; fun_prop
    · exact (jp hs (sq_nonneg d)).ne'
  apply tendsto_order.mpr
  constructor
  · intro d hd
    have h : ratio s d < D := (rm hs hd).trans_eq (gap_eq hD hs)
    filter_upwards [self_mem_nhdsWithin, ((hr d).continuousWithinAt (s := Ici 1)).eventually
      (gt_mem_nhds h)] with t ht hb
    exact (rm ht).lt_iff_lt.mp (show ratio t d < ratio t (gap D t) by rw [gap_eq hD ht]; exact hb)
  · intro d hd
    have h : D < ratio s d := (gap_eq hD hs).symm.trans_lt (rm hs hd)
    filter_upwards [self_mem_nhdsWithin, ((hr d).continuousWithinAt (s := Ici 1)).eventually
      (lt_mem_nhds h)] with t ht hb
    exact (rm ht).lt_iff_lt.mp (show ratio t (gap D t) < ratio t d by rw [gap_eq hD ht]; exact hb)
end Tri
noncomputable section
namespace Tri
open Filter Set Topology
set_option maxHeartbeats 2000000

-- Two polynomial divided differences of d K - D J.
def dd (D t y x : ℝ) :=
  6*t^4-t^2-2*t+(8*t^2+1)*(y^2+y*x+x^2)+
  2*(y^4+y^3*x+y^2*x^2+y*x^3+x^4)-D*4*t*(y+x)
def ds (D t s x : ℝ) :=
  x*(6*(t^3+t^2*s+t*s^2+s^3)+(8*x^2-1)*(t+s)-2)-
  D*(4*(t^2+t*s+s^2)+4*x^2)
lemma secant (D t s y x : ℝ) :
    (y-x)*dd D t y x + (t-s)*ds D t s x =
      (y*K t (y^2)-D*J t (y^2))-(x*K s (x^2)-D*J s (x^2)) := by
  unfold dd ds K J; ring

variable {D s : ℝ}
lemma diagonal (D s x : ℝ) (e : x*K s (x^2)=D*J s (x^2)) :
    dd D s x x * J s (x^2) = M s (x^2) ∧
    2*x*ds D s s x * J s (x^2) = L s (x^2) := by
  constructor
  · have he := congrArg (fun r => 8*s*x*r) e
    unfold dd M K Kw J Jw
    unfold K J at he
    dsimp only at he
    linarith only [he]
  · have he := congrArg (fun r => 2*x*Js s (x^2)*r) e
    unfold ds L K Ks J Js
    unfold Js K J at he
    dsimp only at he
    linarith only [he]

lemma gap_deriv (hD : 0 ≤ D) (hs : 1 < s) :
    HasDerivAt (gap D) (-ds D s s (gap D s)/dd D s (gap D s) (gap D s)) s := by
  let x := gap D s
  have hc := (gap_cont hD).continuousAt (Ici_mem_nhds hs)
  have hn : dd D s x x ≠ 0 := by
    intro hz
    have he := (diagonal D s x (gap_rel hD hs.le)).1
    rw [hz,zero_mul] at he
    exact (mp hs.le (sq_nonneg x)).ne he
  have hd : ContinuousAt (fun t => dd D t (gap D t) x) s := by unfold dd; fun_prop
  have hr : ContinuousAt (fun t => -ds D t s x/dd D t (gap D t) x) s := by
    apply ContinuousAt.div _ hd hn
    unfold ds; fun_prop
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hr.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs),
    mem_nhdsWithin_of_mem_nhds (hd.eventually_ne hn)] with t ht ht1 hne
  change t ≠ s at ht
  change dd D t (gap D t) x ≠ 0 at hne
  rw [slope_def_field, div_eq_div_iff hne (sub_ne_zero.mpr ht)]
  have he := secant D t s (gap D t) (gap D s)
  rw [gap_rel hD ht1,gap_rel hD hs.le] at he
  dsimp [x]
  linarith only [he]

def W (D s : ℝ) := gap D s ^ 2
lemma wn (D s : ℝ) : 0 ≤ W D s := sq_nonneg _
lemma wc (hD : 0 ≤ D) : ContinuousOn (W D) (Ici 1) := (gap_cont hD).pow 2
lemma wd (hD : 0 ≤ D) (hs : 1 < s) :
    HasDerivAt (W D) (-(L s (W D s))/M s (W D s)) s := by
  have h := (gap_deriv hD hs).pow 2
  have ⟨e,f⟩ := diagonal D s (gap D s) (gap_rel hD hs.le)
  have hj := jp hs.le (wn D s)
  have hm := mp hs.le (wn D s)
  unfold W at *
  convert h using 1
  rw [← e, ← f]
  norm_num
  rw [neg_div, mul_div_mul_right _ _ hj.ne']
  ring
end Tri
noncomputable section
namespace Tri
open Set Filter Topology
set_option maxHeartbeats 2400000
def height (D s : ℝ) := P s (W D s) / J s (W D s)
def test (D s : ℝ) := F s (W D s)
variable {D s : ℝ}
lemma hc (hD : 0 ≤ D) : ContinuousOn (height D) (Ici 1) := by
  have h := wc hD
  unfold height
  apply ContinuousOn.div
  · unfold P; fun_prop
  · unfold J; fun_prop
  · exact fun t ht => (jp ht (wn D t)).ne'
lemma tc (hD : 0 ≤ D) : ContinuousOn (test D) (Ici 1) := by
  have h := wc hD
  unfold test F
  fun_prop

lemma pder {f : ℝ → ℝ} {u : ℝ} (h : HasDerivAt f u s) :
    HasDerivAt (fun t => P t (f t)) (Ps s (f s) + Pw s (f s)*u) s := by
  have x := hasDerivAt_id' s
  have y := hasDerivAt_pow 2 s
  have z := y.sub h
  unfold P Ps Pw
  convert (((((y.add h).add (x.mul z)).add (z.pow 2)).sub
    (((hasDerivAt_pow 3 s).const_mul 12).mul h)).sub ((x.const_mul 4).mul (h.pow 2))) using 1
  norm_num; ring

lemma jder {f : ℝ → ℝ} {u : ℝ} (h : HasDerivAt f u s) :
    HasDerivAt (fun t => J t (f t)) (Js s (f s)+Jw s*u) s := by
  unfold J Js Jw
  convert ((((hasDerivAt_pow 3 s).const_mul 4).add
    (((hasDerivAt_id' s).const_mul 4).mul h)).sub_const 1) using 1
  norm_num; ring

lemma fder {f : ℝ → ℝ} {u : ℝ} (h : HasDerivAt f u s) :
    HasDerivAt (fun t => F t (f t)) (Fs s (f s)+Fw s (f s)*u) s := by
  have x := hasDerivAt_id' s
  have y := hasDerivAt_pow 2 s
  have e := (((hasDerivAt_pow 3 s).const_mul 4).add ((x.const_mul 12).mul h)).sub_const 1
  have g := (h.const_mul 4).mul (((y.const_mul 3).add h).pow 2)
  have z := ((y.const_mul 2).const_add 1).add (h.const_mul 2)
  unfold F Fs Fw
  convert ((((x.const_mul 2).const_add 1).const_mul 4).mul (e.sub g)).sub
    (((y.sub h).const_mul 3).mul (z.pow 2)) using 1
  norm_num; ring

lemma td (hD : 0 ≤ D) (hs : 1 < s) :
    HasDerivAt (test D) ((Fs s (W D s)*M s (W D s)-Fw s (W D s)*L s (W D s))/M s (W D s)) s := by
  convert fder (wd hD hs) using 1
  have h := (mp hs.le (wn D s)).ne'
  field_simp
  ring

lemma hd (hD : 0 ≤ D) (hs : 1 < s) :
    deriv (height D) s =
    -(s^2-W D s)*(2*s^2+2*W D s+1)*test D s/(M s (W D s)*J s (W D s)) := by
  have h := wd hD hs
  have hj := (jp hs.le (wn D s)).ne'
  have hm := (mp hs.le (wn D s)).ne'
  unfold height test
  rw [((pder h).div (jder h) hj).deriv]
  field_simp
  linear_combination (M s (W D s)*J s (W D s)) * jac s (W D s)
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1200000
def edge (s : ℝ) := ratio s (s-1)
def q (r : ℝ) := r*(4-r^3)/(1+r+r^2)
lemma eq_edge {s : ℝ} (hs : 1 ≤ s) : edge s = (1-q (2*s-1))/2 := by
  have hr : 0 < 2*s-1 := by linarith
  have hp : 0 < 1+(2*s-1)+(2*s-1)^2 := by positivity
  have hj := (jp hs (sq_nonneg (s-1))).ne'
  unfold edge ratio q
  field_simp
  unfold K J
  ring

lemma edgeMono : StrictMonoOn edge (Ici 1) := by
  intro a ha b hb hab
  rw [eq_edge ha, eq_edge hb]
  have h : q (2*b-1) < q (2*a-1) := by
    set x := 2*a-1
    set y := 2*b-1
    have hx : 1 ≤ x := by unfold x; change 1 ≤ a at ha; linarith
    have hy : x < y := by unfold x y; linarith
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    unfold q
    rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    have hxy : 0 ≤ x*y-1 := by nlinarith
    rw [show x*(4-x^3)*(1+y+y^2) - y*(4-y^3)*(1+x+x^2) =
        (y-x)*(4*(x*y-1)+(x^3+x^2*y+x*y^2+y^3)+x*y*(x^2+x*y+y^2)+x^2*y^2*(x+y)) by ring]
    have : 0 < y-x := by linarith
    positivity
  linarith

lemma edgeCont : ContinuousOn edge (Ici 1) := by
  unfold edge ratio
  apply ContinuousOn.div
  · unfold K; fun_prop
  · unfold J; fun_prop
  · exact fun t ht => (jp ht (sq_nonneg _)).ne'

lemma edgeOne : edge 1 = 0 := by simp [edge,r0]

variable {D s : ℝ}
lemma edgeExists (hD : 0 ≤ D) : ∃ t, 1 ≤ t ∧ edge t = D := by
  have hu : 1 ≤ 2*D+1 := by linarith
  have hr := rbound hu (d := (2*D+1)-1) (by linarith)
  have hy : D ∈ Icc (edge 1) (edge (2*D+1)) :=
    ⟨by rwa [edgeOne], by unfold edge; nlinarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu (edgeCont.mono Icc_subset_Ici_self) hy
  exact ⟨t, ht.1, he⟩

open Classical in
def base (D : ℝ) := if h : 0 ≤ D then (edgeExists h).choose else 1
lemma bone (hD : 0 ≤ D) : 1 ≤ base D := by
  rw [base, dif_pos hD]
  exact (edgeExists hD).choose_spec.1
lemma beq (hD : 0 ≤ D) : edge (base D) = D := by
  rw [base, dif_pos hD]
  exact (edgeExists hD).choose_spec.2
lemma bGap (hD : 0 ≤ D) : gap D (base D) = base D-1 := by
  apply (rm (bone hD)).injective
  exact (gap_eq hD (bone hD)).trans (beq hD).symm
lemma bHeight (hD : 0 ≤ D) : height D (base D) = 1-D := by
  unfold height W
  rw [bGap hD]
  conv_rhs => rw [← beq hD]
  have hj := (jp (bone hD) (sq_nonneg (base D-1))).ne'
  unfold edge ratio
  field_simp
  unfold P J K
  ring
lemma interior_iff (hD : 0 ≤ D) (hs : 1 ≤ s) :
    base D < s ↔ gap D s < s-1 := by
  rw [← edgeMono.lt_iff_lt (bone hD) hs, beq hD]
  conv_rhs => rw [← (rm hs).lt_iff_lt,gap_eq hD hs]
  rfl
lemma hint (hD : 0 ≤ D) (hs : base D < s) : 0 < H s (W D s) := by
  have hx := (bone hD).trans hs.le
  have hy := (interior_iff hD hx).mp hs
  unfold H W
  nlinarith [gap_nn hD hx]
end Tri

noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 2000000
variable {D s : ℝ}

def factor (D s : ℝ) := coef s (W D s) / (V s * M s (W D s))
lemma factorC (hD : 0 ≤ D) : ContinuousOn (factor D) (Ici 1) := by
  have h := wc hD
  unfold factor
  apply ContinuousOn.div
  · unfold coef H; fun_prop
  · unfold V M Kw Jw K J; fun_prop
  · exact fun x hx => (mul_pos (vp hx) (mp hx (wn D x))).ne'

lemma slope_lt (hD : 0 ≤ D) (hs : base D < s) :
    deriv (test D) s < factor D s * test D s := by
  have he := lt_of_le_of_lt (bone hD) hs
  rw [(td hD he).deriv]
  have hp := vp he.le
  have hm := mp he.le (wn D s)
  have hi := mul_pos (hint hD hs) (up he.le (wn D s))
  unfold factor test
  rw [div_mul_eq_mul_div, ← mul_div_mul_left _ _ hp.ne', div_lt_div_iff_of_pos_right (mul_pos hp hm)]
  linarith only [hi,certificate s (W D s)]

theorem turn (hD : 0 ≤ D) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici (base D)) ∧ StrictAntiOn g (Ici (base D)) ∧
    ∀ x, (0 < g x ↔ 0 < test D x) ∧ (g x < 0 ↔ test D x < 0) ∧ (g x = 0 ↔ test D x = 0) := by
  let q := fun t : ℝ => factor D (max t 1)
  have cq : Continuous q := (factorC hD).comp_continuous (continuous_id.max continuous_const)
    (fun t => le_max_right t 1)
  let z := fun t => Real.exp (-(∫ x in (1 : ℝ)..t, q x))
  have zp (t : ℝ) : 0 < z t := Real.exp_pos _
  have zd (t : ℝ) : HasDerivAt z (z t * (-q t)) t :=
    (cq.integral_hasStrictDerivAt 1 t).hasDerivAt.neg.exp
  have zc : Continuous z := continuous_iff_continuousAt.mpr fun t => (zd t).continuousAt
  have hc' : ContinuousOn (fun t => z t*test D t) (Ici (base D)) :=
    zc.continuousOn.mul ((tc hD).mono (Ici_subset_Ici.mpr (bone hD)))
  refine ⟨fun t => z t * test D t,hc',strictAntiOn_of_deriv_neg (convex_Ici _) hc' ?_,?_⟩
  · intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have he := lt_of_le_of_lt (bone hD) ht
    have dt := (td hD he).differentiableAt.hasDerivAt
    rw [((zd t).mul dt).deriv]
    have eq : q t = factor D t := by simp [q,max_eq_left he.le]
    rw [eq]
    linarith only [mul_lt_mul_of_pos_left (slope_lt hD ht) (zp t)]
  · intro x
    have h := zp x
    exact ⟨mul_pos_iff_of_pos_left h, by rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left h, neg_pos], by simp [h.ne']⟩
end Tri


