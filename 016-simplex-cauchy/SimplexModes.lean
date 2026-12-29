import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter
open scoped Topology
namespace CauchySimplex

def z (k l u : ℝ) := k+l*u^2
def B (k l u : ℝ) :=
  2*(1+u+u^2)/z k l u - 1 - (k+l*u^4)/(z k l u)^2
def P (k l u : ℝ) := k^2*(1+2*u)-l^2*u^3*(u+2)
def C (n : ℝ) := (5-n)/n

variable {k l u h : ℝ}

lemma zp (hk : 0 < k) (hl : 0 < l) (u : ℝ) : 0 < z k l u := by
  unfold z
  positivity

lemma B_zero (hk : 0 < k) (l : ℝ) : B k l 0 = 1/k-1 := by
  simp only [B,z]
  field_simp
  <;> ring

lemma B_one (hk : 0 < k) (hl : 0 < l) : B k l 1 = C (k+l) := by
  have hn : 0 < k+l := by positivity
  simp only [B,z,C,one_pow,mul_one]
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
lemma B_deriv (hk : 0 < k) (hl : 0 < l) (u : ℝ) :
    HasDerivAt (B k l) (2*P k l u / z k l u ^ 3) u := by
  have hz := zp hk hl u
  have du := hasDerivAt_id' u
  have dz : HasDerivAt (z k l) _ u :=
    ((du.pow 2).const_mul l).const_add k
  have da := (((du.const_add 1).add (du.pow 2)).const_mul 2).div dz hz.ne'
  have db := (((du.pow 4).const_mul l).const_add k).div (dz.pow 2) (pow_ne_zero 2 hz.ne')
  convert (da.sub_const 1).sub db using 1
  field_simp
  <;> unfold z P
  <;> ring

lemma B_cont (hk : 0 < k) (hl : 0 < l) : Continuous (B k l) :=
  continuous_iff_continuousAt.mpr fun u => (B_deriv hk hl u).continuousAt

lemma P_order (hl : 0 < l) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    P k l b * (1+2*a) < P k l a * (1+2*b) := by
  have hb : 0 < b := by linarith
  have hh : a^3*(1+2*b) < b^3*(1+2*a) := by
    have h1 := pow_lt_pow_left₀ hab ha (by decide : 3 ≠ 0)
    have h2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha hab.le 2) (show 0 ≤ a*b by positivity)
    nlinarith
  have hh' := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left hh (show 0 < a+2 by positivity) |>.trans_le
      (mul_le_mul_of_nonneg_right (show a+2 ≤ b+2 by linarith) (by positivity)))
    (sq_pos_of_pos hl)
  unfold P
  linarith only [hh']

structure Cut (k l w : ℝ) : Prop where
  pos : 0 < w
  le : w ≤ 1
  left : ∀ a, 0 ≤ a → a < w → 0 < P k l a
  right : ∀ a, w < a → a ≤ 1 → P k l a < 0
  fold : w < 1 → P k l w = 0

lemma cut_exists (hk : 0 < k) (hl : 0 < l) :
    ∃ w, Cut k l w ∧ (w < 1 ↔ k < l) := by
  have h0 : 0 < P k l 0 := by simpa [P] using sq_pos_of_pos hk
  have aux : ∀ w, 0 < w → w ≤ 1 → 0 ≤ P k l w →
      (w < 1 → P k l w = 0) → Cut k l w := by
    intro w hw hw1 hp he
    refine ⟨hw,hw1,?_,?_,he⟩
    · intro a ha haw
      have ht := (mul_nonneg hp (show 0 ≤ 1+2*a by positivity)).trans_lt
        (P_order hl ha haw)
      exact pos_of_mul_pos_left ht (by positivity)
    · intro a hwa ha
      have ht := P_order (k:=k) hl hw.le hwa
      rw [he (hwa.trans_le ha),zero_mul] at ht
      exact neg_of_mul_neg_left ht (by positivity)
  rcases lt_or_ge k l with h|h
  · have h1 : P k l 1 < 0 := by unfold P; nlinarith
    have hc : Continuous (P k l) := by unfold P; fun_prop
    obtain ⟨w,⟨hw,hw1⟩,he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
      (show (0:ℝ) ∈ Icc (P k l 1) (P k l 0) from ⟨h1.le,h0.le⟩)
    have hp := lt_of_le_of_ne hw (by rintro rfl; linarith)
    have hq := lt_of_le_of_ne hw1 (by rintro rfl; linarith)
    exact ⟨w,aux w hp hw1 he.ge (fun _ => he),iff_of_true hq h⟩
  · have h1 : 0 ≤ P k l 1 := by unfold P; nlinarith
    exact ⟨1,aux 1 one_pos le_rfl h1 (by simp),iff_of_false (lt_irrefl _) (not_lt.mpr h)⟩


variable {w : ℝ}

lemma Cut.inc (hw : Cut k l w) (hk : 0 < k) (hl : 0 < l) :
    StrictMonoOn (B k l) (Icc 0 w) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (B_cont hk hl).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(B_deriv hk hl x).deriv]
  exact div_pos (mul_pos (by norm_num) (hw.left x hx.1.le hx.2)) (pow_pos (zp hk hl x) _)

lemma Cut.dec (hw : Cut k l w) (hk : 0 < k) (hl : 0 < l) :
    StrictAntiOn (B k l) (Icc w 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (B_cont hk hl).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(B_deriv hk hl x).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (hw.right x hx.1 hx.2.le)) (pow_pos (zp hk hl x) _)

lemma Cut.outer (hw : Cut k l w) (hk : 0 < k) (hl : 0 < l) :
    (∃! u, (0 < u ∧ u < w) ∧ B k l u = h) ↔ 1/k-1 < h ∧ h < B k l w := by
  have hm := hw.inc hk hl
  rw [← B_zero hk l]
  constructor
  · rintro ⟨u,⟨⟨hu,hu'⟩,rfl⟩,_⟩
    exact ⟨hm (left_mem_Icc.mpr hw.pos.le) ⟨hu.le,hu'.le⟩ hu,
      hm ⟨hu.le,hu'.le⟩ (right_mem_Icc.mpr hw.pos.le) hu'⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := intermediate_value_Icc hw.pos.le
      (B_cont hk hl).continuousOn (show h ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
    refine ⟨u,⟨⟨lt_of_le_of_ne hu ?_,lt_of_le_of_ne hu' ?_⟩,rfl⟩,?_⟩
    · rintro rfl; exact lt_irrefl _ ha
    · rintro rfl; exact lt_irrefl _ hb
    · exact fun v hv => hm.injOn ⟨hv.1.1.le,hv.1.2.le⟩ ⟨hu,hu'⟩ hv.2

lemma Cut.inner (hw : Cut k l w) (hk : 0 < k) (hl : 0 < l) :
    (∃! u, (w < u ∧ u < 1) ∧ B k l u = h) ↔ C (k+l) < h ∧ h < B k l w := by
  have hm := hw.dec hk hl
  rw [← B_one hk hl]
  constructor
  · rintro ⟨u,⟨⟨hu,hu'⟩,rfl⟩,_⟩
    exact ⟨hm ⟨hu.le,hu'.le⟩ (right_mem_Icc.mpr hw.le) hu',
      hm (left_mem_Icc.mpr hw.le) ⟨hu.le,hu'.le⟩ hu⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨u,⟨hu,hu'⟩,rfl⟩ := intermediate_value_Icc' hw.le
      (B_cont hk hl).continuousOn (show h ∈ Icc _ _ from ⟨ha.le,hb.le⟩)
    refine ⟨u,⟨⟨lt_of_le_of_ne hu ?_,lt_of_le_of_ne hu' ?_⟩,rfl⟩,?_⟩
    · rintro rfl; exact lt_irrefl _ hb
    · rintro rfl; exact lt_irrefl _ ha
    · exact fun v hv => hm.injOn ⟨hv.1.1.le,hv.1.2.le⟩ ⟨hu,hu'⟩ hv.2

lemma Cut.above (hw : Cut k l w) (hk : 0 < k) (hl : 0 < l) (hw1 : w < 1) :
    max (1/k-1) (C (k+l)) < B k l w := by
  rw [← B_zero hk l, ← B_one hk hl]
  exact max_lt ((hw.inc hk hl) ⟨le_rfl,hw.pos.le⟩ ⟨hw.pos.le,le_rfl⟩ hw.pos)
    ((hw.dec hk hl) ⟨le_rfl,hw.le⟩ ⟨hw.le,le_rfl⟩ hw1)

end CauchySimplex
end


noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace CauchySimplex

variable {I : Type} [Fintype I] {x v : I → ℝ} {h : ℝ}

def mass (x : I → ℝ) := ∑ i, x i
def q (x : I → ℝ) := ∑ i, x i ^ 2
def dot (x v : I → ℝ) := ∑ i, x i * v i
def D (h : ℝ) (x : I → ℝ) (i : I) := h+1+q x-2*x i
def F (h : ℝ) (x : I → ℝ) := ∑ i, (D h x i)⁻¹
def W (h : ℝ) (x : I → ℝ) := ∑ i, 1/(D h x i)^2
def Regular (h : ℝ) (x : I → ℝ) := ∀ i, 0 < D h x i
def plane (I : Type) [Fintype I] := {x : I → ℝ | mass x = 1}
def ray (x v : I → ℝ) (t : ℝ) := x + t • v
def lin (x v : I → ℝ) (i : I) := 2*(dot x v-v i)
def slopeF (h : ℝ) (x v : I → ℝ) :=
  ∑ i, -lin x v i/(D h x i)^2
def H (h : ℝ) (x v : I → ℝ) :=
  (∑ i, (lin x v i)^2/(D h x i)^3) - W h x * q v
def Stationary (h : ℝ) (x : I → ℝ) :=
  mass x = 1 ∧ ∀ v, mass v = 0 → HasDerivAt (fun t => F h (ray x v t)) 0 0
def Peak (h : ℝ) (x : I → ℝ) :=
  mass x = 1 ∧ IsLocalMaxOn (F h) (plane I) x
def StrictPeak (h : ℝ) (x : I → ℝ) :=
  mass x = 1 ∧ ∀ᶠ y in 𝓝 x, mass y = 1 → y ≠ x → F h y < F h x

lemma regular_pos (hh : 0 < h) (x : I → ℝ) : Regular h x := by
  intro i
  have ht : x i ^ 2 ≤ q x :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold D
  nlinarith [sq_nonneg (x i-1)]

lemma q_pos (hv : v ≠ 0) : 0 < q v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

@[simp] lemma ray_zero (x v : I → ℝ) : ray x v 0 = x := by simp [ray]

lemma mass_ray (x v : I → ℝ) (t : ℝ) : mass (ray x v t) = mass x+t*mass v := by
  simp [mass,ray,Finset.sum_add_distrib,Finset.mul_sum]

lemma D_ray (h : ℝ) (x v : I → ℝ) (t : ℝ) (i : I) :
    D h (ray x v t) i = D h x i + t*lin x v i + t^2*q v := by
  have hq : q (ray x v t) = q x+2*t*dot x v+t^2*q v := by
    simp only [q, dot, ray, Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  rw [D,hq,D,lin]
  simp only [ray, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma denom_deriv (h : ℝ) (x v : I → ℝ) (i : I) (t : ℝ) :
    HasDerivAt (fun s => D h (ray x v s) i) (lin x v i+2*t*q v) t := by
  simp only [D_ray]
  have dt := hasDerivAt_id' t
  convert ((dt.mul_const (lin x v i)).const_add (D h x i)).add
    ((dt.pow 2).mul_const (q v)) using 1
  norm_num

lemma first (hd : Regular h x) (v : I → ℝ) :
    HasDerivAt (fun t => F h (ray x v t)) (slopeF h x v) 0 := by
  apply HasDerivAt.sum
  intro i _
  simpa using (denom_deriv h x v i 0).inv (by simpa using (hd i).ne')

lemma second (hd : Regular h x) (v : I → ℝ) :
    HasDerivAt (deriv (fun t => F h (ray x v t))) (2*H h x v) 0 := by
  let g := fun (i : I) (t : ℝ) => -(lin x v i+2*t*q v)/(D h (ray x v t) i)^2
  have hg : ∀ᶠ t in 𝓝 (0:ℝ), deriv (fun s => F h (ray x v s)) t = ∑ i, g i t := by
    have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < D h (ray x v t) i := by
      rw [Filter.eventually_all]
      intro i
      exact (denom_deriv h x v i 0).continuousAt.eventually
        (lt_mem_nhds (by simpa using hd i))
    filter_upwards [hp] with t ht
    apply HasDerivAt.deriv
    apply HasDerivAt.sum
    intro i _
    exact (denom_deriv h x v i t).inv (ht i).ne'
  apply HasDerivAt.congr_of_eventuallyEq _ hg
  simp only [H,W,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply HasDerivAt.sum
  intro i _
  have ht := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (q v)).const_add (lin x v i)).neg
  have hi := (hd i).ne'
  convert ht.div ((denom_deriv h x v i 0).pow 2) (by simpa using pow_ne_zero 2 hi) using 1
  simp only [ray_zero]
  norm_num
  field_simp
  <;> ring

lemma Peak.along {f : ℝ → I → ℝ} {a : ℝ} (hp : Peak h x)
    (hc : ContinuousAt f a) (he : f a = x)
    (hm : ∀ᶠ t in 𝓝 a, mass (f t) = 1) : IsLocalMax (fun t => F h (f t)) a := by
  have hm' : ∀ᶠ y in 𝓝[plane I] x, F h y ≤ F h x := hp.2
  rw [eventually_nhdsWithin_iff] at hm'
  change Tendsto f (𝓝 a) (𝓝 (f a)) at hc
  rw [he] at hc
  change ∀ᶠ t in 𝓝 a, F h (f t) ≤ F h (f a)
  rw [he]
  filter_upwards [hm,hc.eventually hm'] with t ht hle
  exact hle ht

lemma StrictPeak.peak (hs : StrictPeak h x) : Peak h x := by
  refine ⟨hs.1,?_⟩
  change ∀ᶠ y in 𝓝[plane I] x, F h y ≤ F h x
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hs.2] with y hy hym
  by_cases he : y = x
  · rw [he]
  · exact (hy hym he).le

lemma Peak.stat (hp : Peak h x) (hd : Regular h x) : Stationary h x := by
  refine ⟨hp.1,fun v hv => ?_⟩
  have hr := hp.along (f:=ray x v) (by unfold ray; fun_prop) (ray_zero x v)
    (Eventually.of_forall fun t => by rw [mass_ray,hv,hp.1]; ring)
  have hder := first hd v
  rwa [hr.hasDerivAt_eq_zero hder] at hder

def remF (h : ℝ) (x v : I → ℝ) (t : ℝ) :=
  (∑ i, (lin x v i+t*q v)^2 / ((D h x i)^2 * D h (ray x v t) i)) - W h x*q v

lemma rem_zero (h : ℝ) (x v : I → ℝ) : remF h x v 0 = H h x v := by
  simp only [remF,H,ray_zero,zero_mul,add_zero,← pow_succ]

lemma remainder (hd : Regular h x) (hs : Stationary h x) (hv : mass v = 0)
    {t : ℝ} (ht : Regular h (ray x v t)) :
    F h (ray x v t) - F h x = t^2 * remF h x v t := by
  have he := (first hd v).unique (hs.2 v hv)
  suffices F h (ray x v t)-F h x = t*slopeF h x v+t^2*remF h x v t by
    rwa [he,mul_zero,zero_add] at this
  simp only [F,slopeF,remF,W,Finset.sum_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ha := (hd i).ne'
  have hb := (ht i).ne'
  field_simp
  <;> rw [D_ray]
  <;> ring

lemma rem_cont (hd : Regular h x) (v : I → ℝ) :
    ContinuousAt (fun p : ℝ × (I → ℝ) => remF h x p.2 p.1) (0,v) := by
  unfold remF
  refine ContinuousAt.sub (tendsto_finset_sum _ (fun i _ => ?_)) ?_
  · refine ContinuousAt.div ?_ ?_ ?_
    · unfold lin dot q; fun_prop
    · unfold D q ray; fun_prop
    · simp only [ray_zero]
      exact (mul_pos (pow_pos (hd i) _) (hd i)).ne'
  · unfold q; fun_prop

lemma rem_near (hd : Regular h x) (v : I → ℝ) :
    ∀ᶠ p : ℝ × (I → ℝ) in 𝓝 (0,v), Regular h (ray x p.2 p.1) := by
  unfold Regular
  rw [Filter.eventually_all]
  intro i
  have hc : Continuous (fun p : ℝ × (I → ℝ) => D h (ray x p.2 p.1) i) := by
    unfold D q ray; fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hd i))

lemma Peak.nonpos (hp : Peak h x) (hd : Regular h x) (hv : mass v = 0) :
    H h x v ≤ 0 := by
  by_contra! hh
  have hc : Tendsto (fun t : ℝ => (t,v)) (𝓝[>] 0) (𝓝 (0,v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have he := hp.along (f:=ray x v) (by unfold ray; fun_prop) (ray_zero x v)
    (Eventually.of_forall fun t => by rw [mass_ray,hv,hp.1]; ring)
  have hle : ∀ᶠ t in 𝓝[>] (0:ℝ), F h (ray x v t) ≤ F h (ray x v 0) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds he
  have hgt : ∀ᶠ p : ℝ × (I → ℝ) in 𝓝 (0,v), 0 < remF h x p.2 p.1 :=
    (rem_cont hd v).eventually (lt_mem_nhds (by simpa [rem_zero] using hh))
  obtain ⟨t,ht,hreg,hpos,hle'⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((hc.eventually (rem_near hd v)).and ((hc.eventually hgt).and hle))).exists
  rw [ray_zero] at hle'
  apply not_lt_of_ge (sub_nonpos.mpr hle')
  rw [remainder hd (hp.stat hd) hv (t:=t) hreg]
  exact mul_pos (sq_pos_of_pos (show 0 < t from ht)) hpos

lemma strong_max (hd : Regular h x) (hs : Stationary h x)
    (hn : ∀ v, mass v = 0 → v ≠ 0 → H h x v < 0) : StrictPeak h x := by
  let T := Metric.sphere (0 : I → ℝ) 1 ∩ {v | mass v = 0}
  have ht : IsCompact T := (isCompact_sphere _ _).inter_right
    (isClosed_eq (show Continuous (mass (I:=I)) by unfold mass; fun_prop) continuous_const)
  let U := {p : ℝ × (I → ℝ) | Regular h (ray x p.2 p.1) ∧ remF h x p.2 p.1 < 0}
  have hu : {(0:ℝ)} ×ˢ T ⊆ interior U := by
    rintro ⟨t,v⟩ ⟨ht0,hv,hvm⟩
    change t = 0 at ht0
    subst t
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    apply mem_interior_iff_mem_nhds.mpr
    exact (rem_near hd v).and ((rem_cont hd v).eventually
      (eventually_lt_nhds (by simpa [rem_zero] using hn v hvm hv0)))
  obtain ⟨A,G,ha,_,hz,hg,hsub⟩ := generalized_tube_lemma isCompact_singleton ht
    isOpen_interior hu
  have hc : Continuous (fun y => ‖y-x‖) := by fun_prop
  have hh : ∀ᶠ y in 𝓝 x, ‖y-x‖ ∈ A :=
    hc.continuousAt.eventually (ha.eventually_mem (by simpa using hz (mem_singleton (0:ℝ))))
  refine ⟨hs.1,?_⟩
  filter_upwards [hh] with y hy hym hyx
  let t := ‖y-x‖
  let v := t⁻¹ • (y-x)
  have ht0 : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hvm : mass v = 0 := by
    simp only [mass,v,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Finset.mul_sum,
      Finset.sum_sub_distrib]
    change t⁻¹ * (mass y - mass x) = 0
    rw [hym,hs.1,sub_self,mul_zero]
  have hv : v ∈ T := by
    refine ⟨?_,hvm⟩
    rw [Metric.mem_sphere,dist_zero_right]
    rw [show v = t⁻¹ • (y-x) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht0).le]
    exact inv_mul_cancel₀ ht0.ne'
  have huv : (t,v) ∈ U := interior_subset (hsub ⟨hy,hg hv⟩)
  have he : ray x v t = y := by
    rw [ray,show v = t⁻¹ • (y-x) from rfl,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul]
    exact add_sub_cancel _ _
  apply sub_neg.mp
  conv_lhs => lhs; rw [← he]
  rw [remainder hd hs hvm huv.1]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht0) huv.2

end CauchySimplex
end


noncomputable section
open Filter Set
open scoped Topology
namespace CauchySimplex

variable {I : Type} [Fintype I] [DecidableEq I] {x v : I → ℝ} {h u : ℝ}

def K (s : Finset I) : ℝ := s.card
def L (s : Finset I) : ℝ := sᶜ.card
def N (I : Type) [Fintype I] : ℝ := Fintype.card I
def block (s : Finset I) (a b : ℝ) (i : I) : ℝ := if i ∈ s then a else b
def point (s : Finset I) (u : ℝ) := block s (1/z (K s) (L s) u) (u^2/z (K s) (L s) u)
def center (I : Type) [Fintype I] := fun _ : I => 1/N I
def Split (s : Finset I) := s.Nonempty ∧ sᶜ.Nonempty

variable {s : Finset I}

lemma total (s : Finset I) : K s + L s = N I := by
  unfold K L N
  exact_mod_cast Finset.card_add_card_compl s

lemma Split.k (hs : Split s) : 0 < K s := by
  unfold K
  exact_mod_cast Finset.card_pos.mpr hs.1

lemma Split.l (hs : Split s) : 0 < L s := by
  unfold L
  exact_mod_cast Finset.card_pos.mpr hs.2

lemma sum_blocks {a b : ℝ} {f : I → ℝ} (ha : ∀ i ∈ s, f i = a)
    (hb : ∀ i ∈ sᶜ, f i = b) : ∑ i, f i = K s*a+L s*b := by
  rw [← Finset.sum_add_sum_compl s f,
    Finset.sum_congr rfl ha, Finset.sum_congr rfl hb]
  simp [K,L]

lemma block_in {i : I} (hi : i ∈ s) (a b : ℝ) : block s a b i = a := if_pos hi
lemma block_out {i : I} (hi : i ∈ sᶜ) (a b : ℝ) : block s a b i = b :=
  if_neg (Finset.mem_compl.mp hi)

lemma block_mass (s : Finset I) (a b : ℝ) : mass (block s a b) = K s*a+L s*b :=
  sum_blocks (fun _ hi => block_in hi a b) (fun _ hi => block_out hi a b)

lemma point_mass (hs : Split s) (u : ℝ) : mass (point s u) = 1 := by
  rw [point,block_mass,← mul_div_assoc,← mul_div_assoc,← add_div,mul_one]
  exact div_self (zp hs.k hs.l u).ne'

lemma point_q (s : Finset I) (u : ℝ) :
    q (point s u) = (K s + L s * u^4)/(z (K s) (L s) u)^2 := by
  unfold q point
  rw [sum_blocks (s:=s) (a:=(1/z (K s) (L s) u)^2) (b:=(u^2/z (K s) (L s) u)^2)
    (fun i hi => by rw [block_in hi]) (fun i hi => by rw [block_out hi])]
  simp only [div_pow,one_pow]
  ring

lemma slope_eq (h : ℝ) (x v : I → ℝ) :
    slopeF h x v = 2 * ((∑ i, v i * (1/(D h x i)^2)) - dot x v * W h x) := by
  simp only [slopeF,lin,W,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma stat_iff (hd : Regular h x) (hm : mass x = 1) :
    Stationary h x ↔ ∀ i, 1/(D h x i)^2 = x i*W h x := by
  constructor
  · intro hs i
    have aux : ∀ i, 1/(D h x i)^2 - x i*W h x =
        (∑ j, x j*(1/(D h x j)^2))-q x*W h x := by
      intro j
      let w := fun a => (if j=a then (1:ℝ) else 0)-x a
      have hw : mass w = 0 := by
        simp [w,mass,Finset.sum_sub_distrib,show ∑ a, x a = 1 from hm]
      have hj := (first hd w).unique (hs.2 w hw)
      rw [slope_eq] at hj
      simp [w,dot,sub_mul,mul_sub,Finset.sum_sub_distrib,ite_mul,mul_ite,← sq] at hj
      simp only [q,one_div]
      linarith
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset I) = _) (fun j _ => aux j)
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at hsum
    change W h x - mass x*W h x = _ at hsum
    rw [hm,one_mul,sub_self] at hsum
    have hn : 0 < (Finset.univ : Finset I).card := Finset.card_pos.mpr ⟨i,Finset.mem_univ _⟩
    exact sub_eq_zero.mp ((aux i).trans ((mul_eq_zero.mp hsum.symm).resolve_left
      (by exact_mod_cast hn.ne')))
  · intro he
    refine ⟨hm,fun v _ => ?_⟩
    have ht : slopeF h x v = 0 := by
      rw [slope_eq,dot,Finset.sum_mul]
      simp_rw [he]
      simp only [← mul_assoc,mul_comm (v _) (x _),sub_self,mul_zero]
    simpa only [ht] using first hd v

lemma two_only {a b c r w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c)
    (ea : 2/a^2 = (r-a)*w) (eb : 2/b^2 = (r-b)*w) (ec : 2/c^2 = (r-c)*w) :
    b = c := by
  have aux : ∀ d : ℝ, 0 < d → a ≠ d → 2/d^2 = (r-d)*w →
      a^2*d^2*w = 2*(a+d) := by
    intro d hd hne ed
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    field_simp at ea ed
    linear_combination d^2 * ea - a^2 * ed
  have ab := aux b hb hab eb
  have ac := aux c hc hac ec
  apply mul_right_cancel₀ (show 2*(a*(b+c)+b*c) ≠ 0 by positivity)
  linear_combination c^2 * ab - b^2 * ac

lemma normalize (hm : mass x = 1) (hd : Regular h x) (hs : Stationary h x)
    (i : I) : 2/(D h x i)^2 = (h+1+q x-D h x i)*W h x := by
  have he := (stat_iff hd hm).mp hs i
  have ha : h+1+q x-D h x i = 2*x i := by unfold D; ring
  rw [ha]
  linear_combination 2*he

def high (k l u : ℝ) := 2*u*(1+u)/z k l u
def low (k l u : ℝ) := 2*(1+u)/z k l u

lemma D_in {i : I} (hi : i ∈ s) (u h : ℝ) :
    D h (point s u) i = high (K s) (L s) u + (h-B (K s) (L s) u) := by
  rw [D,point_q,point,block_in hi,high,B]
  ring

lemma D_out {i : I} (hi : i ∈ sᶜ) (u h : ℝ) :
    D h (point s u) i = low (K s) (L s) u + (h-B (K s) (L s) u) := by
  rw [D,point_q,point,block_out hi,low,B]
  ring

lemma D_center (I : Type) [Fintype I] (h : ℝ) (i : I) :
    D h (center I) i = h+1-1/N I := by
  have hn : 0 < N I := by
    letI : Nonempty I := ⟨i⟩
    unfold N; positivity
  simp [D,q,center,← show N I = (Fintype.card I : ℝ) from rfl]
  field_simp
  <;> ring

lemma center_mass [Nonempty I] : mass (center I) = 1 := by
  have hn : 0 < N I := by unfold N; positivity
  simp only [mass,center,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  change N I * (1/N I) = 1
  field_simp

lemma center_stat [Nonempty I] (hd : Regular h (center I)) : Stationary h (center I) := by
  apply (stat_iff hd center_mass).mpr
  intro i
  have hn : 0 < N I := by unfold N; positivity
  simp only [W,D_center,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,center]
  rw [← show N I = (Fintype.card I : ℝ) from rfl,← mul_assoc,one_div (N I),inv_mul_cancel₀ hn.ne',one_mul]


lemma point_regular (hs : Split s) (hu : 0 < u) (he : B (K s) (L s) u = h) :
    Regular h (point s u) := by
  intro i
  have hz := zp hs.k hs.l u
  by_cases hi : i ∈ s
  · rw [D_in hi,he,sub_self,add_zero,high]; positivity
  · rw [D_out (Finset.mem_compl.mpr hi),he,sub_self,add_zero,low]; positivity

lemma point_stat (hs : Split s) (hu : 0 < u) (he : B (K s) (L s) u = h) :
    Stationary h (point s u) := by
  have hz := zp hs.k hs.l u
  have hh : 0 < high (K s) (L s) u := by unfold high; positivity
  have hl : 0 < low (K s) (L s) u := by unfold low; positivity
  have hi : high (K s) (L s) u = u*low (K s) (L s) u := by unfold high low; ring
  have hw : W h (point s u) = z (K s) (L s) u / high (K s) (L s) u ^ 2 := by
    unfold W
    rw [sum_blocks (s:=s) (a:=1/high (K s) (L s) u ^ 2) (b:=1/low (K s) (L s) u ^ 2)
      (fun i h' => by rw [D_in h',he,sub_self,add_zero])
      (fun i h' => by rw [D_out h',he,sub_self,add_zero]),hi]
    field_simp
    <;> unfold z
    <;> ring
  apply (stat_iff (point_regular hs hu he) (point_mass hs u)).mpr
  intro i
  rw [hw]
  by_cases h' : i ∈ s
  · rw [D_in h',he,sub_self,add_zero,point,block_in h']
    field_simp
  · have hout := Finset.mem_compl.mpr h'
    rw [D_out hout,he,sub_self,add_zero,point,block_out hout,hi]
    field_simp
    <;> ring

lemma classification [Nonempty I] (hd : Regular h x) :
    Stationary h x ↔ x = center I ∨
      ∃ s : Finset I, Split s ∧ ∃ u : ℝ, 0 < u ∧ u < 1 ∧
        B (K s) (L s) u = h ∧ x = point s u := by
  classical
  constructor
  · intro hs
    have hm := hs.1
    by_cases ha : ∃ i j, D h x i < D h x j
    · right
      obtain ⟨i,j,hij⟩ := ha
      let s := Finset.univ.filter (fun r => D h x r = D h x i)
      have mem : ∀ r, r ∈ s ↔ D h x r = D h x i := by simp [s]
      have hi := (mem i).mpr rfl
      have hj := Finset.mem_compl.mpr (mt (mem j).mp hij.ne')
      have sp : Split s := ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      let u := D h x i / D h x j
      have hu : 0 < u := div_pos (hd i) (hd j)
      have hu1 : u < 1 := (div_lt_one (hd j)).mpr hij
      have e := (stat_iff hd hm).mp hs
      have hw : 0 < W h x := Finset.sum_pos
        (fun r _ => one_div_pos.mpr (sq_pos_of_pos (hd r))) Finset.univ_nonempty
      have hab : x j = u^2*x i := by
        apply mul_right_cancel₀ hw.ne'
        rw [mul_assoc,e i |>.symm,← e j]
        dsimp [u]
        have ha := hd i
        have hb := hd j
        field_simp
      have ea : ∀ r ∈ s, x r = x i := by
        intro r hr
        have er := (mem r).mp hr
        unfold D at er
        linarith
      have eb : ∀ r ∈ sᶜ, x r = u^2*x i := by
        intro r hr
        have hn : D h x i ≠ D h x r := Ne.symm (mt (mem r).mpr (Finset.mem_compl.mp hr))
        have he := two_only (hd i) (hd j) (hd r) hij.ne hn
          (normalize hm hd hs i) (normalize hm hd hs j) (normalize hm hd hs r)
        rw [← hab]
        unfold D at he
        linarith
      have hz := zp sp.k sp.l u
      have hei : x i = 1/z (K s) (L s) u := by
        apply (eq_div_iff hz.ne').mpr
        unfold z
        change ∑ r, x r = 1 at hm
        rw [sum_blocks ea eb] at hm
        linarith
      have he : x = point s u := by
        funext r
        unfold point
        by_cases hr : r ∈ s
        · rw [block_in hr,ea r hr,hei]
        · have hr' := Finset.mem_compl.mpr hr
          rw [block_out hr',eb r hr',hei]
          ring
      refine ⟨s,sp,u,hu,hu1,?_,he⟩
      have hdif : D h x i = u*D h x j := (div_mul_cancel₀ _ (hd j).ne').symm
      rw [he,D_in hi,D_out hj,high,low] at hdif
      apply mul_left_cancel₀ (sub_ne_zero.mpr hu1.ne)
      linear_combination hdif
    · left
      push_neg at ha
      obtain ⟨i⟩ := ‹Nonempty I›
      have he : ∀ j, x j = x i := by
        intro j
        have hj := le_antisymm (ha i j) (ha j i)
        unfold D at hj
        linarith
      have het : x = fun _ => x i := funext he
      have hn : 0 < N I := by unfold N; positivity
      rw [het,mass,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hm
      rw [het]
      funext j
      exact (eq_div_iff hn.ne').mpr ((mul_comm _ _).trans hm)
  · rintro (rfl|⟨s,hs,u,hu,_,he,rfl⟩)
    · exact center_stat hd
    · exact point_stat hs hu he

end CauchySimplex
end


noncomputable section
open Filter Set
open scoped Topology
namespace CauchySimplex

variable {I : Type} [Fintype I] [DecidableEq I] {v : I → ℝ}
  {s : Finset I} {h k l u : ℝ}

def part (s : Finset I) (v : I → ℝ) := ∑ i ∈ s, v i
def dev (s : Finset I) (v : I → ℝ) := ∑ i ∈ s, (v i - part s v/K s)^2
def α (u : ℝ) := 2/(u*(1+u))-1
def β (u : ℝ) := 2*u^2/(1+u)-1
def γ (k l u : ℝ) :=
  (k+l)*(1-u)/(k*l*(1+u)*(z k l u)^2)

lemma part_neg (s : Finset I) (hv : mass v = 0) :
    part sᶜ v = -part s v := by
  have ha := Finset.sum_add_sum_compl s v
  change part s v + part sᶜ v = mass v at ha
  linarith

lemma dev_nonneg (s : Finset I) (v : I → ℝ) : 0 ≤ dev s v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma signs (hk : 0 < k) (hl : 0 < l) (hu : 0 < u) (hu1 : u < 1) :
    0 < α u ∧ β u < 0 ∧ 0 < γ k l u := by
  have hz := zp hk hl u
  refine ⟨sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < u*(1+u))).mpr ?_),
    sub_neg.mpr ((div_lt_iff₀ (by positivity : 0 < 1+u)).mpr ?_),?_⟩
  · nlinarith
  · nlinarith
  · unfold γ; have := sub_pos.mpr hu1; positivity

lemma shift_sq (s : Finset I) (v : I → ℝ) (m : ℝ) (hk : 0 < K s) :
    ∑ i ∈ s, (v i-m)^2 = dev s v + K s * (part s v/K s - m)^2 := by
  have he : ∀ a : ℝ, ∑ i ∈ s, (v i-a)^2 =
      (∑ i ∈ s, v i^2) - 2*part s v*a + K s*a^2 := by
    intro a
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,K,part]
  rw [dev,he,he]
  field_simp
  <;> ring

lemma split_q (hs : Split s) (hv : mass v = 0) :
    q v = dev s v + dev sᶜ v + (1/K s+1/L s)*(part s v)^2 := by
  have hk := hs.k
  have hl := hs.l
  have hc : K sᶜ = L s := rfl
  have he : q v = (∑ i ∈ s, (v i-0)^2)+(∑ i ∈ sᶜ, (v i-0)^2) := by
    simp only [sub_zero,Finset.sum_add_sum_compl,q]
  rw [he,shift_sq _ _ _ hk,shift_sq sᶜ v _ (show 0 < K sᶜ from hl),hc,part_neg s hv]
  field_simp
  <;> ring

lemma dot_point (s : Finset I) (u : ℝ) (hv : mass v = 0) :
    dot (point s u) v = (1-u^2)/z (K s) (L s) u * part s v := by
  unfold dot point
  rw [← Finset.sum_add_sum_compl s]
  rw [Finset.sum_congr rfl (fun i hi => congrArg (· * v i) (block_in hi _ _)),
    Finset.sum_congr rfl (fun i hi => congrArg (· * v i) (block_out hi _ _)),
    ← Finset.mul_sum,← Finset.mul_sum]
  unfold part at *
  have ht := part_neg s hv
  unfold part at ht
  rw [ht]
  ring

lemma coeff (hs : Split s) (hu : 0 < u) (he : B (K s) (L s) u = h) :
    (∀ i ∈ s, 4/(D h (point s u) i)^3 = W h (point s u)*(1+α u)) ∧
    (∀ i ∈ sᶜ, 4/(D h (point s u) i)^3 = W h (point s u)*(1+β u)) := by
  have hst := point_stat hs hu he
  have h1 := (stat_iff (point_regular hs hu he) hst.1).mp hst
  have hz := zp hs.k hs.l u
  have ht : 0 < 1+u := by positivity
  have hh : ∀ i, 4/(D h (point s u) i)^3 =
      W h (point s u)*(4*point s u i/D h (point s u) i) := by
    intro i
    rw [show W h (point s u)*(4*point s u i/D h (point s u) i) =
        4*(point s u i*W h (point s u))/D h (point s u) i by ring,← h1]
    ring
  constructor
  · intro i hi
    rw [hh,D_in hi,he,sub_self,add_zero,high,α,point,block_in hi]
    congr 1
    field_simp
    <;> ring
  · intro i hi
    rw [hh,D_out hi,he,sub_self,add_zero,low,β,point,block_out hi]
    congr 1
    field_simp
    <;> ring

lemma first_term {x : I → ℝ} {a : ℝ}
    (ha : ∀ i ∈ s, 4/(D h x i)^3 = W h x*(1+a)) (v : I → ℝ) :
    ∑ i ∈ s, (lin x v i)^2/(D h x i)^3 =
      W h x*(1+a)*∑ i ∈ s, (v i-dot x v)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← ha i hi,lin]
  ring

set_option maxHeartbeats 1200000 in
lemma axis_coeff (hk : 0 < k) (hl : 0 < l) (hu : 0 < u) (a : ℝ) :
    (1+α u)*k*(a/k-(1-u^2)/z k l u*a)^2 +
    (1+β u)*l*(-a/l-(1-u^2)/z k l u*a)^2 - (1/k+1/l)*a^2 =
    -(γ k l u * P k l u)*a^2 := by
  have hz := zp hk hl u
  have ht : 0 < 1+u := by positivity
  unfold α β γ
  field_simp
  <;> unfold z P
  <;> ring

set_option maxHeartbeats 600000 in
theorem normal_form (hs : Split s) (hu : 0 < u) (he : B (K s) (L s) u = h)
    (hv : mass v = 0) :
    H h (point s u) v = W h (point s u) *
      (α u*dev s v + β u*dev sᶜ v - γ (K s) (L s) u * P (K s) (L s) u * (part s v)^2) := by
  obtain ⟨ha,hb⟩ := coeff hs hu he
  rw [H,← Finset.sum_add_sum_compl s,first_term ha,first_term hb,
    shift_sq _ _ _ hs.k,shift_sq sᶜ _ _ (show 0 < K sᶜ from hs.l),
    show K sᶜ = L s from rfl,part_neg s hv,dot_point s u hv,split_q hs hv]
  linear_combination W h (point s u) * (axis_coeff hs.k hs.l hu (part s v))

theorem center_form [Nonempty I] (hd : Regular h (center I)) (hv : mass v = 0) :
    H h (center I) v = N I * (C (N I)-h)/(h+1-1/N I)^3 * q v := by
  have hn : 0 < N I := by unfold N; positivity
  have hp : 0 < h+1-1/N I := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa only [D_center] using hd i
  have he : dot (center I) v = 0 := by
    simp only [dot,center,← Finset.mul_sum,show ∑ i, v i = 0 from hv,mul_zero]
  simp only [H,lin,he,D_center,W,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    zero_sub,mul_pow,neg_sq]
  have aux : ∀ a b : ℝ, (∑ i, a*v i^2/b) = a*q v/b := by
    intro a b
    simp only [q,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  rw [aux,← show N I = (Fintype.card I : ℝ) from rfl]
  suffices ∀ d : ℝ, 0 < d → d = h+1-1/N I →
      2^2*q v/d^3 - N I * (1/d^2)*q v = N I*(C (N I)-h)/d^3*q v from
    this _ hp rfl
  intro d hd heq
  have hd' : N I*(C (N I)-h) = 4-N I*d := by
    rw [heq,C]
    field_simp
    <;> ring
  rw [hd']
  field_simp
  <;> ring

end CauchySimplex
end

noncomputable section
open Set Filter
open scoped Topology
namespace CauchySimplex
variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {u w h k l : ℝ}

def A (k l h u : ℝ) := high k l u + (h-B k l u)
def E (k l h u : ℝ) := low k l u + (h-B k l u)
def scale (k l u : ℝ) := 4*(k+l)*u/(z k l u)^3

set_option maxHeartbeats 600000 in
lemma axis_derivs (hk : 0 < k) (hl : 0 < l) (h u : ℝ) :
    HasDerivAt (A k l h) (scale k l u*l*u^2) u ∧
    HasDerivAt (E k l h) (-(scale k l u*k)) u := by
  have hz := zp hk hl u
  have du := hasDerivAt_id' u
  have dz : HasDerivAt (z k l) _ u := ((du.pow 2).const_mul l).const_add k
  have db := (B_deriv hk hl u).const_sub h
  constructor
  · convert ((((du.const_mul 2).mul (du.const_add 1)).div dz hz.ne').add db) using 1
    unfold scale
    field_simp
    <;> unfold z P
    <;> ring
  · convert ((((du.const_add 1).const_mul 2).div dz hz.ne').add db) using 1
    unfold scale
    field_simp
    <;> unfold z P
    <;> ring

def curve (s : Finset I) (h : ℝ) (u : ℝ) := F h (point s u)

lemma axis_pos (hs : Split s) (hh : 0 < h) (u : ℝ) :
    0 < A (K s) (L s) h u ∧ 0 < E (K s) (L s) h u := by
  obtain ⟨i,hi⟩ := hs.1
  obtain ⟨j,hj⟩ := hs.2
  exact ⟨by simpa only [D_in hi,A] using regular_pos hh (point s u) i,
    by simpa only [D_out hj,E] using regular_pos hh (point s u) j⟩

lemma axis_value (s : Finset I) (h : ℝ) :
    curve s h = fun t => K s*(A (K s) (L s) h t)⁻¹ + L s*(E (K s) (L s) h t)⁻¹ := by
  funext t
  exact sum_blocks (s:=s) (f:=fun i => (D h (point s t) i)⁻¹)
    (fun _ hi => congrArg Inv.inv (D_in hi t h)) (fun _ hi => congrArg Inv.inv (D_out hi t h))

def multiplier (k l h u : ℝ) :=
  scale k l u*k*l*(1-u)*(A k l h u+u*E k l h u)/((A k l h u)^2*(E k l h u)^2)

lemma axis_calc (k l h u : ℝ) (ha : 0 < A k l h u) (hb : 0 < E k l h u) :
    k*(-(scale k l u*l*u^2)/(A k l h u)^2) + l*(- -(scale k l u*k)/(E k l h u)^2) =
      multiplier k l h u*(h-B k l u) := by
  have he : (1-u)*(h-B k l u) = A k l h u-u*E k l h u := by
    unfold A E high low; ring
  unfold multiplier
  rw [show scale k l u*k*l*(1-u)*(A k l h u+u*E k l h u)/
        ((A k l h u)^2*(E k l h u)^2)*(h-B k l u) =
      scale k l u*k*l*((1-u)*(h-B k l u))*(A k l h u+u*E k l h u)/
        ((A k l h u)^2*(E k l h u)^2) by ring,he]
  field_simp
  <;> ring

lemma curve_deriv (hs : Split s) (hh : 0 < h) (u : ℝ) :
    HasDerivAt (curve s h) (multiplier (K s) (L s) h u*(h-B (K s) (L s) u)) u := by
  obtain ⟨ha,hb⟩ := axis_pos hs hh u
  obtain ⟨da,db⟩ := axis_derivs hs.k hs.l h u
  rw [axis_value,← axis_calc _ _ _ _ ha hb]
  exact ((da.inv ha.ne').const_mul _).add ((db.inv hb.ne').const_mul _)

lemma mult_pos (hs : Split s) (hh : 0 < h) (hu : 0 < u) (hu1 : u < 1) :
    0 < multiplier (K s) (L s) h u := by
  obtain ⟨ha,hb⟩ := axis_pos hs hh u
  have hk := hs.k
  have hl := hs.l
  have hz := zp hk hl u
  have ht := sub_pos.mpr hu1
  unfold multiplier scale; positivity

lemma point_cont (hs : Split s) : Continuous (point s) := by
  apply continuous_pi
  intro i
  have hz : ∀ a, z (K s) (L s) a ≠ 0 := fun a => (zp hs.k hs.l a).ne'
  have hc : Continuous (z (K s) (L s)) := by unfold z; fun_prop
  by_cases hi : i ∈ s
  · simp only [point,block_in hi]
    exact continuous_const.div hc hz
  · simp only [point,block_out (Finset.mem_compl.mpr hi)]
    exact (continuous_id.pow 2).div hc hz

lemma center_point (s : Finset I) : point s 1 = center I := by
  funext i
  simp [point,block,z,total,center]

lemma axis_peak (hs : Split s) (hp : Peak h (point s u)) :
    IsLocalMax (curve s h) u :=
  hp.along (point_cont hs).continuousAt rfl (Eventually.of_forall (point_mass hs))

lemma fold_exclusion (hs : Split s) (hh : 0 < h) (hw : Cut (K s) (L s) w)
    (hwu : w ≤ u) (hw1 : u < 1) (he : B (K s) (L s) u = h) : ¬ Peak h (point s u) := by
  intro hp
  have hc : Continuous (curve s h) := continuous_iff_continuousAt.mpr
    fun t => (curve_deriv hs hh t).continuousAt
  have hm : StrictMonoOn (curve s h) (Icc u 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    have hb := (hw.dec hs.k hs.l) ⟨hwu,hw1.le⟩ ⟨hwu.trans ht.1.le,ht.2.le⟩ ht.1
    rw [he] at hb
    rw [(curve_deriv hs hh t).deriv]
    exact mul_pos (mult_pos hs hh ((hw.pos.trans_le hwu).trans ht.1) ht.2) (sub_pos.mpr hb)
  have hx : ∀ᶠ t in 𝓝 u, curve s h t ≤ curve s h u := axis_peak hs hp
  obtain ⟨t,⟨ht,ht1⟩,ht2⟩ := ((hx.and (eventually_lt_nhds hw1)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] u ≤ 𝓝 u) |>.and
    (show ∀ᶠ t in 𝓝[>] u, u < t from self_mem_nhdsWithin)).exists
  exact not_le_of_gt (hm ⟨le_rfl,hw1.le⟩ ⟨le_of_lt ht2,ht1.le⟩ ht2) ht

lemma center_exclusion (hs : Split s) (hh : 0 < h) (hsz : K s < L s)
    (he : h ≤ C (N I)) : ¬ Peak h (center I) := by
  intro hp
  obtain ⟨w,hw,hw1⟩ := cut_exists hs.k hs.l
  have hc : Continuous (curve s h) := continuous_iff_continuousAt.mpr
    fun t => (curve_deriv hs hh t).continuousAt
  have hm : StrictAntiOn (curve s h) (Icc w 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    have hb := (hw.dec hs.k hs.l) (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hw.le) ht.2
    rw [B_one hs.k hs.l,total] at hb
    rw [(curve_deriv hs hh t).deriv]
    exact mul_neg_of_pos_of_neg (mult_pos hs hh (hw.pos.trans ht.1) ht.2) (sub_neg.mpr (he.trans_lt hb))
  rw [← center_point s] at hp
  have hx : ∀ᶠ t in 𝓝 (1:ℝ), curve s h t ≤ curve s h 1 := axis_peak hs hp
  obtain ⟨t,⟨ht,ht1⟩,ht2⟩ := ((hx.and (lt_mem_nhds (hw1.mpr hsz))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1) |>.and
    (show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin)).exists
  exact not_le_of_gt (hm ⟨ht1.le,le_of_lt ht2⟩ ⟨hw.le,le_rfl⟩ ht2) ht

end CauchySimplex
end

noncomputable section
open Set Filter
open scoped Topology
namespace CauchySimplex

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {x v : I → ℝ}
  {s : Finset I} {h w u : ℝ}

lemma W_pos (hd : Regular h x) : 0 < W h x := Finset.sum_pos
  (fun r _ => one_div_pos.mpr (sq_pos_of_pos (hd r))) Finset.univ_nonempty

lemma one_split (hn : 2 < N I) (i : I) : Split ({i} : Finset I) := by
  have hk : K ({i} : Finset I) = 1 := by simp [K]
  have hl : 0 < L ({i} : Finset I) := by linarith [total ({i} : Finset I)]
  exact ⟨Finset.singleton_nonempty _,Finset.card_pos.mp (by unfold L at hl; exact_mod_cast hl)⟩

lemma lone (i : I) (v : I → ℝ) : dev {i} v = 0 := by simp [dev,part,K]

lemma center_max (hh : 0 < h) (hc : C (N I) < h) : StrictPeak h (center I) := by
  have hd := regular_pos hh (center I)
  apply strong_max hd (center_stat hd)
  intro v hv hv0
  rw [center_form hd hv]
  have hn : 0 < N I := by unfold N; positivity
  have hp : 0 < h+1-1/N I := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa only [D_center] using hd i
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hn (sub_neg.mpr hc)) (by positivity)) (q_pos hv0)

lemma vertex_max (hh : 0 < h) (hs : Split s) (hi : ∃ i, s = {i})
    (hu : 0 < u) (hu1 : u < 1) (he : B (K s) (L s) u = h) (hp : 0 < P (K s) (L s) u) :
    StrictPeak h (point s u) := by
  have hd := regular_pos hh (point s u)
  apply strong_max hd (point_stat hs hu he)
  intro v hv hv0
  have hzero : dev s v = 0 := by obtain ⟨i,rfl⟩ := hi; exact lone i v
  rw [normal_form hs hu he hv,hzero,mul_zero,zero_add]
  obtain ⟨_,hb,hg⟩ := signs hs.k hs.l hu hu1
  apply mul_neg_of_pos_of_neg (W_pos hd)
  have hdev := dev_nonneg sᶜ v
  have ht := mul_pos hg hp
  by_cases ha : part s v = 0
  · have hvp := q_pos hv0
    rw [split_q hs hv,hzero,ha] at hvp
    rw [ha,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_neg_of_neg_of_pos hb (by linarith)
  · exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hb.le hdev).trans_lt
      (mul_pos ht (sq_pos_of_ne_zero ha)))

lemma vertex_only (hh : 0 < h) (hs : Split s)
    (hu : 0 < u) (hu1 : u < 1) (he : B (K s) (L s) u = h) (hp : Peak h (point s u)) :
    ∃ i, s = {i} := by
  obtain ⟨i,hi⟩ := hs.1
  by_contra! hn
  have hex : ∃ j ∈ s, j ≠ i := by
    by_contra! ha
    apply hn i
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨ha j,fun hj => hj.symm ▸ hi⟩
  obtain ⟨j,hj,hji⟩ := hex
  let v := fun a => (if a=i then (1:ℝ) else 0) - (if a=j then (1:ℝ) else 0)
  have hv : mass v = 0 := by simp [mass,v,Finset.sum_sub_distrib]
  have hneq : v ≠ 0 := by
    intro heq
    have := congrFun heq j
    simp [v,hji] at this
  have ha : part s v = 0 := by simp [part,v,Finset.sum_sub_distrib,hi,hj]
  have hb : dev sᶜ v = 0 := by
    rw [dev,part_neg s hv,ha]
    apply Finset.sum_eq_zero
    intro a hat
    have ht := Finset.mem_compl.mp hat
    have h1 : a ≠ i := by rintro rfl; contradiction
    have h2 : a ≠ j := by rintro rfl; contradiction
    simp [v,h1,h2]
  have hd : 0 < dev s v := by
    have := q_pos hneq
    simpa [split_q hs hv,hb,ha] using this
  have ht := hp.nonpos (regular_pos hh _) hv
  rw [normal_form hs hu he hv,hb,ha] at ht
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
  exact not_lt_of_ge ht (mul_pos (W_pos (regular_pos hh _)) (mul_pos (signs hs.k hs.l hu hu1).1 hd))


lemma one_k (i : I) : K ({i} : Finset I) = 1 := by simp [K]
lemma one_l (i : I) : L ({i} : Finset I) = N I - 1 := by
  linarith [total ({i} : Finset I),one_k i]

def Outer (i : I) (u : ℝ) := point {i} u

lemma outer_distinct (hn : 2 < N I) (hu : 0 < u) (hu1 : u < 1) (i j : I) (hij : i ≠ j) :
    Outer i u i > Outer j u i := by
  have hl : 0 < N I-1 := by linarith
  have hz := zp one_pos hl u
  simp only [Outer,point,one_k,one_l,block,Finset.mem_singleton,hij,if_true,if_false]
  exact (div_lt_div_iff_of_pos_right hz).mpr (by nlinarith)

lemma outer_inj (hn : 2 < N I) (hu : 0 < u) (hu1 : u < 1) :
    Function.Injective (fun i : I => Outer i u) := by
  intro i j he
  by_contra hij
  exact (outer_distinct hn hu hu1 i j hij).ne' (congrFun he i)

lemma outer_ne (hn : 2 < N I) (hu : 0 < u) (hu1 : u < 1) (i : I) :
    center I ≠ Outer i u := by
  obtain ⟨j,hj⟩ := (one_split hn i).2
  have hl : 0 < N I-1 := by linarith
  have hz := zp one_pos hl u
  intro he
  have hj' : j ≠ i := by simpa using hj
  have ht : Outer i u i = Outer i u j := by rw [← he]; rfl
  simp only [Outer,point,one_k,one_l,block,Finset.mem_singleton,hj',if_true,if_false] at ht
  have := (div_left_inj' hz.ne').mp ht
  nlinarith

def vertexLaw (I : Type) [Fintype I] (w h u : ℝ) :=
  0 < u ∧ u < w ∧ B 1 (N I-1) u = h

lemma maximum_law (hn : 2 < N I) (hh : 0 < h) (hw : Cut 1 (N I-1) w) :
    Peak h x ↔ (C (N I) < h ∧ x = center I) ∨
      (∃ u : ℝ, vertexLaw I w h u ∧ ∃ i, x = Outer i u) := by
  constructor
  · intro hp
    rcases (classification (regular_pos hh x)).mp (hp.stat (regular_pos hh x)) with
      rfl|⟨s,hs,u,hu,hu1,he,rfl⟩
    · left
      refine ⟨?_,rfl⟩
      obtain ⟨i⟩ := ‹Nonempty I›
      exact lt_of_not_ge fun hc => center_exclusion (one_split hn i) hh
        (by rw [one_k,one_l]; linarith) hc hp
    · right
      obtain ⟨i,rfl⟩ := vertex_only hh hs hu hu1 he hp
      have hw' : Cut (K ({i} : Finset I)) (L ({i} : Finset I)) w := by
        rw [one_k,one_l]; exact hw
      have huw : u < w := lt_of_not_ge fun hge => fold_exclusion hs hh hw' hge hu1 he hp
      rw [one_k,one_l] at he
      exact ⟨u,⟨hu,huw,he⟩,i,rfl⟩
  · rintro (⟨hc,rfl⟩|⟨u,⟨hu,huw,he⟩,i,rfl⟩)
    · exact (center_max hh hc).peak
    · exact (vertex_max hh (one_split hn i) ⟨i,rfl⟩ hu (huw.trans_le hw.le)
        (by rw [one_k,one_l]; exact he)
        (by rw [one_k,one_l]; exact hw.left u hu.le huw)).peak


theorem bandwidth (hn : 2 < N I) :
    ∃ w, Cut 1 (N I-1) w ∧ w < 1 ∧ max 0 (C (N I)) < B 1 (N I-1) w ∧
      ∀ h : ℝ, 0 < h →
      ((∃! u, vertexLaw I w h u) ↔ h < B 1 (N I-1) w) ∧
      (∀ u, vertexLaw I w h u → h < B 1 (N I-1) w) ∧
      (∀ x : I → ℝ, Peak h x ↔ (C (N I) < h ∧ x = center I) ∨
        (∃ u : ℝ, vertexLaw I w h u ∧ ∃ i, x = Outer i u)) := by
  have hl : 0 < N I-1 := by linarith
  obtain ⟨w,hw,hw1⟩ := cut_exists one_pos hl
  have ht := hw1.mpr (by linarith)
  refine ⟨w,hw,ht,?_,fun h hh => ⟨?_,?_,fun _ => maximum_law hn hh hw⟩⟩
  · simpa [show 1+(N I-1) = N I by ring] using hw.above one_pos hl ht
  · simpa only [vertexLaw,one_div,inv_one,sub_self,hh,true_and,and_assoc]
      using hw.outer (h:=h) one_pos hl
  · rintro u ⟨hu,huw,rfl⟩
    exact (hw.inc one_pos hl) ⟨hu.le,huw.le⟩ ⟨hw.pos.le,le_rfl⟩ huw

end CauchySimplex


namespace CauchySimplex
open Set
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem count_peaks (hn : 2 < N I) :
    ∃ M : ℝ, max 0 (C (N I)) < M ∧ ∀ h : ℝ, 0 < h →
      ∃ peaks : Finset (I → ℝ), (∀ x, x ∈ peaks ↔ Peak h x) ∧
        peaks.card = (if C (N I) < h then 1 else 0) +
          (if h < M then Fintype.card I else 0) := by
  classical
  obtain ⟨w,hw,hw1,ht,hall⟩ := bandwidth hn
  refine ⟨B 1 (N I-1) w,ht,fun h hh => ?_⟩
  obtain ⟨hun,hle,he⟩ := hall h hh
  by_cases ha : h < B 1 (N I-1) w
  · obtain ⟨u,hu,huniq⟩ := hun.mpr ha
    have hlt := hu.2.1.trans hw1
    let t := Finset.univ.image fun i : I => Outer i u
    have hcard : t.card = Fintype.card I := by
      exact (Finset.card_image_of_injective _ (outer_inj hn hu.1 hlt)).trans Finset.card_univ
    have hmem : ∀ x : I → ℝ, Peak h x ↔ (C (N I) < h ∧ x = center I) ∨ x ∈ t := by
      intro x
      rw [he]
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨v,hv,i,rfl⟩
        rw [huniq v hv]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · intro hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        exact ⟨u,hu,i,rfl⟩
    have hcen : center I ∉ t := by
      intro hc
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
      exact outer_ne hn hu.1 hlt i hi.symm
    by_cases hc : C (N I) < h
    · refine ⟨insert (center I) t, fun x => by simp [hmem,hc],?_⟩
      rw [Finset.card_insert_of_not_mem hcen,hcard,if_pos hc,if_pos ha,add_comm]
    · exact ⟨t,fun x => by simp [hmem,hc],by simp [hc,ha,hcard]⟩
  · have hmem : ∀ x : I → ℝ, Peak h x ↔ C (N I) < h ∧ x = center I := by
      intro x
      rw [he,or_iff_left]
      rintro ⟨u,hu,_⟩
      exact ha (hle u hu)
    by_cases hc : C (N I) < h
    · exact ⟨{center I},fun x => by simp [hmem,hc],by simp [hc,ha]⟩
    · exact ⟨∅,fun x => by simp [hmem,hc],by simp [hc,ha]⟩

#print axioms first
#print axioms second
#print axioms classification
#print axioms cut_exists
#print axioms Cut.outer
#print axioms Cut.inner
#print axioms center_form
#print axioms normal_form
#print axioms signs
#print axioms maximum_law
#print axioms bandwidth
#print axioms count_peaks
end CauchySimplex
end

noncomputable section
namespace CauchySimplex

variable {I : Type} [Fintype I] [DecidableEq I]
  {s : Finset I} {i j : I} {v : I → ℝ} {h u : ℝ}

/-- One dependent coordinate per group. -/
def fill (s : Finset I) (i : I) (a : I → ℝ) (r : I) :=
  if r = i then -part (s.erase i) a else a r

def metricBlock (s : Finset I) (i : I) (a : I → ℝ) :=
  (∑ r ∈ s.erase i, a r^2) + (part (s.erase i) a)^2

lemma fill_zero (hi : i ∈ s) (a : I → ℝ) :
    part s (fill s i a) = 0 := by
  rw [part,← Finset.sum_erase_add _ _ hi]
  have he : ∑ r ∈ s.erase i, fill s i a r = part (s.erase i) a :=
    Finset.sum_congr rfl fun r hr => if_neg (Finset.mem_erase.mp hr).1
  rw [he]
  simp [fill]

lemma metric_pos (i : I) (a : I → ℝ) (ha : ∃ r ∈ s.erase i, a r ≠ 0) :
    0 < metricBlock s i a := by
  obtain ⟨r,hr,hne⟩ := ha
  exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨r,hr,sq_pos_of_ne_zero hne⟩) (sq_nonneg _)

lemma block_freedom (hi : i ∈ s) (hk : 0 < K s) (a : I → ℝ) (c : ℝ)
    (he : ∀ r ∈ s, v r = fill s i a r + c/K s) :
    part s v = c ∧ dev s v = metricBlock s i a := by
  have hc : part s v = c := by
    unfold part
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    change part s (fill s i a)+K s*(c/K s) = c
    rw [fill_zero hi,zero_add]
    field_simp
  refine ⟨hc,?_⟩
  rw [dev,hc,← Finset.sum_erase_add _ _ hi,metricBlock]
  congr 1
  · apply Finset.sum_congr rfl
    intro r hr
    rw [he r (Finset.mem_erase.mp hr).2,add_sub_cancel_right,fill,
      if_neg (Finset.mem_erase.mp hr).1]
  · rw [he i hi,add_sub_cancel_right,fill,if_pos rfl,neg_sq]

def assemble (s : Finset I) (i j : I) (a b : I → ℝ) (c : ℝ) (r : I) :=
  if r ∈ s then fill s i a r + c/K s else fill sᶜ j b r + (-c)/L s

theorem free_form (hs : Split s) (hi : i ∈ s) (hj : j ∈ sᶜ)
    (hu : 0 < u) (he : B (K s) (L s) u = h) (a b : I → ℝ) (c : ℝ) :
    let v := assemble s i j a b c
    mass v = 0 ∧ part s v = c ∧
    H h (point s u) v = W h (point s u) *
      (α u * metricBlock s i a + β u * metricBlock sᶜ j b -
        γ (K s) (L s) u * P (K s) (L s) u * c^2) ∧
    (s.erase i).card = s.card-1 ∧ (sᶜ.erase j).card = sᶜ.card-1 := by
  let v := assemble s i j a b c
  obtain ⟨ha,hda⟩ := block_freedom (v:=v) hi hs.k a c (fun r hr => if_pos hr)
  obtain ⟨hb,hdb⟩ := block_freedom (v:=v) hj hs.l b (-c)
    (fun r hr => if_neg (Finset.mem_compl.mp hr))
  have hm : mass v = 0 := by
    rw [mass,← Finset.sum_add_sum_compl s]
    exact (congrArg₂ (· + ·) ha hb).trans (add_neg_cancel c)
  refine ⟨hm,ha,?_,Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hj⟩
  dsimp only
  rw [normal_form hs hu he hm,hda,hdb,ha]

#print axioms free_form
#print axioms metric_pos
end CauchySimplex
end

namespace CauchySimplex
variable {I : Type} [Fintype I] [DecidableEq I] {s t : Finset I} {u w : ℝ}

/-- The large group can be read off from the point alone. -/
lemma recover_group (hs : Split s) (hu : 0 < u) (hu1 : u < 1) (i : I) :
    i ∈ s ↔ ∃ j, point s u j < point s u i := by
  have hz := zp hs.k hs.l u
  have hlt : u^2/z (K s) (L s) u < 1/z (K s) (L s) u :=
    (div_lt_div_iff_of_pos_right hz).mpr (by nlinarith)
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := hs.2
    exact ⟨j,by rw [point,block_out hj,block_in hi]; exact hlt⟩
  · rintro ⟨j,hj⟩
    by_contra hn
    rw [point,block_out (Finset.mem_compl.mpr hn)] at hj
    by_cases hjs : j ∈ s
    · rw [block_in hjs] at hj
      exact (not_lt_of_ge hlt.le) hj
    · rw [block_out (Finset.mem_compl.mpr hjs)] at hj
      exact lt_irrefl _ hj

theorem unique_parameters (hs : Split s) (ht : Split t) (hu : 0 < u) (hu1 : u < 1)
    (hw : 0 < w) (hw1 : w < 1) (he : point s u = point t w) :
    s = t ∧ u = w := by
  have hst : s = t := by
    ext i
    rw [recover_group hs hu hu1,recover_group ht hw hw1,he]
  subst t
  obtain ⟨i,hi⟩ := hs.1
  have hh := congrFun he i
  simp only [point,block_in hi,one_div] at hh
  have hz := inv_injective hh
  have hl := hs.l
  unfold z at hz
  have heq : u^2 = w^2 := mul_left_cancel₀ hl.ne' (add_left_cancel hz)
  exact ⟨rfl,by nlinarith⟩

lemma restore_group {i : I} (hi : i ∈ s) (hk : 0 < K s)
    (v : I → ℝ) (r : I) (hr : r ∈ s) :
    fill s i (fun a => v a - part s v/K s) r + part s v/K s = v r := by
  let a := fun j => v j - part s v/K s
  have ha : part s a = 0 := by
    unfold part a
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    change part s v - K s*(part s v/K s) = 0
    field_simp
  have eq : fill s i a r = a r := by
    by_cases hri : r = i
    · subst r
      rw [part,← Finset.sum_erase_add _ _ hi] at ha
      rw [fill,if_pos rfl,part]
      linarith
    · exact if_neg hri
  exact (congrArg (· + part s v/K s) eq).trans (sub_add_cancel _ _)

theorem restore {i j : I} (hs : Split s) (hi : i ∈ s) (hj : j ∈ sᶜ)
    {v : I → ℝ} (hv : mass v = 0) :
    assemble s i j (fun a => v a-part s v/K s)
      (fun b => v b-part sᶜ v/K sᶜ) (part s v) = v := by
  funext r
  by_cases hr : r ∈ s
  · rw [assemble,if_pos hr]
    exact restore_group hi hs.k v r hr
  · rw [assemble,if_neg hr,← part_neg s hv]
    exact restore_group hj hs.l v r (Finset.mem_compl.mpr hr)

#print axioms unique_parameters
#print axioms restore
#print axioms strong_max
#print axioms fold_exclusion
#print axioms center_exclusion
end CauchySimplex

noncomputable section
open Set Filter
open scoped Topology
namespace CauchySimplex
variable {I : Type} [Fintype I] {h u w : ℝ} {x v : I → ℝ}

def Valley (h : ℝ) (x : I → ℝ) :=
  mass x = 1 ∧ IsLocalMinOn (F h) (plane I) x
def StrictValley (h : ℝ) (x : I → ℝ) :=
  mass x = 1 ∧ ∀ᶠ y in 𝓝 x, mass y = 1 → y ≠ x → F h x < F h y

lemma Valley.along {f : ℝ → I → ℝ} {a : ℝ} (hp : Valley h x)
    (hc : ContinuousAt f a) (he : f a = x)
    (hm : ∀ᶠ t in 𝓝 a, mass (f t) = 1) : IsLocalMin (fun t => F h (f t)) a := by
  have hm' : ∀ᶠ y in 𝓝[plane I] x, F h x ≤ F h y := hp.2
  rw [eventually_nhdsWithin_iff] at hm'
  change Tendsto f (𝓝 a) (𝓝 (f a)) at hc
  rw [he] at hc
  change ∀ᶠ t in 𝓝 a, F h (f a) ≤ F h (f t)
  rw [he]
  filter_upwards [hm,hc.eventually hm'] with t ht hle
  exact hle ht

lemma StrictValley.valley (hs : StrictValley h x) : Valley h x := by
  refine ⟨hs.1,?_⟩
  change ∀ᶠ y in 𝓝[plane I] x, F h x ≤ F h y
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hs.2] with y hy hym
  by_cases he : y = x
  · rw [he]
  · exact (hy hym he).le

lemma Valley.stat (hp : Valley h x) (hd : Regular h x) : Stationary h x := by
  refine ⟨hp.1,fun v hv => ?_⟩
  have hr := hp.along (f:=ray x v) (by unfold ray; fun_prop) (ray_zero x v)
    (Eventually.of_forall fun t => by rw [mass_ray,hv,hp.1]; ring)
  have hder := first hd v
  rwa [hr.hasDerivAt_eq_zero hder] at hder

lemma Valley.nonneg (hp : Valley h x) (hd : Regular h x) (hv : mass v = 0) :
    0 ≤ H h x v := by
  by_contra! hh
  have hc : Tendsto (fun t : ℝ => (t,v)) (𝓝[>] 0) (𝓝 (0,v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have he := hp.along (f:=ray x v) (by unfold ray; fun_prop) (ray_zero x v)
    (Eventually.of_forall fun t => by rw [mass_ray,hv,hp.1]; ring)
  have hle : ∀ᶠ t in 𝓝[>] (0:ℝ), F h (ray x v 0) ≤ F h (ray x v t) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds he
  have hgt : ∀ᶠ p : ℝ × (I → ℝ) in 𝓝 (0,v), remF h x p.2 p.1 < 0 :=
    (rem_cont hd v).eventually (eventually_lt_nhds (by simpa [rem_zero] using hh))
  obtain ⟨t,ht,hreg,hpos,hle'⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((hc.eventually (rem_near hd v)).and ((hc.eventually hgt).and hle))).exists
  rw [ray_zero] at hle'
  apply not_lt_of_ge (sub_nonneg.mpr hle')
  rw [remainder hd (hp.stat hd) hv (t:=t) hreg]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < t from ht)) hpos

lemma strong_min (hd : Regular h x) (hs : Stationary h x)
    (hn : ∀ v, mass v = 0 → v ≠ 0 → 0 < H h x v) : StrictValley h x := by
  let T := Metric.sphere (0 : I → ℝ) 1 ∩ {v | mass v = 0}
  have ht : IsCompact T := (isCompact_sphere _ _).inter_right
    (isClosed_eq (show Continuous (mass (I:=I)) by unfold mass; fun_prop) continuous_const)
  let U := {p : ℝ × (I → ℝ) | Regular h (ray x p.2 p.1) ∧ 0 < remF h x p.2 p.1}
  have hu : {(0:ℝ)} ×ˢ T ⊆ interior U := by
    rintro ⟨t,v⟩ ⟨ht0,hv,hvm⟩
    change t = 0 at ht0
    subst t
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    apply mem_interior_iff_mem_nhds.mpr
    exact (rem_near hd v).and ((rem_cont hd v).eventually
      (lt_mem_nhds (by simpa [rem_zero] using hn v hvm hv0)))
  obtain ⟨A,G,ha,_,hz,hg,hsub⟩ := generalized_tube_lemma isCompact_singleton ht
    isOpen_interior hu
  have hc : Continuous (fun y => ‖y-x‖) := by fun_prop
  have hh : ∀ᶠ y in 𝓝 x, ‖y-x‖ ∈ A :=
    hc.continuousAt.eventually (ha.eventually_mem (by simpa using hz (mem_singleton (0:ℝ))))
  refine ⟨hs.1,?_⟩
  filter_upwards [hh] with y hy hym hyx
  let t := ‖y-x‖
  let v := t⁻¹ • (y-x)
  have ht0 : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  have hvm : mass v = 0 := by
    simp only [mass,v,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,← Finset.mul_sum,
      Finset.sum_sub_distrib]
    change t⁻¹ * (mass y - mass x) = 0
    rw [hym,hs.1,sub_self,mul_zero]
  have hv : v ∈ T := by
    refine ⟨?_,hvm⟩
    rw [Metric.mem_sphere,dist_zero_right]
    rw [show v = t⁻¹ • (y-x) from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht0).le]
    exact inv_mul_cancel₀ ht0.ne'
  have huv : (t,v) ∈ U := interior_subset (hsub ⟨hy,hg hv⟩)
  have he : ray x v t = y := by
    rw [ray,show v = t⁻¹ • (y-x) from rfl,smul_smul,mul_inv_cancel₀ ht0.ne',one_smul]
    exact add_sub_cancel _ _
  apply sub_pos.mp
  conv_rhs => lhs; rw [← he]
  rw [remainder hd hs hvm huv.1]
  exact mul_pos (sq_pos_of_pos ht0) huv.2



variable [DecidableEq I] [Nonempty I] {s : Finset I}

lemma rising_excludes_min (hs : Split s) (hh : 0 < h) (hw : Cut (K s) (L s) w)
    (hu : 0 < u) (huw : u ≤ w) (he : B (K s) (L s) u ≤ h) :
    ¬ Valley h (point s u) := by
  intro hp
  have hc : Continuous (curve s h) := continuous_iff_continuousAt.mpr
    fun t => (curve_deriv hs hh t).continuousAt
  have hm : StrictMonoOn (curve s h) (Icc 0 u) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    rw [interior_Icc]
    intro t ht
    have hb := (hw.inc hs.k hs.l) ⟨ht.1.le,ht.2.le.trans huw⟩ ⟨hu.le,huw⟩ ht.2
    rw [(curve_deriv hs hh t).deriv]
    exact mul_pos (mult_pos hs hh ht.1 (ht.2.trans_le (huw.trans hw.le)))
      (sub_pos.mpr (hb.trans_le he))
  have hx : ∀ᶠ t in 𝓝 u, curve s h u ≤ curve s h t :=
    hp.along (point_cont hs).continuousAt rfl (Eventually.of_forall (point_mass hs))
  obtain ⟨t,⟨ht,ht1⟩,ht2⟩ := ((hx.and (lt_mem_nhds hu)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] u ≤ 𝓝 u) |>.and
    (show ∀ᶠ t in 𝓝[<] u, t < u from self_mem_nhdsWithin)).exists
  exact not_le_of_gt (hm ⟨ht1.le,ht2.le⟩ ⟨hu.le,le_rfl⟩ ht2) ht

lemma point_not_min (hh : 0 < h) (hs : Split s) (hu : 0 < u) (hu1 : u < 1)
    (he : B (K s) (L s) u = h) : ¬ Valley h (point s u) := by
  obtain ⟨w,hw,hw1⟩ := cut_exists hs.k hs.l
  rcases le_or_gt u w with huw|hwu
  · exact rising_excludes_min hs hh hw hu huw he.le
  intro hp
  have hkl := hw1.mp (hwu.trans hu1)
  obtain ⟨i,hi⟩ := hs.1
  obtain ⟨j,hj⟩ := hs.2
  have hcard : s.card < sᶜ.card := by unfold K L at hkl; exact_mod_cast hkl
  have hpos := Finset.card_pos.mpr hs.1
  have hex : (sᶜ.erase j).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hzero
    have ha := Finset.card_erase_of_mem hj
    rw [hzero,Finset.card_empty] at ha
    omega
  obtain ⟨r,hr⟩ := hex
  have hn := metric_pos (s:=sᶜ) j (fun _ => 1) ⟨r,hr,one_ne_zero⟩
  obtain ⟨hv,_,hf,_,_⟩ := free_form hs hi hj hu he (fun _ => 0) (fun _ => 1) 0
  have ht := hp.nonneg (regular_pos hh _) hv
  have hz : metricBlock s i (fun _ => 0) = 0 := by simp [metricBlock,part]
  rw [hf,hz] at ht
  simp only [mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero] at ht
  exact not_lt_of_ge ht (mul_neg_of_pos_of_neg (W_pos (regular_pos hh _))
    (mul_neg_of_neg_of_pos (signs hs.k hs.l hu hu1).2.1 hn))

lemma center_min (hh : 0 < h) (hc : h < C (N I)) : StrictValley h (center I) := by
  have hd := regular_pos hh (center I)
  apply strong_min hd (center_stat hd)
  intro v hv hv0
  rw [center_form hd hv]
  have hn : 0 < N I := by unfold N; positivity
  have hp : 0 < h+1-1/N I := by
    obtain ⟨i⟩ := ‹Nonempty I›
    simpa only [D_center] using hd i
  exact mul_pos (div_pos (mul_pos hn (sub_pos.mpr hc)) (by positivity)) (q_pos hv0)

theorem minimum_law (hn : 2 < N I) (hh : 0 < h) :
    Valley h x ↔ h < C (N I) ∧ x = center I := by
  constructor
  · intro hp
    rcases (classification (regular_pos hh x)).mp (hp.stat (regular_pos hh x)) with
      rfl|⟨s,hs,u,hu,hu1,he,rfl⟩
    · refine ⟨?_,rfl⟩
      by_contra! hc
      obtain ⟨i⟩ := ‹Nonempty I›
      let s := ({i} : Finset I)ᶜ
      have hs : Split s := ⟨(one_split hn i).2,by simp [s]⟩
      have hk : K s = N I-1 := one_l i
      have hl : L s = 1 := by linarith [total s]
      obtain ⟨w,hw,hw1⟩ := cut_exists hs.k hs.l
      have hw' : 1 ≤ w := le_of_not_gt (fun ha => by linarith [hw1.mp ha])
      rw [← center_point s] at hp
      exact rising_excludes_min hs hh hw one_pos hw'
        (by rw [B_one hs.k hs.l,total]; exact hc) hp
    · exact (point_not_min hh hs hu hu1 he hp).elim
  · rintro ⟨hc,rfl⟩
    exact (center_min hh hc).valley

#print axioms center_min
#print axioms point_not_min
#print axioms minimum_law
end CauchySimplex
end
