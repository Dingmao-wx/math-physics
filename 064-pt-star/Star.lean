import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Real coordinates for the roots in the upper half-plane. -/
noncomputable section
namespace Star
open Real

def disc (n b u : ℝ) := u^2 - b^2 + 4*n

def width (n b u : ℝ) := √((disc n b u)^2 + 4*(b*u)^2)

def tilt (n b u : ℝ) := √((width n b u - disc n b u)/2)

/-- Squared separation. Its equality to the minimum of the six
    squared Euclidean distances is proved in StarSpectrum. -/
def gapSq (n b u : ℝ) := min (width n b u) ((b - tilt n b u)^2)

structure Chart (n b u a t : ℝ) : Prop where
  hn : 0 < n
  hb : 0 < b
  ht : 0 ≤ t
  re : a^2 - t^2 = disc n b u
  im : a*t = b*u

variable {n b u v a c t s : ℝ}

theorem chart_exists (hn : 0 < n) (hb : 0 < b) (u : ℝ) :
    ∃ a t, Chart n b u a t := by
  have hw : (width n b u)^2 = (disc n b u)^2 + 4*(b*u)^2 :=
    Real.sq_sqrt (by positivity)
  have hd : |disc n b u| ≤ width n b u := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (b*u)])
  obtain ⟨h₁, h₂⟩ := abs_le.mp hd
  let a := √((width n b u + disc n b u)/2)
  let t := tilt n b u
  have ha : a^2 = (width n b u + disc n b u)/2 := Real.sq_sqrt (by linarith)
  have ht : t^2 = (width n b u - disc n b u)/2 := Real.sq_sqrt (by linarith)
  have hr : a^2 - t^2 = disc n b u := by linarith
  have hi : (a*t)^2 = (b*u)^2 := by
    rw [mul_pow a, ha, ht]
    linear_combination hw / 4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · exact ⟨a,t,hn,hb,Real.sqrt_nonneg _,hr,h⟩
  · exact ⟨-a,t,hn,hb,Real.sqrt_nonneg _,by rwa [neg_sq],by rw [neg_mul,h,neg_neg]⟩

namespace Chart

theorem solve (p : Chart n b u a t) :
    width n b u = a^2 + t^2 ∧ tilt n b u = t := by
  have h : width n b u = a^2 + t^2 := by
    unfold width
    rw [← p.re, ← p.im, show (a^2-t^2)^2+4*(a*t)^2 = (a^2+t^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  refine ⟨h, ?_⟩
  unfold tilt
  rw [h, ← p.re, show (a^2+t^2-(a^2-t^2))/2 = t^2 by ring, Real.sqrt_sq p.ht]

theorem gap (p : Chart n b u a t) :
    gapSq n b u = min (a^2 + t^2) ((b-t)^2) := by
  rw [gapSq, p.solve.1, p.solve.2]

theorem curve (p : Chart n b u a t) :
    (a^2+b^2)*(b^2-t^2) = 4*n*b^2 := by
  have h := p.re
  unfold disc at h
  linear_combination b^2 * h - (a*t+b*u) * p.im

theorem of_curve (hn : 0 < n) (hb : 0 < b) (ht : 0 ≤ t)
    (h : (a^2+b^2)*(b^2-t^2) = 4*n*b^2) (hi : a*t = b*u) :
    Chart n b u a t := by
  refine ⟨hn,hb,ht,?_,hi⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
  unfold disc
  linear_combination h + (a*t+b*u) * hi

theorem bound (p : Chart n b u a t) : t < b := by
  have hb := p.hb
  have hn := p.hn
  have hp : 0 < (a^2+b^2)*(b^2-t^2) := p.curve.symm ▸ (show 0 < 4*n*b^2 by positivity)
  have hd := pos_of_mul_pos_right hp (by positivity)
  nlinarith [p.ht]

theorem more (p : Chart n b u a t) (q : Chart n b v c s) (h : t < s) :
    a^2 < c^2 := by
  have hd : b^2-s^2 < b^2-t^2 := by nlinarith [p.ht]
  have hb := p.hb
  have hm := mul_lt_mul_of_pos_left hd (show 0 < c^2+b^2 by positivity)
  rw [q.curve, ← p.curve] at hm
  have hpos : 0 < b^2-t^2 := by nlinarith [p.ht,p.bound]
  exact lt_of_add_lt_add_right (lt_of_mul_lt_mul_right hm hpos.le)

theorem same (p : Chart n b u a t) (q : Chart n b v c t) :
    a^2 = c^2 ∧ u^2 = v^2 := by
  have hd : 0 < b^2-t^2 := by nlinarith [p.ht,p.bound]
  have ha : a^2 = c^2 :=
    add_right_cancel (mul_right_cancel₀ hd.ne' (p.curve.trans q.curve.symm))
  refine ⟨ha, mul_left_cancel₀ (pow_ne_zero 2 p.hb.ne') ?_⟩
  rw [← mul_pow, ← mul_pow, ← p.im, ← q.im, mul_pow, mul_pow, ha]

end Chart
end Star
end


noncomputable section
namespace Star
open Complex Matrix
open scoped ComplexConjugate

/-- The visible pencil zI-H, with one common amplitude per bundle.
    Rows are left leaf, left hub, right hub, right leaf. -/
def pencil (n g u : ℝ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![z-u, -1, 0, 0;
    -↑n, z-I*g, -1, 0;
    0, -1, z+I*g, -↑n;
    0, 0, -1, z-u]

theorem formula (n g u : ℝ) (z : ℂ) :
    (pencil n g u z).det = (z*(z-u)-n)^2 + ((g:ℂ)^2-1)*(z-u)^2 := by
  rw [det_succ_row_zero]
  rw [Fin.sum_univ_four, add_assoc, add_assoc]
  simp only [det_fin_three, submatrix_apply]
  change (-1:ℂ)^0 * (z-u) *
    ((z-I*g)*(z+I*g)*(z-u) - (z-I*g)*(-↑n)*(-1)
     - (-1)*(-1)*(z-u) + (-1)*(-↑n)*0 + 0*(-1)*(-1) - 0*(z+I*g)*0)
    + ((-1:ℂ)^1 * (-1) *
    ((-↑n)*(z+I*g)*(z-u) - (-↑n)*(-↑n)*(-1) - (-1)*0*(z-u) +
      (-1)*(-↑n)*0 + 0*0*(-1) - 0*(z+I*g)*0) +
      ((-1:ℂ)^2*0*_ + (-1:ℂ)^3*0*_)) = _
  simp only [mul_zero,zero_mul,add_zero]
  linear_combination -((g:ℂ)^2*(z-u)^2) * I_sq

def RealSpectrum (n g u : ℝ) := ∀ z : ℂ, (pencil n g u z).det = 0 → z.im = 0

variable {n g u b a t : ℝ}

lemma real_factor (hn : 0 < n) (s u : ℝ) (z : ℂ)
    (h : (z-s)*(z-u)-n = 0) : z.im = 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_re,zero_im,sub_zero] at hr hi
  have he : z.im * (2*z.re-s-u) = 0 := by linarith
  rcases mul_eq_zero.mp he with e|e
  · exact e
  · have hx : z.re-s = -(z.re-u) := by linarith
    rw [hx] at hr
    nlinarith [sq_nonneg (z.re-u),sq_nonneg z.im]

theorem unbroken (hn : 0 < n) (h : g^2 ≤ 1) (u : ℝ) : RealSpectrum n g u := by
  let s := Real.sqrt (1-g^2)
  have hs : (s:ℂ)^2 = 1-(g:ℂ)^2 := by
    exact_mod_cast (show s^2 = 1-g^2 from Real.sq_sqrt (by linarith))
  intro z hz
  rw [formula] at hz
  have he : ((z-s)*(z-u)-n)*((z-↑(-s))*(z-u)-n) = 0 := by
    rw [ofReal_neg]
    linear_combination hz - (z-u)^2 * hs
  rcases mul_eq_zero.mp he with h₁|h₂
  · exact real_factor hn s u z h₁
  · exact real_factor hn (-s) u z h₂

def first (u b a t : ℝ) : ℂ := ⟨(u+a)/2,(b-t)/2⟩
def second (u b a t : ℝ) : ℂ := ⟨(u-a)/2,(b+t)/2⟩

lemma upper (p : Chart n b u a t) (z : ℂ) :
    (z-first u b a t)*(z-second u b a t) = (z-I*b)*(z-u)-n := by
  have h := p.re
  unfold disc at h
  apply Complex.ext
  · simp only [first,second,mul_re,sub_re,sub_im,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    linarith only [h]
  · simp only [first,second,mul_re,sub_re,sub_im,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    linarith only [p.im]

theorem split (p : Chart n b u a t) (hg : g^2 = 1+b^2) (z : ℂ) :
    (pencil n g u z).det =
    (z-first u b a t)*(z-second u b a t)*
    ((z-conj (first u b a t))*(z-conj (second u b a t))) := by
  have hc := congrArg (fun x : ℂ => conj x) (upper p (conj z))
  simp only [map_sub,map_mul,conj_ofReal,conj_I,starRingEnd_self_apply] at hc
  have he : (g:ℂ)^2 = 1+(b:ℂ)^2 := by exact_mod_cast hg
  rw [formula,upper p,hc,he]
  linear_combination ((b:ℂ)^2*(z-u)^2) * I_sq


def dist2 (z w : ℂ) := (z.re-w.re)^2 + (z.im-w.im)^2

def six (x y z w : ℂ) :=
  min (min (dist2 x y) (dist2 z w))
    (min (min (dist2 x z) (dist2 y w)) (min (dist2 x w) (dist2 y z)))

lemma distances (p : Chart n b u a t) :
    six (first u b a t) (second u b a t) (conj (first u b a t))
      (conj (second u b a t)) = gapSq n b u := by
  have e : six (first u b a t) (second u b a t) (conj (first u b a t))
      (conj (second u b a t)) =
      min (min (a^2+t^2) (a^2+t^2))
        (min (min ((b-t)^2) ((b+t)^2)) (min (a^2+b^2) (a^2+b^2))) := by
    simp only [six,dist2,conj_re,conj_im,first,second]
    congr 1 <;> congr 1 <;> first | ring1 | (congr 1 <;> ring)
  have h₁ : (b-t)^2 ≤ (b+t)^2 := by nlinarith [p.hb,p.ht]
  have h₂ : (b-t)^2 ≤ a^2+b^2 := by nlinarith [p.ht,p.bound,sq_nonneg a]
  rw [e,min_self,min_self,min_eq_left h₁,min_eq_left h₂,p.gap]

/-- A factorization as functions of the complex indeterminate certifies
all four roots with multiplicity and their actual separation. -/
theorem spectral_gap (hn : 0 < n) (hb : 0 < b) (hg : g^2 = 1+b^2) (u : ℝ) :
    ∃ x y : ℂ, 0 < x.im ∧ 0 < y.im ∧
      (∀ z : ℂ, (pencil n g u z).det = (z-x)*(z-y)*((z-conj x)*(z-conj y))) ∧
      six x y (conj x) (conj y) = gapSq n b u := by
  obtain ⟨a,t,p⟩ := chart_exists hn hb u
  exact ⟨first u b a t,second u b a t,by simp [first]; linarith [p.bound],
    by simp [second]; linarith [p.ht],split p hg,distances p⟩

theorem threshold (hn : 0 < n) (g u : ℝ) : RealSpectrum n g u ↔ g^2 ≤ 1 := by
  refine ⟨?_,fun h => unbroken hn h u⟩
  intro h
  by_contra! hg
  have hb := Real.sqrt_pos.mpr (show 0 < g^2-1 by linarith)
  obtain ⟨x,y,hx,_,he,_⟩ := spectral_gap hn hb
    (show g^2 = 1+(Real.sqrt (g^2-1))^2 by rw [Real.sq_sqrt (by linarith)];ring) u
  exact hx.ne' (h x (by rw [he];simp))

end Star
end


noncomputable section
namespace Star
open Real
variable {n b u v a c t s : ℝ}

lemma gap_even (n b u v : ℝ) (h : u^2 = v^2) :
    gapSq n b u = gapSq n b v := by
  simp only [gapSq, tilt, width, disc, mul_pow, h]

/-- A sharp upper bound, witnessed at w, with the full equality set. -/
def Peak (n b w d : ℝ) : Prop :=
  gapSq n b w = d ∧ ∀ v, gapSq n b v ≤ d ∧ (gapSq n b v = d ↔ v^2 = w^2)

lemma peak_of_chart (p : Chart n b u a t)
    (h : (b-t)^2 ≤ a^2+t^2)
    (e : t = 0 ∨ a = 0 ∨ a^2+t^2 = (b-t)^2) :
    Peak n b u ((b-t)^2) := by
  have hu := p.gap.trans (min_eq_right h)
  refine ⟨hu,fun v => ?_⟩
  by_cases hv : v^2 = u^2
  · rw [gap_even n b v u hv, hu]
    exact ⟨le_rfl,iff_of_true rfl hv⟩
  obtain ⟨c,s,q⟩ := chart_exists p.hn p.hb v
  have hl : gapSq n b v < (b-t)^2 := by
    rw [q.gap]
    rcases lt_trichotomy s t with hs | hs | hs
    · have hm := q.more p hs
      rcases e with e | e | e
      · linarith [q.ht]
      · nlinarith [sq_nonneg c]
      · exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith [q.ht])
    · subst s
      exact (hv (q.same p).2).elim
    · exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith [q.bound])
  exact ⟨hl.le, iff_of_false hl.ne hv⟩

theorem low (hn : 0 < n) (hb : 0 < b) (h : b^2 ≤ 2*n) :
    Peak n b 0 (b^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ 4*n-b^2 by linarith)
  have p : Chart n b 0 (√(4*n-b^2)) 0 :=
    ⟨hn,hb,le_rfl,by unfold disc; linarith,by ring⟩
  simpa using peak_of_chart p (by linarith) (.inl rfl)

theorem high (hn : 0 < n) (hb : 0 < b) (h : 16*n ≤ 3*b^2) :
    Peak n b 0 ((b-√(b^2-4*n))^2) := by
  have hs := Real.sq_sqrt (show 0 ≤ b^2-4*n by linarith)
  have ht := Real.sqrt_nonneg (b^2-4*n)
  have p : Chart n b 0 0 (√(b^2-4*n)) :=
    ⟨hn,hb,ht,by unfold disc; linarith,by ring⟩
  have hh : b ≤ 2*√(b^2-4*n) := by nlinarith
  exact peak_of_chart p (by nlinarith) (.inr (.inl rfl))

def cubic (b t : ℝ) := (b-t)^2*(b+t)

lemma cubic_strict (hs : 0 ≤ s) (h : s < t) (ht : t < b) :
    cubic b t < cubic b s := by
  have he : ∀ x : ℝ, cubic b x = (b-x)*(b^2-x^2) := by
    intro x
    unfold cubic
    ring
  rw [he, he]
  have h₁ : 0 < b^2-t^2 := by nlinarith
  have h₂ : b^2-t^2 < b^2-s^2 := by nlinarith
  exact (mul_lt_mul_of_pos_right (show b-t < b-s by linarith) h₁).trans
    (mul_lt_mul_of_pos_left h₂ (by linarith))

lemma crossing (hb : 0 < b) (h : 2*n < b^2) (k : 3*b^2 < 16*n) :
    ∃! t, 0 < t ∧ t < b/2 ∧ cubic b t = 2*n*b := by
  have hl : cubic b (b/2) < 2*n*b := by
    unfold cubic
    nlinarith [mul_lt_mul_of_pos_right k hb]
  have hr : 2*n*b < cubic b 0 := by
    unfold cubic
    nlinarith [mul_lt_mul_of_pos_right h hb]
  have hc : Continuous (cubic b) :=
    ((continuous_const.sub continuous_id).pow 2).mul (continuous_const.add continuous_id)
  obtain ⟨t,⟨ht,ht'⟩,eq⟩ :=
    intermediate_value_Icc' (show 0 ≤ b/2 by linarith) hc.continuousOn
      (show 2*n*b ∈ Set.Icc (cubic b (b/2)) (cubic b 0) from ⟨hl.le,hr.le⟩)
  refine ⟨t, ⟨ht.lt_of_ne ?_, ht'.lt_of_ne ?_,eq⟩, ?_⟩
  · intro he
    rw [← he] at eq
    exact hr.ne eq.symm
  · intro he
    rw [he] at eq
    exact hl.ne eq
  · rintro s ⟨hs,hs',he⟩
    rcases lt_trichotomy s t with hst | hst | hst
    · exact ((cubic_strict hs.le hst (by linarith : t < b)).ne (eq.trans he.symm)).elim
    · exact hst
    · exact ((cubic_strict ht hst (by linarith : s < b)).ne (he.trans eq.symm)).elim

def detune (b t : ℝ) := √(b^2-2*b*t)*t/b

theorem middle (hn : 0 < n) (hb : 0 < b) (h : 2*n < b^2) (k : 3*b^2 < 16*n) :
    ∃ t, (0 < t ∧ t < b/2 ∧ cubic b t = 2*n*b) ∧
      (∀ s, 0 < s ∧ s < b/2 ∧ cubic b s = 2*n*b → s = t) ∧
      0 < detune b t ∧ Peak n b (detune b t) ((b-t)^2) := by
  obtain ⟨t,⟨ht,ht',he⟩,hu⟩ := crossing hb h k
  refine ⟨t,⟨ht,ht',he⟩,hu,?_⟩
  have hd : 0 < b^2-2*b*t := by nlinarith
  have ha := Real.sq_sqrt hd.le
  have p : Chart n b (detune b t) (√(b^2-2*b*t)) t := by
    apply Chart.of_curve hn hb ht.le
    · rw [ha]
      unfold cubic at he
      linear_combination 2*b * he
    · unfold detune
      rw [mul_div_cancel₀ _ hb.ne']
  exact ⟨by unfold detune; positivity,peak_of_chart p (by linarith) (.inr (.inr (by linarith)))⟩

theorem joint (hn : 0 < n) (hb : 0 < b) (u : ℝ) :
    gapSq n b u ≤ 2*n ∧ (gapSq n b u = 2*n ↔ b^2 = 2*n ∧ u = 0) := by
  obtain ⟨a,t,p⟩ := chart_exists hn hb u
  have ht := p.ht
  have hs := p.bound
  have hm : 0 < b^2-t^2 := by nlinarith
  have hp : 0 < b^2+t^2 := by positivity
  have h₁ : gapSq n b u ≤ a^2+t^2 := by rw [p.gap]; exact min_le_left _ _
  have h₂ : gapSq n b u ≤ (b-t)^2 := by rw [p.gap]; exact min_le_right _ _
  have h₃ : 0 ≤ 2*b*t*(b-t)^2 := by positivity
  have h₄ : 2*b^2*gapSq n b u + 2*b*t*(b-t)^2 ≤ 4*n*b^2 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
      mul_le_mul_of_nonneg_left h₂ hp.le, p.curve]
  have h₅ : gapSq n b u ≤ 2*n := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*b^2 by positivity)
    linarith only [h₃,h₄]
  refine ⟨h₅,?_,?_⟩
  · intro he
    have hz : t = 0 := by
      by_contra hne
      have ht' := ht.lt_of_ne (Ne.symm hne)
      have h₆ : 0 < 2*b*t*(b-t)^2 := by
        have hbt : 0 < b-t := by linarith
        positivity
      rw [he] at h₄
      linarith only [h₄,h₆]
    have hu : u = 0 := by
      apply (mul_eq_zero.mp (show b*u = 0 by rw [← p.im,hz,mul_zero])).resolve_left hb.ne'
    have hr := p.re
    unfold disc at hr
    rw [hu,hz] at hr
    rw [hz] at h₁ h₂
    exact ⟨by linarith,hu⟩
  · rintro ⟨he,rfl⟩
    exact (low hn hb he.le).1.trans he

theorem attained (hn : 0 < n) : gapSq n (√(2*n)) 0 = 2*n :=
  (joint hn (by positivity : 0 < √(2*n)) 0).2.mpr ⟨Real.sq_sqrt (by positivity), rfl⟩

end Star
end


noncomputable section
namespace Star
open Filter Topology
open scoped ComplexConjugate

/-- Threshold in the physical gain variable. -/
def critical (n u : ℝ) : ℝ := sInf {g : ℝ | 0 ≤ g ∧ ¬RealSpectrum n g u}

theorem constant_threshold {n : ℝ} (hn : 0 < n) (u : ℝ) : critical n u = 1 := by
  have he : {g : ℝ | 0 ≤ g ∧ ¬RealSpectrum n g u} = Set.Ioi (1:ℝ) := by
    ext g
    simp only [Set.mem_setOf_eq, threshold hn,not_le,Set.mem_Ioi]
    constructor
    · rintro ⟨hg,he⟩
      nlinarith
    · intro hg
      exact ⟨by linarith, by nlinarith⟩
  rw [critical,he,csInf_Ioi]

theorem all_optimal {n : ℝ} (hn : 0 < n) (u v : ℝ) :
    critical n v ≤ critical n u := by
  rw [constant_threshold hn, constant_threshold hn]

theorem asymptotic (u : ℕ → ℝ) :
    Tendsto (fun k : ℕ => critical (k:ℝ) (u k)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  exact (constant_threshold (by exact_mod_cast hk : 0 < (k:ℝ)) (u k)).symm

/-- At the joint extremum the four roots are the corners of a square. -/
theorem square {n g b : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hg : g^2 = 1+b^2) (h : b^2 = 2*n) (z : ℂ) :
    (pencil n g 0 z).det =
      (z-(⟨b/2,b/2⟩:ℂ))*(z-(⟨-b/2,b/2⟩:ℂ))*
        ((z-conj (⟨b/2,b/2⟩:ℂ))*(z-conj (⟨-b/2,b/2⟩:ℂ))) := by
  have p : Chart n b 0 b 0 := ⟨hn,hb,le_rfl,by unfold disc;linarith,by ring⟩
  simpa only [first,second,zero_add,zero_sub,sub_zero,add_zero] using Star.split p hg z

theorem physical_joint {n g : ℝ} (hn : 0 < n) (hg : 1 < g^2) (u : ℝ) :
    ∃ x y : ℂ, (∀ z, (pencil n g u z).det = (z-x)*(z-y)*((z-conj x)*(z-conj y))) ∧
      six x y (conj x) (conj y) ≤ 2*n ∧
      (six x y (conj x) (conj y) = 2*n ↔ g^2 = 1+2*n ∧ u = 0) := by
  have h : 0 < g^2-1 := by linarith
  have hb := Real.sqrt_pos.mpr h
  have he : g^2 = 1+(Real.sqrt (g^2-1))^2 := by rw [Real.sq_sqrt h.le];ring
  obtain ⟨x,y,_,_,hf,hd⟩ := spectral_gap hn hb he u
  refine ⟨x,y,hf,?_⟩
  rw [hd,(joint hn hb u).2,Real.sq_sqrt h.le]
  exact ⟨(joint hn hb u).1,and_congr (by constructor <;> intro h' <;> linarith) Iff.rfl⟩

#print axioms constant_threshold
#print axioms all_optimal
#print axioms asymptotic
#print axioms spectral_gap
#print axioms low
#print axioms middle
#print axioms high
#print axioms joint
#print axioms attained
#print axioms square
#print axioms physical_joint
end Star
end

