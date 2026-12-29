import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! The alternating curvature per unit logarithmic scale force. -/
noncomputable section
open Set Real
namespace MieHex

def a : ℝ := log 3 / 2
def b : ℝ := log 2
def X (s : ℝ) := exp (-a * s)
def Y (s : ℝ) := exp (-b * s)
def D (s : ℝ) := 2 + 2 * X s + Y s
def N (s : ℝ) := (s + 1) * X s - 3
def H (s : ℝ) := N s / D s

lemma apos : 1/2 < a := by
  have h : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).2
    (by linarith [exp_one_lt_d9])
  unfold a
  linarith

lemma bpos : 1/2 < b := by unfold b; linarith [log_two_gt_d9]
lemma bsmall : b < 3/4 := by unfold b; linarith [log_two_lt_d9]
lemma ab : a < b := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2*2)
  rw [Real.log_mul (by norm_num) (by norm_num)] at h
  unfold a b
  linarith

lemma Dpos (s : ℝ) : 0 < D s := by unfold D X Y; positivity

lemma Xpow (s : ℝ) : (3 : ℝ) ^ (-s/2) = X s := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3)]
  unfold X a
  congr 1
  ring

lemma Ypow (s : ℝ) : (4 : ℝ) ^ (-s/2) = Y s := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]
  have h : log 4 = log 2 + log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h]
  unfold Y b
  congr 1
  ring

def top (s : ℝ) :=
  X s * D s - a * (2*s+8) * X s + (b-a) * (s+1) * X s * Y s - 3*b*Y s

lemma Hdiff (s : ℝ) : HasDerivAt H (top s / D s ^ 2) s := by
  have hx : HasDerivAt X (-a * X s) s := by
    unfold X
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-a)).exp
  have hy : HasDerivAt Y (-b * Y s) s := by
    unfold Y
    simpa [mul_comm] using ((hasDerivAt_id' s).const_mul (-b)).exp
  have hn := ((((hasDerivAt_id' s).add_const 1).mul hx).sub_const 3)
  have hd := ((hx.const_mul 2).const_add 2).add hy
  convert hn.div hd (Dpos s).ne' using 1
  unfold top D
  ring

lemma top_neg {s : ℝ} (hs : 0 < s) : top s < 0 := by
  have hx : 0 < X s := exp_pos _
  have hy : 0 < Y s := exp_pos _
  have h1 : X s < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith [apos] : -a < 0) hs)
  have hyx : Y s ≤ X s :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [ab]) hs.le)
  have hx2 : X s * X s ≤ Y s := by
    unfold X Y
    rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [apos,bsmall]) hs.le
  have hsy : (s+1)*Y s ≤ 2 := by
    unfold Y
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (b*s), mul_lt_mul_of_pos_right bpos hs]
  have t1 := mul_le_mul_of_nonneg_left
    (show D s ≤ 2 + 3*X s by unfold D; linarith) hx.le
  have t2 := mul_lt_mul_of_pos_right
    (show 4 < a*(2*s+8) by nlinarith [apos]) hx
  have t3 : (b-a)*(s+1)*X s*Y s ≤ X s / 2 := by
    have ht := mul_le_mul_of_nonneg_left hsy (sub_nonneg.mpr ab.le)
    have hw : (b-a)*((s+1)*Y s) ≤ 1/2 := by linarith [apos,bsmall]
    linarith [mul_le_mul_of_nonneg_right hw hx.le]
  have t4 := mul_lt_mul_of_pos_right bpos hy
  have t5 := mul_lt_mul_of_pos_left h1 hx
  unfold top
  linarith only [t1,t2,t3,t4,t5,hx2]

theorem ratio_strict : StrictAntiOn H (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun s _ => (Hdiff s).continuousAt.continuousWithinAt
  intro s hs
  rw [(Hdiff s).deriv]
  exact div_neg_of_neg_of_pos (top_neg (interior_subset hs : s ∈ Ioi (0:ℝ)))
    (pow_pos (Dpos s) _)

end MieHex

/-! Five squared chord lengths, each with multiplicity three.
    Logarithmic mean radius L, relative difference t, chord parameters m. -/
noncomputable section
open Set Filter Real Topology
namespace MieHex

abbrev Triple := ℝ × ℝ × ℝ
def reg : Triple := (1,1,4)
def poly (u : Triple) (t : ℝ) := u.1 + u.2.1*t + u.2.2*t^2
def vel (u : Triple) (t : ℝ) := u.2.1 + 2*u.2.2*t
def cross (m : ℝ) : Triple := (m,0,4-m)
def plus : Triple := (3,6,3)
def minus : Triple := (3,-6,3)

lemma chords (t m : ℝ) :
    poly plus t = 3*(1+t)^2 ∧ poly minus t = 3*(1-t)^2 ∧
    poly (cross m) t = (1+t)^2 + (1-t)^2 - (2-m)*(1+t)*(1-t) := by
  simp only [poly,plus,minus,cross]
  exact ⟨by ring, by ring, by ring⟩

def F (s : ℝ) (u : Triple) (t : ℝ) := poly u t ^ (-s/2)
def F1 (s : ℝ) (u : Triple) (t : ℝ) :=
  vel u t * (-s/2) * poly u t ^ (-s/2-1)
def F2 (s : ℝ) (u : Triple) (t : ℝ) :=
  2*u.2.2 * (-s/2) * poly u t ^ (-s/2-1) +
    vel u t * (-s/2) * (vel u t * (-s/2-1) * poly u t ^ (-s/2-1-1))

lemma dpoly (u : Triple) (t : ℝ) : HasDerivAt (poly u) (vel u t) t := by
  convert (((hasDerivAt_id' t).const_mul u.2.1).const_add u.1).add
    (((hasDerivAt_id' t).pow 2).const_mul u.2.2) using 1
  unfold vel
  norm_num
  ring

lemma dF (s : ℝ) (u : Triple) (t : ℝ) (hu : 0 < poly u t) :
    HasDerivAt (F s u) (F1 s u t) t :=
  (dpoly u t).rpow_const (.inl hu.ne')

lemma dF1 (s : ℝ) (u : Triple) (t : ℝ) (hu : 0 < poly u t) :
    HasDerivAt (F1 s u) (F2 s u t) t := by
  have hv : HasDerivAt (vel u) (2*u.2.2) t := by
    simpa only [mul_one, vel] using
      (((hasDerivAt_id' t).const_mul (2*u.2.2)).const_add u.2.1)
  exact (hv.mul_const (-s/2)).mul
    ((dpoly u t).rpow_const (p := -s/2-1) (.inl hu.ne'))

def five (f : ℝ → Triple → ℝ → ℝ) (s : ℝ) (m : Triple) (t : ℝ) :=
  f s plus t + f s minus t + f s (cross m.1) t +
  f s (cross m.2.1) t + f s (cross m.2.2) t

def valid (m : Triple) (t : ℝ) :=
  0 < poly plus t ∧ 0 < poly minus t ∧ 0 < poly (cross m.1) t ∧
  0 < poly (cross m.2.1) t ∧ 0 < poly (cross m.2.2) t

lemma dfive {f g : ℝ → Triple → ℝ → ℝ}
    (h : ∀ s u t, 0 < poly u t → HasDerivAt (f s u) (g s u t) t)
    (s : ℝ) (m : Triple) (t : ℝ) (hv : valid m t) :
    HasDerivAt (five f s m) (five g s m t) t := by
  obtain ⟨hp,hn,hx,hy,hz⟩ := hv
  exact ((((h s _ t hp).add (h s _ t hn)).add (h s _ t hx)).add
    (h s _ t hy)).add (h s _ t hz)

lemma poly_zero (u : Triple) : poly u 0 = u.1 := by simp [poly]
lemma vel_zero (u : Triple) : vel u 0 = u.2.1 := by simp [vel]

lemma at_reg (s : ℝ) : five F s reg 0 = D s := by
  simp only [five, F, poly_zero, reg, plus, minus, cross, Xpow, Ypow, Real.one_rpow, D]

  ring

lemma at_zero (s : ℝ) (m : Triple) : five F1 s m 0 = 0 := by
  simp [five,F1,vel,poly,plus,minus,cross]


lemma curvature (s : ℝ) : five F2 s reg 0 = 2*s*N s := by
  simp only [five,F2,vel_zero,poly_zero,reg,plus,minus,cross,mul_zero,
    add_zero,zero_add,zero_mul,Real.one_rpow,
    sub_self,Real.rpow_sub_one (by norm_num : (3:ℝ) ≠ 0),Xpow,N]
  ring

/-- Interaction energy divided by three. The parameters are P,Q,c,L,m. -/
abbrev Params := ℝ × ℝ × ℝ × ℝ × Triple
def combine (f : ℝ → Triple → ℝ → ℝ) (z : Params) (t : ℝ) :=
  exp (-z.1 * z.2.2.2.1) * five f z.1 z.2.2.2.2 t -
  z.2.2.1 * exp (-z.2.1 * z.2.2.2.1) * five f z.2.1 z.2.2.2.2 t
def energy := combine F
def force := combine F1
def bend := combine F2

lemma energy_d (z : Params) (t : ℝ) (hv : valid z.2.2.2.2 t) :
    HasDerivAt (energy z) (force z t) t :=
  ((dfive dF z.1 _ t hv).const_mul _).sub ((dfive dF z.2.1 _ t hv).const_mul _)

lemma force_d (z : Params) (t : ℝ) (hv : valid z.2.2.2.2 t) :
    HasDerivAt (force z) (bend z t) t :=
  ((dfive dF1 z.1 _ t hv).const_mul _).sub ((dfive dF1 z.2.1 _ t hv).const_mul _)

lemma force_zero (z : Params) : force z 0 = 0 := by
  simp [force,combine,at_zero]

lemma valid_zero : valid reg 0 := by norm_num [valid,poly,plus,minus,cross,reg]

end MieHex

noncomputable section
open Set Filter Real Topology
namespace MieHex

def weight (s L : ℝ) := s * exp (-s*L) * D s
def center (P Q c : ℝ) := log (P*D P / (c*Q*D Q)) / (P-Q)
def regular (P Q c L : ℝ) : Params := (P,Q,c,L,reg)

lemma scale_d (P Q c L : ℝ) :
    HasDerivAt (fun u => energy (regular P Q c u) 0)
      (c * weight Q L - weight P L) L := by
  have hP := (((hasDerivAt_id' L).const_mul (-P)).exp).mul_const (five F P reg 0)
  have hQ := ((((hasDerivAt_id' L).const_mul (-Q)).exp).const_mul c).mul_const
    (five F Q reg 0)
  convert hP.sub hQ using 1
  rw [at_reg, at_reg]
  unfold weight
  ring

lemma scale_iff {P Q c : ℝ} (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) (L : ℝ) :
    weight P L = c * weight Q L ↔ L = center P Q c := by
  have hp' := hq.trans hp
  have hd := Dpos P
  have he := Dpos Q
  have hn : 0 < c*Q*D Q := by positivity
  have ht : 0 < P*D P/(c*Q*D Q) := by positivity
  calc
    _ ↔ exp ((P-Q)*L) = P*D P/(c*Q*D Q) := by
      rw [show (P-Q)*L = -Q*L - -P*L by ring, Real.exp_sub,
        div_eq_div_iff (exp_pos _).ne' hn.ne']
      unfold weight
      constructor <;> intro h <;> linarith only [h]
    _ ↔ (P-Q)*L = log (P*D P/(c*Q*D Q)) := by
      rw [← Real.exp_eq_exp (x := (P-Q)*L) (y := log (P*D P/(c*Q*D Q))), Real.exp_log ht]
    _ ↔ _ := by rw [center, eq_div_iff (sub_pos.mpr hp).ne', mul_comm L]

theorem scale_unique {P Q c : ℝ} (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) (L : ℝ) :
    deriv (fun u => energy (regular P Q c u) 0) L = 0 ↔ L = center P Q c := by
  rw [(scale_d P Q c L).deriv, sub_eq_zero, eq_comm, scale_iff hq hp hc]

lemma bend_reg (P Q c L : ℝ) :
    bend (regular P Q c L) 0 = 2 * (weight P L * H P - c * weight Q L * H Q) := by
  change exp (-P*L)*five F2 P reg 0 - c*exp (-Q*L)*five F2 Q reg 0 = _
  rw [curvature,curvature]
  have hw (s : ℝ) : weight s L * H s = s * exp (-s*L) * N s := by
    unfold weight H
    rw [mul_assoc _ (D s), mul_div_cancel₀ _ (Dpos s).ne']
  rw [mul_assoc c (weight Q L),hw,hw]
  ring

theorem bend_neg {P Q c : ℝ} (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) :
    bend (regular P Q c (center P Q c)) 0 < 0 := by
  rw [bend_reg, (scale_iff hq hp hc _).2 rfl, ← mul_sub]
  have h : H P < H Q := ratio_strict hq (hq.trans hp) hp
  have hW : 0 < weight Q (center P Q c) :=
    mul_pos (mul_pos hq (exp_pos _)) (Dpos _)
  exact mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (mul_pos hc hW) (sub_neg.mpr h))

end MieHex

/-! Joint variation of the two powers, attraction, scale and three cross chords. -/
namespace MieHex
open Set Filter Topology

section Vary
variable {T : Type*} [TopologicalSpace T] {x : T}

lemma cont_F2 {s t : T → ℝ} {u : T → Triple}
    (hs : ContinuousAt s x) (hu : ContinuousAt u x) (ht : ContinuousAt t x)
    (hp : 0 < poly (u x) (t x)) :
    ContinuousAt (fun y => F2 (s y) (u y) (t y)) x := by
  have h : ContinuousAt (fun y => poly (u y) (t y)) x :=
    (hu.fst.add (hu.snd.fst.mul ht)).add (hu.snd.snd.mul (ht.pow 2))
  have v : ContinuousAt (fun y => vel (u y) (t y)) x :=
    hu.snd.fst.add ((continuousAt_const.mul hu.snd.snd).mul ht)
  have d : ContinuousAt (fun y => -s y/2) x := hs.neg.div_const _
  have e := d.sub (continuousAt_const (y := (1:ℝ)))
  have f := e.sub (continuousAt_const (y := (1:ℝ)))
  exact (((continuousAt_const.mul hu.snd.snd).mul d).mul (h.rpow e (.inl hp.ne'))).add
    ((v.mul d).mul ((v.mul e).mul (h.rpow f (.inl hp.ne'))))

lemma cont_chord {m : T → ℝ} (hm : ContinuousAt m x) :
    ContinuousAt (fun y => cross (m y)) x :=
  hm.prodMk (continuousAt_const.prodMk (continuousAt_const.sub hm))

lemma cont_five {s t : T → ℝ} {m : T → Triple}
    (hs : ContinuousAt s x) (hm : ContinuousAt m x) (ht : ContinuousAt t x)
    (hv : valid (m x) (t x)) :
    ContinuousAt (fun y => five F2 (s y) (m y) (t y)) x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
  exact ((((cont_F2 hs (continuousAt_const (y := plus)) ht h₁).add
    (cont_F2 hs (continuousAt_const (y := minus)) ht h₂)).add
    (cont_F2 hs (cont_chord hm.fst) ht h₃)).add
    (cont_F2 hs (cont_chord hm.snd.fst) ht h₄)).add
    (cont_F2 hs (cont_chord hm.snd.snd) ht h₅)

end Vary

lemma cont_bend (z : Params) (t : ℝ) (hv : valid z.2.2.2.2 t) :
    ContinuousAt (fun y : Params × ℝ => bend y.1 y.2) (z,t) := by
  have ha : ContinuousAt (fun y : Params × ℝ => y.1) (z,t) := continuous_fst.continuousAt
  have ht : ContinuousAt (fun y : Params × ℝ => y.2) (z,t) := continuous_snd.continuousAt
  have hl := ha.snd.snd.snd.fst
  have hm := ha.snd.snd.snd.snd
  exact (((ha.fst.neg.mul hl).rexp).mul (cont_five ha.fst hm ht hv)).sub
    ((ha.snd.snd.fst.mul (ha.snd.fst.neg.mul hl).rexp).mul (cont_five ha.snd.fst hm ht hv))

lemma keep_pos {T : Type*} [TopologicalSpace T] {x : T} {f : T → ℝ}
    (h : ContinuousAt f x) (hp : 0 < f x) : ∀ᶠ y in 𝓝 x, 0 < f y :=
  h.tendsto.eventually_const_lt hp

lemma near_valid (z : Params) (t : ℝ) (hv : valid z.2.2.2.2 t) :
    ∀ᶠ y : Params × ℝ in 𝓝 (z,t), valid y.1.2.2.2.2 y.2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
  unfold valid
  simp only [Filter.eventually_and]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply keep_pos
    · simp only [poly,cross]
      fun_prop
    · assumption

def Exclusion (z : Params) : Prop :=
  ∃ U ∈ 𝓝 z, ∃ I ∈ 𝓝 (0:ℝ), ∀ w ∈ U, ∀ t ∈ I,
    valid w.2.2.2.2 t ∧ (deriv (energy w) t = 0 ↔ t = 0) ∧
    (t ≠ 0 → t * deriv (energy w) t < 0)

lemma exclusion_of_neg (z : Params) (hv : valid z.2.2.2.2 0) (hb : bend z 0 < 0) :
    Exclusion z := by
  have h : {y : Params × ℝ | valid y.1.2.2.2.2 y.2 ∧ bend y.1 y.2 < 0} ∈ 𝓝 (z,0) :=
    (near_valid z 0 hv).and ((cont_bend z 0 hv).tendsto.eventually_lt_const hb)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨l,r,h0,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨U,hU,Ioo l r,isOpen_Ioo.mem_nhds h0,?_⟩
  intro w hw t ht
  have hh (u : ℝ) (hu : u ∈ Ioo l r) : valid w.2.2.2.2 u ∧ bend w u < 0 :=
    hUV (show (w,u) ∈ U ×ˢ V from ⟨hw,hr hu⟩)
  have anti : StrictAntiOn (force w) (Ioo l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact fun u hu => (force_d w u (hh u hu).1).continuousAt.continuousWithinAt
    intro u hu
    have hd := hh u (interior_subset hu)
    rw [(force_d w u hd.1).deriv]
    exact hd.2
  refine ⟨(hh t ht).1,?_⟩
  rw [(energy_d w t (hh t ht).1).deriv]
  constructor
  · exact ⟨fun he => anti.injOn ht h0 (he.trans (force_zero w).symm),
      fun he => he.symm ▸ force_zero w⟩
  intro hn
  rcases lt_or_gt_of_ne hn with hl|hr'
  · exact mul_neg_of_neg_of_pos hl (by simpa only [force_zero] using anti ht h0 hl)
  · exact mul_neg_of_pos_of_neg hr' (by simpa only [force_zero] using anti h0 ht hr')

end MieHex


namespace MieHex
open Set Filter Topology

theorem free_hexagon {P Q c : ℝ} (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) :
    let L := center P Q c
    let z := regular P Q c L
    (∀ v, deriv (fun u => energy (regular P Q c u) 0) v = 0 ↔ v = L) ∧
    HasDerivAt (energy z) 0 0 ∧ deriv (deriv (energy z)) 0 < 0 ∧ Exclusion z := by
  let z := regular P Q c (center P Q c)
  have hv : valid z.2.2.2.2 0 := valid_zero
  have hn : bend z 0 < 0 := bend_neg hq hp hc
  have he : deriv (energy z) =ᶠ[𝓝 0] force z := by
    have h := (continuousAt_const (y := z)).prodMk
      (continuousAt_id (x := (0 : ℝ)))
    have h' : ∀ᶠ t in 𝓝 (0:ℝ), valid z.2.2.2.2 t :=
      h.tendsto.eventually (near_valid z 0 hv)
    exact h'.mono fun t ht => (energy_d z t ht).deriv
  refine ⟨scale_unique hq hp hc, ?_, ?_, exclusion_of_neg z hv hn⟩
  · simpa only [force_zero] using energy_d z 0 hv
  · exact lt_of_eq_of_lt (he.deriv_eq.trans (force_d z 0 hv).deriv) hn

theorem mie {p : ℝ} (h : 0 < p) :
    let L := center (2*p) p 2
    let z := regular (2*p) p 2 L
    (∀ v, deriv (fun u => energy (regular (2*p) p 2 u) 0) v = 0 ↔ v = L) ∧
    HasDerivAt (energy z) 0 0 ∧ deriv (deriv (energy z)) 0 < 0 ∧ Exclusion z :=
  free_hexagon h (by linarith : p < 2*p) (by norm_num : (0:ℝ) < 2)

#print axioms chords
#print axioms ratio_strict
#print axioms free_hexagon
#print axioms mie
end MieHex

namespace MieHex
open Real

/-- Pair energy at the length corresponding to a normalized squared chord. -/
def pair (P Q c L : ℝ) (u : Triple) (t : ℝ) :=
  let r := exp L * √(poly u t)
  r ^ (-P) - c * r ^ (-Q)

lemma one_power (s L : ℝ) (u : Triple) (t : ℝ) (hu : 0 < poly u t) :
    (exp L * √(poly u t)) ^ (-s) = exp (-s*L) * F s u t := by
  rw [Real.mul_rpow (exp_pos _).le (Real.sqrt_nonneg _), ← Real.exp_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, mul_comm L,
    show (1:ℝ)/2 * -s = -s/2 by ring]
  rfl

/-- The fifteen pairs, grouped by the threefold rotation.
    The last three rows are the three cyclic shifts of the cross distances. -/
def total (P Q c L : ℝ) (m : Triple) (t : ℝ) :=
  let f := fun u => pair P Q c L u t
  let i := f (cross m.1)
  let j := f (cross m.2.1)
  let k := f (cross m.2.2)
  (f plus + f plus + f plus) + (f minus + f minus + f minus) +
    (i+j+k) + (j+k+i) + (k+i+j)

theorem pair_sum (P Q c L : ℝ) (m : Triple) (t : ℝ) (h : valid m t) :
    total P Q c L m t = 3 * energy (P,Q,c,L,m) t := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  simp only [total, pair, one_power _ _ _ _ h₁, one_power _ _ _ _ h₂,
    one_power _ _ _ _ h₃, one_power _ _ _ _ h₄, one_power _ _ _ _ h₅,
    energy, combine, five]
  ring

#print axioms pair_sum
end MieHex

namespace MieHex
open Set Filter Topology

def full (z : Params) := total z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

lemma full_loc {z : Params} {t : ℝ} (h : valid z.2.2.2.2 t) :
    full z =ᶠ[𝓝 t] (fun u => 3 * energy z u) := by
  have hc : ContinuousAt (fun u : ℝ => (z,u)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hv : ∀ᶠ u in 𝓝 t, valid z.2.2.2.2 u :=
    hc.tendsto.eventually (near_valid z t h)
  exact hv.mono fun u hu => pair_sum _ _ _ _ _ _ hu

/-- Statement directly for the sum over the fifteen physical pairs. -/
theorem physical {P Q c : ℝ} (hq : 0 < Q) (hp : Q < P) (hc : 0 < c) :
    let z := regular P Q c (center P Q c)
    (∀ v, deriv (fun u => full (regular P Q c u) 0) v = 0 ↔ v = center P Q c) ∧
    deriv (full z) 0 = 0 ∧ deriv (deriv (full z)) 0 < 0 ∧
    ∃ U ∈ 𝓝 z, ∃ I ∈ 𝓝 (0:ℝ), ∀ w ∈ U, ∀ t ∈ I, t ≠ 0 → t * deriv (full w) t < 0 := by
  let z := regular P Q c (center P Q c)
  obtain ⟨hL,h₁,h₂,U,hU,I,hI,h⟩ := free_hexagon hq hp hc
  have he := full_loc (z := z) (t := 0) valid_zero
  refine ⟨?_, ?_, ?_, U,hU,I,hI,?_⟩
  · intro v
    have hf : (fun u => full (regular P Q c u) 0) =
        (fun u => 3 * energy (regular P Q c u) 0) :=
      funext fun u => pair_sum P Q c u reg 0 valid_zero
    rw [hf, deriv_const_mul_field, mul_eq_zero, or_iff_right (by norm_num : (3:ℝ) ≠ 0)]
    exact hL v
  · rw [he.deriv_eq, deriv_const_mul_field, h₁.deriv, mul_zero]
  · rw [he.deriv.deriv_eq, deriv_const_mul_field', deriv_const_mul_field]
    exact mul_neg_of_pos_of_neg (by norm_num) h₂
  intro w hw t ht hn
  have hw' := h w hw t ht
  rw [(full_loc (z := w) hw'.1).deriv_eq, deriv_const_mul_field, mul_left_comm]
  exact mul_neg_of_pos_of_neg (by norm_num) (hw'.2.2 hn)

#print axioms physical
end MieHex

