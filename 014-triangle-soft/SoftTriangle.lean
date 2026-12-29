import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft
set_option maxHeartbeats 600000
def D : Set ℝ := Ioo (-(1/2)) 1
def X (t : ℝ) := 1-t
def Y (t : ℝ) := 1+2*t
def U (t : ℝ) := Y t / X t
def H (a t : ℝ) := if t = 0 then 1/a else 3*t / ((U t)^a-1)
def S (a t : ℝ) := H a t - X t ^ 2
def Z (t r : ℝ) := X t + 3*t*r
def G (a t r : ℝ) := (X t)^a * (Z t r)^(1-a)
lemma xp {t : ℝ} (h : t ∈ D) : 0 < X t := sub_pos.mpr h.2
lemma yp {t : ℝ} (h : t ∈ D) : 0 < Y t := by unfold Y; linarith [h.1]
lemma up {t : ℝ} (h : t ∈ D) : 0 < U t := div_pos (yp h) (xp h)
lemma zp {t r : ℝ} (h : t ∈ D) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < Z t r := by
  have p := add_pos (mul_pos (sub_pos.mpr hr.2) (xp h)) (mul_pos hr.1 (yp h))
  unfold Z X Y at *
  linarith
lemma gp {a t r : ℝ} (h : t ∈ D) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < G a t r :=
  mul_pos (rpow_pos_of_pos (xp h) _) (rpow_pos_of_pos (zp h hr) _)
lemma ugt {t : ℝ} (h : t ∈ D) (ht : 0 < t) : 1 < U t := by
  rw [U, lt_div_iff₀ (xp h)]; unfold X Y; linarith
lemma ult {t : ℝ} (h : t ∈ D) (ht : t < 0) : U t < 1 := by
  rw [U, div_lt_iff₀ (xp h)]; unfold X Y; linarith
lemma hp {a t : ℝ} (ha : 0 < a) (ht : t ∈ D) : 0 < H a t := by
  unfold H
  split
  · positivity
  next hn =>
    rcases lt_or_gt_of_ne hn with hn|hn
    · exact div_pos_of_neg_of_neg (by linarith)
        (sub_neg.mpr (Real.rpow_lt_one (up ht).le (ult ht hn) ha))
    · exact div_pos (by linarith) (sub_pos.mpr (Real.one_lt_rpow (ugt ht hn) ha))

lemma geom {a x y u v l m : ℝ} (ha : 0 < a) (hb : a < 1)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hl : 0 < l) (hm : 0 < m) :
    l*(x^a*y^(1-a))+m*(u^a*v^(1-a)) ≤ (l*x+m*u)^a*(l*y+m*v)^(1-a) := by
  let A := l*x+m*u
  let B := l*y+m*v
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have aux : ∀ i j : ℝ, 0 < i → 0 < j →
      i^a*j^(1-a) ≤ (a*(i/A)+(1-a)*(j/B))*(A^a*B^(1-a)) := by
    intro i j hi hj
    have e := Real.geom_mean_le_arith_mean2_weighted ha.le (sub_nonneg.mpr hb.le)
      (div_pos hi pa).le (div_pos hj pb).le (show a+(1-a)=1 by ring)
    rw [Real.div_rpow hi.le pa.le, Real.div_rpow hj.le pb.le, div_mul_div_comm] at e
    exact (div_le_iff₀ (by positivity)).mp e
  have e : l*(a*(x/A)+(1-a)*(y/B))+m*(a*(u/A)+(1-a)*(v/B))=1 := by
    field_simp
    unfold A B
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left (aux x y hx hy) hl.le)
    (mul_le_mul_of_nonneg_left (aux u v hu hv) hm.le)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc m, ← add_mul, e, one_mul]

lemma quad {i j A B C l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (pa : 0 < A) (pb : 0 < B) (_pc : 0 < C) (e : l*A+m*B ≤ C) :
    (l*i+m*j)^2/C ≤ l*(i^2/A)+m*(j^2/B) := by
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) e).trans ?_
  have pp : 0 < l*A+m*B := by positivity
  field_simp
  rw [div_le_div_iff₀ pp (mul_pos pa pb)]
  nlinarith only [mul_nonneg (mul_pos hl hm).le (sq_nonneg (i*B-j*A))]

def P (a t r : ℝ) := if t = 0 then r*a else ((Z t r / X t)^a-1)/(3*t)

lemma prim {a t r : ℝ} (ht : t ∈ D) (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (P a t) (a / G a t r) r := by
  by_cases h : t = 0
  · subst t
    unfold P
    simpa [G,Z,X] using (hasDerivAt_id' r).mul_const a
  have px := xp ht
  have pz : 0 < Z t r := by
    rcases hr.1.eq_or_lt with e|e
    · subst r; simpa [Z] using px
    rcases hr.2.eq_or_lt with f|f
    · subst r; unfold Z X; linarith [ht.1]
    exact zp ht ⟨e,f⟩
  have d : HasDerivAt (Z t) (3*t) r := by
    unfold Z; simpa only [mul_one] using ((hasDerivAt_id' r).const_mul (3*t)).const_add (X t)
  have d' := ((((d.div_const (X t)).rpow_const (p := a)
    (Or.inl (div_pos pz px).ne')).sub_const 1).div_const (3*t))
  unfold P; simp only [if_neg h]
  convert d' using 1
  unfold G
  rw [Real.div_rpow pz.le px.le, show a-1 = -(1-a) by ring, Real.rpow_neg pz.le,
    Real.rpow_neg px.le, Real.rpow_sub px, Real.rpow_one]
  field_simp
  ring




lemma endP {a t : ℝ} (ha : 0 < a) (ht : t ∈ D) :
    H a t ^ 2 * (P a t 1 - P a t 0) = H a t := by
  have p := hp ha ht
  by_cases h : t = 0
  · subst t; simp [H,P]; field_simp; ring
  have e : Z t 1 = Y t := by unfold Z X Y; ring
  have f : Z t 0 = X t := by simp [Z]
  simp only [P,H,if_neg h,e,f,div_self (xp ht).ne',Real.one_rpow,sub_self,zero_div,sub_zero]
  have n : U t ^ a - 1 ≠ 0 := by
    intro n
    simp [H,h,n] at p
  unfold U at *
  field_simp
  ring

lemma conc {a : ℝ} (ha : 0 < a) (hb : a < 1) : StrictConcaveOn ℝ D (S a) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy ne l m hl hm eq
  simp only [smul_eq_mul]
  let t := l*x+m*y
  have ht : t ∈ D := (convex_Ioo _ _ : Convex ℝ D) hx hy hl.le hm.le eq
  let k := l*H a x + m*H a y
  let f := fun r => l*(H a x ^ 2 * P a x r)+m*(H a y ^ 2 * P a y r)-k^2*P a t r
  let g := fun r => l*(H a x ^ 2 * (a / G a x r))+m*(H a y ^ 2 * (a / G a y r))-k^2*(a / G a t r)
  have df : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt f (g r) r := by
    intro r hr
    exact ((((prim hx hr).const_mul _).const_mul _).add
      (((prim hy hr).const_mul _).const_mul _)).sub ((prim ht hr).const_mul _)
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun r hr => (df r hr).continuousAt.continuousWithinAt)
    (fun r hr => df r (Ioo_subset_Icc_self hr))
  have ex : X t = l*X x + m*X y := by unfold X t; linarith
  have ez : Z t r = l*Z x r + m*Z y r := by unfold Z; rw [ex]; unfold t; ring
  have eg : l*G a x r + m*G a y r ≤ G a t r := by
    unfold G
    rw [ex,ez]
    exact geom ha hb (xp hx) (zp hx hr) (xp hy) (zp hy hr) hl hm
  have e := mul_le_mul_of_nonneg_left (quad (i := H a x) (j := H a y) hl hm
    (gp hx hr) (gp hy hr) (gp ht hr) eg) ha.le
  have ng : 0 ≤ g r := by
    unfold g k
    simp only [div_eq_mul_inv] at e ⊢
    linarith only [e]
  rw [er,sub_zero,div_one] at ng
  have q : k^2*(P a t 1 - P a t 0) ≤ k := by
    unfold f at ng
    have ek : k = l*H a x+m*H a y := rfl
    linarith only [ng,congrArg (l * ·) (endP ha hx),congrArg (m * ·) (endP ha hy),ek]
  have pt := hp ha ht
  have pk : 0 < k := add_pos (mul_pos hl (hp ha hx)) (mul_pos hm (hp ha hy))
  have ee : H a t * (P a t 1 - P a t 0) = 1 := by
    apply mul_left_cancel₀ pt.ne'
    linarith only [endP ha ht]
  have kh : k ≤ H a t := by
    apply le_of_mul_le_mul_left _ pk
    have w := mul_le_mul_of_nonneg_right q pt.le
    linarith only [w,congrArg (k^2 * ·) ee]
  have strict : (X t)^2 < l*X x ^2 + m*X y ^2 := by
    rw [ex]
    have nx : X x - X y ≠ 0 := by unfold X; intro bad; apply ne; linarith
    have e1 := mul_pos (mul_pos hl hm) (sq_pos_of_ne_zero nx)
    linarith only [e1, congrArg (l * X x ^ 2 * ·) eq, congrArg (m * X y ^ 2 * ·) eq]
  change l*S a x + m*S a y < S a t
  unfold S
  unfold k at kh
  linarith



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft
set_option maxHeartbeats 800000

lemma zeroD : (0:ℝ) ∈ D := by norm_num [D]
lemma s0 (a : ℝ) : S a 0 = 1/a-1 := by simp [S,H,X]
def A (s t : ℝ) := s+X t ^ 2
def B (s t : ℝ) := A s t + 3*t
lemma ap {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < A s t := by unfold A; positivity
lemma bp {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < B s t := by
  unfold B A X
  nlinarith [sq_nonneg (t+1/2)]
lemma rise {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ t ∈ D, 0 < t ∧ S a 0 < S a t := by
  let q := 1/a
  have eq : a*q=1 := by unfold q; field_simp
  have hq : 1 < q := by unfold q; rw [lt_div_iff₀ ha]; linarith
  let s := q-1
  have hs : 0 < s := sub_pos.mpr hq
  let L := fun t => q+1-(2*q+1+a*(2*q-2))*t+(a-1)*t^2+(2-a)*t^3
  have hc : Continuous L := by unfold L; fun_prop
  have he : ∀ᶠ t in 𝓝 (0:ℝ), 0 < L t :=
    hc.continuousAt.eventually (Ioi_mem_nhds (show 0 < L 0 by unfold L; linarith))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp he
  let t := min (δ/2) (1/2)
  have pt : 0 < t := lt_min (by linarith) (by norm_num)
  have lt : t < 1 := (min_le_right _ _).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have dt : t ∈ D := ⟨by linarith,lt⟩
  let f := fun z => log (B s z) - log (A s z) - a*(log (Y z)-log (X z))
  let g := fun z => (2*z+1)/B s z - (2*z-2)/A s z - a*(2/Y z - (-1)/X z)
  have df : ∀ z ∈ Icc 0 t, HasDerivAt f (g z) z := by
    intro z hz
    have dz : z ∈ D := ⟨by linarith [hz.1], hz.2.trans_lt lt⟩
    have dx : HasDerivAt X (-1) z := (hasDerivAt_id' z).const_sub 1
    have dy : HasDerivAt Y 2 z := by
      unfold Y
      simpa using ((hasDerivAt_id' z).const_mul 2).const_add 1
    have da : HasDerivAt (A s) (2*z-2) z := by
      convert (dx.pow 2).const_add s using 1
      unfold X; ring
    have db : HasDerivAt (B s) (2*z+1) z := by
      convert da.add ((hasDerivAt_id' z).const_mul 3) using 1
      ring
    exact ((db.log (bp hs z).ne').sub (da.log (ap hs z).ne')).sub
      (((dy.log (yp dz).ne').sub (dx.log (xp dz).ne')).const_mul a)
  obtain ⟨z,hz,eg⟩ := exists_hasDerivAt_eq_slope f g pt
    (fun r hr => (df r hr).continuousAt.continuousWithinAt)
    (fun r hr => df r (Ioo_subset_Icc_self hr))
  have dz : z ∈ D := ⟨by linarith [hz.1],hz.2.trans lt⟩
  have pl : 0 < L z := hd (by
    rw [Real.dist_eq,sub_zero,abs_of_pos hz.1]
    exact hz.2.trans_le ((min_le_left _ _).trans (by linarith)))
  have px := xp dz
  have py := yp dz
  have pa := ap hs z
  have pb := bp hs z
  have idg : g z = 3*z*L z/(A s z*B s z*X z*Y z) := by
    rw [eq_div_iff (by positivity)]
    have base : g z * (A s z * B s z * X z * Y z) =
        ((2*z+1)*A s z-(2*z-2)*B s z)*X z*Y z-a*(2*X z+Y z)*A s z*B s z := by
      unfold g
      field_simp
      ring
    rw [base]
    unfold L B A X Y s
    linear_combination -3*(q-z)*eq
  have pg : 0 < g z := by rw [idg]; have := hz.1; positivity
  rw [eg,sub_zero] at pg
  have pf := (div_pos_iff_of_pos_right pt).mp pg
  have base : f 0 = 0 := by simp [f,B,Y,X]
  rw [base,sub_zero] at pf
  have cmp : U t ^ a < B s t / A s t := by
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (up dt) a) (div_pos (bp hs t) (ap hs t))).mp
    rw [Real.log_rpow (up dt),U,Real.log_div (yp dt).ne' (xp dt).ne',
      Real.log_div (bp hs t).ne' (ap hs t).ne']
    exact sub_pos.mp pf
  rw [lt_div_iff₀ (ap hs t)] at cmp
  refine ⟨t,dt,pt,?_⟩
  rw [s0,S,H,if_neg pt.ne',lt_sub_iff_add_lt,lt_div_iff₀
    (sub_pos.mpr (Real.one_lt_rpow (ugt dt pt) ha))]
  change (s+X t^2)*_ < _
  unfold B A at cmp
  linarith


def T (a t : ℝ) := 3*t*X t^a/(Y t^a-X t^a)-X t^2
lemma TS {a t : ℝ} (_ha : 0 < a) (ht : t ∈ D) (ne : t ≠ 0) : T a t = S a t := by
  unfold T S H U
  rw [if_neg ne,Real.div_rpow (yp ht).le (xp ht).le,div_sub_one (Real.rpow_pos_of_pos (xp ht) a).ne',
    div_div_eq_mul_div]
lemma sc {a : ℝ} (ha : 0 < a) (hb : a < 1) : ContinuousOn (S a) D :=
  (conc ha hb).concaveOn.continuousOn isOpen_Ioo

def E (a t : ℝ) := if t = 0 then 1/a-1 else T a t
lemma es {a t : ℝ} (ha : 0 < a) (ht : t ∈ D) : E a t = S a t := by
  unfold E
  split
  next h => subst t; exact (s0 _).symm
  next h => exact TS ha ht h
lemma ec {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ContinuousOn (E a) (Icc (-(1/2)) 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  by_cases eq : t = 0
  · subst t
    have n : D ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds zeroD
    exact ((sc ha hb).continuousAt n).congr (eventuallyEq_of_mem n (fun _ h => (es ha h).symm))
  have hx : Continuous X := by unfold X; fun_prop
  have hy : Continuous Y := by unfold Y; fun_prop
  have posx : 0 ≤ X t := sub_nonneg.mpr ht.2
  have posy : 0 ≤ Y t := by unfold Y; linarith [ht.1]
  have ne : Y t ^ a - X t ^ a ≠ 0 := by
    apply sub_ne_zero.mpr
    rcases lt_or_gt_of_ne eq with e|e
    · exact (Real.rpow_lt_rpow posy (by unfold X Y; linarith) ha).ne
    · exact (Real.rpow_lt_rpow posx (by unfold X Y; linarith) ha).ne'
  have tc : ContinuousAt (T a) t :=
    ((((continuousAt_const (y := (3:ℝ))).mul (continuousAt_id' t)).mul
      (hx.continuousAt.rpow_const (.inr ha.le))).div
      ((hy.continuousAt.rpow_const (.inr ha.le)).sub
      (hx.continuousAt.rpow_const (.inr ha.le))) ne).sub (hx.continuousAt.pow 2)
  apply tc.congr
  filter_upwards [eventually_ne_nhds eq] with z hz
  simp [E,hz]

lemma el {a : ℝ} (ha : 0 < a) : E a (-(1/2)) = -3/4 := by
  norm_num [E,T,X,Y,Real.zero_rpow ha.ne']
  have p := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3/2) a
  field_simp
  ring
lemma er {a : ℝ} (ha : 0 < a) : E a 1 = 0 := by simp [E,T,X,Real.zero_rpow ha.ne']


structure Crest (a m : ℝ) : Prop where
  pos : 0 < m
  mem : m ∈ D
  high : S a 0 < S a m
  best : ∀ t ∈ D, t ≠ m → S a t < S a m
  left : ∀ {x y}, x ∈ D → x < y → y ≤ m → S a x < S a y
  right : ∀ {x y}, m ≤ x → x < y → y ∈ D → S a y < S a x

lemma crest {a : ℝ} (ha : 0 < a) (hb : a < 1) : ∃ m, Crest a m := by
  obtain ⟨t,dt,pt,st⟩ := rise ha hb
  obtain ⟨m,hm,h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : -(1/2:ℝ) ≤ 1)) (ec ha hb)
  have high : S a 0 < E a m := st.trans_le ((es ha dt).symm.le.trans (h (Ioo_subset_Icc_self dt)))
  have pl : 0 < S a 0 := by rw [s0,sub_pos,lt_div_iff₀ ha]; linarith
  have dm : m ∈ D := by
    refine ⟨lt_of_le_of_ne hm.1 ?_,lt_of_le_of_ne hm.2 ?_⟩
    · intro e; rw [← e,el ha] at high; linarith
    · intro e; rw [e,er ha] at high; linarith
  rw [es ha dm] at high
  have maxm : ∀ z ∈ D, S a z ≤ S a m := by
    intro z dz
    rw [← es ha dz,← es ha dm]
    exact h (Ioo_subset_Icc_self dz)
  have mid : ∀ {x y z : ℝ}, x ∈ D → z ∈ D → x < y → y < z →
      min (S a x) (S a z) < S a y := by
    intro x y z dx dz xy yz
    exact (conc ha hb).lt_on_openSegment dx dz (xy.trans yz).ne
      (by rw [openSegment_eq_Ioo (xy.trans yz)]; exact ⟨xy,yz⟩)
  have pm : 0 < m := by
    by_contra! e
    rcases e.eq_or_lt with eq|neg
    · rw [eq] at high; exact lt_irrefl _ high
    have w := mid dm dt neg pt
    exact (not_lt_of_ge (le_min high.le st.le)) w
  have best : ∀ z ∈ D, z ≠ m → S a z < S a m := by
    intro z dz ne
    apply lt_of_le_of_ne (maxm z dz)
    intro eq
    let b := (z+m)/2
    have db : b ∈ D := ⟨by unfold b; linarith [dm.1,dz.1], by unfold b; linarith [dm.2,dz.2]⟩
    apply not_lt_of_ge (maxm b db)
    rcases lt_or_gt_of_ne ne with n|n
    · simpa [eq] using mid dz (y := b) dm (by unfold b; linarith) (by unfold b; linarith)
    · simpa [eq] using mid dm (y := b) dz (by unfold b; linarith) (by unfold b; linarith)
  refine ⟨m,pm,dm,high,best,?_,?_⟩
  · intro x y dx xy ym
    rcases ym.eq_or_lt with e|e
    · subst y; exact best x dx xy.ne
    simpa only [min_eq_left (maxm x dx)] using mid dx dm xy e
  · intro x y mx xy dy
    rcases mx.eq_or_lt with e|e
    · subst x; exact best y dy xy.ne'
    simpa only [min_eq_right (maxm y dy)] using mid dm dy e xy

structure PairAt (a s m l r : ℝ) : Prop where
  dl : l ∈ D
  dr : r ∈ D
  lm : l < m
  mr : m < r
  sl : S a l = s
  sr : S a r = s
  all : ∀ t ∈ D, S a t = s ↔ t = l ∨ t = r
  sign : ∀ t ∈ D, s < S a t ↔ l < t ∧ t < r
  low : l < 0 ↔ s < S a 0
  zero : l = 0 ↔ s = S a 0
  up : 0 < l ↔ S a 0 < s


lemma pairAt {a s m : ℝ} (ha : 0 < a) (hb : a < 1) (c : Crest a m)
    (hs : 0 < s) (h : s < S a m) : ∃ l r, PairAt a s m l r := by
  have em := es ha c.mem
  obtain ⟨l,hl,el'⟩ := intermediate_value_Icc c.mem.1.le
    ((ec ha hb).mono (Icc_subset_Icc_right c.mem.2.le))
    (show s ∈ Icc (E a (-(1/2))) (E a m) from ⟨by rw [el ha]; linarith, by rw [em]; exact h.le⟩)
  obtain ⟨r,hr,er'⟩ := intermediate_value_Icc' c.mem.2.le
    ((ec ha hb).mono (Icc_subset_Icc_left c.mem.1.le))
    (show s ∈ Icc (E a 1) (E a m) from ⟨by rw [er ha]; exact hs.le, by rw [em]; exact h.le⟩)
  have dl : l ∈ D := ⟨lt_of_le_of_ne hl.1 (by
    intro e; rw [← e,el ha] at el'; linarith), hl.2.trans_lt c.mem.2⟩
  have dr : r ∈ D := ⟨c.mem.1.trans_le hr.1,lt_of_le_of_ne hr.2 (by
    intro e; rw [e,er ha] at er'; linarith)⟩
  rw [es ha dl] at el'
  rw [es ha dr] at er'
  have lm : l < m := lt_of_le_of_ne hl.2 (by intro e; rw [e] at el'; linarith)
  have mr : m < r := lt_of_le_of_ne hr.1 (by intro e; rw [← e] at er'; linarith)
  have left : ∀ t ∈ D, t < l → S a t < s :=
    fun t dt tl => (c.left dt tl lm.le).trans_eq el'
  have right : ∀ t ∈ D, r < t → S a t < s :=
    fun t dt rt => (c.right mr.le rt dt).trans_eq er'
  have between : ∀ t : ℝ, l < t → t < r → s < S a t := by
    intro t lt tr
    rcases le_total t m with e|e
    · exact el'.symm.trans_lt (c.left dl lt e)
    · exact er'.symm.trans_lt (c.right e tr dr)
  have low : l < 0 ↔ s < S a 0 := by
    constructor
    · exact fun e => between _ e (c.pos.trans mr)
    intro e
    apply lt_of_not_ge; intro n
    rcases n.eq_or_lt with f|f
    · rw [← f] at el'; linarith
    exact not_le_of_gt (left 0 zeroD f) e.le
  have up' : 0 < l ↔ S a 0 < s := by
    refine ⟨left _ zeroD,fun e => ?_⟩
    apply lt_of_not_ge; intro n
    rcases n.eq_or_lt with f|f
    · rw [f] at el'; linarith
    exact not_le_of_gt (low.mp f) e.le
  refine ⟨l,r,dl,dr,lm,mr,el',er',?_,?_,low,?_,up'⟩
  · intro t dt
    constructor
    · intro e
      rcases lt_trichotomy t l with n|n|n
      · exact ((left t dt n).ne e).elim
      · exact .inl n
      rcases lt_trichotomy t r with f|f|f
      · exact ((between t n f).ne' e).elim
      · exact .inr f
      exact ((right t dt f).ne e).elim
    · rintro (rfl|rfl) <;> assumption
  · intro t dt
    refine ⟨fun e => ⟨?_,?_⟩,fun e => between t e.1 e.2⟩
    · apply lt_of_not_ge; intro n
      rcases n.eq_or_lt with f|f
      · rw [f] at e; linarith
      exact not_le_of_gt (left t dt f) e.le
    · apply lt_of_not_ge; intro n
      rcases n.eq_or_lt with f|f
      · rw [← f] at e; linarith
      exact not_le_of_gt (right t dt f) e.le
  · constructor
    · intro e; rw [e] at el'; exact el'.symm
    intro e
    exact le_antisymm (not_lt.mp (fun p => (up'.mp p).ne' e))
      (not_lt.mp (fun p => (low.mp p).ne e))



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft
set_option maxHeartbeats 650000

def F (k s t : ℝ) := (A s t)^(-k)+2*(B s t)^(-k)
def J (k s t : ℝ) := 2*k*(X t*(A s t)^(-k-1)-Y t*(B s t)^(-k-1))

lemma dF {k s : ℝ} (hs : 0 < s) (t : ℝ) : HasDerivAt (F k s) (J k s t) t := by
  have dx : HasDerivAt X (-1) t := (hasDerivAt_id' t).const_sub 1
  have da := (dx.pow 2).const_add s
  have db := da.add ((hasDerivAt_id' t).const_mul 3)
  have d1 := da.rpow_const (p := -k) (Or.inl (ap hs t).ne')
  have d2 := db.rpow_const (p := -k) (Or.inl (bp hs t).ne')
  convert d1.add (d2.const_mul 2) using 1
  unfold J B A X Y
  ring

structure Like (x y : ℝ) : Prop where
  pos : 0 < x ↔ 0 < y
  neg : x < 0 ↔ y < 0
lemma Like.zero {x y : ℝ} (h : Like x y) : x = 0 ↔ y = 0 := by
  constructor
  · intro e
    exact le_antisymm (not_lt.mp (fun p => (h.pos.mpr p).ne' e))
      (not_lt.mp (fun p => (h.neg.mpr p).ne e))
  intro e
  exact le_antisymm (not_lt.mp (fun p => (h.pos.mp p).ne' e))
    (not_lt.mp (fun p => (h.neg.mp p).ne e))

lemma negMul {a b : ℝ} (h : 0 < a) : a*b < 0 ↔ b < 0 := by
  constructor
  · intro e
    exact lt_of_not_ge (fun w => not_le_of_gt e (mul_nonneg h.le w))
  exact mul_neg_of_pos_of_neg h

lemma likeJ {k a s t : ℝ} (hk : 0 < k) (ha : 0 < a) (eq : (k+1)*a = 1)
    (hs : 0 < s) (dt : t ∈ D) :
    Like (J k s t) (t*(S a t-s)) := by
  have px := xp dt
  have py := yp dt
  have pa := ap hs t
  have pb := bp hs t
  have pu := up dt
  let b := B s t / A s t
  have p : 0 < b := div_pos pb pa
  have idj : J k s t = (2*k*X t*(B s t)^(-k-1))*(b^(k+1)-U t) := by
    have rw1 : (B s t)^(-k-1) * b^(k+1) = (A s t)^(-k-1) := by
      unfold b
      rw [div_rpow pb.le pa.le, show -k-1 = -(k+1) by ring,
        Real.rpow_neg pb.le, Real.rpow_neg pa.le]
      field_simp
    unfold J U
    have e := div_mul_cancel₀ (Y t) px.ne'
    linear_combination -2*k*X t*rw1 + 2*k*(B s t)^(-k-1)*e
  have c : 0 < 2*k*X t*(B s t)^(-k-1) := by positivity
  have pw : (b^(k+1))^a = b := by rw [← Real.rpow_mul p.le,eq,Real.rpow_one]
  have pp := Real.rpow_pos_of_pos p (k+1)
  have h : Like (J k s t) (b-U t^a) := by
    constructor
    · rw [idj,mul_pos_iff_of_pos_left c,sub_pos,sub_pos,
        ← Real.rpow_lt_rpow_iff pu.le pp.le ha,pw]
    · rw [idj,negMul c,sub_neg,sub_neg,
        ← Real.rpow_lt_rpow_iff pp.le pu.le ha,pw]
  by_cases n : t = 0
  · subst t
    simpa [b,B,U,X,Y,div_self pa.ne'] using h
  have pos : 0 < (U t ^ a - 1)/t := by
    rcases lt_or_gt_of_ne n with e|e
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_one pu.le (ult dt e) ha)) e
    exact div_pos (sub_pos.mpr (Real.one_lt_rpow (ugt dt e) ha)) e
  have e : b-U t^a = ((U t^a-1)/t/A s t)*(t*(S a t-s)) := by
    have ne := (ne_of_gt pos)
    have nn : U t^a-1 ≠ 0 := by intro u; rw [u,zero_div] at ne; contradiction
    unfold S H b B
    rw [if_neg n]
    field_simp
    unfold A
    ring
  have pc := div_pos pos pa
  exact ⟨h.pos.trans (by rw [e,mul_pos_iff_of_pos_left pc]),
    h.neg.trans (by rw [e,negMul pc])⟩

lemma radial {k a s t : ℝ} (hk : 0 < k) (ha : 0 < a) (eq : (k+1)*a = 1)
    (hs : 0 < s) : J k s t = 0 ↔ t = 0 ∨ t ∈ D ∧ S a t = s := by
  by_cases dt : t ∈ D
  · rw [(likeJ hk ha eq hs dt).zero,mul_eq_zero,sub_eq_zero,and_iff_right dt]
  have ne : t ≠ 0 := by rintro rfl; exact dt zeroD
  simp only [dt,ne,false_and,or_self,iff_false]
  have pa := Real.rpow_pos_of_pos (ap hs t) (-k-1)
  have pb := Real.rpow_pos_of_pos (bp hs t) (-k-1)
  unfold J X Y
  apply mul_ne_zero (by positivity)
  apply sub_ne_zero.mpr
  by_cases h : -(1/2) < t
  · have w : 1 ≤ t := not_lt.mp (fun u => dt ⟨h,u⟩)
    exact ((mul_nonpos_of_nonpos_of_nonneg (by linarith : 1-t ≤ 0) pa.le).trans_lt
      (mul_pos (by linarith : 0 < 1+2*t) pb)).ne
  exact ((mul_nonpos_of_nonpos_of_nonneg (by linarith : 1+2*t ≤ 0) pb.le).trans_lt
      (mul_pos (by linarith : 0 < 1-t) pa)).ne'



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft
set_option maxHeartbeats 750000

def bend (k x y z : ℝ) :=
  (z-y)*x^(-k-1)+(x-z)*y^(-k-1)+(y-x)*z^(-k-1)
lemma bend_pos {k x y z : ℝ} (hk : 0 < k) (px : 0 < x) (xy : x < y) (yz : y < z) :
    0 < bend k x y z := by
  let f := fun x : ℝ => x^(-k-1)
  let g := fun x : ℝ => (-k-1)*x^(-k-1-1)
  have d : ∀ x, 0 < x → HasDerivAt f (g x) x :=
    fun x p => Real.hasDerivAt_rpow_const (.inl p.ne')
  have sec : ∀ a b, 0 < a → a < b → ∃ c ∈ Ioo a b, g c = (f b-f a)/(b-a) := by
    intro a b pa ab
    exact exists_hasDerivAt_eq_slope f g ab
      (fun r hr => (d r (pa.trans_le hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => d r (pa.trans hr.1))
  obtain ⟨u,hu,eu⟩ := sec x y px xy
  obtain ⟨v,hv,ev⟩ := sec y z (px.trans xy) yz
  have e : g u < g v := mul_lt_mul_of_neg_left
    (Real.rpow_lt_rpow_of_neg (px.trans hu.1) (hu.2.trans hv.1) (by linarith : -k-1-1 < 0))
    (by linarith)
  rw [eu,ev,div_lt_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)] at e
  unfold f at e
  unfold bend
  linarith only [e]

/-- The sorted squared distances plus s, in the chamber 0 ≤ θ ≤ π/3,
where u = √3 tan(θ/2). -/
def den (u : ℝ) := 3+u^2
def I (s r u : ℝ) := s+1+r^2+ r*(2*u^2-6)/den u
def K (s r u : ℝ) := s+1+r^2+ r*(3-u^2-6*u)/den u
def N (s r u : ℝ) := s+1+r^2+ r*(3-u^2+6*u)/den u
def V (k s r u : ℝ) := I s r u ^ (-k)+ K s r u ^ (-k)+ N s r u ^ (-k)
def W (k s r u : ℝ) := (-k*2/den u)*bend k (I s r u) (K s r u) (N s r u)

lemma dp (u : ℝ) : 0 < den u := by unfold den; positivity
lemma orderD {r s u : ℝ} (hs : 0 < s) (hr : 0 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < I s r u ∧ 0 < K s r u ∧ 0 < N s r u := by
  have d := dp u
  have b : 0 < s+(1-r)^2 := by positivity
  have h : s+(1-r)^2 ≤ I s r u := by
    unfold I
    rw [← sub_le_iff_le_add',le_div_iff₀ d]
    unfold den
    nlinarith only [mul_nonneg hr.le (sq_nonneg u)]
  have e : I s r u ≤ K s r u := by
    unfold I K
    rw [add_le_add_iff_left,div_le_div_iff_of_pos_right d]
    apply mul_le_mul_of_nonneg_left _ hr.le
    nlinarith [hu.1,hu.2]
  have f : K s r u ≤ N s r u := by
    unfold K N
    rw [add_le_add_iff_left,div_le_div_iff_of_pos_right d]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.1]) hr.le
  exact ⟨b.trans_le h,b.trans_le (h.trans e),b.trans_le (h.trans (e.trans f))⟩
lemma wneg {k r s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (hu : u ∈ Ioo (0:ℝ) 1) : W k s r u < 0 := by
  have d := dp u
  apply mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) d)
  apply bend_pos hk (orderD hs hr (Ioo_subset_Icc_self hu)).1
  · unfold I K
    rw [add_lt_add_iff_left,div_lt_div_iff_of_pos_right d]
    apply mul_lt_mul_of_pos_left _ hr
    nlinarith [hu.1,hu.2]
  · unfold K N
    rw [add_lt_add_iff_left,div_lt_div_iff_of_pos_right d]
    exact mul_lt_mul_of_pos_left (by linarith [hu.1]) hr


lemma dV {k r s u : ℝ} (hs : 0 < s) (hr : 0 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (V k s r) (W k s r u) u := by
  obtain ⟨pi,pk,pn⟩ := orderD hs hr hu
  have d := dp u
  have du := hasDerivAt_id' u
  have dd : HasDerivAt den (2*u) u := by
    unfold den
    simpa using (du.pow 2).const_add 3
  have di : HasDerivAt (I s r) (2/den u*(N s r u-K s r u)) u := by
    convert (((((du.pow 2).const_mul 2).sub_const 6).const_mul r).div dd d.ne').const_add
      (s+1+r^2) using 1
    unfold N K
    field_simp
    unfold den
    ring
  have dk : HasDerivAt (K s r) (2/den u*(I s r u-N s r u)) u := by
    convert (((((du.pow 2).const_sub 3).sub (du.const_mul 6)).const_mul r).div dd d.ne').const_add
      (s+1+r^2) using 1
    unfold N I
    field_simp
    unfold den
    ring
  have dn : HasDerivAt (N s r) (2/den u*(K s r u-I s r u)) u := by
    convert (((((du.pow 2).const_sub 3).add (du.const_mul 6)).const_mul r).div dd d.ne').const_add
      (s+1+r^2) using 1
    unfold K I
    field_simp
    unfold den
    ring
  convert ((di.rpow_const (p := -k) (.inl pi.ne')).add
    (dk.rpow_const (p := -k) (.inl pk.ne'))).add
    (dn.rpow_const (p := -k) (.inl pn.ne')) using 1
  unfold W bend
  ring

lemma angular {k r s : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) :
    StrictAntiOn (V k s r) (Icc 0 1) := by
  intro x hx y hy xy
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (V k s r) (W k s r) xy
    (fun z hz => (dV hs hr (Icc_subset_Icc hx.1 hy.2 hz)).continuousAt.continuousWithinAt)
    (fun z hz => dV hs hr (Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hz)))
  have neg := wneg hk hs hr (show u ∈ Ioo (0:ℝ) 1 from
    ⟨hx.1.trans_lt hu.1,hu.2.trans_le hy.2⟩)
  rw [e] at neg
  rw [div_lt_iff₀ (sub_pos.mpr xy),zero_mul] at neg
  exact sub_neg.mp neg

lemma axis0 (k s r : ℝ) : V k s r 0 = F k s r := by
  have i : I s r 0 = A s r := by unfold I A X den; ring
  have j : K s r 0 = B s r := by unfold K B A X den; ring
  have n : N s r 0 = B s r := by unfold N B A X den; ring
  unfold V F; rw [i,j,n]; ring

lemma axis1 (k s r : ℝ) : V k s r 1 = F k s (-r) := by
  have i : I s r 1 = B s (-r) := by unfold I B A X den; ring
  have j : K s r 1 = B s (-r) := by unfold K B A X den; ring
  have n : N s r 1 = A s (-r) := by unfold N A X den; ring
  unfold V F; rw [i,j,n]; ring

lemma atCenter (k s u : ℝ) : V k s 0 u = F k s 0 := by
  simp [V,F,I,K,N,B,A,X]
  ring

lemma angular_zero {k r s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (hu : u ∈ Icc (0:ℝ) 1) : deriv (V k s r) u = 0 ↔ u = 0 ∨ u = 1 := by
  rw [(dV hs hr hu).deriv]
  constructor
  · intro e
    rcases hu.1.eq_or_lt with f|f
    · exact .inl f.symm
    rcases hu.2.eq_or_lt with g|g
    · exact .inr g
    exact ((wneg hk hs hr (show u ∈ Ioo (0:ℝ) 1 from ⟨f,g⟩)).ne e).elim
  rintro (rfl|rfl)
  · have e : K s r 0 = N s r 0 := by unfold K N; ring
    unfold W bend; rw [e]; ring
  · have e : I s r 1 = K s r 1 := by unfold I K; ring
    unfold W bend; rw [e]; ring

def Critical (k s r u : ℝ) : Prop :=
  deriv (fun z => V k s z u) r = 0 ∧ deriv (V k s r) u = 0

lemma critical_iff {k s a r u : ℝ} (hk : 0 < k) (ha : 0 < a) (eq : (k+1)*a = 1)
    (hs : 0 < s) (hr : 0 < r) (hu : u ∈ Icc (0:ℝ) 1) :
    Critical k s r u ↔ (u = 0 ∧ r ∈ D ∧ S a r = s) ∨
      (u = 1 ∧ -r ∈ D ∧ S a (-r) = s) := by
  unfold Critical
  rw [angular_zero hk hs hr hu]
  by_cases eu : u = 0
  · subst u
    have e : (fun z => V k s z 0) = F k s := funext (axis0 k s)
    rw [e,(dF hs r).deriv,radial hk ha eq hs]
    simp [hr.ne']
  by_cases fu : u = 1
  · subst u
    have e : (fun z => V k s z 1) = F k s ∘ Neg.neg := funext (axis1 k s)
    rw [e,((dF (k := k) hs (-r)).comp r (hasDerivAt_id' r).neg).deriv]
    simp [radial hk ha eq hs,hr.ne']
  simp [eu,fu]


lemma origin {k s : ℝ} (hs : 0 < s) (u : ℝ) : Critical k s 0 u := by
  have h : 0 < s+1 := by linarith
  have D0 : ∀ c : ℝ, HasDerivAt (fun r : ℝ => (s+1+r^2+r*c/den u)^(-k))
      (c/den u * (-k) * (s+1)^(-k-1)) 0 := by
    intro c
    have d := (((hasDerivAt_id' (0:ℝ)).pow 2).const_add (s+1)).add
      (((hasDerivAt_id' (0:ℝ)).mul_const c).div_const (den u))
    simpa using d.rpow_const (p := -k) (Or.inl (by simpa using h.ne'))
  constructor
  · have d := ((D0 (2*u^2-6)).add (D0 (3-u^2-6*u))).add (D0 (3-u^2+6*u))
    exact d.deriv.trans (by ring)
  · have e : V k s 0 = fun _ => F k s 0 := funext (atCenter k s)
    rw [e,deriv_const]



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft
set_option maxHeartbeats 600000

/-- Cartesian point (x, √3 y). -/
def cart (k s x y : ℝ) :=
  (s+(x-1)^2+3*y^2)^(-k) +
  (s+(x+1/2)^2+3*(y-1/2)^2)^(-k) +
  (s+(x+1/2)^2+3*(y+1/2)^2)^(-k)

def cx (r u : ℝ) := r*(3-u^2)/den u
def cy (r u : ℝ) := 2*r*u/den u

theorem pullback (k s r u : ℝ) : cart k s (cx r u) (cy r u) = V k s r u := by
  have p := dp u
  have i : s+(cx r u-1)^2+3*(cy r u)^2 = I s r u := by
    unfold cx cy I
    field_simp
    unfold den
    ring
  have j : s+(cx r u+1/2)^2+3*(cy r u-1/2)^2 = K s r u := by
    unfold cx cy K
    field_simp
    unfold den
    ring
  have n : s+(cx r u+1/2)^2+3*(cy r u+1/2)^2 = N s r u := by
    unfold cx cy N
    field_simp
    unfold den
    ring
  unfold cart V
  rw [i,j,n]

lemma sector_cover {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) :
    ∃ r u : ℝ, 0 ≤ r ∧ u ∈ Icc (0:ℝ) 1 ∧ cx r u = x ∧ cy r u = y := by
  have nx := hy.trans hx
  by_cases h : x = 0
  · have e := le_antisymm (hx.trans h.le) hy
    exact ⟨0,0,le_rfl,⟨le_rfl,zero_le_one⟩,by simp [cx,h],by simp [cy,e]⟩
  let r := Real.sqrt (x^2+3*y^2)
  have pr : 0 ≤ r := Real.sqrt_nonneg _
  have er : r^2 = x^2+3*y^2 := Real.sq_sqrt (by positivity)
  have px := lt_of_le_of_ne nx (Ne.symm h)
  have d : 0 < r+x := by positivity
  have ry : 2*y ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg nx hy)]
  let u := 3*y/(r+x)
  have pu : 0 ≤ u := by unfold u; positivity
  have qu : u ≤ 1 := by unfold u; rw [div_le_iff₀ d]; linarith
  have pd := dp u
  have e : u*(r+x) = 3*y := div_mul_cancel₀ _ d.ne'
  have f : (u*(r+x))^2 = (3*y)^2 := congrArg (· ^ 2) e
  refine ⟨r,u,pr,⟨pu,qu⟩,?_,?_⟩
  · rw [cx,div_eq_iff pd.ne']
    apply mul_right_cancel₀ (pow_ne_zero 2 d.ne')
    unfold den
    linear_combination 3*(r+x)*er - (r+x)*f
  rw [cy,div_eq_iff pd.ne']
  apply mul_right_cancel₀ (pow_ne_zero 2 d.ne')
  unfold den
  linear_combination 3*y*er + 2*r*(r+x)*e - y*f

def mirrors (x y : ℝ) : Set (ℝ × ℝ) :=
  {(x,y),(x,-y),((-x+3*y)/2,(x+y)/2),((-x+3*y)/2,-((x+y)/2)),
   ((-x-3*y)/2,(x-y)/2),((-x-3*y)/2,-((x-y)/2))}

theorem chamber (x y : ℝ) :
    ∃ p ∈ mirrors x y, 0 ≤ p.2 ∧ p.2 ≤ p.1 := by
  by_cases high : |y| ≤ x
  · rcases le_total 0 y with h|h
    · exact ⟨(x,y),by simp [mirrors],h,(le_abs_self y).trans high⟩
    exact ⟨(x,-y),by simp [mirrors],neg_nonneg.mpr h,(neg_le_abs y).trans high⟩
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at high
    rcases le_total 0 (x+y) with u|u
    · exact ⟨((-x+3*y)/2,(x+y)/2),by simp [mirrors],by dsimp; linarith,by dsimp; linarith⟩
    exact ⟨((-x+3*y)/2,-((x+y)/2)),by simp [mirrors],by dsimp; linarith,by dsimp; linarith⟩
  rw [abs_of_nonpos h] at high
  rcases le_total 0 (x-y) with u|u
  · exact ⟨((-x-3*y)/2,(x-y)/2),by simp [mirrors],by dsimp; linarith,by dsimp; linarith⟩
  exact ⟨((-x-3*y)/2,-((x-y)/2)),by simp [mirrors],by dsimp; linarith,by dsimp; linarith⟩

lemma invariant (k s x y : ℝ) {p : ℝ × ℝ} (hp : p ∈ mirrors x y) :
    cart k s p.1 p.2 = cart k s x y := by
  simp only [mirrors,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [cart] <;> ring

theorem cover (k s x y : ℝ) :
    ∃ r u : ℝ, 0 ≤ r ∧ u ∈ Icc (0:ℝ) 1 ∧ (cx r u,cy r u) ∈ mirrors x y ∧
      V k s r u = cart k s x y := by
  obtain ⟨p,hp,hy,hx⟩ := chamber x y
  obtain ⟨r,u,pr,hu,ex,ey⟩ := sector_cover hy hx
  refine ⟨r,u,pr,hu,by rw [ex,ey]; exact hp,?_⟩
  rw [← pullback,ex,ey]
  exact invariant k s x y hp



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft

lemma jump {k s t : ℝ} {P : ℝ → Prop} (hs : 0 < s) (hp : ∀ᶠ x in 𝓝 t, P x) :
    ∀ᶠ z in 𝓝 t, z ≠ t → ∃ x, P x ∧ ((z < x ∧ x < t) ∨ (t < x ∧ x < z)) ∧
      F k s z - F k s t = J k s x * (z-t) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hp
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro z hz ne
  rw [Real.dist_eq,abs_lt] at hz
  have aux : ∀ a b : ℝ, a < b → ∃ c ∈ Ioo a b, F k s b-F k s a = J k s c*(b-a) := by
    intro a b ab
    obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (F k s) (J k s) ab
      (fun x _ => (dF hs x).continuousAt.continuousWithinAt) (fun x _ => dF hs x)
    exact ⟨c,hc,((eq_div_iff (sub_pos.mpr ab).ne').mp h).symm⟩
  rcases lt_or_gt_of_ne ne with n|n
  · obtain ⟨c,hc,h⟩ := aux z t n
    refine ⟨c,hd ?_,.inl hc,by linarith⟩
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hc.1,hc.2,hz.1,hz.2]
  obtain ⟨c,hc,h⟩ := aux t z n
  refine ⟨c,hd ?_,.inr hc,h⟩
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hc.1,hc.2,hz.1,hz.2]

def Peak (k s t : ℝ) :=
  ∀ᶠ z in 𝓝 t, ∀ u ∈ Icc (0:ℝ) 1, (z ≠ t ∨ u ≠ 0) → V k s z u < F k s t
def ValleyR (k s t : ℝ) := ∀ᶠ z in 𝓝 t, z ≠ t → F k s t < F k s z
def PeakR (k s t : ℝ) := ∀ᶠ z in 𝓝 t, z ≠ t → F k s z < F k s t
def Fall (k s t : ℝ) :=
  ∀ᶠ z in 𝓝 t, (z < t → F k s t < F k s z) ∧ (t < z → F k s z < F k s t)

lemma peak {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t)
    (h : PeakR k s t) : Peak k s t := by
  filter_upwards [h,Ioi_mem_nhds ht] with z hz p
  intro u hu ne
  have q := angular hk hs (show 0 < z from p)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  by_cases e : z = t
  · have w := q h0 hu (lt_of_le_of_ne hu.1 (ne.resolve_left (not_ne_iff.mpr e)).symm)
    rw [axis0,e] at w
    subst z; exact w
  have w := q.antitoneOn h0 hu hu.1
  rw [axis0] at w
  exact w.trans_lt (hz e)

structure Model (k a s m : ℝ) : Prop where
  hk : 0 < k
  ha : 0 < a
  hb : a < 1
  eq : (k+1)*a = 1
  hs : 0 < s
  c : Crest a m

variable {k a s m : ℝ}

lemma inner_pos (h : Model k a s m) {t : ℝ} (dt : t ∈ D) (pt : 0 < t)
    (lt : t < m) (e : S a t = s) : ValleyR k s t := by
  have p : ∀ᶠ x in 𝓝 t, x ∈ D ∧ 0 < x ∧ x < m := by
    filter_upwards [isOpen_Ioo.mem_nhds dt,Ioi_mem_nhds pt,Iio_mem_nhds lt] with x dx u v
    exact ⟨dx,u,v⟩
  filter_upwards [jump (k := k) h.hs p] with z hz
  intro ne
  obtain ⟨x,⟨dx,px,xm⟩,w,ex⟩ := hz ne
  have j := likeJ h.hk h.ha h.eq h.hs dx
  apply sub_pos.mp
  rw [ex]
  rcases w with ⟨zx,xt⟩|⟨tx,xz⟩
  · exact mul_pos_of_neg_of_neg (j.neg.mpr (mul_neg_of_pos_of_neg px
      (sub_neg.mpr ((h.c.left dx xt lt.le).trans_eq e)))) (sub_neg.mpr (zx.trans xt))
  exact mul_pos (j.pos.mpr (mul_pos px
    (sub_pos.mpr (e.symm.trans_lt (h.c.left dt tx xm.le))))) (sub_pos.mpr (tx.trans xz))

lemma inner_neg (h : Model k a s m) {t : ℝ} (dt : t ∈ D) (nt : t < 0)
    (e : S a t = s) : PeakR k s t := by
  have p : ∀ᶠ x in 𝓝 t, x ∈ D ∧ x < 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds dt,Iio_mem_nhds nt] with x dx n
    exact ⟨dx,n⟩
  filter_upwards [jump (k := k) h.hs p] with z hz
  intro ne
  obtain ⟨x,⟨dx,nx⟩,w,ex⟩ := hz ne
  have j := likeJ h.hk h.ha h.eq h.hs dx
  apply sub_neg.mp
  rw [ex]
  rcases w with ⟨zx,xt⟩|⟨tx,xz⟩
  · exact mul_neg_of_pos_of_neg (j.pos.mpr (mul_pos_of_neg_of_neg nx
      (sub_neg.mpr ((h.c.left dx xt (nt.trans h.c.pos).le).trans_eq e)))) (sub_neg.mpr (zx.trans xt))
  exact mul_neg_of_neg_of_pos (j.neg.mpr (mul_neg_of_neg_of_pos nx
    (sub_pos.mpr (e.symm.trans_lt (h.c.left dt tx (nx.trans h.c.pos).le))))) (sub_pos.mpr (tx.trans xz))


lemma outer (h : Model k a s m) {t : ℝ} (dt : t ∈ D) (mt : m < t)
    (e : S a t = s) : Peak k s t := by
  have pt := h.c.pos.trans mt
  apply peak h.hk h.hs pt
  have p : ∀ᶠ x in 𝓝 t, x ∈ D ∧ m < x := by
    filter_upwards [isOpen_Ioo.mem_nhds dt,Ioi_mem_nhds mt] with x dx n
    exact ⟨dx,n⟩
  filter_upwards [jump (k := k) h.hs p] with z hz
  intro ne
  obtain ⟨x,⟨dx,mx⟩,w,ex⟩ := hz ne
  have j := likeJ h.hk h.ha h.eq h.hs dx
  have px := h.c.pos.trans mx
  apply sub_neg.mp
  rw [ex]
  rcases w with ⟨zx,xt⟩|⟨tx,xz⟩
  · exact mul_neg_of_pos_of_neg (j.pos.mpr (mul_pos px
      (sub_pos.mpr (e.symm.trans_lt (h.c.right mx.le xt dt))))) (sub_neg.mpr (zx.trans xt))
  exact mul_neg_of_neg_of_pos (j.neg.mpr (mul_neg_of_pos_of_neg px
    (sub_neg.mpr ((h.c.right mt.le tx dx).trans_eq e)))) (sub_pos.mpr (tx.trans xz))

lemma foldPt (h : Model k a s m) (e : s = S a m) : Fall k s m := by
  have p : ∀ᶠ x in 𝓝 m, x ∈ D ∧ 0 < x := by
    filter_upwards [isOpen_Ioo.mem_nhds h.c.mem,Ioi_mem_nhds h.c.pos] with x dx n
    exact ⟨dx,n⟩
  filter_upwards [jump (k := k) h.hs p] with z hz
  have aux : ∀ x ∈ D, 0 < x → x ≠ m → J k s x < 0 := by
    intro x dx px ne
    exact (likeJ h.hk h.ha h.eq h.hs dx).neg.mpr
      (mul_neg_of_pos_of_neg px (sub_neg.mpr ((h.c.best x dx ne).trans_eq e.symm)))
  constructor
  · intro n
    obtain ⟨x,⟨dx,px⟩,w,ex⟩ := hz n.ne
    have nx : x ≠ m := by rcases w with ⟨_,u⟩|⟨_,u⟩ <;> linarith
    exact sub_pos.mp (ex.symm ▸ mul_pos_of_neg_of_neg (aux x dx px nx) (sub_neg.mpr n) :
      0 < F k s z - F k s m)
  intro n
  obtain ⟨x,⟨dx,px⟩,w,ex⟩ := hz n.ne'
  have nx : x ≠ m := by rcases w with ⟨u,_⟩|⟨u,_⟩ <;> linarith
  apply sub_neg.mp
  rw [ex]
  exact mul_neg_of_neg_of_pos (aux x dx px nx) (sub_pos.mpr n)

def CenterHigh (k s : ℝ) :=
  ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → ∀ u ∈ Icc (0:ℝ) 1, V k s r u < F k s 0
def CenterLow (k s : ℝ) :=
  ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → ∀ u ∈ Icc (0:ℝ) 1, F k s 0 < V k s r u
def CenterSplit (k s : ℝ) :=
  ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → V k s r 1 < F k s 0 ∧ F k s 0 < V k s r 0

lemma center (h : Model k a s m) :
    (s < S a 0 → CenterLow k s) ∧ (S a 0 < s → CenterHigh k s) ∧
    (s = S a 0 → CenterSplit k s) := by
  have d0 : D ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds zeroD
  have c0 := (sc h.ha h.hb).continuousAt d0
  have neg : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id' (0:ℝ)).neg.tendsto
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro e
    have p : ∀ᶠ x in 𝓝 (0:ℝ), x ∈ D ∧ s < S a x :=
      (eventually_mem_set.mpr d0).and (c0.eventually (Ioi_mem_nhds e))
    filter_upwards [neg.eventually (jump (k := k) h.hs p)] with r hz
    intro pr u hu
    have n := neg_lt_zero.mpr pr
    obtain ⟨x,⟨dx,l⟩,w,ex⟩ := hz n.ne
    have nx : x < 0 := by rcases w with ⟨_,v⟩|⟨_,v⟩ <;> linarith
    apply lt_of_lt_of_le _ ((angular h.hk h.hs pr).antitoneOn hu h1 hu.2)
    rw [axis1,← sub_pos,ex]
    exact mul_pos_of_neg_of_neg ((likeJ h.hk h.ha h.eq h.hs dx).neg.mpr
      (mul_neg_of_neg_of_pos nx (sub_pos.mpr l))) (sub_neg.mpr n)
  · intro e
    have p : ∀ᶠ x in 𝓝 (0:ℝ), x ∈ D ∧ S a x < s :=
      (eventually_mem_set.mpr d0).and (c0.eventually (Iio_mem_nhds e))
    filter_upwards [jump (k := k) h.hs p] with r hz
    intro pr u hu
    obtain ⟨x,⟨dx,l⟩,w,ex⟩ := hz pr.ne'
    have px : 0 < x := by rcases w with ⟨v,_⟩|⟨v,_⟩ <;> linarith
    apply lt_of_le_of_lt ((angular h.hk h.hs pr).antitoneOn h0 hu hu.1)
    rw [axis0,← sub_neg,ex]
    exact mul_neg_of_neg_of_pos ((likeJ h.hk h.ha h.eq h.hs dx).neg.mpr
      (mul_neg_of_pos_of_neg px (sub_neg.mpr l))) (sub_pos.mpr pr)
  intro e
  have p : ∀ᶠ x in 𝓝 (0:ℝ), x ∈ D ∧ x < m := by
    filter_upwards [d0,Iio_mem_nhds h.c.pos] with x dx n
    exact ⟨dx,n⟩
  have j := jump (k := k) h.hs p
  filter_upwards [j,neg.eventually j] with r p1 p2
  intro pr
  constructor
  · have n := neg_lt_zero.mpr pr
    obtain ⟨x,⟨dx,_⟩,w,ex⟩ := p2 n.ne
    have nx : x < 0 := by rcases w with ⟨_,v⟩|⟨_,v⟩ <;> linarith
    rw [axis1,← sub_neg,ex]
    exact mul_neg_of_pos_of_neg ((likeJ h.hk h.ha h.eq h.hs dx).pos.mpr
      (mul_pos_of_neg_of_neg nx (sub_neg.mpr ((h.c.left dx nx h.c.pos.le).trans_eq e.symm))))
      (sub_neg.mpr n)
  obtain ⟨x,⟨dx,xm⟩,w,ex⟩ := p1 pr.ne'
  have px : 0 < x := by rcases w with ⟨v,_⟩|⟨v,_⟩ <;> linarith
  rw [axis0,← sub_pos,ex]
  exact mul_pos ((likeJ h.hk h.ha h.eq h.hs dx).pos.mpr
      (mul_pos px (sub_pos.mpr (e.trans_lt (h.c.left zeroD px xm.le))))) (sub_pos.mpr pr)



end Soft
end

noncomputable section
open Set Real Filter
open scoped Topology
namespace Soft

def aOf (k : ℝ) := 1/(k+1)

lemma pars {k : ℝ} (hk : 0 < k) :
    0 < aOf k ∧ aOf k < 1 ∧ (k+1)*aOf k = 1 ∧ S (aOf k) 0 = k := by
  have h : 0 < k+1 := by linarith
  unfold aOf
  rw [s0,div_lt_iff₀ h]
  refine ⟨by positivity,by linarith,by field_simp,by simp⟩

lemma hasCrest {k : ℝ} (hk : 0 < k) : ∃ m, Crest (aOf k) m :=
  crest (pars hk).1 (pars hk).2.1

def tip (k : ℝ) := if h : 0 < k then Classical.choose (hasCrest h) else 0
def upper (k : ℝ) := S (aOf k) (tip k)
lemma tipSpec {k : ℝ} (hk : 0 < k) : Crest (aOf k) (tip k) := by
  rw [tip,dif_pos hk]
  exact Classical.choose_spec (hasCrest hk)
lemma wide {k : ℝ} (hk : 0 < k) : k < upper k :=
  (pars hk).2.2.2.symm.trans_lt (tipSpec hk).high

lemma upper_increases : StrictMonoOn upper (Ioi 0) := by
  intro i hi j hj ij
  have pi : 0 < i := hi
  have pj : 0 < j := hj
  have c := tipSpec pi
  have d := tipSpec pj
  have h := ugt c.mem c.pos
  have lt : aOf j < aOf i :=
    one_div_lt_one_div_of_lt (by linarith : 0 < i+1) (by linarith)
  have e : S (aOf i) (tip i) < S (aOf j) (tip i) := by
    simp only [S,H,if_neg c.pos.ne',sub_lt_sub_iff_right]
    exact div_lt_div_of_pos_left (by linarith [c.pos])
      (sub_pos.mpr (Real.one_lt_rpow h (pars pj).1))
      (sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt h lt) _)
  by_cases t : tip i = tip j
  · exact e.trans_eq (congrArg (S (aOf j)) t)
  exact e.trans (d.best _ c.mem t)

structure Diagram (k s : ℝ) : Prop where
  window : k < upper k
  centerPoint : ∀ u, Critical k s 0 u
  centerMin : s < k → CenterLow k s
  centerMax : k < s → CenterHigh k s
  centerSaddle : s = k → CenterSplit k s
  angularOrder : ∀ r, 0 < r → StrictAntiOn (V k s r) (Icc 0 1)
  locus : ∀ r u, 0 < r → u ∈ Icc (0:ℝ) 1 →
    (Critical k s r u ↔ (u = 0 ∧ r ∈ D ∧ S (aOf k) r = s) ∨
      (u = 1 ∧ -r ∈ D ∧ S (aOf k) (-r) = s))
  below : s < upper k → ∃ l r, PairAt (aOf k) s (tip k) l r ∧
    0 < r ∧ Peak k s r ∧ (l < 0 → PeakR k s l) ∧ (0 < l → ValleyR k s l)
  fold : s = upper k → Fall k s (tip k) ∧
    ∀ t ∈ D, S (aOf k) t = s ↔ t = tip k
  above : upper k < s → ∀ t ∈ D, S (aOf k) t < s

theorem diagram {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : Diagram k s := by
  obtain ⟨ha,hb,eq,e⟩ := pars hk
  have c := tipSpec hk
  have h : Model k (aOf k) s (tip k) := ⟨hk,ha,hb,eq,hs,c⟩
  have z := center h
  rw [e] at z
  refine ⟨wide hk,origin hs,z.1,z.2.1,z.2.2,fun _ => angular hk hs,
    fun _ _ => critical_iff hk ha eq hs,?_,?_,?_⟩
  · intro lo
    obtain ⟨l,r,p⟩ := pairAt ha hb c hs lo
    exact ⟨l,r,p,c.pos.trans p.mr,outer h p.dr p.mr p.sr,
      fun n => inner_neg h p.dl n p.sl,fun n => inner_pos h p.dl n p.lm p.sl⟩
  · intro f
    refine ⟨foldPt h f,fun t dt => ⟨fun et => ?_,fun et => et.symm ▸ f.symm⟩⟩
    by_contra ne
    exact (c.best t dt ne).ne (et.trans f)
  intro hi t dt
  by_cases et : t = tip k
  · subst t; exact hi
  exact (c.best t dt et).trans hi

#print axioms diagram
#print axioms upper_increases


/-- Strict modes in the closed fundamental sector away from the origin. -/
def Mode (k s r u : ℝ) :=
  0 < r ∧ u ∈ Icc (0:ℝ) 1 ∧ Critical k s r u ∧
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,u), p.2 ∈ Icc (0:ℝ) 1 → p ≠ (r,u) →
      V k s p.1 p.2 < V k s r u

lemma mode_outer {k s r : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 < r)
    (dr : r ∈ D) (e : S (aOf k) r = s) (p : Peak k s r) : Mode k s r 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  refine ⟨hr,h0,((diagram hk hs).locus _ _ hr h0).mpr (.inl ⟨rfl,dr,e⟩),?_⟩
  have t : Tendsto Prod.fst (𝓝 (r,(0:ℝ))) (𝓝 r) := continuousAt_fst
  filter_upwards [t.eventually p] with z hz
  intro dz ne
  rw [axis0]
  apply hz _ dz
  by_contra! h
  exact ne (Prod.ext h.1 h.2)

lemma mode_axis {k s r u : ℝ} (hk : 0 < k) (hs : 0 < s) (h : Mode k s r u) :
    u = 0 ∧ PeakR k s r := by
  obtain ⟨pr,du,c,p⟩ := h
  have e : u = 0 := by
    rcases ((diagram hk hs).locus _ _ pr du).mp c with b|b
    · exact b.1
    have e := b.1
    subst u
    have t : Tendsto (fun z : ℝ => (r,z)) (𝓝[<] 1) (𝓝 (r,1)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    obtain ⟨z,hz,pz,nz⟩ := ((t.eventually p).and
      ((eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))).and
        self_mem_nhdsWithin)).exists
    have lz : z < 1 := nz
    have dz : z ∈ Icc (0:ℝ) 1 := ⟨le_of_lt pz,lz.le⟩
    have f := angular hk hs pr dz du lz
    exact (not_le_of_gt f (hz dz (by simp [lz.ne])).le).elim
  subst u
  refine ⟨rfl,?_⟩
  have t : Tendsto (fun z : ℝ => (z,(0:ℝ))) (𝓝 r) (𝓝 (r,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually p] with z hz
  intro ne
  simpa only [axis0] using hz du (by simp [ne])

lemma center_iff {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : CenterHigh k s ↔ k < s := by
  have d := diagram hk hs
  refine ⟨fun h => ?_,d.centerMax⟩
  have p : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply lt_of_not_ge
  intro e
  have w := (eventually_nhdsWithin_of_eventually_nhds h).and p
  rcases e.eq_or_lt with eq|lt
  · obtain ⟨r,⟨a,b⟩,c⟩ := (w.and
      (eventually_nhdsWithin_of_eventually_nhds (d.centerSaddle eq))).exists
    exact not_le_of_gt (a b 0 h0) (c b).2.le
  obtain ⟨r,⟨a,b⟩,c⟩ := (w.and
    (eventually_nhdsWithin_of_eventually_nhds (d.centerMin lt))).exists
  exact not_le_of_gt (a b 0 h0) (c b 0 h0).le

theorem modes {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    (∃ r u, Mode k s r u) ↔ s < upper k := by
  have d := diagram hk hs
  constructor
  · rintro ⟨r,u,h⟩
    obtain ⟨e,p⟩ := mode_axis hk hs h
    subst u
    have l := (d.locus _ _ h.1 h.2.1).mp h.2.2.1
    simp only [zero_ne_one,false_and,or_false,true_and] at l
    rcases lt_trichotomy s (upper k) with a|a|a
    · exact a
    · obtain ⟨f,eq⟩ := d.fold a
      have t := (eq r l.1).mp l.2
      subst r
      have n : ∀ᶠ z in 𝓝[<] (tip k), z < tip k := self_mem_nhdsWithin
      obtain ⟨z,⟨b,c⟩,g⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (Filter.Eventually.and p f)).and n).exists
      exact (not_le_of_gt (b g.ne) (c.1 g).le).elim
    exact ((d.above a r l.1).ne l.2).elim
  intro e
  obtain ⟨l,r,p,hr,pk,_⟩ := d.below e
  exact ⟨r,0,mode_outer hk hs hr p.dr p.sr pk⟩

theorem four {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    CenterHigh k s ∧ (∃ r u, Mode k s r u) ↔ k < s ∧ s < upper k := by
  rw [center_iff hk hs,modes hk hs]

#print axioms four


lemma excl {k s r : ℝ} (v : ValleyR k s r) (p : PeakR k s r) : False := by
  have n : ∀ᶠ z in 𝓝[>] r, r < z := self_mem_nhdsWithin
  obtain ⟨z,⟨a,b⟩,g⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (Filter.Eventually.and v p)).and n).exists
  exact not_le_of_gt (a g.ne') (b g.ne').le

theorem unique_mode_orbit {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (lo : s < upper k) :
    ∃ r, 0 < r ∧ ∀ t u, Mode k s t u ↔ t = r ∧ u = 0 := by
  have d := diagram hk hs
  obtain ⟨l,r,p,pr,pk,_,valley⟩ := d.below lo
  refine ⟨r,pr,fun t u => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨e,f⟩ := mode_axis hk hs h
    subst u
    have w := (d.locus _ _ h.1 h.2.1).mp h.2.2.1
    have g : t ∈ D ∧ S (aOf k) t = s := by simpa using w
    rcases (p.all _ g.1).mp g.2 with et|et
    · subst t; exact (excl (valley h.1) f).elim
    exact ⟨et,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact mode_outer hk hs pr p.dr p.sr pk

theorem exact_interval {p b R : ℝ} (hp : 0 < p) (hb : 0 < b) (hR : 0 < R) :
    let k := p/2
    let s := (b/R)^2
    Diagram k s ∧
    ((CenterHigh k s ∧ ∃ r u, Mode k s r u) ↔
      R*Real.sqrt k < b ∧ b < R*Real.sqrt (upper k)) := by
  intro k s
  have hk : 0 < k := by unfold k; positivity
  have hs : 0 < s := by unfold s; positivity
  have pbr := div_pos hb hR
  refine ⟨diagram hk hs,?_⟩
  rw [four hk hs, mul_comm R, mul_comm R, ← lt_div_iff₀ hR, ← div_lt_iff₀ hR,
    Real.sqrt_lt' pbr,Real.lt_sqrt pbr.le]

#print axioms unique_mode_orbit
#print axioms exact_interval


#print axioms cover
#print axioms critical_iff
#print axioms pairAt
end Soft
end
