/- 
  Real spectrum thresholds for a path with gain and loss one site in.
  Energy is the polynomial variable. The real parameter t is gamma squared.
  Main interfaces: Inner.threshold, Inner.full_contacts, Inner.seven_pos,
  Inner.seven_neg, Inner.zero_result. No external certificate files.
-/
import Mathlib.Tactic.Choose
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
open Polynomial Filter Topology Set
noncomputable section
namespace Inner
abbrev RP := Polynomial ℝ
def line (p q : RP) (t : ℝ) := p + C t * q
abbrev RealSpec (p : RP) := p.Splits (RingHom.id ℝ)
def lag (p : RP) (x : ℝ) :=
  (p.derivative.eval x)^2 - p.eval x * p.derivative.derivative.eval x

theorem lag_mul (p q : RP) (x : ℝ) :
    lag (p*q) x = (q.eval x)^2 * lag p x + (p.eval x)^2 * lag q x := by
  simp only [lag, derivative_mul, map_add, eval_add, eval_mul]
  ring

theorem lag_nonneg {p : RP} (s : RealSpec p) (x : ℝ) : 0 ≤ lag p x := by
  rw [eq_prod_roots_of_splits_id s, lag_mul]
  have h (m : Multiset ℝ) : 0 ≤ lag (m.map (fun a => X - C a)).prod x := by
    induction m using Multiset.induction_on with
    | empty => simp [lag]
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, lag_mul]
      simp only [lag, map_sub, derivative_X, derivative_C, derivative_one, map_zero,
        eval_zero, eval_one, sub_zero, mul_zero] at *
      exact add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) ih)
  have hc : lag (C p.leadingCoeff) x = 0 := by simp [lag]
  rw [hc, mul_zero, zero_add]
  exact mul_nonneg (sq_nonneg _) (h _)

theorem lag_one {p : RP} (s : RealSpec p) (pn : p ≠ 0) (x y : ℝ) (hy : y ∈ p.roots) :
    (p.eval x)^2 ≤ (x-y)^2 * lag p x := by
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (isRoot_of_mem_roots hy)
  rw [hr] at s pn ⊢
  have hn := lag_nonneg (splits_of_splits_mul _ pn s).2 x
  rw [lag_mul, show lag (X-C y) x = 1 by simp [lag]]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_one, mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hn)) (sq_nonneg _)

theorem prod_bound {p : RP} (m : p.Monic) (s : RealSpec p) (x r : ℝ) (hr : 0 ≤ r)
    (hy : ∀ y ∈ p.roots, r ≤ |x-y|) : r^p.natDegree ≤ |p.eval x| := by
  rw [eval_eq_prod_roots_sub_of_monic_of_splits_id m s, ← splits_iff_card_roots.mp s]
  generalize p.roots = l at *
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, abs_mul]
    exact mul_le_mul (hy a (by simp)) (ih fun y h => hy y (by simp [h])) (by positivity) (abs_nonneg _)

theorem critical {p q : RP} {x : ℝ} (h : p.eval x = 0) (hd : p.derivative.eval x = 0)
    (b : q.eval x ≠ 0) (m : ∀ t, (line p q t).Monic)
    (deg : ∀ t, (line p q t).natDegree = p.natDegree) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), RealSpec (line p q t) := by
  intro hs
  let r := Real.sqrt ((q.eval x)^2 / (|lag q x|+1))
  have hr : 0 < r := by unfold r; positivity
  have hrq : r^2 * |lag q x| < (q.eval x)^2 := by
    have he : r^2 = (q.eval x)^2 / (|lag q x|+1) := Real.sq_sqrt (by positivity)
    rw [he,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_ne_zero b]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), |t * q.eval x| < r^p.natDegree := by
    exact (continuousAt_id.mul continuousAt_const).abs.eventually (gt_mem_nhds (by simpa using pow_pos hr p.natDegree))
  have ex : ∃ t : ℝ, t ≠ 0 ∧ RealSpec (line p q t) ∧ |t * q.eval x| < r^p.natDegree ∧
      0 ≤ t * (q.eval x * p.derivative.derivative.eval x) := by
    rcases le_total 0 (q.eval x * p.derivative.derivative.eval x) with hh | hh
    · obtain ⟨t,⟨ht,ht'⟩,ht0⟩ := (((hs.and he).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
      exact ⟨t,ne_of_gt ht0,ht,ht',mul_nonneg (le_of_lt ht0) hh⟩
    · obtain ⟨t,⟨ht,ht'⟩,ht0⟩ := (((hs.and he).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio (0:ℝ) ∈ 𝓝[<] 0)).exists
      exact ⟨t,ne_of_lt ht0,ht,ht',mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht0) hh⟩
  obtain ⟨t,tn,s,small,ht⟩ := ex
  have ev : (line p q t).eval x = t*q.eval x := by simp [line,h]
  have bound : lag (line p q t) x ≤ t^2 * |lag q x| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (lag q x)) (sq_nonneg t))
    simp [line,lag,derivative_mul,h,hd]
    linarith
  apply not_le_of_gt small
  rw [← ev, ← deg t]
  apply prod_bound (m t) s _ _ hr.le
  intro y hy
  by_contra! hlt
  have ha := lag_one s (m t).ne_zero x y hy
  rw [ev,mul_pow] at ha
  have hc : (x-y)^2 ≤ r^2 := by nlinarith [sq_abs (x-y),abs_nonneg (x-y)]
  have h₁ := mul_le_mul hc bound (lag_nonneg s x) (sq_nonneg r)
  nlinarith [mul_lt_mul_of_pos_left hrq (sq_pos_of_ne_zero tn)]

theorem im_bound {p : RP} (m : p.Monic) (s : RealSpec p) (z : ℂ) :
    |z.im|^p.natDegree ≤ ‖(p.map Complex.ofRealHom).eval z‖ := by
  conv_rhs => rw [eq_prod_roots_of_monic_of_splits_id m s, Polynomial.map_multiset_prod,
    eval_multiset_prod]
  rw [← splits_iff_card_roots.mp s]
  generalize p.roots = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
      Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, norm_mul]
    apply mul_le_mul _ ih (by positivity) (norm_nonneg _)
    simpa using Complex.abs_im_le_norm (z - (a:ℂ))

theorem of_bound {p : RP}
    (h : ∀ z : ℂ, |z.im|^p.natDegree ≤ ‖(p.map Complex.ofRealHom).eval z‖) :
    RealSpec p := by
  refine splits_id_of_splits Complex.ofRealHom ((splits_id_iff_splits Complex.ofRealHom).mp (IsAlgClosed.splits _)) ?_
  intro z hz
  have hh := h z
  rw [show (p.map Complex.ofRealHom).eval z = 0 from isRoot_of_mem_roots hz, norm_zero] at hh
  have he : z.im = 0 := by
    by_contra hn
    exact not_le_of_gt (pow_pos (abs_pos.mpr hn) _) hh
  exact ⟨z.re, Complex.ext rfl (by simpa using he.symm)⟩

theorem line_deg {p q : RP} (hd : q.natDegree < p.natDegree) (t : ℝ) :
    (line p q t).natDegree = p.natDegree :=
  natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt hd)

theorem line_monic {p q : RP} (m : p.Monic) (hd : q.natDegree < p.natDegree) (t : ℝ) :
    (line p q t).Monic := by
  unfold Monic leadingCoeff
  rw [line_deg hd]
  exact (coeff_add_eq_left_of_lt ((natDegree_C_mul_le _ _).trans_lt hd)).trans m

theorem closed_line {p q : RP} (m : p.Monic) (hd : q.natDegree < p.natDegree) :
    IsClosed {t | RealSpec (line p q t)} := by
  have he : {t | RealSpec (line p q t)} =
      ⋂ z : ℂ, {t : ℝ | |z.im|^p.natDegree ≤ ‖(p.map Complex.ofRealHom).eval z +
        (t:ℂ) * (q.map Complex.ofRealHom).eval z‖} := by
    ext t
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro hs z
      simpa [line_deg hd, show ∀ s, (line p q s).map Complex.ofRealHom =
        p.map Complex.ofRealHom + C (s:ℂ) * q.map Complex.ofRealHom by simp [line]] using
          im_bound (line_monic m hd t) hs z
    · intro hs
      apply of_bound
      intro z
      rw [line_deg hd]
      simpa [line] using hs z
  rw [he]
  exact isClosed_iInter fun z => isClosed_le continuous_const (by fun_prop)

theorem large_bad {p q : RP} (m : p.Monic) (b : q.Monic)
    (d : p.natDegree = q.natDegree + 2) : ∃ t : ℝ, 0 < t ∧ ¬ RealSpec (line p q t) := by
  let g := p - X^2*q
  have mg : (X^2*q).Monic := (monic_X_pow 2).mul b
  have de : p.degree = (X^2*q).degree := by
    rw [degree_eq_natDegree m.ne_zero, degree_eq_natDegree mg.ne_zero,
      natDegree_mul (monic_X_pow 2).ne_zero b.ne_zero, natDegree_X_pow, d, add_comm]
  have dg : g.natDegree < p.natDegree := by
    by_cases hg : g = 0
    · rw [hg,natDegree_zero,d]; omega
    exact natDegree_lt_natDegree hg (degree_sub_lt de m.ne_zero (m.trans mg.symm))
  let y := (∑ i ∈ g.support, |g.coeff i|) + 1
  have hy : 1 ≤ y := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have yp : 0 < y := by linarith
  let z : ℂ := y * Complex.I
  refine ⟨y^2,by positivity,fun hs => ?_⟩
  have h := im_bound (line_monic m (by omega : q.natDegree < p.natDegree) (y^2)) hs z
  have hz : z^2 = -(↑(y^2 : ℝ) : ℂ) := by simp [z,mul_pow]
  have eq : ((line p q (y^2)).map Complex.ofRealHom).eval z = g.eval₂ Complex.ofRealHom z := by
    rw [eval₂_eq_eval_map]
    simp [line,g,hz,sub_eq_add_neg]
  rw [eq, line_deg (by omega : q.natDegree < p.natDegree), show z.im = y by simp [z],
      abs_of_pos yp, eval₂_eq_sum, sum_def] at h
  apply not_lt_of_ge h
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    _ ≤ ∑ i ∈ g.support, |g.coeff i| * y^(p.natDegree-1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_pow,show ‖z‖ = y by simp [z,abs_of_pos yp]]
      have hd := le_natDegree_of_mem_supp i hi
      simpa using mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy
        (by omega : i ≤ p.natDegree-1)) (abs_nonneg (g.coeff i))
    _ < y * y^(p.natDegree-1) := by
      rw [← Finset.sum_mul]
      exact mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ = y^p.natDegree := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
end Inner

open Polynomial Filter Topology Set
noncomputable section
namespace Inner

def Simple (p : RP) := ∀ x : ℝ, p.eval x = 0 → p.derivative.eval x ≠ 0

theorem simple_nodup {p : RP} (hp : p ≠ 0) (hs : Simple p) : p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_cases h : p.IsRoot x
  · obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr h
    have h' := hs x h
    rw [hr] at hp h' ⊢
    simp [derivative_mul] at h'
    rw [rootMultiplicity_mul hp, rootMultiplicity_X_sub_C, rootMultiplicity_eq_zero
      (show ¬ r.IsRoot x from h')]
    simp
  rw [rootMultiplicity_eq_zero h]
  exact Nat.zero_le _

theorem sign_root {p : RP} {a b : ℝ} (h : a < b) (e : p.eval a * p.eval b < 0) :
    ∃ x ∈ Ioo a b, p.eval x = 0 := by
  rcases mul_neg_iff.mp e with k | k
  · exact intermediate_value_Ioo' h.le p.continuous.continuousOn ⟨k.2,k.1⟩
  · exact intermediate_value_Ioo h.le p.continuous.continuousOn k

theorem persists {p q : RP} {t x : ℝ} (hx : (line p q t).eval x = 0)
    (hs : (line p q t).derivative.eval x ≠ 0) {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∀ᶠ s in 𝓝 t, ∃ y ∈ U, (line p q s).eval y = 0 := by
  obtain ⟨r,he⟩ := dvd_iff_isRoot.mpr (show (line p q t).IsRoot x from hx)
  rw [he] at hs
  simp [derivative_mul] at hs
  have ev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < r.eval y * r.eval x :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu).and
      ((r.continuous.continuousAt.mul continuousAt_const).eventually
        (lt_mem_nhds (mul_self_pos.mpr hs)))
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp ev
  let a := x - δ/2
  let b := x + δ/2
  have ab : a < b := by unfold a b; linarith
  have hab (y : ℝ) (hy : y ∈ Icc a b) : y ∈ U ∧ 0 < r.eval y * r.eval x := by
    apply hδ
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    unfold a b at hy
    constructor <;> linarith [hy.1,hy.2]
  have ra := (hab a (left_mem_Icc.mpr ab.le)).2
  have rb := (hab b (right_mem_Icc.mpr ab.le)).2
  have rr : 0 < r.eval a * r.eval b := by
    rcases mul_pos_iff.mp ra with ha|ha <;> rcases mul_pos_iff.mp rb with hb|hb
    · exact mul_pos ha.1 hb.1
    · linarith [ha.2,hb.2]
    · linarith [ha.2,hb.2]
    · exact mul_pos_of_neg_of_neg ha.1 hb.1
  have hm : (line p q t).eval a * (line p q t).eval b < 0 := by
    rw [he]
    simp only [eval_mul,eval_sub,eval_X,eval_C,mul_mul_mul_comm (a-x) (r.eval a)]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (by unfold a; linarith) (by unfold b; linarith)) rr
  have hc : Continuous (fun s => (line p q s).eval a * (line p q s).eval b) := by
    simp only [line,eval_add,eval_mul,eval_C]; fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hm)] with s he'
  obtain ⟨y,hy,h⟩ := sign_root (p := line p q s) ab he'
  exact ⟨y,(hab y (Ioo_subset_Icc_self hy)).1,h⟩

theorem open_simple {p q : RP} (m : p.Monic) (d : q.natDegree < p.natDegree)
    {t : ℝ} (sp : RealSpec (line p q t)) (hs : Simple (line p q t)) :
    ∀ᶠ s in 𝓝 t, RealSpec (line p q s) := by
  classical
  let L := (line p q t).roots.toFinset
  let U := fun x : ℝ => {z : ℝ | ∀ y ∈ L, x ≠ y → dist z x < dist z y}
  have hu (x : ℝ) : U x ∈ 𝓝 x := by
    change ∀ᶠ z in 𝓝 x, ∀ y ∈ (↑L : Set ℝ), x ≠ y → dist z x < dist z y
    rw [eventually_all_finite L.finite_toSet]
    intro y _
    by_cases h : x = y
    · simp [h]
    have e : dist x x < dist x y := by simpa using dist_pos.mpr h
    simp only [h,ne_eq,not_false_eq_true,true_implies]
    exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).mem_nhds e
  have ev : ∀ᶠ s in 𝓝 t, ∀ x ∈ (↑L : Set ℝ), ∃ y ∈ U x, (line p q s).eval y = 0 := by
    rw [eventually_all_finite L.finite_toSet]
    intro x hx
    have h := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (show x ∈ L from hx))
    exact persists h (hs x h) (hu x)
  filter_upwards [ev] with s he
  choose! f hf h0 using he
  have hcard : L.card ≤ (line p q s).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Multiset.mem_toFinset.mpr ((mem_roots (line_monic m d s).ne_zero).mpr (h0 x hx))
    intro x hx y hy eq
    by_contra hne
    have hxy := hf x hx y hy hne
    rw [eq] at hxy
    exact lt_asymm hxy (hf y hy x hx (Ne.symm hne))
  apply splits_iff_card_roots.mpr
  refine le_antisymm (card_roots' _) ?_
  unfold L at hcard
  rw [Multiset.toFinset_card_of_nodup (simple_nodup (line_monic m d t).ne_zero hs),
    splits_iff_card_roots.mp sp,line_deg d] at hcard
  rw [line_deg d]
  exact hcard.trans (Multiset.toFinset_card_le _)

def Bad (p q : RP) := {t : ℝ | 0 < t ∧ ¬ RealSpec (line p q t)}
def cut (p q : RP) := sInf (Bad p q)
def contact (p q : RP) (t x : ℝ) :=
  (line p q t).eval x = 0 ∧ (line p q t).derivative.eval x = 0

theorem bad_bdd (p q : RP) : BddBelow (Bad p q) := ⟨0,fun _ h => h.1.le⟩

theorem boundary {p q : RP} (m : p.Monic) (b : q.Monic)
    (d : p.natDegree = q.natDegree + 2) (s : RealSpec p) (hs : Simple p) :
    0 < cut p q ∧ (∀ t, 0 ≤ t → t ≤ cut p q → RealSpec (line p q t)) ∧
      ∃ x, contact p q (cut p q) x := by
  have hd : q.natDegree < p.natDegree := by omega
  have ne : (Bad p q).Nonempty := large_bad m b d
  have low : 0 ≤ cut p q := le_csInf ne fun _ h => h.1.le
  have lim : cut p q ∈ closure (Bad p q) := csInf_mem_closure ne (bad_bdd p q)
  have ev : ¬ ∀ᶠ t in 𝓝 (cut p q), RealSpec (line p q t) := by
    intro e
    obtain ⟨t,ht,ht'⟩ := mem_closure_iff_nhds.mp lim _ e
    exact ht'.2 ht
  have eq : line p q 0 = p := by simp [line]
  have pos : 0 < cut p q := by
    apply low.lt_of_ne
    intro h
    apply ev
    rw [← h]
    exact open_simple m hd (by rw [eq]; exact s) (by rw [eq]; exact hs)
  have before (t : ℝ) (ht : 0 ≤ t) (hlt : t < cut p q) : RealSpec (line p q t) := by
    rcases ht.eq_or_lt with e | e
    · rw [← e,eq]; exact s
    by_contra h
    exact not_le_of_gt hlt (csInf_le (bad_bdd p q) (show t ∈ Bad p q from ⟨e,h⟩))
  have good : RealSpec (line p q (cut p q)) := by
    have hh := closure_minimal (show Ioo 0 (cut p q) ⊆ {t | RealSpec (line p q t)} from
      fun t h => before t h.1.le h.2) (closed_line m hd)
    rw [closure_Ioo pos.ne] at hh
    exact hh ⟨pos.le,le_rfl⟩
  refine ⟨pos,fun t ht h => ?_,?_⟩
  · rcases h.eq_or_lt with h|h
    · rwa [h]
    exact before t ht h
  by_contra! hn
  exact ev (open_simple m hd good fun x hx hdx => hn x ⟨hx,hdx⟩)

theorem lower_contact {p q : RP} (m : p.Monic) (b : q.Monic)
    (d : p.natDegree = q.natDegree + 2) (s : RealSpec p) (hs : Simple p)
    {t x : ℝ} (ht : 0 < t) (hx : contact p q t x) (hq : q.eval x ≠ 0) : cut p q ≤ t := by
  by_contra! he
  have hd : q.natDegree < p.natDegree := by omega
  have hd' : q.natDegree < (line p q t).natDegree := by rwa [line_deg hd]
  apply critical hx.1 hx.2 hq (line_monic (line_monic m hd t) hd') (line_deg hd')
  have hm : ∀ᶠ r : ℝ in 𝓝 0, t + r ∈ Ioo 0 (cut p q) :=
    (continuousAt_const.add continuousAt_id).eventually
      (isOpen_Ioo.mem_nhds (by simpa using (show t ∈ Ioo 0 (cut p q) from ⟨ht,he⟩)))
  filter_upwards [hm] with r hr
  rw [show line (line p q t) q r = line p q (t+r) by simp [line,add_mul,add_assoc]]
  exact (boundary m b d s hs).2.1 _ hr.1.le hr.2.le

def height (p q : RP) (x : ℝ) := -p.eval x / q.eval x
def station (p q : RP) (x : ℝ) :=
  q.eval x ≠ 0 ∧ p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x = 0 ∧
    0 < height p q x
theorem station_iff {p q : RP} (x : ℝ) :
    station p q x ↔ q.eval x ≠ 0 ∧ 0 < height p q x ∧ contact p q (height p q x) x := by
  by_cases h : q.eval x = 0
  · simp [station,h]
  simp [station,contact,height,line,derivative_mul,h]
  constructor
  · rintro ⟨e,hp⟩
    refine ⟨hp,?_⟩
    field_simp
    linarith
  · rintro ⟨hp,e⟩
    field_simp at e
    exact ⟨by linarith,hp⟩

theorem contact_height {p q : RP} {x t : ℝ} (h : q.eval x ≠ 0) (e : contact p q t x) :
    height p q x = t := by
  have he := e.1
  simp [line] at he
  exact (div_eq_iff h).mpr (by linarith)

theorem finite_station {a c : RP} (s : RealSpec a) (hs : Simple a)
    (dp : a.degree ≠ 0) (cop : IsCoprime a c) :
    {x | station a c x}.Finite := by
  let w := a.derivative*c - a*c.derivative
  have hw : w ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_root_of_splits _ s dp
    have e : a.eval x = 0 := by simpa using hx
    have ne : c.eval x ≠ 0 := by
      intro h
      obtain ⟨i,j,he⟩ := cop
      have v := congrArg (eval x) he
      simp [e,h] at v
    intro h
    have z := congrArg (eval x) h
    unfold w at z
    simp [e,hs x e,ne] at z
  apply (finite_setOf_isRoot hw).subset
  intro x h
  change w.eval x = 0
  simp only [w,eval_mul,eval_sub]
  exact h.2.1

def red (p q : RP) := p / gcd p q
def den (p q : RP) := q / gcd p q
def Formula (p q : RP) :=
  0 < cut p q ∧
  (∀ t, 0 ≤ t → t ≤ cut p q → RealSpec (line p q t)) ∧
  {x | station (red p q) (den p q) x}.Finite ∧
  IsLeast (height (red p q) (den p q) '' {x | station (red p q) (den p q) x}) (cut p q) ∧
  (∀ x, contact (red p q) (den p q) (cut p q) x ↔
    station (red p q) (den p q) x ∧ height (red p q) (den p q) x = cut p q)

theorem formula {p q : RP} (m : p.Monic) (b : q.Monic)
    (d : p.natDegree = q.natDegree + 2) (s : RealSpec p) (hs : Simple p) : Formula p q := by
  let g := gcd p q
  let a := red p q
  let c := den p q
  have ng : g ≠ 0 := by
    intro h
    have hq : g ∣ q := gcd_dvd_right p q
    rw [h, zero_dvd_iff] at hq
    exact b.ne_zero hq
  have ep : g*a = p := EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left p q)
  have eq : g*c = q := EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right p q)
  have mg : g.Monic := by
    have H := monic_normalize ng
    unfold g at H
    rw [normalize_gcd] at H
    exact H
  have ma := mg.of_mul_monic_left (show (g*a).Monic by rw [ep]; exact m)
  have mc := mg.of_mul_monic_left (show (g*c).Monic by rw [eq]; exact b)
  have da : a.natDegree = c.natDegree + 2 := by
    rw [← ep, ← eq, natDegree_mul ng ma.ne_zero,natDegree_mul ng mc.ne_zero] at d
    omega
  have ss := splits_of_splits_mul _ (show g*a ≠ 0 by rw [ep]; exact m.ne_zero)
    (show RealSpec (g*a) by rw [ep]; exact s)
  have sa : Simple a := by
    intro x hx hdx
    apply hs x
    · rw [← ep,eval_mul,hx,mul_zero]
    rw [← ep, derivative_mul]
    simp [hx,hdx]
  have fact (t : ℝ) : line p q t = g * line a c t := by
    unfold line
    rw [← ep,← eq]
    ring
  have equiv (t : ℝ) : RealSpec (line p q t) ↔ RealSpec (line a c t) := by
    have h := (line_monic m (by omega : q.natDegree < p.natDegree) t).ne_zero
    rw [fact] at h ⊢
    exact ⟨fun u => (splits_of_splits_mul _ h u).2,fun u => splits_mul _ ss.1 u⟩
  have ec : cut p q = cut a c := by simp only [cut,Bad,equiv]
  have nc (x t : ℝ) (hx : contact a c t x) : c.eval x ≠ 0 := by
    intro e
    have he := hx.1
    simp [line,e] at he
    obtain ⟨i,j,h⟩ := (isCoprime_div_gcd_div_gcd b.ne_zero : IsCoprime a c)
    change i*a+j*c=1 at h
    have v := congrArg (eval x) h
    simp [he,e] at v
  obtain ⟨pos,good,x,hx⟩ := boundary ma mc da ss.2 sa
  have fin : {x | station a c x}.Finite := by
    refine finite_station ss.2 sa ?_ (isCoprime_div_gcd_div_gcd b.ne_zero)
    have hdeg := degree_lt_degree (show (1 : RP).natDegree < a.natDegree by
      rw [natDegree_one,da]
      omega)
    rw [degree_one] at hdeg
    exact hdeg.ne'
  unfold Formula
  rw [ec]
  refine ⟨pos,fun t h h' => (equiv t).mpr (good t h h'),fin,⟨?_,?_⟩,?_⟩
  · have e := contact_height (nc x _ hx) hx
    refine ⟨x,(station_iff x).mpr ?_,e⟩
    change c.eval _ ≠ 0 ∧ 0 < height a c _ ∧ contact a c (height a c _) _
    rw [e]
    exact ⟨nc x _ hx,pos,hx⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hn,hp,hh⟩ := (station_iff y).mp hy
    exact lower_contact ma mc da ss.2 sa hp hh hn
  intro y
  constructor
  · intro h
    have e := contact_height (nc y _ h) h
    refine ⟨(station_iff y).mpr ?_,e⟩
    rw [e]
    exact ⟨nc y _ h,pos,h⟩
  rintro ⟨hs',he⟩
  rw [← he]
  exact ((station_iff y).mp hs').2.2
end Inner

open Polynomial Filter Topology Set
noncomputable section
namespace Inner

def pair (u : ℝ) : ℕ → RP × RP
  | 0 => (X-C u,1)
  | k+1 => (X * (pair u k).1 - (pair u k).2, (pair u k).1)
def base (k : ℕ) (u : ℝ) :=
  (X-C u) * (pair u (k+2)).1 - (pair u (k+2)).2
def bulk : ℕ → RP
  | 0 => 1
  | k+1 => (pair 0 k).1
def gain (k : ℕ) (u : ℝ) := (X-C u)^2 * bulk k

/-- Degree, real Wronskian and complex orientation along the Hermitian path. -/
def Jac (k : ℕ) (p q : RP) :=
  p.Monic ∧ p.natDegree = k+1 ∧ q.natDegree = k ∧
  (∀ x, 0 < p.derivative.eval x * q.eval x - p.eval x * q.derivative.eval x) ∧
  (∀ z : ℂ, z.im ≠ 0 →
   0 < z.im * ((p.eval₂ Complex.ofRealHom z) * star (q.eval₂ Complex.ofRealHom z)).im)

theorem jac_step {k : ℕ} {p q : RP} (h : Jac k p q) (a : ℝ) :
    Jac (k+1) ((X-C a)*p-q) p := by
  obtain ⟨m,d,d',hr,hc⟩ := h
  have de : ((X-C a)*p).natDegree = k+1+1 := by
    rw [natDegree_mul (monic_X_sub_C a).ne_zero m.ne_zero,natDegree_X_sub_C,d,add_comm]
  have dl : q.natDegree < ((X-C a)*p).natDegree := by omega
  refine ⟨((monic_X_sub_C a).mul m).sub_of_left (degree_lt_degree dl),
    (natDegree_sub_eq_left_of_natDegree_lt dl).trans de,d,?_,?_⟩
  · intro x
    simp [derivative_mul]
    linarith [hr x,sq_nonneg (p.eval x)]
  · intro z hz
    specialize hc z hz
    simp only [eval₂_sub,eval₂_mul,eval₂_X,eval₂_C, Complex.ofRealHom_eq_coe]
    generalize p.eval₂ Complex.ofRealHom z = v at *
    generalize q.eval₂ Complex.ofRealHom z = w at *
    simp [Complex.mul_im,Complex.mul_re] at hc ⊢
    linarith [sq_nonneg (z.im*v.re),sq_nonneg (z.im*v.im)]

theorem pair_jac (u : ℝ) (k : ℕ) : Jac k (pair u k).1 (pair u k).2 := by
  induction k with
  | zero =>
    refine ⟨monic_X_sub_C u,natDegree_X_sub_C u,natDegree_one,?_,?_⟩
    · simp [pair]
    intro z hn
    simpa [pair] using mul_self_pos.mpr hn
  | succ k ih =>
    simpa [pair] using jac_step ih 0

theorem base_props (k : ℕ) (u : ℝ) :
    (base k u).Monic ∧ (base k u).natDegree = k+4 ∧
    RealSpec (base k u) ∧ Simple (base k u) := by
  obtain ⟨m,d,_,hr,hc⟩ := jac_step (pair_jac u (k+2)) u
  refine ⟨m,d,?_,?_⟩
  · refine splits_id_of_splits Complex.ofRealHom
      ((splits_id_iff_splits Complex.ofRealHom).mp (IsAlgClosed.splits _)) ?_
    intro z hz
    have e := isRoot_of_mem_roots hz
    rw [IsRoot,eval_map] at e
    have hi : z.im = 0 := by
      by_contra hn
      specialize hc z hn
      unfold base at e
      rw [e,zero_mul,Complex.zero_im,mul_zero] at hc
      exact lt_irrefl _ hc
    exact ⟨z.re,Complex.ext rfl (by simpa using hi.symm)⟩
  intro x h h'
  specialize hr x
  unfold base at h h'
  rw [h,h'] at hr
  simp at hr

theorem gain_props (k : ℕ) (u : ℝ) :
    (gain k u).Monic ∧ (gain k u).natDegree = k+2 := by
  have h : (bulk k).Monic ∧ (bulk k).natDegree = k := by
    cases k with
    | zero => exact ⟨monic_one,natDegree_one⟩
    | succ k => exact ⟨(pair_jac 0 k).1,(pair_jac 0 k).2.1⟩
  have m := (monic_X_sub_C u).pow 2
  refine ⟨m.mul h.1,?_⟩
  unfold gain
  rw [natDegree_mul m.ne_zero h.1.ne_zero,natDegree_pow,natDegree_X_sub_C,h.2,mul_one,add_comm]

theorem chain (k : ℕ) (u : ℝ) : Formula (base k u) (gain k u) := by
  obtain ⟨m,d,s,hs⟩ := base_props k u
  obtain ⟨b,e⟩ := gain_props k u
  exact formula m b (by omega) s hs

def transfer (z : ℂ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, v => v
  | k+1, v => (z*(transfer z k v).1 - (transfer z k v).2,(transfer z k v).1)

/-- Unit left amplitude, zero ghost amplitudes. The two defect steps flank k free steps. -/
def residual (k : ℕ) (u γ : ℝ) (z : ℂ) :=
  let d := z-u
  let v := transfer z k ((z-γ*Complex.I)*d-1,d)
  d*((z+γ*Complex.I)*v.1-v.2)-v.1

theorem trans_add (k : ℕ) (z a b c d w : ℂ) :
    transfer z k (a-w*c,b-w*d) =
    ((transfer z k (a,b)).1-w*(transfer z k (c,d)).1,
     (transfer z k (a,b)).2-w*(transfer z k (c,d)).2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [transfer,ih]; congr 1; ring

theorem trans_pair (k : ℕ) (u : ℝ) (z : ℂ) :
    transfer z k (z-u,1) = ((pair u k).1.eval₂ Complex.ofRealHom z,
      (pair u k).2.eval₂ Complex.ofRealHom z) := by
  induction k with
  | zero => simp [pair,transfer]
  | succ k ih => simp [pair,transfer,ih]

theorem trans_shift (k : ℕ) (z a b : ℂ) :
    transfer z k (z*a-b,a) = transfer z (k+1) (a,b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (z*(transfer z k (z*a-b,a)).1-(transfer z k (z*a-b,a)).2,
      (transfer z k (z*a-b,a)).1) = _
    rw [ih]; rfl

theorem trans_bulk (k : ℕ) (z : ℂ) :
    (transfer z k (1,0)).1 = (bulk k).eval₂ Complex.ofRealHom z := by
  cases k with
  | zero => simp [transfer,bulk]
  | succ k =>
    rw [← trans_shift]
    simpa [bulk] using congrArg Prod.fst (trans_pair k 0 z)

theorem trans_rel (k : ℕ) (z d : ℂ) :
    (transfer z k (z*d-1,d)).1 =
    (z*d-1)*(transfer z k (1,0)).1-d*(transfer z k (1,0)).2 := by
  have aux : (transfer z k (z*d-1,d)).1 =
      (z*d-1)*(transfer z k (1,0)).1-d*(transfer z k (1,0)).2 ∧
      (transfer z k (z*d-1,d)).2 =
      d*(transfer z k (1,0)).1-(transfer z k (1,0)).2 := by
    induction k with
    | zero => simp [transfer]
    | succ k ih =>
      simp only [transfer,ih.1,ih.2]
      constructor <;> ring
  exact aux.1

theorem residual_eq (k : ℕ) (u γ : ℝ) (z : ℂ) :
    residual k u γ z = (line (base k u) (gain k u) (γ^2)).eval₂ Complex.ofRealHom z := by
  let d := z-(u:ℂ)
  let a := transfer z k (z*d-1,d)
  let b := transfer z k (1,0)
  have h0 : (base k u).eval₂ Complex.ofRealHom z = d*(z*a.1-a.2)-a.1 := by
    unfold a d
    rw [trans_shift,trans_pair]
    simp [base,pair]
  have hb : (bulk k).eval₂ Complex.ofRealHom z = b.1 := (trans_bulk k z).symm
  have ha : a.1 = (z*d-1)*b.1-d*b.2 := trans_rel k z d
  have hv : transfer z k ((z-γ*Complex.I)*d-1,d) =
      (a.1-γ*Complex.I*d*b.1,a.2-γ*Complex.I*d*b.2) := by
    convert trans_add k z (z*d-1) d 1 0 (γ*Complex.I*d) using 2
    simp [a,b]
    ring
  change d*((z+γ*Complex.I)*(transfer z k ((z-γ*Complex.I)*d-1,d)).1-
    (transfer z k ((z-γ*Complex.I)*d-1,d)).2) -
    (transfer z k ((z-γ*Complex.I)*d-1,d)).1 = _
  rw [hv]
  simp only [line, gain,eval₂_add,eval₂_mul,eval₂_C,h0,eval₂_pow,eval₂_sub,eval₂_X,hb,
    Complex.ofRealHom_eq_coe,Complex.ofReal_pow]
  change d*((z+γ*Complex.I)*(a.1-γ*Complex.I*d*b.1)-(a.2-γ*Complex.I*d*b.2)) -
    (a.1-γ*Complex.I*d*b.1) = d*(z*a.1-a.2)-a.1 + (γ:ℂ)^2 * (d^2*b.1)
  rw [ha]
  linear_combination -(γ:ℂ)^2*d^2*b.1 * Complex.I_sq
end Inner


open Polynomial Filter Topology Set
noncomputable section
namespace Inner
abbrev P (u t : ℝ) := line (base 3 u) (gain 3 u) t
def f (u t x : ℝ) := x*(x^2-2)*((x-u)^2*(t-1)+1) +
    (x*(x-u)-2)*(x-u)*(x^4-3*x^2+1)

theorem seven_eval (u t x : ℝ) : (P u t).eval x = f u t x := by
  simp [P,line,base,gain,pair,bulk,f]
  ring

theorem seven_gain (u x : ℝ) : (gain 3 u).eval x = (x-u)^2*x*(x^2-2) := by
  simp [gain,bulk,pair]
  ring

def cap (u : ℝ) : ℝ := if u < 1/8 then 1 else if u < 2/3 then 7/10 else 16/25

theorem cap_bounds (u : ℝ) : 16/25 ≤ cap u ∧ cap u ≤ 1 := by
  unfold cap
  split_ifs <;> norm_num

theorem cubic (w v u : ℝ) (hw : 0 < w) (hl : w ≤ 1) (hv : 0 < v)
    (hu : u ≤ 2*v) :
    0 < w*(w^2+cap u*w+2*(cap u-1))+2*(1-w^2)*v+w*v^2 := by
  have h : 0 ≤ 1-w^2 := by nlinarith
  have ws := mul_nonneg hw.le (sq_nonneg (w-1/5))
  have vt := mul_nonneg hw.le (sq_nonneg v)
  unfold cap
  split_ifs with a b
  · have l := mul_nonneg h hv.le
    linarith [pow_pos hw 3,sq_nonneg w]
  · have l := mul_nonneg h (show 0 ≤ v-1/16 by linarith)
    linarith [sq_nonneg (w-1/3),sq_nonneg w]
  · have l := mul_nonneg h (show 0 ≤ v-1/3 by linarith)
    linarith [sq_nonneg (w-5/4),sq_nonneg w]

theorem seven_cap {u x : ℝ} (hu : 0 < u) (hx : u < x) (ha : 2 < x^2) :
    0 < f u (cap u) x := by
  have xp := hu.trans hx
  have dp := sub_pos.mpr hx
  have wp := sub_pos.mpr ha
  rcases le_total (x^2-2) 1 with h|h
  · have xl : x ≤ 2 := by nlinarith
    have h₁ : u ≤ 2*(u/(x-u)) := by
      rw [← mul_div_assoc,le_div_iff₀ dp]
      nlinarith
    have v := cubic _ _ _ wp h (div_pos hu dp) h₁
    have he : x*f u (cap u) x =
        (x-u)^2 * ((x^2-2)*((x^2-2)^2+cap u*(x^2-2)+2*(cap u-1))+
          2*(1-(x^2-2)^2)*(u/(x-u))+(x^2-2)*(u/(x-u))^2) := by
      unfold f
      field_simp
      ring
    exact pos_of_mul_pos_right (he.symm ▸ mul_pos (sq_pos_of_pos dp) v :
      0 < x*f u (cap u) x) xp.le
  have hs : 3 ≤ x^2*(x^2-2)^2 := by
    exact le_trans (show (3:ℝ) ≤ 3*1^2 by norm_num)
      (mul_le_mul (by linarith) (by gcongr) (by norm_num) (sq_nonneg x))
  have hl : 0 < cap u * (x^2*(x^2-2)^2) - 1 := by
    nlinarith [(cap_bounds u).1]
  have he : x*(x^2-2)*f u (cap u) x =
      ((x^4-3*x^2+1)*(x-u)-x*(x^2-2))^2 +
      (x-u)^2*(cap u*(x^2*(x^2-2)^2)-1) := by unfold f; ring
  apply pos_of_mul_pos_right _ (mul_pos xp wp).le
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos dp) hl)

theorem test_neg {u t : ℝ} (hu : 0 < u) (ht : t < cap u) :
    ∃ y : ℝ, -(11/10) ≤ y ∧ y ≤ -(3/4) ∧ f u t y < 0 := by
  unfold cap at ht
  split_ifs at ht with h k
  · refine ⟨-(11/10),le_rfl,by norm_num,?_⟩
    unfold f
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sq_pos_of_neg
      (show -(11/10)-u < 0 by linarith)),mul_nonneg hu.le (sub_nonneg.mpr h.le)]
  · refine ⟨-(11/10),le_rfl,by norm_num,?_⟩
    unfold f
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sq_pos_of_neg
      (show -(11/10)-u < 0 by linarith)),mul_nonneg hu.le (sub_nonneg.mpr k.le)]
  · refine ⟨-(3/4),by norm_num,le_rfl,?_⟩
    unfold f
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sq_pos_of_neg
      (show -(3/4)-u < 0 by linarith)), mul_nonneg (show 0 ≤ u+2/3 by linarith) (show 0 ≤ u-2/3 by linarith)]

theorem pm {u a t : ℝ} (ha : a^2=2) :
    f u t a = a*u*(a-u) := by
  unfold f
  rw [show a^4 = 4 by nlinarith [show a^4=(a^2)^2 by ring],ha]
  rw [show a*(a-u)-2 = -a*u by nlinarith]
  ring

theorem five {u t a : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hc : t < cap u)
    (ha : a^2 = 2) (hap : 0 < a) :
    ∃ i j k l m : ℝ, i < j ∧ j < k ∧ k < l ∧ l < m ∧ m ≤ max a u ∧
      (P u t).eval i = 0 ∧ (P u t).eval j = 0 ∧ (P u t).eval k = 0 ∧
      (P u t).eval l = 0 ∧ (P u t).eval m = 0 := by
  have h₁ : (11:ℝ)/10 < a := by nlinarith
  have h₂ : a < 3 := by nlinarith
  obtain ⟨y,yl,yr,hy⟩ := test_neg hu hc
  have hn : (P u t).eval (-3) < 0 := by
    rw [seven_eval]
    unfold f
    nlinarith [mul_nonneg ht (sq_nonneg (-3-u))]
  have hm : 0 < (P u t).eval (-a) := by
    rw [seven_eval,pm (by nlinarith : (-a)^2=2)]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) hu) (by linarith)
  have hz : 0 < (P u t).eval 0 := by rw [seven_eval]; unfold f; nlinarith
  rw [← seven_eval] at hy
  obtain ⟨i,hi,ei⟩ := sign_root (by linarith : -3 < -a) (mul_neg_of_neg_of_pos hn hm)
  obtain ⟨j,hj,ej⟩ := sign_root (by linarith : -a < y) (mul_neg_of_pos_of_neg hm hy)
  obtain ⟨k,hk,ek⟩ := sign_root (by linarith : y < 0) (mul_neg_of_neg_of_pos hy hz)
  have hh : ∃ l m : ℝ, 0 < l ∧ l < m ∧ m ≤ max a u ∧
        (P u t).eval l = 0 ∧ (P u t).eval m = 0 := by
    have hau : (P u t).eval a = a*u*(a-u) := by rw [seven_eval,pm ha]
    have huu : (P u t).eval u = u*(u^2-2) := by rw [seven_eval]; simp [f]
    rcases lt_trichotomy u a with h|h|h
    · have h1 : (P u t).eval u < 0 := huu.trans_lt (mul_neg_of_pos_of_neg hu (by nlinarith))
      have h2 : 0 < (P u t).eval a := hau.symm ▸ mul_pos (mul_pos hap hu) (sub_pos.mpr h)
      obtain ⟨l,hl,el⟩ := sign_root hu (mul_neg_of_pos_of_neg hz h1)
      obtain ⟨m,hm',em⟩ := sign_root h (mul_neg_of_neg_of_pos h1 h2)
      exact ⟨l,m,hl.1,hl.2.trans hm'.1,hm'.2.le.trans (le_max_left _ _),el,em⟩
    · have h1 : (P u t).eval 1 < 0 := by
        rw [seven_eval]
        unfold f
        nlinarith [mul_nonneg ht (sq_nonneg (1-u))]
      obtain ⟨l,hl,el⟩ := sign_root (by norm_num : (0:ℝ)<1) (mul_neg_of_pos_of_neg hz h1)
      exact ⟨l,a,hl.1,hl.2.trans (by linarith),le_max_left _ _,el,by rw [hau,h]; ring⟩
    have h1 : (P u t).eval a < 0 := hau.trans_lt (mul_neg_of_pos_of_neg
      (mul_pos hap hu) (sub_neg.mpr h))
    have h2 : 0 < (P u t).eval u := by rw [huu]; exact mul_pos hu (by nlinarith)
    obtain ⟨l,hl,el⟩ := sign_root hap (mul_neg_of_pos_of_neg hz h1)
    obtain ⟨m,hm',em⟩ := sign_root h (mul_neg_of_neg_of_pos h1 h2)
    exact ⟨l,m,hl.1,hl.2.trans hm'.1,hm'.2.le.trans (le_max_right _ _),el,em⟩
  obtain ⟨l,m,hl,hlm,hb,el,em⟩ := hh
  exact ⟨i,j,k,l,m,hi.2.trans hj.1,hj.2.trans hk.1,hk.2.trans hl,hlm,hb,ei,ej,ek,el,em⟩

theorem no_seven {u t a : ℝ} (hu : 0 < u) (ht : 0 ≤ t) (hc : t < cap u)
    (ha : a^2 = 2) (hap : 0 < a)
    {x y : ℝ} (hx : max a u < x) (hy : x < y)
    (ex : (P u t).eval x = 0) (ey : (P u t).eval y = 0)
    {z : ℝ} (hz : contact (base 3 u) (gain 3 u) t z) : False := by
  obtain ⟨i,j,k,l,m,hij,hjk,hkl,hlm,hm,ei,ej,ek,el,em⟩ := five hu ht hc ha hap
  obtain ⟨r,er⟩ := dvd_iff_isRoot.mpr (show (P u t).IsRoot z from hz.1)
  have hr : r.eval z = 0 := by
    have h : (P u t).derivative.eval z = 0 := hz.2
    rw [er] at h
    simpa [derivative_mul] using h
  have hd : (P u t).natDegree = 7 := by
    obtain ⟨_,d,_⟩ := base_props 3 u
    obtain ⟨_,e⟩ := gain_props 3 u
    exact (line_deg (by omega : (gain 3 u).natDegree < (base 3 u).natDegree) t).trans d
  rw [er] at hd
  have rn : r ≠ 0 := by intro h; simp [h] at hd
  rw [natDegree_mul (monic_X_sub_C z).ne_zero rn,natDegree_X_sub_C] at hd
  have mem (w : ℝ) (ew : (P u t).eval w = 0) : w ∈ r.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots rn,IsRoot]
    rw [er,eval_mul,eval_sub,eval_X,eval_C] at ew
    rcases mul_eq_zero.mp ew with e|e
    · rwa [sub_eq_zero.mp e]
    exact e
  have hn : [i,j,k,l,m,x,y].Nodup := by
    have hmx := hm.trans_lt hx
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    repeat' apply And.intro
    all_goals intro he; linarith
  have hsub : [i,j,k,l,m,x,y].toFinset ⊆ r.roots.toFinset := by
    intro w hw
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply mem <;> assumption
  have hh := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [List.toFinset_card_of_nodup hn] at hh
  simp only [List.length_cons,List.length_nil] at hh
  omega

theorem seven_boundary (u : ℝ) :
    0 < cut (base 3 u) (gain 3 u) ∧
    (∀ t, 0 ≤ t → t ≤ cut (base 3 u) (gain 3 u) → RealSpec (P u t)) ∧
    ∃ x, contact (base 3 u) (gain 3 u) (cut (base 3 u) (gain 3 u)) x := by
  obtain ⟨m,d,s,hs⟩ := base_props 3 u
  obtain ⟨b,e⟩ := gain_props 3 u
  exact boundary m b (by omega) s hs

theorem seven_lower {u t x : ℝ} (ht : 0 < t)
    (hx : contact (base 3 u) (gain 3 u) t x) (hq : (gain 3 u).eval x ≠ 0) :
    cut (base 3 u) (gain 3 u) ≤ t := by
  obtain ⟨m,d,s,hs⟩ := base_props 3 u
  obtain ⟨b,e⟩ := gain_props 3 u
  exact lower_contact m b (by omega) s hs ht hx hq

def aux (u x : ℝ) := (x^4-3*x^2+1)*(x-u)-x*(x^2-2)

theorem leftPoint {u a : ℝ} (hu : 0 < u) (ha : a^2 = 2) (hap : 0 < a) :
    ∃ l, max a u ≤ l ∧ 0 < (P u 0).eval l ∧ aux u l < 0 := by
  have h4 : a^4=4 := by rw [show a^4=(a^2)^2 by ring,ha]; norm_num
  rcases lt_trichotomy u a with h|h|h
  · refine ⟨a,max_le le_rfl h.le,?_,?_⟩
    · rw [seven_eval,pm ha]
      exact mul_pos (mul_pos hap hu) (sub_pos.mpr h)
    unfold aux
    rw [h4,ha]
    linarith
  · subst u
    have l : (7:ℝ)/5 < a := by nlinarith
    have r : a < (3:ℝ)/2 := by nlinarith
    refine ⟨3/2,max_le r.le r.le,?_,?_⟩
    · rw [seven_eval]
      unfold f
      nlinarith
    unfold aux
    linarith
  refine ⟨u,max_le h.le le_rfl,?_,?_⟩
  · rw [seven_eval]
    simp only [f,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,mul_one,mul_zero,add_zero]
    exact mul_pos hu (by nlinarith)
  have hh := mul_pos hu (show 0 < u^2-2 by nlinarith)
  unfold aux
  simpa using hh

theorem exterior {u a x : ℝ} (ha : a^2 = 2) (hap : 0 < a) (hx : max a u < x) :
    u < x ∧ 2 < x^2 ∧ 0 < (gain 3 u).eval x := by
  have h := (le_max_left a u).trans_lt hx
  have h' := (le_max_right a u).trans_lt hx
  have w : 2 < x^2 := by nlinarith
  exact ⟨h',w,by rw [seven_gain]; exact mul_pos (mul_pos
    (sq_pos_of_pos (sub_pos.mpr h')) (hap.trans h)) (sub_pos.mpr w)⟩

theorem bracket {u a : ℝ} (hu : 0 < u) (ha : a^2 = 2) (hap : 0 < a) :
    ∃ l x r : ℝ, max a u < l ∧ l < x ∧ x < r ∧
      (P u 0).eval l = 0 ∧ (P u 0).eval x < 0 ∧ (P u 0).eval r = 0 := by
  obtain ⟨b,hb,pb,ab⟩ := leftPoint hu ha hap
  let c := max (u+1) (max (b+1) 4)
  have hc : u+1 ≤ c := le_max_left _ _
  have h4 : 4 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have bc : b < c := (lt_add_one b).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hpos : 0 < aux u c := by
    unfold aux
    have hh : c*(c^2-2) < c^4-3*c^2+1 := by
      have h2 : 4*c ≤ c^2 := by nlinarith
      have h3 : 4*c^2 ≤ c^3 := by nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ c)]
      nlinarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ c)]
    have h' := mul_pos (by linarith : 0 < c) (by nlinarith : 0 < c^2-2)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ c-u by linarith)
      (show 0 ≤ c^4-3*c^2+1 by linarith)]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo bc.le
    (show ContinuousOn (aux u) (Icc b c) by unfold aux; fun_prop)
    (show (0:ℝ) ∈ Ioo (aux u b) (aux u c) from ⟨ab,hpos⟩)
  obtain ⟨hux,hw,_⟩ := exterior ha hap (hb.trans_lt hx.1)
  have px : (P u 0).eval x < 0 := by
    rw [seven_eval]
    have he : x*(x^2-2)*f u 0 x = (aux u x)^2-(x-u)^2 := by unfold f aux; ring
    rw [hz] at he
    exact neg_of_mul_neg_right (by nlinarith [sq_pos_of_pos (sub_pos.mpr hux)] :
      x*(x^2-2)*f u 0 x < 0) (mul_pos (hu.trans hux) (sub_pos.mpr hw)).le
  obtain ⟨l,hl,pl⟩ := sign_root hx.1 (mul_neg_of_pos_of_neg pb px)
  have lim := (base 3 u).tendsto_atTop_of_leadingCoeff_nonneg
    (by rw [degree_eq_natDegree (base_props 3 u).1.ne_zero,(base_props 3 u).2.1]; norm_num)
    (by rw [show (base 3 u).leadingCoeff = 1 from (base_props 3 u).1]; norm_num)
  obtain ⟨y,hy,hp⟩ := ((eventually_gt_atTop x).and (lim.eventually (eventually_gt_atTop 0))).exists
  have py : 0 < (P u 0).eval y := by simpa [P,line] using hp
  obtain ⟨r,hr,pr⟩ := sign_root hy (mul_neg_of_neg_of_pos px py)
  exact ⟨l,x,r,hb.trans_lt hl.1,hl.2,hr.1,pl,px,pr⟩

abbrev topH (u : ℝ) := height (base 3 u) (gain 3 u)
abbrev topT (u : ℝ) := cut (base 3 u) (gain 3 u)

theorem diffH (u t x : ℝ) (h : (gain 3 u).eval x ≠ 0) :
    (P u t).eval x = (gain 3 u).eval x * (t-topH u x) := by
  simp only [P,line,topH,height,eval_add,eval_mul,eval_C]
  field_simp
  ring

theorem get_peak {u a : ℝ} (hu : 0 < u) (ha : a^2=2) (hap : 0 < a) :
    ∃ x : ℝ, max a u < x ∧ 0 < topH u x ∧ (∃ l r, max a u < l ∧ l < x ∧ x < r ∧ (P u 0).eval l = 0 ∧ (P u 0).eval r = 0 ∧ IsMaxOn (topH u) (Icc l r) x) ∧
      contact (base 3 u) (gain 3 u) (topH u x) x := by
  obtain ⟨l,y,r,hl,ly,yr,pl,py,pr⟩ := bracket hu ha hap
  have qp (x : ℝ) (hx : x ∈ Icc l r) := (exterior ha hap (hl.trans_le hx.1)).2.2
  have cont : ContinuousOn (topH u) (Icc l r) :=
    (base 3 u).continuous.neg.continuousOn.div (gain 3 u).continuous.continuousOn
      (fun x hx => (qp x hx).ne')
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (ly.trans yr).le) cont
  have yp : 0 < topH u y := by
    rw [diffH u 0 y (qp y ⟨ly.le,yr.le⟩).ne'] at py
    exact sub_neg.mp (neg_of_mul_neg_right py (qp y ⟨ly.le,yr.le⟩).le)
  have xp := yp.trans_le (hh (show y ∈ Icc l r from ⟨ly.le,yr.le⟩))
  have pn : (P u 0).eval x < 0 := by
    rw [diffH u 0 x (qp x hx).ne']
    exact mul_neg_of_pos_of_neg (qp x hx) (sub_neg.mpr xp)
  have he : (P u (topH u x)).eval x = 0 := by
    rw [diffH _ _ _ (qp x hx).ne',sub_self,mul_zero]
  have hlx := hx.1.lt_of_ne (fun h => by rw [← h,pl] at pn; exact lt_irrefl _ pn)
  have hxr := hx.2.lt_of_ne (fun h => by rw [h,pr] at pn; exact lt_irrefl _ pn)
  have hm : IsLocalMin (fun z => (P u (topH u x)).eval z) x := by
    filter_upwards [Icc_mem_nhds hlx hxr] with z hz
    change (P u (topH u x)).eval x ≤ (P u (topH u x)).eval z
    rw [he,diffH _ _ _ (qp z hz).ne']
    exact mul_nonneg (qp z hz).le (sub_nonneg.mpr (hh hz))
  exact ⟨x,hl.trans hlx,xp,⟨l,r,hl,hlx,hxr,pl,pr,hh⟩,he,(P u (topH u x)).deriv.symm.trans hm.deriv_eq_zero⟩

theorem cap_at {u a x : ℝ} (hu : 0 < u) (ha : a^2=2) (hap : 0 < a)
    (hx : max a u < x) : topH u x < cap u := by
  obtain ⟨h,w,q⟩ := exterior ha hap hx
  have e := seven_cap hu h w
  rw [← seven_eval,diffH _ _ _ q.ne'] at e
  exact sub_pos.mp (pos_of_mul_pos_right e q.le)

/-- The top gap determines the threshold for positive end potential. -/
theorem seven_pos {u a : ℝ} (hu : 0 < u) (ha : a^2=2) (hap : 0 < a) :
    0 < topT u ∧ topT u < cap u ∧
    ∃ x : ℝ, max a u < x ∧ topH u x = topT u ∧
      contact (base 3 u) (gain 3 u) (topT u) x ∧
      (∀ y, max a u < y → y ≠ x → topH u y < topT u) ∧
      (∀ t, 0 ≤ t → t < topT u → Simple (P u t)) := by
  obtain ⟨x,hx,xp,⟨l,r,hl,lx,xr,pl,pr,hm⟩,cx⟩ := get_peak hu ha hap
  have hc := cap_at hu ha hap hx
  have lb := seven_lower xp cx (exterior ha hap hx).2.2.ne'
  obtain ⟨pos,_,z,hz⟩ := seven_boundary u
  have cp : topT u < cap u := lb.trans_lt hc
  have posAt (t : ℝ) (ht : 0 < t) (w : ℝ) (hw : max a u < w) (pw : (P u 0).eval w = 0) :
      0 < (P u t).eval w := by
    have h : (base 3 u).eval w = 0 := by simpa [P,line] using pw
    simp only [P,line,eval_add,eval_mul,eval_C,h,zero_add]
    exact mul_pos ht (exterior ha hap hw).2.2
  have L := posAt (topT u) pos l hl pl
  have R := posAt (topT u) pos r (hx.trans xr) pr
  have negAt (t w : ℝ) (hw : max a u < w) (h : t < topH u w) : (P u t).eval w < 0 := by
    have qp := (exterior ha hap hw).2.2
    rw [diffH _ _ _ qp.ne']
    exact mul_neg_of_pos_of_neg qp (sub_neg.mpr h)
  have exactT : topH u x = topT u := by
    refine le_antisymm (le_of_not_gt ?_) lb
    intro h
    have n := negAt _ _ hx h
    obtain ⟨i,hi,ei⟩ := sign_root lx (mul_neg_of_pos_of_neg L n)
    obtain ⟨j,hj,ej⟩ := sign_root xr (mul_neg_of_neg_of_pos n R)
    exact no_seven hu pos.le cp ha hap (hl.trans hi.1) (hi.2.trans hj.1) ei ej hz
  rw [exactT] at cx
  refine ⟨pos,cp,x,hx,exactT,cx,?_,?_⟩
  · intro y hy ne
    have left (w : ℝ) (hw : max a u < w) (wx : w < x) (e : (P u (topT u)).eval w = 0) :
        False := no_seven hu pos.le cp ha hap hw wx e cx.1 cx
    have right (w : ℝ) (xw : x < w) (e : (P u (topT u)).eval w = 0) :
        False := no_seven hu pos.le cp ha hap hx xw cx.1 e cx
    by_contra! hn
    rcases hn.eq_or_lt with e | h
    · have ey : (P u (topT u)).eval y = 0 := by
        rw [diffH _ _ _ (exterior ha hap hy).2.2.ne',e,sub_self,mul_zero]
      exact (lt_or_gt_of_ne ne).elim (fun h => left y hy h ey) (fun h => right y h ey)
    have ny := negAt _ _ hy h
    by_cases yl : y < l
    · obtain ⟨w,hw,ew⟩ := sign_root yl (mul_neg_of_neg_of_pos ny L)
      exact left w (hy.trans hw.1) (hw.2.trans lx) ew
    by_cases yr : r < y
    · obtain ⟨w,hw,ew⟩ := sign_root yr (mul_neg_of_pos_of_neg R ny)
      exact right w (xr.trans hw.1) ew
    exact not_le_of_gt h ((hm (show y ∈ Icc l r from ⟨le_of_not_gt yl,le_of_not_gt yr⟩)).trans_eq exactT)
  intro t ht h
  rcases ht.eq_or_lt with e|e
  · rw [← e]
    simpa [P,line] using (base_props 3 u).2.2.2
  intro w hw hd
  have n := negAt t x hx (h.trans_eq exactT.symm)
  obtain ⟨i,hi,ei⟩ := sign_root lx (mul_neg_of_pos_of_neg (posAt t e l hl pl) n)
  obtain ⟨j,hj,ej⟩ := sign_root xr (mul_neg_of_neg_of_pos n (posAt t e r (hx.trans xr) pr))
  exact no_seven hu ht (h.trans cp) ha hap (hl.trans hi.1) (hi.2.trans hj.1) ei ej
    (z:=w) ⟨hw,hd⟩

end Inner
open Polynomial Filter Topology Set
noncomputable section
namespace Inner

def fixed : RP := X*(X^2-C 2)
def quart : RP := X^4-C 4*X^2+C 2
theorem zero_factor (t : ℝ) : P 0 t = fixed * line quart (X^2) t := by
  apply Polynomial.funext
  intro x
  rw [seven_eval]
  simp [f,fixed,line,quart]
  ring

theorem quart_props : quart.Monic ∧ quart.natDegree = 4 ∧ RealSpec quart ∧ Simple quart := by
  obtain ⟨m,d,s,hs⟩ := base_props 3 0
  have hf : fixed*quart = base 3 0 := by simpa [line,P] using (zero_factor 0).symm
  have fm : fixed.Monic := monic_X.mul ((monic_X_pow 2).sub_of_left (degree_lt_degree
    (by simp : (C (2:ℝ)).natDegree < (X^2 : RP).natDegree)))
  have qm := fm.of_mul_monic_left (show (fixed*quart).Monic by rwa [hf])
  have fd : fixed.natDegree = 3 := by
    unfold fixed
    have e : (C (2:ℝ)).natDegree < (X^2 : RP).natDegree := by simp
    have en := (monic_X_pow 2).sub_of_left (degree_lt_degree e)
    rw [natDegree_mul monic_X.ne_zero en.ne_zero,natDegree_X,
      natDegree_sub_eq_left_of_natDegree_lt e,natDegree_X_pow]
  rw [← hf,natDegree_mul fm.ne_zero qm.ne_zero,fd] at d
  have sp := splits_of_splits_mul _ (show fixed*quart ≠ 0 by rw [hf]; exact m.ne_zero)
    (show RealSpec (fixed*quart) by rwa [hf])
  refine ⟨qm,by omega,sp.2,?_⟩
  intro x h h'
  apply hs x
  · rw [← hf,eval_mul,h,mul_zero]
  rw [← hf,derivative_mul]
  simp [h,h']

theorem zero_cut : topT 0 = cut quart (X^2) := by
  have fs : RealSpec fixed := by
    have hp : RealSpec (P 0 0) := by simpa [P,line] using (base_props 3 0).2.2.1
    have ne : P 0 0 ≠ 0 := by simpa [P,line] using (base_props 3 0).1.ne_zero
    rw [zero_factor] at hp ne
    exact (splits_of_splits_mul _ ne hp).1
  have h (t : ℝ) : RealSpec (P 0 t) ↔ RealSpec (line quart (X^2) t) := by
    rw [zero_factor]
    have hn : fixed * line quart (X^2) t ≠ 0 := by
      rw [← zero_factor]
      exact (line_monic (base_props 3 0).1 (by
        rw [(base_props 3 0).2.1,(gain_props 3 0).2]; decide) t).ne_zero
    exact ⟨fun v => (splits_of_splits_mul _ hn v).2,fun v => splits_mul _ fs v⟩
  unfold topT cut Bad
  exact congrArg sInf (Set.ext (fun t => and_congr_right fun _ => not_congr (h t)))

theorem quart_meet (t x : ℝ) : contact quart (X^2) t x ↔
    t = 4 - 2*Real.sqrt 2 ∧ x^2 = Real.sqrt 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [contact,line,quart,derivative_mul,derivative_pow]
  constructor
  · rintro ⟨h,d⟩
    have hx : x ≠ 0 := by intro e; rw [e] at h; norm_num at h
    have he : 2*x^2-4+t=0 := by
      apply (mul_eq_zero.mp (show x*(2*x^2-4+t)=0 by linarith)).resolve_left hx
    have hp : (x^2)^2=2 := by
      linarith [congrArg (fun a => a*x^2) he]
    have ex : x^2 = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (sq_nonneg x),hp]
    exact ⟨by linarith,ex⟩
  rintro ⟨rfl,he⟩
  constructor
  · rw [show x^4=(x^2)^2 by ring,he,h2]
    nlinarith
  · linarith [congrArg (fun a => a*x) he]

theorem zero_result : topT 0 = 4-2*Real.sqrt 2 ∧
    (∀ x, contact quart (X^2) (topT 0) x ↔ x^2=Real.sqrt 2) ∧
    (∀ x, x^2=2 → contact (base 3 0) (gain 3 0) 1 x) ∧ 1 < topT 0 := by
  obtain ⟨m,d,s,h⟩ := quart_props
  obtain ⟨_,_,w,hw⟩ := boundary m (monic_X_pow 2) (by rw [natDegree_X_pow,d]) s h
  have eq := zero_cut.trans (((quart_meet _ _).mp hw).1)
  refine ⟨eq,fun x => by rw [quart_meet,eq]; simp,?_,?_⟩
  · intro x e
    change (P 0 1).eval x = 0 ∧ (P 0 1).derivative.eval x = 0
    rw [zero_factor,derivative_mul]
    have l : fixed.eval x = 0 := by simp [fixed,e]
    have r : (line quart (X^2) 1).eval x = 0 := by
      simp [line,quart,show x^4=(x^2)^2 by ring,e]
      norm_num
    simp [l,r]
  rw [eq]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem mirror (u t : ℝ) : P (-u) t = C (-1) * (P u t).comp (-X) := by
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_comp,eval_neg,eval_X,eval_C,seven_eval,seven_eval]
  unfold f
  ring

theorem mirror_cut (u : ℝ) : topT (-u) = topT u := by
  have h (v t : ℝ) (s : RealSpec (P v t)) : RealSpec (P (-v) t) := by
    rw [mirror]
    exact splits_mul _ (splits_C _ _) s.comp_neg_X
  have e (t : ℝ) : RealSpec (P (-u) t) ↔ RealSpec (P u t) :=
    ⟨fun s => by simpa using h (-u) t s, h u t⟩
  unfold topT cut Bad
  exact congrArg sInf (Set.ext (fun t => and_congr_right fun _ => not_congr (e t)))

theorem mirror_H (u x : ℝ) : topH (-u) (-x) = topH u x := by
  have e : (base 3 (-u)).eval (-x) = -(base 3 u).eval x := by
    have h := congrArg (eval (-x)) (mirror u 0)
    rw [eval_mul,eval_comp,eval_neg,eval_X,eval_C] at h
    simpa [P,line] using h
  unfold topH height
  rw [e,seven_gain,seven_gain,show (-x- -u)^2 * -x * ((-x)^2-2) =
    -((x-u)^2*x*(x^2-2)) by ring]
  simp [div_neg,neg_div]

theorem mirror_contact {u t x : ℝ} (h : contact (base 3 u) (gain 3 u) t x) :
    contact (base 3 (-u)) (gain 3 (-u)) t (-x) := by
  change (P u t).eval x = 0 ∧ (P u t).derivative.eval x = 0 at h
  change (P (-u) t).eval (-x) = 0 ∧ (P (-u) t).derivative.eval (-x) = 0
  rw [mirror,derivative_mul,derivative_comp]
  simp [eval_comp,h.1,h.2]

theorem seven_neg {u a : ℝ} (hu : u < 0) (ha : a^2 = 2) (hap : 0 < a) :
    0 < topT u ∧ topT u < cap (-u) ∧
    ∃ x : ℝ, x < min (-a) u ∧ topH u x = topT u ∧
      contact (base 3 u) (gain 3 u) (topT u) x ∧
      (∀ y, y < min (-a) u → y ≠ x → topH u y < topT u) ∧
      (∀ t, 0 ≤ t → t < topT u → Simple (P u t)) := by
  obtain ⟨hp,hb,x,hx,he,hc,hh,hs⟩ := seven_pos (neg_pos.mpr hu) ha hap
  rw [mirror_cut] at hp hb he hc hh hs
  rw [max_lt_iff] at hx
  refine ⟨hp,hb,-x,lt_min (neg_lt_neg hx.1) (by linarith),?_,?_,?_,?_⟩
  · simpa using (mirror_H (-u) x).trans he
  · simpa using mirror_contact hc
  · intro y hy hn
    rw [lt_min_iff] at hy
    rw [← mirror_H u y]
    exact hh (-y) (max_lt (by linarith) (by linarith)) (by intro e; apply hn; linarith)
  intro t ht hl y hy hdy
  have hm := mirror_contact (u := u) (t := t) (x := y) ⟨hy,hdy⟩
  exact hs t ht hl _ hm.1 hm.2
end Inner

namespace Inner
def RealLevels (k : ℕ) (u γ : ℝ) :=
  ∀ z : ℂ, residual k u γ z = 0 → z.im = 0

theorem real_levels_iff (k : ℕ) (u γ : ℝ) :
    RealLevels k u γ ↔ RealSpec (line (base k u) (gain k u) (γ^2)) := by
  let p := line (base k u) (gain k u) (γ^2)
  constructor
  · intro h
    refine splits_id_of_splits Complex.ofRealHom
      ((splits_id_iff_splits Complex.ofRealHom).mp (IsAlgClosed.splits _)) ?_
    intro z hz
    have e := isRoot_of_mem_roots hz
    rw [IsRoot,eval_map] at e
    have hi := h z ((residual_eq k u γ z).trans e)
    exact ⟨z.re,Complex.ext rfl (by simpa using hi.symm)⟩
  intro h z hz
  have hd : (gain k u).natDegree < (base k u).natDegree := by
    rw [(gain_props k u).2,(base_props k u).2.1]; omega
  have e := im_bound (line_monic (base_props k u).1 hd (γ^2)) h z
  rw [eval_map, ← residual_eq,hz,norm_zero] at e
  by_contra hn
  exact not_le_of_gt (pow_pos (abs_pos.mpr hn) _) e

theorem threshold (k : ℕ) (u : ℝ) :
    cut (base k u) (gain k u) = sInf {t : ℝ | 0 < t ∧ ¬ RealLevels k u (Real.sqrt t)} ∧
    Formula (base k u) (gain k u) := by
  refine ⟨?_,chain k u⟩
  unfold cut Bad
  apply congrArg sInf
  ext t
  simp only [mem_setOf_eq]
  exact and_congr_right fun ht => by rw [real_levels_iff,Real.sq_sqrt ht.le]

theorem full_contacts (k : ℕ) (u t x : ℝ) :
    let p := base k u
    let q := gain k u
    contact p q t x ↔ contact (red p q) (den p q) t x ∨
      ((gcd p q).eval x = 0 ∧ (line (red p q) (den p q) t).eval x = 0) := by
  intro p q
  let g := gcd p q
  let a := red p q
  let c := den p q
  have ng : g ≠ 0 := by
    intro h
    have hq : g ∣ q := gcd_dvd_right p q
    rw [h,zero_dvd_iff] at hq
    exact (gain_props k u).1.ne_zero hq
  have ep : g*a = p := EuclideanDomain.mul_div_cancel' ng (gcd_dvd_left p q)
  have eq : g*c = q := EuclideanDomain.mul_div_cancel' ng (gcd_dvd_right p q)
  have sg : Simple g := by
    intro y hy hdy
    have h : Simple p := (base_props k u).2.2.2
    rw [← ep] at h
    apply h y
    · rw [eval_mul,hy,zero_mul]
    simp [derivative_mul,hy,hdy]
  have fact : line p q t = g * line a c t := by
    unfold line
    rw [← ep,← eq]
    ring
  change contact p q t x ↔ contact a c t x ∨ (g.eval x = 0 ∧ (line a c t).eval x = 0)
  unfold contact
  rw [fact,derivative_mul,eval_mul,eval_add,eval_mul,eval_mul]
  by_cases he : g.eval x = 0
  · simp [he,sg x he]
    tauto
  simp [he]
  intro h
  simp [h,he]
end Inner

#print axioms Inner.critical
#print axioms Inner.boundary
#print axioms Inner.formula
#print axioms Inner.residual_eq
#print axioms Inner.threshold
#print axioms Inner.full_contacts
#print axioms Inner.seven_pos
#print axioms Inner.seven_neg
#print axioms Inner.zero_result
#print axioms Inner.quart_meet
#print axioms Inner.five
#print axioms Inner.zero_factor

