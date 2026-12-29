import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

-- Normalized weights for an antipodal pair.
def w (u : ℝ) := √(1-4*u)
def d (u : ℝ) := √((1+w u)/2)
def f (u : ℝ) := (2+w u)/(3*w u^3*d u)
def g (u : ℝ) := 1/2 - w u^2/(2*(2+w u))
def c (u : ℝ) := g u + 1/(3*f u)
def L (u : ℝ) := 6/w u^2 - 1/((2+w u)*(1+w u))
def j (u : ℝ) := (4+w u)/(2+w u)^2
def dc (u : ℝ) := j u - L u/(3*f u)

variable {u v : ℝ}

lemma wp (h : u < 1/4) : 0 < w u := sqrt_pos.2 (by linarith)
lemma ws (h : u < 1/4) : w u ^2 = 1-4*u := sq_sqrt (by linarith)
lemma dp (u : ℝ) : 0 < d u := sqrt_pos.2 (by unfold w; positivity)
lemma ds (u : ℝ) : d u^2 = (1+w u)/2 := sq_sqrt (by unfold w; positivity)
lemma fp (h : u < 1/4) : 0 < f u := by
  have := wp h
  have := dp u
  unfold f
  positivity
lemma w1 (h : 0 ≤ u) : w u ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
@[simp] lemma w0 : w 0 = 1 := by simp [w]
@[simp] lemma d0 : d 0 = 1 := by norm_num [d]
@[simp] lemma f0 : f 0 = 1 := by norm_num [f]
@[simp] lemma g0 : g 0 = 1/3 := by norm_num [g]
@[simp] lemma c0 : c 0 = 2/3 := by norm_num [c]

lemma dw (h : u < 1/4) : HasDerivAt w (-2/w u) u := by
  convert (((hasDerivAt_id' u).const_mul 4).const_sub 1).sqrt
    (by linarith : 1-4*u ≠ 0) using 1
  unfold w
  ring

lemma df (h : u < 1/4) : HasDerivAt f (f u * L u) u := by
  have a := wp h
  have b := dp u
  have l := dw h
  have dd : HasDerivAt d (-(1/w u)/(2*d u)) u := by
    convert (((l.const_add 1).div_const 2).sqrt (by positivity)) using 1
    unfold d
    ring
  convert (l.const_add 2).div (((l.pow 3).const_mul 3).mul dd) (by positivity) using 1
  unfold f L
  have : 0 < 2+w u := by positivity
  have : 0 < 1+w u := by positivity
  rw [show -(1/w u)/(2*d u) = -(d u)/(w u*(1+w u)) by
    field_simp; nlinarith [ds u]]
  field_simp
  ring

lemma dg (h : u < 1/4) : HasDerivAt g (j u) u := by
  have a := wp h
  have l := dw h
  convert (((l.pow 2).div ((l.const_add 2).const_mul 2) (by positivity)).const_sub (1/2)) using 1
  unfold j
  field_simp
  ring

lemma cd (h : u < 1/4) : HasDerivAt c (dc u) u := by
  have a := fp h
  convert (dg h).add ((hasDerivAt_const u (1:ℝ)).div ((df h).const_mul 3) (by positivity)) using 1
  unfold dc
  field_simp
  ring

lemma lm (hu : 0 ≤ u) (hv : v < 1/4) (e : u ≤ v) : L u ≤ L v := by
  have a := wp (e.trans_lt hv)
  have b := wp hv
  have r : w v ≤ w u := sqrt_le_sqrt (by linarith)
  have t := w1 hu
  unfold L
  have e1 : 6/w u^2 + 6*(w u-w v) ≤ 6/w v^2 := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have m : w u^2*w v^2 ≤ w u+w v := by
      nlinarith [mul_le_mul_of_nonneg_left (show w v^2 ≤ 1 by nlinarith) (sq_nonneg (w u))]
    nlinarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr m)]
  have e2 : 1/((2+w v)*(1+w v)) ≤ 1/((2+w u)*(1+w u)) + 6*(w u-w v) := by
    rw [div_add' _ _ _ (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have m : 3+w u+w v ≤ 6*((2+w v)*(1+w v))*((2+w u)*(1+w u)) := by
      nlinarith [show 0 ≤ w u*w v by positivity, show 0 ≤ w u^2*w v by positivity,
        show 0 ≤ w v^2*w u by positivity, show 0 ≤ w u^2*w v^2 by positivity]
    nlinarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr m)]
  linarith

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {u v : ℝ}

lemma mvt {a b : ℝ} (lt : a < b) {p q : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt p (q x) x) :
    ∃ x ∈ Ioo a b, p b - p a = q x * (b-a) := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope p q lt
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => h z (Ioo_subset_Icc_self hz))
  exact ⟨x,hx,((eq_div_iff (sub_pos.mpr lt).ne').mp e).symm⟩

lemma Lpos (a : 0 ≤ u) (b : u < 1/4) : 0 < L u := by
  have := lm (le_refl 0) b a
  norm_num [L] at this ⊢
  linarith

lemma finc (a : 0 ≤ u) (b : v < 1/4) (e : u < v) : f u < f v := by
  obtain ⟨x,hx,eq⟩ := mvt e (p := f) (q := fun x => f x * L x)
    (fun x h => df (h.2.trans_lt b))
  exact sub_pos.mp (eq.symm ▸ mul_pos (mul_pos (fp (hx.2.trans b))
    (Lpos (a.trans hx.1.le) (hx.2.trans b))) (sub_pos.mpr e) : 0 < f v - f u)

lemma jbounds (a : 0 ≤ u) (b : u < 1/4) : 1/2 < j u ∧ j u ≤ 1 := by
  have := wp b
  have t := w1 a
  unfold j
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  rw [div_le_one (by positivity)]; nlinarith

lemma ginc (a : 0 ≤ u) (b : v < 1/4) (e : u < v) : g u < g v := by
  obtain ⟨x,hx,eq⟩ := mvt e (p := g) (q := j) (fun x h => dg (h.2.trans_lt b))
  apply sub_pos.mp
  rw [eq]
  exact mul_pos (by linarith [(jbounds (a.trans hx.1.le) (hx.2.trans b)).1]) (sub_pos.mpr e)

lemma glow (a : 0 ≤ u) (b : u < 1/4) : 1/3 ≤ g u := by
  rcases a.eq_or_lt with e|l
  · rw [← e,g0]
  simpa using (ginc (le_refl _) b l).le

lemma clow (a : 0 ≤ u) (b : u < 1/4) : 4/9 < c u := by
  have p := wp b
  have t := w1 a
  have q := dp u
  have d1 : (2+w u)/4 ≤ d u := by nlinarith [ds u]
  have e1 : 1/2 - w u^2/4 ≤ g u := by
    unfold g
    rw [sub_le_sub_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ w u^3 by positivity]
  have e2 : w u^3/4 ≤ 1/(3*f u) := by
    unfold f
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left d1 (pow_nonneg p.le 3)]
  unfold c
  nlinarith only [e1,e2,mul_nonneg (sq_nonneg (w u-2/3))
    (show 0 ≤ w u+1/3 by linarith)]

lemma dbot (a : 0 ≤ u) (b : u < 1/4) : -(3/2) < dc u := by
  have p := wp b
  have t := w1 a
  have q := dp u
  have le : d u ≤ 1 := by nlinarith [ds u]
  have r : L u ≤ 6/w u^2 := sub_le_self _ (by positivity)
  have e : L u/(3*f u) ≤ 2 := by
    apply le_trans (div_le_div_of_nonneg_right r (by have := fp b; positivity))
    unfold f
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg (w u)) (show 0 ≤ 2*(2+w u)-6*w u*d u by nlinarith [mul_le_mul_of_nonneg_left le p.le])]
  unfold dc
  linarith [(jbounds a b).1]

lemma dtop (a : 0 ≤ u) (b : u ≤ 3/16) : dc u < 0 := by
  have l : u < 1/4 := by linarith
  have p := wp l
  have t := w1 a
  have q := dp u
  have lo : 1/2 ≤ w u := by nlinarith [ws l]
  have le : 4/5 ≤ d u := by nlinarith [ds u]
  have r : (11/2)/w u^2 ≤ L u := by
    unfold L
    rw [le_sub_comm,← sub_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : 22/25 ≤ L u/(3*f u) := by
    apply le_trans _ (div_le_div_of_nonneg_right r (by have := fp l; positivity))
    unfold f
    rw [le_div_iff₀ (by positivity)]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg (w u)) (show 0 ≤ 11/2*w u*d u - 22/25*(2+w u) by nlinarith [mul_le_mul_of_nonneg_left le p.le])]
  have j1 : j u < 22/25 := by
    unfold j
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold dc
  linarith

lemma ctan (a : 0 ≤ u) (b : u < 1/4) : 2/3 - 3*u/2 ≤ c u := by
  rcases a.eq_or_lt with e|l
  · rw [← e,c0]; norm_num
  obtain ⟨x,hx,eq⟩ := mvt l (p := c) (q := dc) (fun x h => cd (h.2.trans_lt b))
  rw [c0] at eq
  nlinarith [dbot hx.1.le (hx.2.trans b)]

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {u v U V : ℝ}

lemma logdf (b : u < 1/4) : HasDerivAt (fun x => log (f x)) (L u) u := by
  convert (df b).log (fp b).ne' using 1
  exact (mul_div_cancel_left₀ _ (fp b).ne').symm

lemma shift (a : 0 ≤ v) (b : U < 1/4) (e : v ≤ u) (t : u < U) :
    log (f (v+(U-u))) - log (f v) ≤ log (f U) - log (f u) := by
  let p := fun x => log (f (u+x)) - log (f (v+x))
  have h : ∀ x ∈ Icc 0 (U-u), HasDerivAt p (L (u+x) - L (v+x)) x := by
    intro x hx
    have hx' := hx.2
    have i := hasDerivAt_id' x
    simpa only [mul_one, Function.comp_def] using
      ((logdf (u := u+x) (by linarith)).comp x (i.const_add u)).sub
      ((logdf (u := v+x) (by linarith)).comp x (i.const_add v))
  obtain ⟨x, hx, eq⟩ := mvt (sub_pos.mpr t) h
  have r := lm (u := v+x) (v := u+x) (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
  dsimp [p] at eq
  rw [show u+(U-u)=U by ring, add_zero, add_zero] at eq
  linarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr (show 0 ≤ U-u by linarith))]

lemma shift_lt (a : 0 ≤ v) (e : v ≤ u) (t : u ≤ U) (b : U < 1/4)
    (z : 0 ≤ V) (k : V < 1/4) (r : f U / f V < f u / f v) :
    U-u < V-v := by
  have l : log (f U) - log (f V) < log (f u) - log (f v) := by
    rw [← Real.log_div (fp b).ne' (fp k).ne',
      ← Real.log_div (fp (t.trans_lt b)).ne' (fp (e.trans_lt (t.trans_lt b))).ne']
    exact Real.log_lt_log (div_pos (fp b) (fp k)) r
  have m : log (f (v+(U-u))) - log (f v) ≤ log (f U) - log (f u) := by
    rcases t.eq_or_lt with h|h
    · simp [h]
    exact shift a b e h
  by_contra! hn
  have hv : V ≤ v+(U-u) := by linarith
  rcases hv.eq_or_lt with h|h
  · rw [← h] at m; linarith
  have := Real.log_lt_log (fp k) (finc z (by linarith : v+(U-u) < 1/4) h)
  linarith

lemma csec (a : 0 ≤ u) (b : u ≤ 3/16) (z : 0 ≤ U) (k : U ≤ 3/16) :
    -(3/2) * max (U-u) 0 ≤ c U - c u := by
  rcases lt_trichotomy u U with e|e|e
  · obtain ⟨x,hx,eq⟩ := mvt e (p := c) (q := dc)
      (fun y hy => cd (by linarith [hy.2]))
    rw [max_eq_left (sub_nonneg.mpr e.le),eq]
    exact mul_le_mul_of_nonneg_right (dbot (a.trans hx.1.le) (by linarith [hx.2])).le
      (sub_nonneg.mpr e.le)
  · simp [e]
  obtain ⟨x,hx,eq⟩ := mvt e (p := c) (q := dc)
    (fun y hy => cd (by linarith [hy.2]))
  rw [max_eq_right (sub_nonpos.mpr e.le),mul_zero]
  linarith [mul_neg_of_neg_of_pos (dtop (z.trans hx.1.le) (hx.2.le.trans b)) (sub_pos.mpr e)]

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

-- The two active components agree on Track. R is the remaining balance.
def K (H s : ℝ) := H*(1+s)^2/(H+s)^2 * (√(1+s)/√(H+s))
def R (H s u v : ℝ) := (1+s)*c u + (H+s)/H*g v
def S (H : ℝ) := H/(1+H)
def D (H s : ℝ) := (H+s)^2/H

structure Track (H s u v : ℝ) : Prop where
  sp : 0 < s
  un : 0 ≤ u
  vn : 0 ≤ v
  ub : u < 1/4
  vb : v < 1/4
  geo : (1+s)^2*u+D H s*v = s
  ratio : f u / f v = K H s

variable {H s t u v U V : ℝ}

lemma boundsS (p : 0 < H) (b : s ≤ S H) : s < H ∧ s < 1 := by
  unfold S at b
  have := (le_div_iff₀ (by positivity : 0 < 1+H)).mp b
  constructor <;> nlinarith

lemma dpos (p : 0 < H) (h : 0 < s) : 0 < D H s := by unfold D; positivity
lemma Klo (p : 0 < H) (q : H < 1) (a : 0 < s) (b : s ≤ S H) : 1 < K H s := by
  obtain ⟨h,l⟩ := boundsS p b
  have e : 1 < H*(1+s)^2/(H+s)^2 := by
    rw [one_lt_div (by positivity)]
    nlinarith only [mul_pos (sub_pos.mpr q) (show 0 < H-s^2 by nlinarith)]
  have r : 1 < √(1+s)/√(H+s) := by
    rw [one_lt_div (by positivity)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  unfold K
  nlinarith

lemma Khi (p : 1 ≤ H) (a : 0 < s) (b : s ≤ S H) : K H s ≤ 1 := by
  have hp : 0 < H := by linarith
  obtain ⟨h,l⟩ := boundsS hp b
  have e : H*(1+s)^2/(H+s)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ H-s^2 by nlinarith)]
  have r : √(1+s)/√(H+s) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact sqrt_le_sqrt (by linarith)
  exact mul_le_one₀ e (by positivity) r

lemma Kdec (p : 0 < H) (q : H < 1) (a : 0 < s) (b : s < t) : K H t < K H s := by
  have ht := a.trans b
  have e : (1+t)/(H+t) < (1+s)/(H+s) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have r := Real.sqrt_lt_sqrt (by positivity) e
  rw [Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)] at r
  have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e (by positivity) (by decide : 2 ≠ 0)) p
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc] at h
  exact mul_lt_mul_of_pos_right h (by positivity : 0 < √(1+t)/√(H+t)) |>.trans
    (mul_lt_mul_of_pos_left r (by positivity))

lemma Track.vu (tr : Track H s u v) (p : 0 < H) (q : H < 1) (b : s ≤ S H) : v < u := by
  have l := (Klo p q tr.sp b).trans_eq tr.ratio.symm
  rw [one_lt_div (fp tr.vb)] at l
  by_contra! e
  rcases e.eq_or_lt with r|r
  · rw [r] at l; exact lt_irrefl _ l
  exact (not_lt_of_ge l.le) (finc tr.un tr.vb r)

lemma Track.small (tr : Track H s u v) (p : 0 < H) (e : R H s u v ≤ 1) : s < S H := by
  have a := tr.sp
  have r := mul_lt_mul_of_pos_left (clow tr.un tr.ub) (show 0 < 1+s by positivity)
  have m := mul_le_mul_of_nonneg_left (glow tr.vn tr.vb) (show 0 ≤ (H+s)/H by positivity)
  unfold R at e
  have t : (1+s)*(1/3)+(H+s)/H*(1/3) < 1 := by linarith
  unfold S
  field_simp at t
  rw [div_lt_one (by positivity)] at t
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma Track.third (tr : Track H s u v) (p : 0 < H) (q : H < 1)
    (e : R H s u v ≤ 1) : s < 1/3 := by
  have a := tr.sp
  have r := mul_lt_mul_of_pos_left (clow tr.un tr.ub) (show 0 < 1+s by positivity)
  have m := mul_le_mul_of_nonneg_left (glow tr.vn tr.vb) (show 0 ≤ (H+s)/H by positivity)
  have l : 1+s ≤ (H+s)/H := by rw [le_div_iff₀ p]; nlinarith
  unfold R at e
  linarith

lemma Track.us (tr : Track H s u v) (p : 0 < H) (b : s ≤ 1/3) : u ≤ 3/16 := by
  have e := mul_nonneg (dpos p tr.sp).le tr.vn
  by_contra! h
  have z : 0 < 1+s := by linarith [tr.sp]
  nlinarith only [e,tr.geo,mul_lt_mul_of_pos_left h (pow_pos z 2),
    mul_nonneg (show 0 ≤ 1-3*s by linarith) (show 0 ≤ 3-s by linarith)]

lemma noHigh (tr : Track H s u v) (h : 1 ≤ H) (e : R H s u v ≤ 1) : False := by
  have p : 0 < H := by linarith
  have a := tr.sp
  have l := tr.ratio.trans_le (Khi h a (tr.small p e).le)
  rw [div_le_one (fp tr.vb)] at l
  have r : u ≤ v := le_of_not_gt (fun z => (not_lt_of_ge l) (finc tr.vn tr.ub z))
  have du : (H+2*s)*u ≤ D H s*v := by
    have b : H+2*s ≤ D H s := by
      unfold D
      rw [le_div_iff₀ p]
      nlinarith
    exact mul_le_mul b r tr.un (dpos p a).le
  have lim : (1+H+4*s)*u ≤ s := by
    nlinarith only [du,tr.geo,mul_nonneg (sq_nonneg s) tr.un]
  have low := mul_le_mul_of_nonneg_left (ctan tr.un tr.ub) (show 0 ≤ 1+s by positivity)
  have low' := mul_le_mul_of_nonneg_left (glow tr.vn tr.vb) (show 0 ≤ (H+s)/H by positivity)
  unfold R at e
  have k : (1+s)*(2/3-3*u/2)+(H+s)/H*(1/3) ≤ 1 := by linarith
  field_simp at k
  rw [div_le_one (by positivity)] at k
  have l1 : (4*H+2)*s ≤ 9*H*((1+s)*u) := by linarith
  have l2 : 0 < (4*H+2)*(1+H+4*s)-9*H*(1+s) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1+H+4*s by positivity),
    mul_le_mul_of_nonneg_left lim (show 0 ≤ 9*H*(1+s) by positivity),mul_pos a l2]

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H s t u v U V : ℝ}

lemma Track.unique (p : 0 < H) (x : Track H s u v) (y : Track H s U V) :
    u = U ∧ v = V := by
  have a := x.sp
  have b := dpos p a
  have r := x.ratio.trans y.ratio.symm
  rw [div_eq_div_iff (fp x.vb).ne' (fp y.vb).ne'] at r
  have m : u = U := by
    rcases lt_trichotomy u U with h|h|h
    · have l : V < v := by
        by_contra! k
        nlinarith only [x.geo,y.geo,mul_le_mul_of_nonneg_left k b.le,
          mul_lt_mul_of_pos_left h (show 0 < (1+s)^2 by positivity)]
      exact False.elim ((mul_lt_mul (finc x.un y.ub h) (finc y.vn x.vb l).le
        (fp y.vb) (fp y.ub).le).ne r)
    · exact h
    have l : v < V := by
      by_contra! k
      nlinarith only [x.geo,y.geo,mul_le_mul_of_nonneg_left k b.le,
        mul_lt_mul_of_pos_left h (show 0 < (1+s)^2 by positivity)]
    exact False.elim ((mul_lt_mul (finc y.un x.ub h) (finc x.vn y.vb l).le
      (fp x.vb) (fp x.ub).le).ne r.symm)
  subst U
  exact ⟨rfl,mul_left_cancel₀ b.ne' (by linarith only [x.geo,y.geo] : D H s*v = D H s*V)⟩

lemma Track.geoLt (p : 0 < H) (x : Track H s u v) (y : Track H t U V)
    (a : s < t) (b : t ≤ S H) :
    0 < (1+s)^2*(U-u) + D H s*(V-v) ∧
    (1+s)^2*(U-u) + D H s*(V-v) ≤ t-s := by
  have z := x.sp
  have t0 := y.sp
  obtain ⟨th,tl⟩ := boundsS p b
  have ea : s*(1+t)^2 < t*(1+s)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr a) (show 0 < 1-s*t by nlinarith)]
  have eb : s*D H t < t*D H s := by
    unfold D
    rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right p]
    nlinarith only [mul_pos (sub_pos.mpr a) (show 0 < H^2-s*t by nlinarith)]
  have e : s < (1+s)^2*U + D H s*V := by
    apply lt_of_mul_lt_mul_left _ t0.le
    have w1 := mul_le_mul_of_nonneg_right ea.le y.un
    have w2 := mul_le_mul_of_nonneg_right eb.le y.vn
    rcases y.un.eq_or_lt with h|h
    · have r : 0 < V := by
        rcases y.vn.eq_or_lt with i|i
        · have f1 := y.geo; rw [← h,← i] at f1; linarith
        exact i
      nlinarith only [w1,mul_lt_mul_of_pos_right eb r,congrArg (fun k => s*k) y.geo]
    nlinarith only [w2,mul_lt_mul_of_pos_right ea h,congrArg (fun k => s*k) y.geo]
  have m : D H s ≤ D H t := by
    unfold D
    exact div_le_div_of_nonneg_right (by nlinarith) p.le
  constructor
  · linarith only [x.geo,e]
  nlinarith only [x.geo,y.geo,mul_le_mul_of_nonneg_right m y.vn,
    mul_le_mul_of_nonneg_right (show (1+s)^2 ≤ (1+t)^2 by nlinarith) y.un]

lemma Track.moves (p : 0 < H) (q : H < 1) (x : Track H s u v) (y : Track H t U V)
    (a : s < t) (b : t ≤ S H) :
    v < V ∧ (1+H)*(1+s)*max (U-u) 0 ≤ t-s := by
  obtain ⟨l,r⟩ := Track.geoLt p x y a b
  have d := dpos p x.sp
  have sp := x.sp
  rcases lt_or_ge U u with h|h
  · rw [max_eq_right (sub_nonpos.mpr h.le),mul_zero]
    refine ⟨?_,sub_nonneg.mpr a.le⟩
    by_contra! i
    nlinarith only [l,mul_nonpos_of_nonneg_of_nonpos d.le (sub_nonpos.mpr i),
      mul_neg_of_pos_of_neg (show 0 < (1+s)^2 by positivity) (sub_neg.mpr h)]
  have m := shift_lt x.vn (x.vu p q (a.le.trans b)).le h y.ub y.vn y.vb
    (by rw [y.ratio,x.ratio]; exact Kdec p q sp a)
  have e : (1+H)*(1+s) ≤ (1+s)^2 + D H s := by
    unfold D
    field_simp
    rw [le_div_iff₀ p]
    nlinarith [mul_nonneg (show 0 ≤ H*s by positivity) (sub_nonneg.mpr q.le),
      show 0 ≤ H*s^2 by positivity]
  rw [max_eq_left (sub_nonneg.mpr h)]
  exact ⟨by linarith,by nlinarith only [r,mul_lt_mul_of_pos_left m d,
    mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h)]⟩

lemma coeff (p : 0 < H) : 3/2 < (1+H)*(4/9+1/(3*H)) := by
  have t : 0 < 8*H^2-13*H+6 := by nlinarith [sq_nonneg (16*H-13)]
  have r : 0 < 18*H := by positivity
  apply lt_of_mul_lt_mul_left _ r.le
  rw [show 18*H*((1+H)*(4/9+1/(3*H))) = (1+H)*(8*H+6) by field_simp; ring]
  linarith

lemma Track.rise (p : 0 < H) (q : H < 1) (x : Track H s u v) (y : Track H t U V)
    (a : s < t) (b : t ≤ S H) (l : t ≤ 1/3) :
    R H s u v < R H t U V := by
  obtain ⟨i,m⟩ := x.moves p q y a b
  have z := x.sp
  have ec := mul_le_mul_of_nonneg_left (csec x.un (x.us p (a.le.trans l)) y.un (y.us p l))
    (show 0 ≤ 1+s by positivity)
  have eg := mul_lt_mul_of_pos_left (ginc x.vn y.vb i) (show 0 < (H+s)/H by positivity)
  have ec' := mul_lt_mul_of_pos_left (clow y.un y.ub) (sub_pos.mpr a)
  have eg' := mul_le_mul_of_nonneg_left (glow y.vn y.vb) (div_nonneg (sub_nonneg.mpr a.le) p.le)
  have r : (3/2)*((1+s)*max (U-u) 0) < (t-s)*(4/9+1/(3*H)) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+H by positivity)
    nlinarith only [mul_lt_mul_of_pos_left (coeff p) (sub_pos.mpr a),m]
  have k : (t-s)*(4/9+1/(3*H)) = (t-s)*(4/9)+(t-s)/H*(1/3) := by ring
  have o : (H+t)/H = (H+s)/H+(t-s)/H := by ring
  unfold R
  rw [o]
  rw [k] at r
  linarith only [ec,eg,ec',eg',r]

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

-- Comparison on the equator and the threshold equation.
def rho (s : ℝ) := 1/(s*√s)
def P (s : ℝ) := (1+s/3)/(1-s)^3
def M (s : ℝ) := 2/(1-s)^2 - rho (1+s)
def power (s : ℝ) := s ^ (5/3 : ℝ)
def Q (s : ℝ) := s/(1-s)
def N (s : ℝ) := 2/3 - Q s - 3*Q s^2 - 4/3*Q s^3 +
  (1/(1+s)+rho (1+s)/(1+√(1+s)))
def J (H s : ℝ) := H/(H+s)*rho (H+s)

variable {s t H : ℝ}

lemma rhop (p : 0 < s) : 0 < rho s := by unfold rho; positivity
@[simp] lemma rho1 : rho 1 = 1 := by norm_num [rho]
lemma rhodec (a : 0 < s) (h : s < t) : rho t < rho s := by
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul h (sqrt_le_sqrt h.le) (sqrt_pos.mpr a) (a.trans h).le)

lemma Minc (a : 0 ≤ s) (b : t < 1) (h : s < t) : M s < M t := by
  apply sub_lt_sub
  · exact div_lt_div_of_pos_left (by norm_num) (pow_pos (by linarith) _)
      (by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2-s-t by linarith)])
  exact rhodec (by positivity) (by linarith)

lemma Pinc (a : 0 ≤ s) (b : t < 1) (h : s < t) : P s < P t := by
  have z : 0 < 1-t := by linarith
  have k : 0 < 1-s := by linarith
  unfold P
  exact div_lt_div₀ (by linarith) (pow_le_pow_left₀ z.le (by linarith) 3)
    (by linarith) (by positivity)

@[simp] lemma M0 : M 0 = 1 := by norm_num [M]
@[simp] lemma P0 : P 0 = 1 := by norm_num [P]
lemma Mp (a : 0 ≤ s) (b : s < 1) : 0 < M s := by
  rcases a.eq_or_lt with k|k
  · rw [← k,M0]; norm_num
  linarith [Minc (le_refl 0) b k,M0]

lemma Ndec (a : 0 ≤ s) (b : t < 1) (h : s < t) : N t < N s := by
  have t0 := a.trans_lt h
  have z : 0 < 1-t := by linarith
  have k : 0 < 1-s := by linarith
  have q : Q s < Q t := by
    unfold Q
    rw [div_lt_div_iff₀ k z]
    linarith
  have q0 : 0 ≤ Q s := div_nonneg a k.le
  have l := one_div_lt_one_div_of_lt (show 0 < 1+s by positivity) (by linarith : 1+s < 1+t)
  have r : rho (1+t)/(1+√(1+t)) ≤ rho (1+s)/(1+√(1+s)) :=
    div_le_div₀ (rhop (by positivity)).le (rhodec (by positivity) (by linarith)).le
      (by positivity) (by linarith [sqrt_le_sqrt (show 1+s ≤ 1+t by linarith)])
  unfold N
  linarith [pow_le_pow_left₀ q0 q.le 2,pow_le_pow_left₀ q0 q.le 3]

lemma Nformula (a : 0 ≤ s) (b : s < 1) : M s - P s = s*N s := by
  have k : 0 < 1-s := by linarith
  have m : 1-rho (1+s) = s*(1/(1+s)+rho (1+s)/(1+√(1+s))) := by
    unfold rho
    have e := sq_sqrt (show 0 ≤ 1+s by positivity)
    have y : s = (√(1+s)-1)*(1+√(1+s)) := by nlinarith
    rw [mul_add,show s*(1/((1+s)*√(1+s))/(1+√(1+s))) =
        (√(1+s)-1)*(1/((1+s)*√(1+s))) by
          rw [← mul_div_assoc,div_eq_iff (by positivity)]
          linear_combination (1/((1+s)*√(1+s))) * y]
    field_simp
    ring
  unfold M P N Q
  rw [mul_add s _ (1/(1+s)+rho (1+s)/(1+√(1+s))),← m]
  field_simp
  ring

lemma powrho (a : 0 < s) : power (rho s) = rho s / s := by
  have r : rho s = s ^ (-(1+1/2) : ℝ) := by
    rw [Real.rpow_neg a.le,Real.rpow_add a,Real.rpow_one,← Real.sqrt_eq_rpow]
    exact one_div _
  unfold power
  rw [r,← Real.rpow_mul a.le,show -(1+1/2:ℝ)*(5/3) = -(1+1/2)-1 by norm_num,
    Real.rpow_sub_one a.ne']

lemma uniqueTest (a : 0 ≤ s) (b : t < 1) (h : s < t) :
    N t - power (M t) < N s - power (M s) := by
  exact sub_lt_sub (Ndec a b h)
    (Real.rpow_lt_rpow (Mp a (h.trans b)).le (Minc a b h) (by norm_num))

lemma contRho (a : 0 < s) : ContinuousAt rho s :=
  continuousAt_const.div (continuousAt_id.mul continuousAt_id.sqrt)
    (show s * √s ≠ 0 by positivity)

lemma contM (a : 0 ≤ s) (b : s < 1) : ContinuousAt M s := by
  have z : 0 < 1-s := by linarith
  exact (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
    (show (1-s)^2 ≠ 0 by positivity)).sub
     ((contRho (by positivity : 0 < 1+s)).comp (continuousAt_const.add continuousAt_id))

lemma contN (a : 0 ≤ s) (b : s < 1) : ContinuousAt N s := by
  have z : 0 < 1-s := by linarith
  have cq : ContinuousAt Q s := continuousAt_id.div (continuousAt_const.sub continuousAt_id) z.ne'
  have cr : ContinuousAt (fun x => rho (1+x)) s :=
    (contRho (by positivity : 0 < 1+s)).comp (continuousAt_const.add continuousAt_id)
  unfold N
  have l : 1+s ≠ 0 := by positivity
  have r : 1+√(1+s) ≠ 0 := by positivity
  fun_prop (disch := assumption)

lemma iv {F G : ℝ → ℝ} {b : ℝ} (p : 0 < b)
    (m : ∀ x ∈ Icc 0 b, ContinuousAt F x) (n : ∀ x ∈ Icc 0 b, ContinuousAt G x)
    (l : F 0 < G 0) (r : G b < F b) :
    ∃ x ∈ Ioo 0 b, F x = G x := by
  obtain ⟨x,⟨a,h⟩,e⟩ := intermediate_value_Icc p.le (f := fun x => F x - G x)
    (fun z hz => ((m z hz).sub (n z hz)).continuousWithinAt)
    (show 0 ∈ Icc (F 0-G 0) (F b-G b) from ⟨by linarith,by linarith⟩)
  change F x - G x = 0 at e
  refine ⟨x,⟨a.lt_of_ne ?_,h.lt_of_ne ?_⟩,sub_eq_zero.mp e⟩ <;>
    intro hx <;> subst x <;> linarith

lemma Mhalf : 7 < M (1/2) := by
  have h := rhodec (s := 1) (t := 1+1/2) (by norm_num) (by norm_num)
  rw [rho1] at h
  unfold M
  norm_num
  norm_num at h
  linarith

lemma tau : ∃ t ∈ Ioo (0:ℝ) (1/2), N t = power (M t) := by
  have m : ∀ x ∈ Icc (0:ℝ) (1/2), ContinuousAt (fun x => power (M x)) x := by
    intro x hx
    have b : x < 1 := by linarith [hx.2]
    exact (contM hx.1 b).rpow_const (.inl (Mp hx.1 b).ne')
  have h : N (1/2) < power (M (1/2)) := by
    have l : N (1/2) < 0 := by
      have e := Nformula (s:=1/2) (by norm_num) (by norm_num)
      have k : M (1/2) < 8 := by
        unfold M
        have := rhop (show (0:ℝ)<1+1/2 by norm_num)
        norm_num at *
        linarith
      have p : 8 < P (1/2) := by norm_num [P]
      linarith
    exact l.trans (Real.rpow_pos_of_pos (by linarith [Mhalf]) _)
  obtain ⟨t,ht,e⟩ := iv (by norm_num : (0:ℝ)<1/2) m
    (G := N) (fun x hx => contN hx.1 (by linarith [hx.2]))
    (by norm_num [power,N,Q]) h
  exact ⟨t,ht,e.symm⟩

lemma rhoHalf : rho (1/2) < 4 := by
  have p := Real.sqrt_pos.mpr (show (0:ℝ)<1/2 by norm_num)
  unfold rho
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_sqrt (show (0:ℝ)≤1/2 by norm_num)]

lemma crossing (p : 0 < H) (q : H < 1) :
    (∃ t ∈ Ioo (0:ℝ) (1/2), M t = rho (H+t)) ∧
    (∃ t ∈ Ioo (0:ℝ) (1/2), P t = J H t) := by
  have r := rhodec p q
  rw [rho1] at r
  have k := (rhodec (s := 1/2) (t := H+1/2) (by norm_num) (by linarith)).trans rhoHalf
  have rc : ∀ x ∈ Icc (0:ℝ) (1/2), ContinuousAt (fun x => rho (H+x)) x := by
    intro x hx
    exact (contRho (by linarith [hx.1] : 0 < H+x)).comp (continuousAt_const.add continuousAt_id)
  constructor
  · exact iv (by norm_num) (fun x hx => contM hx.1 (by linarith [hx.2]))
      rc (by simpa using r) (by linarith [Mhalf])
  apply iv (by norm_num)
  · intro x hx
    have : 1-x ≠ 0 := by linarith [hx.2]
    unfold P
    fun_prop (disch := positivity)
  · intro x hx
    have : H+x ≠ 0 := by linarith [hx.1]
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) this).mul (rc x hx)
  · simpa [J,div_self p.ne'] using r
  · have l : H/(H+1/2)<1 := by rw [div_lt_one (by positivity)]; linarith
    have m := mul_lt_mul_of_pos_right l (rhop (by positivity : 0 < H+1/2))
    unfold J
    linarith [show 8 < P (1/2) by norm_num [P]]

lemma Jdec (p : 0 < H) (a : 0 ≤ s) (h : s < t) : J H t < J H s := by
  have b := a.trans_lt h
  exact mul_lt_mul (div_lt_div_of_pos_left p (by positivity) (by linarith))
    (rhodec (by positivity) (by linarith : H+s < H+t)).le
    (rhop (by positivity)) (by positivity)

structure Cut (T t : ℝ) : Prop where
  tp : 0 < t
  tb : t < 1/2
  zero : N t = power (M t)
  pos : 0 < T
  low : T < 1
  eq : M t = rho (T+t)

lemma cut_ex : ∃ T t, Cut T t := by
  obtain ⟨t,⟨a,b⟩,e⟩ := tau
  have k : t < 1 := by linarith
  have r := Mp a.le k
  let B := M t ^ (-(2/3) : ℝ)
  have bp : 0 < B := Real.rpow_pos_of_pos r _
  have rb : rho B = M t := by
    unfold rho
    rw [Real.sqrt_eq_rpow]
    unfold B
    rw [← Real.rpow_mul r.le,← Real.rpow_add r]
    norm_num [Real.rpow_neg r.le,Real.rpow_one]
  have m : t < B := by
    have w := Nformula a.le k
    rw [e,← rb,powrho bp] at w
    have z : 0 < P t := by unfold P; exact div_pos (by positivity) (pow_pos (by linarith) _)
    have l : t*(rho B/B) < rho B := by linarith
    rw [← mul_div_assoc,div_lt_iff₀ bp] at l
    exact lt_of_mul_lt_mul_right (by linarith : t*rho B < B*rho B) (rhop bp).le
  have n : B < 1 := by
    have z := Minc (le_refl _) k a
    rw [M0,← rb] at z
    by_contra i0
    have h : 1 ≤ B := le_of_not_gt i0
    rcases h.eq_or_lt with i|i
    · rw [← i,rho1] at z; linarith
    linarith [rhodec (by norm_num) i,rho1]
  exact ⟨B-t,t,a,b,e,by linarith,by linarith,by rw [sub_add_cancel,rb]⟩

variable {T x : ℝ}
lemma Cut.test (cut : Cut T t) (p : 0 < H) (a : 0 < x) (b : x < 1/2)
    (e : M x = rho (H+x)) : P x < J H x ↔ T < H := by
  have k : x < 1 := by linarith
  have l : t < 1 := by linarith [cut.tb]
  have m : J H x - P x = x*(N x - power (M x)) := by
    have w := Nformula a.le k
    rw [mul_sub,← w,e,powrho (by positivity)]
    unfold J
    field_simp
    ring
  have tp := cut.tp
  have pp := cut.pos
  have zz := cut.zero
  have ee := cut.eq
  rcases lt_trichotomy x t with h|h|h
  · have f : T < H := by
      by_contra! r
      have v := rhodec (by positivity : 0 < H+x) (by linarith : H+x<T+t)
      linarith [Minc a.le l h]
    have o := uniqueTest a.le l h
    exact iff_of_true (by nlinarith only [m,mul_pos a (show 0 < N x-power (M x) by linarith)]) f

  · subst x
    rw [zz] at m
    exact iff_of_false (by linarith) (fun i => by
      have v := rhodec (by positivity : 0 < T+t) (by linarith : T+t<H+t)
      linarith)
  have f : H < T := by
    by_contra! r
    have v := rhodec (by positivity : 0 < T+t) (by linarith : T+t<H+x)
    linarith [Minc tp.le k h]
  have o := uniqueTest tp.le k h
  exact iff_of_false (by nlinarith only [m,mul_neg_of_pos_of_neg a (show N x-power (M x) < 0 by linarith)]) (not_lt_of_ge f.le)

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

def U0 (s : ℝ) := s/(1+s)^2

variable {s t H T u v x : ℝ}

lemma U0lt (a : 0 < s) (b : s < 1) : U0 s < 1/4 := by
  unfold U0
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (show 1-s ≠ 0 by linarith)]

lemma wU (a : 0 < s) (b : s < 1) : w (U0 s) = (1-s)/(1+s) := by
  have k : 0 < 1-s := by linarith
  unfold w U0
  rw [show 1-4*(s/(1+s)^2)=((1-s)/(1+s))^2 by field_simp; ring,
    Real.sqrt_sq (by positivity)]

lemma fU (a : 0 < s) (b : s < 1) :
    f (U0 s) = (1+s)^2*√(1+s)*P s := by
  have k : 0 < 1-s := by linarith
  have r : d (U0 s) = 1/√(1+s) := by
    unfold d
    rw [wU a b,show (1+(1-s)/(1+s))/2=1/(1+s) by field_simp; ring,
      Real.sqrt_div (by norm_num),Real.sqrt_one]
  unfold f P
  rw [r,wU a b]
  field_simp
  ring

lemma KJ (p : 0 < H) (a : 0 < s) :
    K H s = (1+s)^2*√(1+s)*J H s := by
  unfold K J rho
  field_simp
  ring

lemma Rstart (p : 0 < H) (a : 0 < s) (b : s < 1) (e : P s = J H s) :
    3*P s*(1-R H s (U0 s) 0) = M s - rho (H+s) := by
  have k : 0 < 1-s := by linarith
  have l : 0 < P s := by unfold P; positivity
  have r : P s*((H+s)/H) = rho (H+s) := by rw [e]; unfold J; field_simp
  have m : 3*P s*(1-(1+s)*g (U0 s)) = 2/(1-s)^2 := by
    unfold g P
    rw [wU a b]
    field_simp
    ring
  have q : 3*P s*((1+s)*(1/(3*f (U0 s)))) = rho (1+s) := by
    rw [fU a b]
    unfold rho
    field_simp
    ring
  unfold M R c
  rw [g0]
  linarith only [m,q,r]

lemma start (p : 0 < H) (q : H < 1) (cut : Cut T t) :
    ∃ s ∈ Ioo (0:ℝ) (1/2), P s = J H s ∧ Track H s (U0 s) 0 ∧
      (R H s (U0 s) 0 < 1 ↔ T < H) := by
  obtain ⟨⟨x,⟨a,b⟩,e⟩,⟨s,⟨i,j⟩,r⟩⟩ := crossing p q
  have k : s < 1 := by linarith
  have l : x < 1 := by linarith
  refine ⟨s,⟨i,j⟩,r,⟨i,by unfold U0; positivity,le_rfl,U0lt i k,by norm_num,?_,?_⟩,?_⟩
  · unfold U0
    field_simp

  · rw [f0,div_one,fU i k,KJ p i,r]
  rw [← cut.test p a b e]
  have m := Rstart p i k r
  have z : 0 < 3*P s := by unfold P; exact mul_pos (by norm_num) (div_pos (by positivity) (pow_pos (by linarith) _))
  have y : R H s (U0 s) 0 < 1 ↔ rho (H+s) < M s := by
    rw [← sub_pos,← sub_pos (a:=M s),← m]
    exact (mul_pos_iff_of_pos_left z).symm
  rw [y]
  rcases lt_trichotomy s x with h|h|h
  · have w := rhodec (show 0 < H+s by positivity) (show H+s < H+x by linarith)
    exact iff_of_false (by linarith [Minc i.le l h]) (by linarith [Jdec p i.le h,Pinc i.le l h])
  · subst x; rw [e,r]; simp
  have w := rhodec (show 0 < H+x by positivity) (show H+x < H+s by linarith)
  exact iff_of_true (by linarith [Minc a.le k h]) (by linarith [Jdec p a.le h,Pinc a.le k h])

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H s t u v T : ℝ}

-- Existence via compactness of the graph over the radius interval.
lemma angle (p : 0 < H) (q : H < 1) (a : 0 < s) (b : s ≤ S H)
    (m : J H s ≤ P s) : ∃ u v, Track H s u v := by
  have z := (boundsS p b).2
  have A : 0 < (1+s)^2 := by positivity
  have B := dpos p a
  let r := s / ((1+s)^2 + D H s)
  let y := fun x : ℝ => (s-(1+s)^2*x)/D H s
  have rp : 0 < r := by unfold r; positivity
  have rle : r ≤ U0 s := div_le_div_of_nonneg_left a.le A (by linarith)
  have yr : y r = r := by
    have e : r*((1+s)^2+D H s)=s := div_mul_cancel₀ _ (by positivity)
    exact (div_eq_iff B.ne').mpr (by linarith)
  have ye : y (U0 s) = 0 := by
    unfold y U0
    rw [mul_div_cancel₀ _ A.ne',sub_self,zero_div]
  have ub := U0lt a z
  have yc : Continuous y := by unfold y; fun_prop
  have range : ∀ x ∈ Icc r (U0 s), y x ∈ Icc (0:ℝ) r := by
    intro x hx
    have l : y (U0 s) ≤ y x := div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hx.2 A.le]) B.le
    have i : y x ≤ y r := div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left hx.1 A.le]) B.le
    rw [ye] at l
    rw [yr] at i
    exact ⟨l,i⟩
  have cont : ContinuousOn (fun x => f x / f (y x)) (Icc r (U0 s)) := by
    intro x hx
    have l := (range x hx).2.trans_lt (rle.trans_lt ub)
    exact ((df (hx.2.trans_lt ub)).continuousAt.div
      ((df l).continuousAt.comp yc.continuousAt) (fp l).ne').continuousWithinAt
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc rle cont (show K H s ∈ Icc (f r / f (y r))
      (f (U0 s) / f (y (U0 s))) from ⟨by
        rw [yr,div_self (fp (rle.trans_lt ub)).ne']; exact (Klo p q a b).le,by
        rw [ye,f0,div_one,fU a z,KJ p a]; exact mul_le_mul_of_nonneg_left m (by positivity)⟩)
  refine ⟨x,y x,a,rp.le.trans hx.1,(range x hx).1,hx.2.trans_lt ub,
    (range x hx).2.trans_lt (rle.trans_lt ub),?_,e⟩
  unfold y
  rw [mul_div_cancel₀ _ B.ne']
  ring

lemma Track.box (p : 0 < H) (q : H < 1) (tr : Track H s u v) (b : s ≤ S H) :
    u ≤ 2/9 ∧ v ≤ 2/9 := by
  have a := tr.sp
  have l : s ≤ 1/2 := by
    unfold S at b
    have := (le_div_iff₀ (by positivity : 0 < 1+H)).mp b
    nlinarith
  have r : u ≤ 2/9 := by
    by_contra! h
    nlinarith only [tr.geo,mul_nonneg (dpos p a).le tr.vn,
      mul_lt_mul_of_pos_left h (show 0 < (1+s)^2 by positivity),
      mul_nonneg (show 0 ≤ 1-2*s by linarith) (show 0 ≤ 2-s by linarith)]
  exact ⟨r,(tr.vu p q b).le.trans r⟩

abbrev Box := Icc (0:ℝ) (2/9)
abbrev Window (s H : ℝ) := Icc s (S H)
abbrev Space (s H : ℝ) := Window s H × Box × Box

def Graph (H s : ℝ) : Set (Space s H) :=
  {x | Track H x.1 x.2.1 x.2.2}

lemma boxLt (x : Box) : (x : ℝ) < 1/4 := by linarith [x.property.2]
lemma graphClosed (p : 0 < H) (a : 0 < s) : IsClosed (Graph H s) := by
  let A := fun x : Space s H => (x.1 : ℝ)
  let U := fun x : Space s H => (x.2.1 : ℝ)
  let V := fun x : Space s H => (x.2.2 : ℝ)
  have ca : Continuous A := by unfold A; fun_prop
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  have ap (x : Space s H) : 0 < A x := a.trans_le x.1.property.1
  have cf : Continuous fun x => f (U x) :=
    continuous_iff_continuousAt.mpr fun x => (df (boxLt x.2.1)).continuousAt.comp (f := U) cu.continuousAt
  have cg : Continuous fun x => f (V x) :=
    continuous_iff_continuousAt.mpr fun x => (df (boxLt x.2.2)).continuousAt.comp (f := V) cv.continuousAt
  have ck : Continuous fun x => K H (A x) := by
    unfold K
    fun_prop (disch := intro x; have := ap x; positivity)
  have cd' : Continuous fun x => (1+A x)^2*U x+D H (A x)*V x := by
    unfold D
    fun_prop
  have eq : Graph H s = {x | (1+A x)^2*U x+D H (A x)*V x = A x} ∩
      {x | f (U x)/f (V x) = K H (A x)} := by
    ext x
    exact ⟨fun tr => ⟨tr.geo,tr.ratio⟩, fun h => ⟨ap x,x.2.1.property.1,
      x.2.2.property.1,boxLt _,boxLt _,h.1,h.2⟩⟩
  rw [eq]
  exact (isClosed_eq cd' ca).inter (isClosed_eq (cf.div cg (fun x => (fp (boxLt x.2.2)).ne')) ck)

lemma trackIV (p : 0 < H) (q : H < 1) (a : 0 < s) (b : s < S H)
    (all : ∀ t ∈ Window s H, ∃ u v, Track H t u v)
    (left : Track H s u v) (l : R H s u v < 1) :
    ∃ t ∈ Window s H, ∃ u v, Track H t u v ∧ R H t u v = 1 := by
  let A := fun x : Space s H => (x.1 : ℝ)
  let U := fun x : Space s H => (x.2.1 : ℝ)
  let V := fun x : Space s H => (x.2.2 : ℝ)
  let B := fun x : Space s H => R H (A x) (U x) (V x)
  have ca : Continuous A := by unfold A; fun_prop
  have cu : Continuous U := by unfold U; fun_prop
  have cv : Continuous V := by unfold V; fun_prop
  have cc : Continuous fun x => c (U x) :=
    continuous_iff_continuousAt.mpr fun x => (cd (boxLt x.2.1)).continuousAt.comp (f := U) cu.continuousAt
  have cg : Continuous fun x => g (V x) :=
    continuous_iff_continuousAt.mpr fun x => (dg (boxLt x.2.2)).continuousAt.comp (f := V) cv.continuousAt
  have cb : Continuous B := by unfold B R; fun_prop
  let lo := A '' (Graph H s ∩ {x | B x ≤ 1})
  let hi := A '' (Graph H s ∩ {x | 1 ≤ B x})
  have lc : IsClosed lo :=
    (((graphClosed p a).inter (isClosed_le cb continuous_const)).isCompact.image ca).isClosed
  have hc : IsClosed hi :=
    (((graphClosed p a).inter (isClosed_le continuous_const cb)).isCompact.image ca).isClosed
  have mem : ∀ t ∈ Window s H, ∀ u v, Track H t u v →
      (R H t u v ≤ 1 → t ∈ lo) ∧ (1 ≤ R H t u v → t ∈ hi) := by
    intro t ht u v tr
    obtain ⟨ub,vb⟩ := tr.box p q ht.2
    let x : Space s H := (⟨t,ht⟩,⟨u,tr.un,ub⟩,⟨v,tr.vn,vb⟩)
    exact ⟨fun h => ⟨x,⟨tr,h⟩,rfl⟩,fun h => ⟨x,⟨tr,h⟩,rfl⟩⟩
  have cov : Window s H ⊆ lo ∪ hi := by
    intro t ht
    obtain ⟨u,v,tr⟩ := all t ht
    exact (le_total (R H t u v) 1).imp (mem t ht u v tr).1 (mem t ht u v tr).2
  have le : s ∈ Window s H := ⟨le_rfl,b.le⟩
  have ri : S H ∈ Window s H := ⟨b.le,le_rfl⟩
  obtain ⟨u',v',tr⟩ := all _ ri
  have r : 1 ≤ R H (S H) u' v' := le_of_not_gt fun e => (lt_irrefl _ (tr.small p e.le))
  obtain ⟨t,ht,⟨x,⟨xt,xl⟩,ex⟩,⟨y,⟨yt,yl⟩,ey⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc lo hi lc hc cov
      ⟨s,le,(mem _ le _ _ left).1 l.le⟩ ⟨S H,ri,(mem _ ri _ _ tr).2 r⟩
  change Track H (A x) (U x) (V x) at xt
  change Track H (A y) (U y) (V y) at yt
  change R H (A x) (U x) (V x) ≤ 1 at xl
  change 1 ≤ R H (A y) (U y) (V y) at yl
  rw [ex] at xt xl
  rw [ey] at yt yl
  obtain ⟨eu,ev⟩ := xt.unique p yt
  rw [← eu,← ev] at yl
  exact ⟨t,ht,U x,V x,xt,le_antisymm xl yl⟩

structure Root (H s u v : ℝ)  : Prop extends Track H s u v where
  vp : 0 < v
  hit : R H s u v = 1

lemma Root.unique {t U V : ℝ} (p : 0 < H) (x : Root H s u v) (y : Root H t U V) :
    s = t ∧ u = U ∧ v = V := by
  have q : H < 1 := lt_of_not_ge fun h => noHigh x.toTrack h x.hit.le
  have i := x.toTrack
  have j := y.toTrack
  rcases lt_trichotomy s t with h|h|h
  · linarith [i.rise p q j h (j.small p y.hit.le).le (j.third p q y.hit.le).le,x.hit,y.hit]
  · subst t; exact ⟨rfl,i.unique p j⟩
  linarith [j.rise p q i h (i.small p x.hit.le).le (i.third p q x.hit.le).le,x.hit,y.hit]

lemma Track.before (p : 0 < H) (q : H < 1) (tr : Root H s u v)
    (i : 0 < t) (j : t < 1/2) (e : P t = J H t) : t < s := by
  have l := tr.toTrack.small p tr.hit.le
  have k := (boundsS p l.le).2
  have r : u < U0 s := by
    unfold U0
    rw [lt_div_iff₀ (by have := tr.sp; positivity)]
    nlinarith only [tr.geo,mul_pos (dpos p tr.sp) tr.vp]
  have m := finc tr.un (U0lt tr.sp k) r
  have g := finc (le_refl _) tr.vb tr.vp
  rw [f0] at g
  have a := (div_lt_self (fp tr.ub) g).trans m
  rw [tr.ratio,KJ p tr.sp,fU tr.sp k] at a
  have w := lt_of_mul_lt_mul_left a (by have := tr.sp; positivity)
  by_contra! b
  rcases b.eq_or_lt with h|h
  · subst t; linarith
  linarith [Pinc tr.sp.le (show t < 1 by linarith) h,Jdec p tr.sp.le h]

lemma roots (p : 0 < H) (cut : Cut T t) :
    (∃ s u v, Root H s u v) ↔ T < H ∧ H < 1 := by
  constructor
  · rintro ⟨s,u,v,x⟩
    have q : H < 1 := lt_of_not_ge fun h => noHigh x.toTrack h x.hit.le
    obtain ⟨y,⟨i,j⟩,e,tr,r⟩ := start p q cut
    have l := Track.before p q x i j e
    have k := tr.rise p q x.toTrack l (x.toTrack.small p x.hit.le).le
      (x.toTrack.third p q x.hit.le).le
    exact ⟨r.mp (k.trans_eq x.hit),q⟩
  rintro ⟨a,q⟩
  obtain ⟨s,⟨i,j⟩,e,tr,r⟩ := start p q cut
  have l := r.mpr a
  have b := tr.small p l.le
  have all : ∀ t ∈ Window s H, ∃ u v, Track H t u v := by
    intro z hz
    apply angle p q (i.trans_le hz.1) hz.2
    rcases hz.1.eq_or_lt with h|h
    · rw [← h,e]
    exact (Jdec p i.le h).le.trans (e.ge.trans (Pinc i.le (boundsS p hz.2).2 h).le)
  obtain ⟨z,hz,u,v,w,m⟩ := trackIV p q i b all tr l
  have h : s < z := by
    rcases hz.1.eq_or_lt with h|h
    · subst z
      obtain ⟨r1,r2⟩ := tr.unique p w
      rw [← r1,← r2] at m
      linarith
    exact h
  exact ⟨z,u,v,w,(tr.moves p q w h hz.2).1,m⟩

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H s u v : ℝ}

lemma regular (p : 0 < H) (x : Root H s u v) :
    0 < 1-2*(1+s)*u-2*(H+s)/H*v := by
  have a := x.sp
  have q : H < 1 := lt_of_not_ge fun h => noHigh x.toTrack h x.hit.le
  have b := (boundsS p (x.toTrack.small p x.hit.le).le).1
  have d : (H+s)*(2*(H+s)/H*v) = 2*(D H s*v) := by unfold D; ring
  have e : (H+s)*(2*(1+s)*u) ≤ 2*((1+s)^2*u) := by
    nlinarith only [mul_le_mul_of_nonneg_right q.le
      (show 0 ≤ 2*(1+s)*u by have := x.un; positivity)]
  apply pos_of_mul_pos_right _ (show 0 ≤ H+s by positivity)
  nlinarith only [d,e,x.geo,b]

lemma tanPos (p : 0 < H) (x : Root H s u v) {r i j k : ℝ} (kr : k < 0)
    (a : 0 < r)
    (e : (1+s)^2*i + D H s*j = (1-2*(1+s)*u-2*(H+s)/H*v)*r)
    (l : L u*i - L v*j = k*r) :
    0 < (c u + g v/H)*r + (1+s)*dc u*i + (H+s)/H*Bip.j v*j := by
  have t := x.sp
  have q : H < 1 := lt_of_not_ge fun h => noHigh x.toTrack h x.hit.le
  have h := x.toTrack.vu p q (x.toTrack.small p x.hit.le).le
  have w := lm x.vn x.ub h.le
  have l1 := Lpos x.un x.ub
  have l2 := Lpos x.vn x.vb
  have e1 := mul_pos (regular p x) a
  have e2 := mul_neg_of_neg_of_pos kr a
  have b := dpos p t
  have t1 : 0 < 1+s := by positivity
  have v1 : 0 < j := by
    by_contra! j0
    have i0 : i ≤ 0 := by
      by_contra! f
      linarith only [l,e2,mul_nonpos_of_nonneg_of_nonpos l2.le j0,mul_pos l1 f]
    linarith only [e,e1,mul_nonpos_of_nonneg_of_nonpos b.le j0,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1+s)) i0]
  have jj : 0 < Bip.j v := by linarith [(jbounds x.vn x.vb).1]
  have v2 : 0 < (H+s)/H*Bip.j v*j := by positivity
  have c1 := clow x.un x.ub
  have g1 := div_le_div_of_nonneg_right (glow x.vn x.vb) p.le
  have m : (4/9+1/(3*H))*r < (c u + g v/H)*r := by
    rw [show 1/(3*H)=(1/3)/H by ring]
    apply mul_lt_mul_of_pos_right _ a
    linarith
  rcases le_or_gt i 0 with f|f
  · have y := dtop x.un (x.toTrack.us p (x.toTrack.third p q x.hit.le).le)
    have z := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos t1.le y.le) f
    linarith only [z,m,v2,show 0 < (4/9+1/(3*H))*r by positivity]
  have ij : i < j := by
    by_contra! n
    have := mul_le_mul w n v1.le l1.le
    linarith
  have lim : (1+H)*(1+s)*i ≤ r := by
    have z : (1+H)*(1+s) ≤ (1+s)^2+D H s := by
      have z1 : H+2*s ≤ D H s := by unfold D; rw [le_div_iff₀ p]; nlinarith
      nlinarith
    have z2 : (1-2*(1+s)*u-2*(H+s)/H*v) ≤ 1 := by
      have := x.un
      have := x.vn
      linarith only [show 0 ≤ 2*(1+s)*u by positivity,show 0 ≤ 2*(H+s)/H*v by positivity]
    nlinarith only [e,mul_le_mul_of_nonneg_right z f.le,mul_lt_mul_of_pos_left ij b,
      mul_le_mul_of_nonneg_right z2 a.le]
  have m1 := mul_lt_mul_of_pos_left (dbot x.un x.ub) (mul_pos t1 f)
  have m2 := mul_lt_mul_of_pos_right (coeff p) (mul_pos t1 f)
  have m3 := mul_le_mul_of_nonneg_right lim (show 0 ≤ 4/9+1/(3*H) by positivity)
  nlinarith only [m,m1,m2,m3,v2]

lemma tangent (p : 0 < H) (x : Root H s u v) {r i j k : ℝ} (kr : k < 0)
    (e : (1+s)^2*i + D H s*j = (1-2*(1+s)*u-2*(H+s)/H*v)*r)
    (l : L u*i - L v*j = k*r)
    (z : (c u + g v/H)*r + (1+s)*dc u*i + (H+s)/H*Bip.j v*j = 0) :
    r = 0 ∧ i = 0 ∧ j = 0 := by
  have h : r = 0 := by
    rcases lt_trichotomy r 0 with h|h|h
    · have := tanPos (i := -i) (j := -j) p x kr (neg_pos.mpr h) (by linarith) (by linarith)
      linarith
    · exact h
    linarith [tanPos p x kr h e l]
  subst r
  simp only [mul_zero] at e l
  have a := Lpos x.un x.ub
  have b := Lpos x.vn x.vb
  have c1 := dpos p x.sp
  have key : (1+s)^2*L v+D H s*L u ≠ 0 := ne_of_gt (by positivity)
  have i0 : i = 0 := by
    apply (mul_eq_zero.mp (show ((1+s)^2*L v+D H s*L u)*i = 0 by
      linear_combination L v * e + D H s * l)).resolve_left key
  rw [i0,mul_zero,zero_add] at e
  exact ⟨rfl,i0,(mul_eq_zero.mp e).resolve_left c1.ne'⟩

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-- The common total inverse-cube weight in units of 6/(1+s)^(5/2). -/
def total (H s u w v : ℝ) :=
  (1+s)*(f u*g u + f w*g w) + K H s*f v*((H+s)/H*g v)

def normX (s x : ℝ) := x^2/(1+s)^2
def normZ (H s z : ℝ) := H*z^2/(H+s)^2
def rad (x y z : ℝ) := x^2+y^2+z^2

/-- The negative field multiplied by a positive scalar. -/
def F (H x y z : ℝ) : ℝ × ℝ × ℝ :=
  let s := rad x y z
  let u := normX s x
  let w := normX s y
  let v := normZ H s z
  let W := total H s u w v
  (x*(f u-W), y*(f w-W), z*(K H s*f v-W))

def Ordinary (H x y z : ℝ) : Prop :=
  let s := rad x y z
  normX s x < 1/4 ∧ normX s y < 1/4 ∧ normZ H s z < 1/4

def ZeroAt (H x y z : ℝ) : Prop := z ≠ 0 ∧ Ordinary H x y z ∧ F H x y z = 0

variable {H s x y z u v : ℝ}

lemma swap (H x y z : ℝ) :
    F H y x z = ((F H x y z).2.1,(F H x y z).1,(F H x y z).2.2) := by
  have r : rad y x z = rad x y z := by unfold rad; ring
  simp only [F,r,total,add_comm (f (normX (rad x y z) y)*g (normX (rad x y z) y))]

lemma swapZero (a : ZeroAt H x y z) : ZeroAt H y x z := by
  obtain ⟨h,⟨i,j,k⟩,e⟩ := a
  refine ⟨h,?_,by rw [swap,e]; rfl⟩
  have r : rad y x z = rad x y z := by unfold rad; ring
  simp only [Ordinary,r]
  exact ⟨j,i,k⟩

lemma total₂ (H s u v : ℝ) (hu : u < 1/4) :
    total H s u 0 v = f u*R H s u v + (K H s*f v - f u)*((H+s)/H*g v) := by
  have b := fp hu
  unfold R total c
  rw [f0,g0]
  field_simp
  ring

lemma plane (p : 0 < H) (a : ZeroAt H x y z) : x = 0 ∨ y = 0 := by
  obtain ⟨h,⟨i,j,k⟩,e⟩ := a
  by_contra! r
  let s := rad x y z
  let u := normX s x
  let w := normX s y
  let v := normZ H s z
  let W := total H s u w v
  have t : 0 < s := by unfold s rad; nlinarith [sq_pos_of_ne_zero h]
  simp only [Prod.mk_eq_zero, F] at e
  change x*(f u-W) = 0 ∧ y*(f w-W) = 0 ∧ z*(K H s*f v-W) = 0 at e
  have b1 := sub_eq_zero.mp ((mul_eq_zero.mp e.1).resolve_left r.1)
  have b2 := sub_eq_zero.mp ((mul_eq_zero.mp e.2.1).resolve_left r.2)
  have b3 := sub_eq_zero.mp ((mul_eq_zero.mp e.2.2).resolve_left h)
  have wp : 0 < W := by rw [← b1]; exact fp i
  have q : W = (1+s)*(W*g u+W*g w)+W*((H+s)/H*g v) := by
    exact (show W = (1+s)*(f u*g u+f w*g w)+K H s*f v*((H+s)/H*g v) from rfl).trans
      (by rw [b1,b2,b3])
  have l1 : 1/3 ≤ g u := glow (by unfold u normX; positivity) i
  have l2 : 1/3 ≤ g w := glow (by unfold w normX; positivity) j
  have l3 : 1/3 ≤ g v := glow (by unfold v normZ; positivity) k
  have q1 : 1 < (H+s)/H := by rw [one_lt_div p]; linarith
  have m : 1 < (1+s)*(g u+g w)+(H+s)/H*g v := by
    nlinarith only [l1,l2,l3,mul_pos t (show 0 < g u+g w by linarith),
      mul_pos (sub_pos.mpr q1) (show 0 < g v by linarith)]
  nlinarith only [q,mul_lt_mul_of_pos_left m wp]

lemma normalZ (p : 0 < H) (a : 0 < s) (z : ℝ) :
    D H s * normZ H s z = z^2 := by
  unfold D normZ
  field_simp; ring

lemma normalX (a : 0 < s) (x : ℝ) :
    (1+s)^2 * normX s x = x^2 := by
  unfold normX
  field_simp

lemma off (p : 0 < H) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    ZeroAt H x 0 z ↔ Root H (rad x 0 z) (normX (rad x 0 z) x) (normZ H (rad x 0 z) z) := by
  let s := rad x 0 z
  let u := normX s x
  let v := normZ H s z
  have a : 0 < s := by unfold s rad; nlinarith [sq_pos_of_ne_zero z0]
  have l : normX s 0 = 0 := by simp [normX]
  have b : 0 < v := by unfold v normZ; positivity
  have g1 : (1+s)^2*u+D H s*v = s := by
    unfold u v
    rw [normalX a,normalZ p a]
    simp [s,rad]
  constructor
  · rintro ⟨_,⟨i,_,j⟩,e⟩
    change (x*(f u-total H s u (normX s 0) v),0*(f (normX s 0)-total H s u (normX s 0) v),
      z*(K H s*f v-total H s u (normX s 0) v)) = ((0:ℝ),(0:ℝ),(0:ℝ)) at e
    rw [l] at e
    have ex : x*(f u-total H s u 0 v) = 0 := congrArg Prod.fst e
    have ez : z*(K H s*f v-total H s u 0 v) = 0 := congrArg (fun t => t.2.2) e
    have r := sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left x0)
    have w := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left z0)
    have t := r.trans w.symm
    refine ⟨⟨a,by unfold normX; positivity,b.le,i,j,g1,(div_eq_iff (fp j).ne').mpr t⟩,b,?_⟩
    rw [total₂ _ _ _ _ i,← t,sub_self,zero_mul,add_zero] at r
    exact mul_left_cancel₀ (fp i).ne' (r.symm.trans (mul_one _).symm)
  intro r
  have t : f u = K H s*f v := (div_eq_iff (fp r.vb).ne').mp r.ratio
  have w : total H s u 0 v = f u := by
    rw [total₂ _ _ _ _ r.ub,← t,sub_self,zero_mul,add_zero,r.hit,mul_one]
  refine ⟨z0,⟨r.ub,by change normX s 0 < _; rw [l]; norm_num,r.vb⟩,?_⟩
  change (x*(f u-total H s u (normX s 0) v),0*(f (normX s 0)-total H s u (normX s 0) v),
    z*(K H s*f v-total H s u (normX s 0) v)) = ((0:ℝ),(0:ℝ),(0:ℝ))
  simp only [l,w,← t,sub_self,zero_mul,mul_zero]

lemma realize (p : 0 < H) (r : Root H s u v) :
    ∃ X Z : ℝ, 0 < X ∧ 0 < Z ∧ ∀ x z : ℝ, ZeroAt H x 0 z ∧ x ≠ 0 ↔ x^2 = X ∧ z^2 = Z := by
  have q : H < 1 := lt_of_not_ge fun h => noHigh r.toTrack h r.hit.le
  have y := r.toTrack.vu p q (r.toTrack.small p r.hit.le).le
  have a := r.sp
  have xp := mul_pos (show 0 < (1+s)^2 by positivity) (r.vp.trans y)
  have zp := mul_pos (dpos p a) r.vp
  refine ⟨_,_,xp,zp,?_⟩
  intro x z
  constructor
  · rintro ⟨e,h⟩
    have l := (off p h e.1).mp e
    obtain ⟨i,j,k⟩ := l.unique p r
    rw [← i,← j,← k,normalX l.sp,normalZ p l.sp]
    exact ⟨rfl,rfl⟩
  rintro ⟨ex,ez⟩
  have x0 : x ≠ 0 := by intro h; rw [h] at ex; nlinarith
  have z0 : z ≠ 0 := by intro h; rw [h] at ez; nlinarith
  refine ⟨(off p x0 z0).mpr ?_,x0⟩
  have i : rad x 0 z = s := by simp [rad,ex,ez,r.geo]
  have j : normX s x = u := mul_left_cancel₀ (show (1+s)^2 ≠ 0 by positivity)
    ((normalX a x).trans ex)
  have k : normZ H s z = v := mul_left_cancel₀ (dpos p a).ne' ((normalZ p a z).trans ez)
  rw [i,j,k]
  exact r

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

def vz (H s : ℝ) := H*s/(H+s)^2
def polar (H s : ℝ) := K H s*f (vz H s) - total H s 0 0 (vz H s)
def test (H s : ℝ) := √H - (H-s)^2*rho (1+s)
def scale (H s : ℝ) := 2*(1+s)^2*√(1+s)/(3*(H-s)^2)

variable {H s z : ℝ}

lemma vlt (p : 0 < H) (a : 0 < s) (b : s ≠ H) : vz H s < 1/4 := by
  unfold vz
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr b)]

lemma wV (p : 0 < H) (a : 0 < s) :
    w (vz H s) = |H-s|/(H+s) := by
  unfold w vz
  rw [show 1-4*(H*s/(H+s)^2)=((H-s)/(H+s))^2 by field_simp; ring,
    Real.sqrt_sq_eq_abs,abs_div,abs_of_pos (by positivity : 0 < H+s)]

lemma polarForm (p : 0 < H) (a : 0 < s) (b : s ≠ H) :
    polar H s =
    K H s*((H-s)*(2+w (vz H s))+(H+s)*w (vz H s)^2) /
      (6*H*w (vz H s)^3*d (vz H s)) - (1+s)*(2/3) := by
  have i := wp (vlt p a b)
  have j := dp (vz H s)
  unfold polar total
  rw [f0,g0]
  unfold f g
  field_simp
  ring

lemma outside (p : 0 < H) (a : 0 < s) (b : H < s) : polar H s < 0 := by
  have r := wV p a
  rw [abs_of_neg (sub_neg.mpr b)] at r
  have l : (H-s)*(2+w (vz H s))+(H+s)*w (vz H s)^2 < 0 := by
    rw [r,show (H-s)*(2+ -(H-s)/(H+s))+(H+s)*(-(H-s)/(H+s))^2 =
      2*(H-s) by field_simp; ring]
    linarith
  rw [polarForm p a b.ne']
  have i := wp (vlt p a b.ne')
  have j := dp (vz H s)
  have k : 0 < K H s := by unfold K; positivity
  exact sub_neg.mpr ((div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg k l)
    (by positivity)).trans (by positivity))

lemma inside (p : 0 < H) (a : 0 < s) (b : s < H) :
    polar H s = scale H s*test H s := by
  have r := wV p a
  have l := sub_pos.mpr b
  rw [abs_of_pos l] at r
  have k : d (vz H s) = √H / √(H+s) := by
    unfold d
    rw [r,show (1+(H-s)/(H+s))/2 = H/(H+s) by field_simp;ring,Real.sqrt_div p.le]
  rw [polarForm p a b.ne,k,r]
  have n : (H-s)*(2+(H-s)/(H+s))+(H+s)*((H-s)/(H+s))^2 = 4*H*(H-s)/(H+s) := by
    field_simp;ring
  rw [n]
  unfold scale test rho K
  have r1 : √H*√H = H := Real.mul_self_sqrt p.le
  have r2 : H/√H = √H := (div_eq_iff (by positivity)).mpr r1.symm
  have m : H*(1+s)^2/(H+s)^2*(√(1+s)/√(H+s))*(4*H*(H-s)/(H+s)) /
      (6*H*((H-s)/(H+s))^3*(√H/√(H+s))) =
      2*(1+s)^2*√(1+s)/(3*(H-s)^2)*(H/√H) := by
    field_simp
    ring_nf
    simp only [Real.sq_sqrt p.le]
    ring
  rw [m,r2]
  field_simp
  ring

lemma testInc (p : 0 < H) {t : ℝ} (a : 0 ≤ s) (b : t ≤ H) (h : s < t) :
    test H s < test H t := by
  have w : (H-t)^2 < (H-s)^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*H-s-t by linarith)]

  unfold test
  exact sub_lt_sub_left (mul_lt_mul w (rhodec (by positivity) (by linarith : 1+s < 1+t)).le
    (rhop (by linarith)) (sq_nonneg _)) _

lemma testEx (p : 0 < H) : (∃ s ∈ Ioo 0 H, test H s = 0) ↔ 1 < H := by
  have z : test H 0 = √H-H^2 := by simp [test]
  constructor
  · rintro ⟨s,⟨a,b⟩,e⟩
    have r := testInc p (le_refl _) b.le a
    by_contra! h
    have i : H ≤ √H := by nlinarith [Real.sq_sqrt p.le,Real.sqrt_nonneg H]
    nlinarith
  intro h
  have i : √H ≤ H := by nlinarith [Real.sq_sqrt p.le,Real.sqrt_nonneg H]
  apply iv (F := test H) (G := fun _ => 0) p
  · intro s hs
    have c : ContinuousAt (fun x => rho (1+x)) s :=
      (contRho (by linarith [hs.1] : 0 < 1+s)).comp (continuousAt_const.add continuousAt_id)
    exact continuousAt_const.sub (((continuousAt_const.sub continuousAt_id).pow 2).mul c)
  · exact fun _ _ => continuousAt_const
  · nlinarith
  simp [test,p]

lemma axis (p : 0 < H) :
    ZeroAt H 0 0 z ↔ z^2 ∈ Ioo 0 H ∧ test H (z^2) = 0 := by
  have r : rad 0 0 z = z^2 := by simp [rad]
  have e : F H 0 0 z = (0,0,z*polar H (z^2)) := by
    simp [F,r,normX,normZ,polar,vz]
  have m : Ordinary H 0 0 z ↔ vz H (z^2) < 1/4 := by
    simp [Ordinary,r,normX,normZ,vz,show (0:ℝ)<1/4 by norm_num]
  unfold ZeroAt
  rw [e,m]
  constructor
  · rintro ⟨h,l,w⟩
    have a := sq_pos_of_ne_zero h
    have g : polar H (z^2) = 0 := (mul_eq_zero.mp
      (show z*polar H (z^2)=0 from congrArg (fun t => t.2.2) w)).resolve_left h
    have b : z^2 < H := by
      rcases lt_trichotomy (z^2) H with i|i|i
      · exact i
      · rw [i] at l
        unfold vz at l
        rw [div_lt_iff₀ (by positivity)] at l
        nlinarith
      linarith [outside p a i]
    rw [inside p a b] at g
    have sp : 0 < scale H (z^2) := by
      have := sub_pos.mpr b
      unfold scale
      positivity
    exact ⟨⟨a,b⟩,(mul_eq_zero.mp g).resolve_left sp.ne'⟩
  rintro ⟨⟨a,b⟩,i⟩
  refine ⟨by intro h; rw [h] at a; norm_num at a,vlt p a b.ne,?_⟩
  rw [inside p a b,i,mul_zero,mul_zero]
  rfl

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H s u v i j r k : ℝ}

lemma derK (p : 0 < H) (q : H < 1) (a : 0 < s) :
    ∃ k < 0, HasDerivAt (K H) (K H s * k) s := by
  let A := fun x : ℝ => (1+x)/(H+x)
  have b : 0 < A s := by unfold A; positivity
  have l : HasDerivAt A ((H-1)/(H+s)^2) s := by
    convert ((hasDerivAt_id' s).const_add 1).div ((hasDerivAt_id' s).const_add H)
      (by positivity) using 1
    ring
  let m := (H-1)/(H+s)^2
  have mn : m < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  let d := H*(2*A s*m*√(A s)+A s^2*(m/(2*√(A s))))
  have dn : d < 0 := by
    have := sqrt_pos.mpr b
    exact mul_neg_of_pos_of_neg p (add_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) mn) this)
      (mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos mn (by positivity))))
  have y : ∀ᶠ x in 𝓝 s, K H x = H*(A x ^2*√(A x)) := by
    filter_upwards [Ioi_mem_nhds a] with x hx
    unfold K A
    change 0 < x at hx
    rw [sqrt_div (by positivity),div_pow]
    ring
  have kp : 0 < K H s := by unfold K; positivity
  refine ⟨d/K H s,div_neg_of_neg_of_pos dn kp,?_⟩
  rw [mul_div_cancel₀ _ kp.ne']
  apply HasDerivAt.congr_of_eventuallyEq _ (show K H =ᶠ[𝓝 s] (fun x => H*(A x^2*√(A x))) from y)
  convert (((l.pow 2).mul (l.sqrt b.ne')).const_mul H) using 1
  unfold d m
  ring

def dW (H s u v r i j a b : ℝ) :=
  r*(f u*g u+1/3) + (1+s)*(a*g u+f u*(Bip.j u*i)) +
    b*((H+s)/H*g v) + K H s*f v*(r/H*g v+(H+s)/H*(Bip.j v*j))

lemma linearR (p : 0 < H) (x : Root H s u v) {a b : ℝ}
    (i0 : a = f u*L u*i) (e : a = b) (w : a = dW H s u v r i j a b) :
    (c u + g v/H)*r + (1+s)*dc u*i + (H+s)/H*Bip.j v*j = 0 := by
  have h := (div_eq_iff (fp x.vb).ne').mp x.ratio
  have z := fp x.ub
  have m : dW H s u v r i j a b - a*R H s u v =
      f u*((c u+g v/H)*r+(1+s)*dc u*i+(H+s)/H*Bip.j v*j) := by
    unfold dW R dc c
    rw [← e,i0,← h]
    field_simp
    ring
  rw [x.hit,mul_one,← w,sub_self] at m
  exact (mul_eq_zero.mp m.symm).resolve_left z.ne'

lemma linearK (x : Root H s u v)
    (e : f u*L u*i = K H s*k*r*f v+K H s*(f v*L v*j)) : L u*i-L v*j=k*r := by
  have h := (div_eq_iff (fp x.vb).ne').mp x.ratio
  have t : f u*(L u*i-L v*j-k*r)=0 := by
    linear_combination e - (L v*j+k*r)*h
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (fp x.ub).ne')

lemma totalD {S U Y V : ℝ → ℝ} (x : Root H (S 0) (U 0) (V 0))
    (s0 : HasDerivAt S r 0) (u0 : HasDerivAt U i 0)
    (y0 : HasDerivAt Y 0 0) (yz : Y 0 = 0) (v0 : HasDerivAt V j 0)
    {a b : ℝ} (fu : HasDerivAt (fun t => f (U t)) a 0)
    (kv : HasDerivAt (fun t => K H (S t)*f (V t)) b 0) :
    HasDerivAt (fun t => total H (S t) (U t) (Y t) (V t))
      (dW H (S 0) (U 0) (V 0) r i j a b) 0 := by
  have yl : Y 0 < 1/4 := by rw [yz]; norm_num
  have l := (s0.const_add 1).mul ((fu.mul ((dg x.ub).comp 0 u0)).add
    (((df yl).comp 0 y0).mul ((dg yl).comp 0 y0)))
  have h := kv.mul (((s0.const_add H).div_const H).mul ((dg x.vb).comp 0 v0))
  convert l.add h using 1
  simp [dW,Function.comp_def,yz]
  ring

def line (x a : ℝ) (t : ℝ) := x+t*a
@[simp] lemma line0 (x a : ℝ) : line x a 0 = x := by simp [line]
lemma lineD (x a : ℝ) : HasDerivAt (line x a) a 0 := by
  convert ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x using 1
  ring

def Flat (f : ℝ → ℝ) := HasDerivAt f 0 0
def Null (H x y z a b c : ℝ) : Prop :=
  let L := fun t => F H (line x a t) (line y b t) (line z c t)
  Flat (fun t => (L t).1) ∧ Flat (fun t => (L t).2.1) ∧ Flat (fun t => (L t).2.2)

def Simple (H x y z : ℝ) := ∀ a b c, Null H x y z a b c → a = 0 ∧ b = 0 ∧ c = 0

lemma flatMul {x a b : ℝ} {Y : ℝ → ℝ} (y : HasDerivAt Y b 0)
    (e : Flat (fun t => line x a t*Y t)) : a*Y 0+x*b = 0 := by
  simpa using ((lineD x a).mul y).unique e

lemma flatActive {x a b : ℝ} {Y : ℝ → ℝ} (h : x ≠ 0) (z : Y 0 = 0)
    (y : HasDerivAt Y b 0) (e : Flat (fun t => line x a t*Y t)) : b = 0 := by
  have l := flatMul y e
  rw [z,mul_zero,zero_add] at l
  exact (mul_eq_zero.mp l).resolve_left h

lemma coord {x a : ℝ} {S U : ℝ → ℝ} (s0 : HasDerivAt S r 0) (u0 : HasDerivAt U i 0)
    (e : ∀ᶠ t in 𝓝 (0:ℝ), (1+S t)^2*U t = line x a t ^2) :
    2*(1+S 0)*r*U 0+(1+S 0)^2*i = 2*x*a := by
  have l := ((((s0.const_add 1).pow 2).mul u0).congr_of_eventuallyEq
    (show (fun t => line x a t ^2) =ᶠ[𝓝 (0:ℝ)] _ from Filter.EventuallyEq.symm e)).unique
      ((lineD x a).pow 2)
  simpa using l

lemma coordZ {z a : ℝ} {S V : ℝ → ℝ} (s0 : HasDerivAt S r 0) (v0 : HasDerivAt V j 0)
    (e : ∀ᶠ t in 𝓝 (0:ℝ), D H (S t)*V t = line z a t ^2) :
    2*(H+S 0)/H*r*V 0+D H (S 0)*j = 2*z*a := by
  have l := (((((s0.const_add H).pow 2).div_const H).mul v0).congr_of_eventuallyEq
    (show (fun t => line z a t ^2) =ᶠ[𝓝 (0:ℝ)] _ from Filter.EventuallyEq.symm e)).unique
      ((lineD z a).pow 2)
  simp at l
  unfold D
  linear_combination l

lemma simpleOff (p : 0 < H) {x z : ℝ} (ex : x ≠ 0) (ez : z ≠ 0)
    (w : ZeroAt H x 0 z) : Simple H x 0 z := by
  intro a b c h
  let S := fun t => rad (line x a t) (line 0 b t) (line z c t)
  let U := fun t => normX (S t) (line x a t)
  let Y := fun t => normX (S t) (line 0 b t)
  let V := fun t => normZ H (S t) (line z c t)
  have yz : Y 0 = 0 := by simp [Y,normX]
  have rt : Root H (S 0) (U 0) (V 0) := by simpa [U,V,S] using (off p ex ez).mp w
  have q : H < 1 := lt_of_not_ge fun l => noHigh rt.toTrack l rt.hit.le
  have sp := rt.sp
  let r := 2*x*a+2*z*c
  have sd : HasDerivAt S r 0 := by
    simpa [S,rad,r] using ((((lineD x a).pow 2).add ((lineD 0 b).pow 2)).add
      ((lineD z c).pow 2))
  have ud := ((lineD x a).pow 2).div ((sd.const_add 1).pow 2)
    (show (1+S 0)^2 ≠ 0 by positivity)
  have yd : HasDerivAt Y 0 0 := by
    simpa [Y,normX] using (((lineD 0 b).pow 2).div ((sd.const_add 1).pow 2)
      (show (1+S 0)^2 ≠ 0 by positivity))
  have vd := (((lineD z c).pow 2).const_mul H).div ((sd.const_add H).pow 2)
    (show (H+S 0)^2 ≠ 0 by positivity)
  let i := deriv U 0
  let j := deriv V 0
  have du : HasDerivAt U i 0 := ud.differentiableAt.hasDerivAt
  have dv : HasDerivAt V j 0 := vd.differentiableAt.hasDerivAt
  have ev := sd.continuousAt.eventually (Ioi_mem_nhds sp)
  have cx := coord (x:=x) (a:=a) sd du (ev.mono fun t ht => normalX ht _)
  have cz := coordZ (H:=H) (z:=z) (a:=c) sd dv (ev.mono fun t ht => normalZ p ht _)
  obtain ⟨k,kn,kd⟩ := derK p q sp
  have fu := (df rt.ub).comp 0 du
  have kv := (kd.comp 0 sd).mul ((df rt.vb).comp 0 dv)
  have tw := totalD rt sd du yd yz dv fu kv
  have eq := (div_eq_iff (fp rt.vb).ne').mp rt.ratio
  have wt : total H (S 0) (U 0) (Y 0) (V 0) = f (U 0) := by
    rw [yz,total₂ _ _ _ _ rt.ub,← eq,sub_self,zero_mul,add_zero,rt.hit,mul_one]
  have l := flatActive ex (by simp only [Function.comp_apply,wt,sub_self]) (fu.sub tw) h.1
  have m := flatActive ez (by simp only [Function.comp_apply,wt,← eq,sub_self]) (kv.sub tw) h.2.2
  have b0 := flatMul (((df (u := Y 0) (by rw [yz];norm_num)).comp 0 yd).sub tw) h.2.1
  have uu : 0 < U 0 := rt.vp.trans (rt.toTrack.vu p q (rt.toTrack.small p rt.hit.le).le)
  have bu := finc (le_refl _) rt.ub uu
  simp only [Function.comp_apply,zero_mul,add_zero] at b0
  rw [wt,yz] at b0
  have bz := (mul_eq_zero.mp b0).resolve_right (sub_ne_zero.mpr bu.ne)
  have lk := (sub_eq_zero.mp l).trans (sub_eq_zero.mp m).symm
  have lm := linearK rt (r:=r) (i:=i) (j:=j) (k:=k) lk
  have lr := linearR (r:=r) (i:=i) (j:=j) p rt rfl lk (sub_eq_zero.mp l)
  have geo : (1+S 0)^2*i+D H (S 0)*j =
      (1-2*(1+S 0)*U 0-2*(H+S 0)/H*V 0)*r := by
    linear_combination cx + cz
  obtain ⟨r0,i0,j0⟩ := tangent p rt kn geo lm lr
  rw [r0,i0] at cx
  rw [r0,j0] at cz
  exact ⟨(mul_eq_zero.mp (show x*a=0 by linarith)).resolve_left ex,bz,
    (mul_eq_zero.mp (show z*c=0 by linarith)).resolve_left ez⟩

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H s z : ℝ}

lemma testD (p : 0 < s) (q : s < H) : ∃ m > 0, HasDerivAt (test H) m s := by
  have a := sub_pos.mpr q
  have d := hasDerivAt_id' s
  have l := d.const_add 1
  have b : 0 < 1+s := by positivity
  have v := (hasDerivAt_const s (1:ℝ)).div (l.mul (l.sqrt b.ne'))
    (show (1+s)*√(1+s) ≠ 0 by positivity)
  let m := -(1*√(1+s)+(1+s)*(1/(2*√(1+s)))) / ((1+s)*√(1+s))^2
  have n : m < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have vr : HasDerivAt (fun t => rho (1+t)) m s := by
    simpa [rho,m] using v
  have h := ((((d.const_sub H).pow 2).mul vr).const_sub (√H))
  refine ⟨_,?_,h⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  nlinarith only [mul_neg_of_pos_of_neg (pow_pos a 2) n,mul_pos a (rhop b)]

lemma poleDiff (p : 0 < H) (a : 0 < s) (b : s < H) (e : test H s = 0) :
    ∃ m > 0, HasDerivAt (polar H) m s := by
  obtain ⟨m,h,l⟩ := testD a b
  have y := sub_pos.mpr b
  have d : DifferentiableAt ℝ (scale H) s := by
    unfold scale
    have l := (hasDerivAt_id' s).const_add 1
    exact ((((l.pow 2).const_mul 2).mul (l.sqrt (by positivity))).div
      ((((hasDerivAt_id' s).const_sub H).pow 2).const_mul 3)
        (show 3*(H-s)^2 ≠ 0 by positivity)).differentiableAt
  have eq : polar H =ᶠ[𝓝 s] fun x => scale H x * test H x := by
    filter_upwards [Ioo_mem_nhds a b] with t ht using inside p ht.1 ht.2
  have k := (d.hasDerivAt.mul l).congr_of_eventuallyEq eq
  rw [e,mul_zero,zero_add] at k
  exact ⟨_,mul_pos (by unfold scale; positivity) h,k⟩

lemma axisLarge (p : 0 < H) (a : 0 < s) (b : s < H) (e : test H s = 0) :
    1 < total H s 0 0 (vz H s) := by
  let W := total H s 0 0 (vz H s)
  have l : K H s*f (vz H s) = W := by
    apply sub_eq_zero.mp
    change polar H s = 0
    rw [inside p a b,e,mul_zero]
  have k : 0 < K H s := by unfold K; positivity
  have z := vlt p a b.ne
  have wp : 0 < W := by rw [← l]; exact mul_pos k (fp z)
  have r : W = (1+s)*(1/3+1/3)+W*((H+s)/H*g (vz H s)) := by
    conv_lhs => unfold W total
    rw [f0,g0,one_mul,l]
  have m := glow (by unfold vz; positivity) z
  have y : 1 ≤ (H+s)/H := by rw [le_div_iff₀ p]; linarith
  have t : 1/3 ≤ (H+s)/H*g (vz H s) := by nlinarith
  change 1 < W
  linarith only [r,a,mul_le_mul_of_nonneg_left t wp.le]

lemma nullX {x y z a b c : ℝ} (p : 0 < H)
    (o : Ordinary H x y z) (sp : 0 < rad x y z)
    (h : Null H x y z a b c) (xx : x = 0)
    (l : 1 < total H (rad x y z) (normX (rad x y z) x) (normX (rad x y z) y)
      (normZ H (rad x y z) z)) : a = 0 := by
  subst x
  let S := fun t => rad (line 0 a t) (line y b t) (line z c t)
  let U := fun t => normX (S t) (line 0 a t)
  let Y := fun t => normX (S t) (line y b t)
  let V := fun t => normZ H (S t) (line z c t)
  have s0 : S 0 = rad 0 y z := by simp [S]
  have u0 : U 0 = 0 := by simp [U,normX]
  obtain ⟨ox,oy,oz⟩ := o
  have ou : U 0 < 1/4 := by rw [u0];norm_num
  have ov : V 0 < 1/4 := by simpa [V,s0] using oz
  have ow : Y 0 < 1/4 := by simpa [Y,s0] using oy
  have sp' : 0 < S 0 := s0.symm ▸ sp
  have sd : DifferentiableAt ℝ S 0 := by unfold S rad line; fun_prop
  have l1 := sd.hasDerivAt.const_add 1
  have l2 := sd.hasDerivAt.const_add H
  have ax : (1+S 0)^2 ≠ 0 := by positivity
  have az : (H+S 0)^2 ≠ 0 := by positivity
  have du : DifferentiableAt ℝ U 0 := (((lineD 0 a).pow 2).div (l1.pow 2) ax).differentiableAt
  have dy : DifferentiableAt ℝ Y 0 := (((lineD y b).pow 2).div (l1.pow 2) ax).differentiableAt
  have dv : DifferentiableAt ℝ V 0 := ((((lineD z c).pow 2).const_mul H).div (l2.pow 2) az).differentiableAt
  have dk : DifferentiableAt ℝ (fun t => K H (S t)) 0 := by
    unfold K
    exact ((((l1.pow 2).const_mul H).div (l2.pow 2) az).mul
      ((l1.sqrt (by positivity)).div (l2.sqrt (by positivity))
        (show √(H+S 0) ≠ 0 by positivity))).differentiableAt
  have f1 := ((df ou).comp 0 du.hasDerivAt).differentiableAt
  have f2 := ((df ow).comp 0 dy.hasDerivAt).differentiableAt
  have f3 := ((df ov).comp 0 dv.hasDerivAt).differentiableAt
  have g1 := ((dg ou).comp 0 du.hasDerivAt).differentiableAt
  have g2 := ((dg ow).comp 0 dy.hasDerivAt).differentiableAt
  have g3 := ((dg ov).comp 0 dv.hasDerivAt).differentiableAt
  have dt : DifferentiableAt ℝ (fun t => f (U t)-total H (S t) (U t) (Y t) (V t)) 0 := by
    exact f1.sub (((differentiableAt_const _).add sd |>.mul ((f1.mul g1).add (f2.mul g2))).add
      ((dk.mul f3).mul ((((differentiableAt_const _).add sd).div_const H).mul g3)))
  have k := flatMul dt.hasDerivAt h.1
  rw [zero_mul,add_zero] at k
  apply (mul_eq_zero.mp k).resolve_right
  apply sub_ne_zero.mpr
  rw [u0,f0]
  simpa [U,Y,V,s0,normX] using (show f 0 < total H (rad 0 y z) (normX (rad 0 y z) 0)
    (normX (rad 0 y z) y) (normZ H (rad 0 y z) z) by rw [f0];exact l).ne

lemma nullSwap {x y z a b c : ℝ} (h : Null H x y z a b c) : Null H y x z b a c := by
  unfold Null at *
  simp only [swap H (line x a _) (line y b _)] 
  exact ⟨h.2.1,h.1,h.2.2⟩

lemma axisSimple (p : 0 < H) (e : ZeroAt H 0 0 z) : Simple H 0 0 z := by
  obtain ⟨⟨a,b⟩,eq⟩ := (axis p).mp e
  have ez := e.1
  have l := axisLarge p a b eq
  have h : 1 < total H (rad 0 0 z) (normX (rad 0 0 z) 0) (normX (rad 0 0 z) 0)
      (normZ H (rad 0 0 z) z) := by simpa [rad,normX,normZ,vz] using l
  have k : 0 < rad 0 0 z := by simpa [rad] using a
  intro i j m r
  have i0 := nullX p e.2.1 k r rfl h
  have j0 := nullX p e.2.1 k (nullSwap r) rfl h
  subst i
  subst j
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨u,up,du⟩ := poleDiff p a b eq
  have zz : polar H (z^2) = 0 := by rw [inside p a b,eq,mul_zero]
  have h3 : Flat (fun t => line z m t*polar H (line z m t ^2)) := by
    simpa [Flat,F,polar,normX,normZ,rad,vz,Function.comp_def,show line 0 0 = fun _ => 0 by
      ext; simp [line]] using r.2.2
  have d : HasDerivAt (fun t => line z m t^2) (2*z*m) 0 := by simpa using (lineD z m).pow 2
  have dd : HasDerivAt (fun t => polar H (line z m t^2)) (u*(2*z*m)) 0 := by
    have dk : HasDerivAt (polar H) u (line z m 0^2) := by rw [line0];exact du
    exact dk.comp 0 d
  have t := flatActive ez (by simp [zz]) dd h3
  exact (mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left up.ne')).resolve_left
    (mul_ne_zero (by norm_num) ez)

lemma simple (p : 0 < H) {x y z : ℝ} (e : ZeroAt H x y z) : Simple H x y z := by
  rcases plane p e with i|i
  · subst x
    by_cases j : y = 0
    · subst y; exact axisSimple p e
    intro a b c h
    obtain ⟨u,v,w⟩ := simpleOff p j e.1 (swapZero e) b a c (nullSwap h)
    exact ⟨v,u,w⟩
  subst y
  by_cases j : x = 0
  · subst x; exact axisSimple p e
  exact simpleOff p j e.1 e

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

def Side (H : ℝ) := ∃ X Z : ℝ, 0 < X ∧ 0 < Z ∧ ∀ x y z : ℝ,
  ZeroAt H x y z ↔ ((x^2=X ∧ y=0) ∨ (y^2=X ∧ x=0)) ∧ z^2=Z
def Axial (H : ℝ) := ∃ Z : ℝ, 0 < Z ∧ ∀ x y z : ℝ,
  ZeroAt H x y z ↔ x=0 ∧ y=0 ∧ z^2=Z
def EmptyOff (H : ℝ) := ∀ x y z : ℝ, ¬ZeroAt H x y z

variable {H T t : ℝ}
lemma noAxis (p : 0 < H) (q : H ≤ 1) {z : ℝ} : ¬ZeroAt H 0 0 z :=
  fun e => (not_lt_of_ge q) ((testEx p).mp ⟨_,(axis p).mp e⟩)

lemma noSide (p : 0 < H) (cut : Cut T t) (q : ¬(T < H ∧ H < 1)) {x y z : ℝ}
    (e : ZeroAt H x y z) : x = 0 ∧ y = 0 := by
  have k : ∀ a : ℝ, ZeroAt H a 0 z → a = 0 := by
    intro a w
    by_contra h
    exact q ((roots p cut).mp ⟨_,_,_,(off p h w.1).mp w⟩)
  rcases plane p e with i|i
  · subst x; exact ⟨rfl,k _ (swapZero e)⟩
  subst y;exact ⟨k _ e,rfl⟩

lemma eight (p : 0 < H) (cut : Cut T t) (q : T < H ∧ H < 1) : Side H := by
  obtain ⟨s,u,v,r⟩ := (roots p cut).mpr q
  obtain ⟨X,Z,xp,zp,eq⟩ := realize p r
  refine ⟨X,Z,xp,zp,?_⟩
  intro x y z
  constructor
  · intro e
    rcases plane p e with i|i
    · subst x
      have h : y ≠ 0 := by intro k;subst y;exact noAxis p q.2.le e
      obtain ⟨l,w⟩ := (eq y z).mp ⟨swapZero e,h⟩
      exact ⟨.inr ⟨l,rfl⟩,w⟩
    subst y
    have h : x ≠ 0 := by intro k;subst x;exact noAxis p q.2.le e
    obtain ⟨l,w⟩ := (eq x z).mp ⟨e,h⟩
    exact ⟨.inl ⟨l,rfl⟩,w⟩
  rintro ⟨(⟨l,rfl⟩|⟨l,rfl⟩),w⟩
  · exact ((eq x z).mpr ⟨l,w⟩).1
  exact swapZero ((eq y z).mpr ⟨l,w⟩).1

lemma two (p : 0 < H) (cut : Cut T t) (q : 1 < H) : Axial H := by
  obtain ⟨s,⟨a,b⟩,e⟩ := (testEx p).mpr q
  refine ⟨s,a,?_⟩
  intro x y z
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := noSide p cut (fun v => (not_lt_of_ge q.le) v.2) h
    obtain ⟨⟨i,j⟩,m⟩ := (axis p).mp h
    refine ⟨rfl,rfl,?_⟩
    rcases lt_trichotomy (z^2) s with l|l|l
    · linarith [testInc p i.le b.le l]
    · exact l
    linarith [testInc p a.le j.le l]
  rintro ⟨rfl,rfl,i⟩
  apply (axis p).mpr
  rw [i]
  exact ⟨⟨a,b⟩,e⟩

theorem classification :
    ∃ T t, Cut T t ∧ ∀ H : ℝ, 0 < H →
      (H ≤ T ∨ H = 1 → EmptyOff H) ∧
      (T < H ∧ H < 1 → Side H) ∧ (1 < H → Axial H) ∧
      ∀ x y z : ℝ, ZeroAt H x y z → Simple H x y z := by
  obtain ⟨T,t,cut⟩ := cut_ex
  refine ⟨T,t,cut,?_⟩
  intro H p
  refine ⟨?_,eight p cut,two p cut,fun x y z => simple p⟩
  intro h x y z e
  obtain ⟨rfl,rfl⟩ := noSide p cut (by rcases h with i|i <;> intro l <;> linarith [l.1,l.2]) e
  exact noAxis p (by rcases h with i|i <;> linarith [cut.low]) e

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

-- Conversion to the unscaled electric field of six unit charges.
def pair (C t : ℝ) := rho (C-2*t)+rho (C+2*t)
def diff (C t : ℝ) := rho (C-2*t)-rho (C+2*t)
def rawW (h s x y z : ℝ) := pair (1+s) x+pair (1+s) y+pair (h^2+s) (h*z)
def field (h x y z : ℝ) : ℝ × ℝ × ℝ :=
  let s := rad x y z
  let W := rawW h s x y z
  (x*W-diff (1+s) x, y*W-diff (1+s) y, z*W-h*diff (h^2+s) (h*z))
def regularAt (h x y z : ℝ) :=
  let s := rad x y z
  (0 < 1+s-2*x ∧ 0 < 1+s+2*x) ∧ (0 < 1+s-2*y ∧ 0 < 1+s+2*y) ∧
    (0 < h^2+s-2*(h*z) ∧ 0 < h^2+s+2*(h*z))
def equilibrium (h x y z : ℝ) := z ≠ 0 ∧ regularAt h x y z ∧ field h x y z = 0
def scaleF (s : ℝ) := (1+s)^2*√(1+s)/6

variable {C t u h x y z : ℝ}

lemma norm_ok (a : 0 < C) (e : t^2/C^2 = u) :
    u < 1/4 ↔ 0 < C-2*t ∧ 0 < C+2*t := by
  rw [← e, div_lt_iff₀ (by positivity)]
  constructor
  · intro l
    constructor <;> nlinarith
  rintro ⟨l,r⟩
  nlinarith [mul_pos l r]

lemma pair_id (a : 0 < C) (b : u < 1/4) (e : t^2/C^2 = u) :
    pair C t = 6*rho C*f u*g u ∧ diff C t = 6*t*rho C/C*f u := by
  obtain ⟨l,r⟩ := (norm_ok a e).mp b
  let P := √(C+2*t)
  let N := √(C-2*t)
  have p : 0 < P := sqrt_pos.mpr r
  have n : 0 < N := sqrt_pos.mpr l
  have ps : P^2 = C+2*t := sq_sqrt r.le
  have ns : N^2 = C-2*t := sq_sqrt l.le
  have i := wp b
  have j := dp u
  have k := sqrt_pos.mpr a
  have m : P*N = C*w u := by
    have z : (P*N)^2=(C*w u)^2 := by
      rw [mul_pow,mul_pow,ps,ns,ws b,← e]
      field_simp;ring
    nlinarith [mul_pos p n,mul_pos a i]
  have y : P+N = 2*√C*d u := by
    have z : (P+N)^2=(2*√C*d u)^2 := by
      rw [mul_pow,mul_pow,ds u,sq_sqrt a.le]
      nlinarith
    nlinarith [mul_pos k j]
  have w1 : P-N = 2*t/(√C*d u) := by
    rw [eq_div_iff (by positivity)]
    nlinarith only [ps,ns,congrArg (fun z => (P-N)*z) y]
  have e1 : P^3+N^3 = 2*√C*d u*(2*C-C*w u) := by
    rw [← y,← m,show 2*C=P^2+N^2 by linarith]
    ring
  have e2 : P^3-N^3 = 2*t/(√C*d u)*(2*C+C*w u) := by
    rw [← w1,← m,show 2*C=P^2+N^2 by linarith]
    ring
  have en : rho (C-2*t) = 1/N^3 := by
    change 1/((C-2*t)*N) = _
    rw [← ns];ring
  have ep : rho (C+2*t) = 1/P^3 := by
    change 1/((C+2*t)*P) = _
    rw [← ps];ring
  unfold pair diff
  rw [en,ep]
  constructor
  · rw [div_add_div _ _ (by positivity) (by positivity),one_mul,mul_one,e1,mul_comm (N^3),← mul_pow,m]
    have gf : g u = d u^2*(2-w u)/(2+w u) := by
      rw [ds u]
      unfold g
      field_simp
      ring
    rw [gf]
    unfold rho f
    field_simp
    ring_nf
    simp only [sq_sqrt a.le]
    ring
  rw [div_sub_div _ _ (by positivity) (by positivity),one_mul,mul_one,e2,mul_comm (N^3),← mul_pow,m]
  unfold rho f
  field_simp
  ring

lemma radnon (x y z : ℝ) : 0 ≤ rad x y z := by unfold rad; positivity

lemma valid (p : 0 < h) : regularAt h x y z ↔ Ordinary (h^2) x y z := by
  have s := radnon x y z
  have a : 0 < 1+rad x y z := by positivity
  have b : 0 < h^2+rad x y z := by positivity
  exact and_congr (norm_ok (t:=x) a rfl).symm (and_congr (norm_ok (t:=y) a rfl).symm
    (norm_ok (t:=h*z) (u:=normZ (h^2) (rad x y z) z) b (by unfold normZ;ring)).symm)

lemma convertW {s : ℝ} (p : 0 < h) (r : 0 ≤ s)
    (i : normX s x < 1/4) (j : normX s y < 1/4) (k : normZ (h^2) s z < 1/4) :
    scaleF s * rawW h s x y z = total (h^2) s (normX s x) (normX s y) (normZ (h^2) s z) ∧
    scaleF s * diff (1+s) x = x*f (normX s x) ∧
    scaleF s * diff (1+s) y = y*f (normX s y) ∧
    scaleF s * (h*diff (h^2+s) (h*z)) = z*(K (h^2) s*f (normZ (h^2) s z)) := by
  have a : 0 < 1+s := by positivity
  have b : 0 < h^2+s := by positivity
  obtain ⟨l,l'⟩ := pair_id (t:=x) a i rfl
  obtain ⟨m,m'⟩ := pair_id (t:=y) a j rfl
  obtain ⟨n,n'⟩ := pair_id (t:=h*z) b k (by unfold normZ;ring)
  unfold rawW total scaleF K
  rw [l,m,n,l',m',n']
  unfold rho
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

lemma field_eq (p : 0 < h) (o : regularAt h x y z) :
    F (h^2) x y z = (-scaleF (rad x y z)) • field h x y z := by
  obtain ⟨i,j,k⟩ := (valid p).mp o
  obtain ⟨w,l,m,n⟩ := convertW p (radnon x y z) i j k
  simp only [F,field,Prod.smul_mk,smul_eq_mul,← w,Prod.mk.injEq]
  exact ⟨by linarith only [l],by linarith only [m],by linarith only [n]⟩

lemma actual (p : 0 < h) : equilibrium h x y z ↔ ZeroAt (h^2) x y z := by
  have s := radnon x y z
  have a : 0 < scaleF (rad x y z) := by unfold scaleF; positivity
  constructor
  · rintro ⟨e,o,w⟩
    exact ⟨e,(valid p).mp o,by rw [field_eq p o,w,smul_zero]⟩
  rintro ⟨e,o,w⟩
  have b := (valid p).mpr o
  rw [field_eq p b] at w
  exact ⟨e,b,(smul_eq_zero.mp w).resolve_left (neg_ne_zero.mpr a.ne')⟩

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

def singularDirection (h x y z a b c : ℝ) :=
  let L := fun t => field h (line x a t) (line y b t) (line z c t)
  Flat (fun t => (L t).1) ∧ Flat (fun t => (L t).2.1) ∧ Flat (fun t => (L t).2.2)

variable {h x y z : ℝ}

lemma transfer (p : 0 < h) (e : equilibrium h x y z) {a b c : ℝ}
    (k : singularDirection h x y z a b c) : a = 0 ∧ b = 0 ∧ c = 0 := by
  apply simple (pow_pos p 2) ((actual p).mp e)
  let X := line x a
  let Y := line y b
  let Z := line z c
  let S := fun t => rad (X t) (Y t) (Z t)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), regularAt h (X t) (Y t) (Z t) := by
    have k0 {f : ℝ → ℝ} (w : Continuous f) (i : 0 < f 0) :
        ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t := w.continuousAt.eventually (Ioi_mem_nhds i)
    obtain ⟨⟨i,j⟩,⟨l,m⟩,r,u⟩ := e.2.1
    unfold regularAt
    simp only [Filter.eventually_and]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> apply k0
    all_goals first | (unfold X Y Z rad line; fun_prop) | (simp only [X,Y,Z,line0]; assumption)
  have i : DifferentiableAt ℝ (fun t => -scaleF (S t)) 0 := by
    have v := radnon x y z
    have sp : 0 ≤ S 0 := radnon _ _ _
    have sd : DifferentiableAt ℝ S 0 := by unfold S X Y Z rad line; fun_prop
    have l := sd.hasDerivAt.const_add 1
    exact (((l.pow 2).mul (l.sqrt (by positivity))).div_const 6).neg.differentiableAt
  let W := fun t => field h (X t) (Y t) (Z t)
  have w : W 0 = (0,0,0) := by
    simpa [W,X,Y,Z] using (show field h x y z = (0,0,0) from e.2.2)
  have l {f g : ℝ → ℝ} (u : Flat f) (v : f 0 = 0)
      (r : ∀ᶠ t in 𝓝 (0:ℝ), g t = -scaleF (S t)*f t) : Flat g := by
    have y := (i.hasDerivAt.mul u).congr_of_eventuallyEq
      (show g =ᶠ[𝓝 (0:ℝ)] fun t => -scaleF (S t)*f t from r)
    simpa [Flat,v] using y
  exact ⟨l k.1 (congrArg Prod.fst w) (ev.mono fun _ o => congrArg Prod.fst (field_eq p o)),
    l k.2.1 (congrArg (fun t => t.2.1) w)
      (ev.mono fun _ o => congrArg (fun t => t.2.1) (field_eq p o)),
    l k.2.2 (congrArg (fun t => t.2.2) w)
      (ev.mono fun _ o => congrArg (fun t => t.2.2) (field_eq p o))⟩

-- The complete off-equator classification for the physical field.
theorem bipyramid :
    ∃ T t, Cut T t ∧ (∀ T' t', Cut T' t' → T' = T ∧ t' = t) ∧
    ∀ h : ℝ, 0 < h →
      ((h^2 ≤ T ∨ h^2 = 1) → ∀ x y z, ¬equilibrium h x y z) ∧
      (T < h^2 ∧ h^2 < 1 → ∃ X Z : ℝ, 0 < X ∧ 0 < Z ∧ ∀ x y z,
        equilibrium h x y z ↔ ((x^2=X ∧ y=0) ∨ (y^2=X ∧ x=0)) ∧ z^2=Z) ∧
      (1 < h^2 → ∃ Z : ℝ, 0 < Z ∧ ∀ x y z, equilibrium h x y z ↔
        x=0 ∧ y=0 ∧ z^2=Z) ∧
      ∀ x y z a b c, equilibrium h x y z → singularDirection h x y z a b c →
        a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨T,t,cut,k⟩ := classification
  refine ⟨T,t,cut,?_,?_⟩
  · intro U u y
    have e : u = t := by
      rcases lt_trichotomy u t with i|i|i
      · linarith [uniqueTest y.tp.le (show t < 1 by linarith [cut.tb]) i,y.zero,cut.zero]
      · exact i
      linarith [uniqueTest cut.tp.le (show u < 1 by linarith [y.tb]) i,y.zero,cut.zero]
    subst u
    refine ⟨?_,rfl⟩
    have a := cut.tp
    have b := cut.pos
    have c := y.pos
    rcases lt_trichotomy U T with i|i|i
    · linarith [rhodec (by positivity : 0 < U+t) (by linarith : U+t < T+t),y.eq,cut.eq]
    · exact i
    linarith [rhodec (by positivity : 0 < T+t) (by linarith : T+t < U+t),y.eq,cut.eq]
  intro h p
  obtain ⟨l,m,n,_⟩ := k (h^2) (pow_pos p 2)
  refine ⟨fun a x y z e => l a x y z ((actual p).mp e),?_,?_,
    fun _ _ _ _ _ _ e r => transfer p e r⟩
  · intro a
    obtain ⟨X,Z,i,j,w⟩ := m a
    exact ⟨X,Z,i,j,fun x y z => (actual p).trans (w x y z)⟩
  intro a
  obtain ⟨Z,i,w⟩ := n a
  exact ⟨Z,i,fun x y z => (actual p).trans (w x y z)⟩

end Bip
end

noncomputable section
open Set Real Filter Topology
namespace Bip
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

variable {H t h x : ℝ}

lemma rhoD {a : ℝ} (p : 0 < a) : HasDerivAt rho (-3*rho a/(2*a)) a := by
  have l := hasDerivAt_id' a
  convert (hasDerivAt_const a (1:ℝ)).div (l.mul (l.sqrt p.ne')) (by positivity) using 1
  unfold rho
  have e : 1*√a+a*(1/(2*√a)) = 3/2*√a := by
    field_simp
    nlinarith [Real.sq_sqrt p.le]
  rw [e]
  field_simp
  ring

lemma equatorFlat (h x : ℝ) (p : 0 < h) (o : regularAt h x 0 0)
    (w : rawW h (x^2) x 0 0 = 6*J (h^2) (x^2)) :
    singularDirection h x 0 0 0 0 1 := by
  let S := fun z : ℝ => x^2+z^2
  have sd : HasDerivAt S 0 0 := by simpa [S] using
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_add (x^2))
  have ha := sd.const_add 1
  have hb := sd.const_add (h^2)
  have e : 0 < 1+S 0-2*x ∧ 0 < 1+S 0+2*x := by simpa [rad,S] using o.1
  have f : 0 < 1+S 0 := by unfold S; positivity
  have g : 0 < h^2+S 0 := by unfold S; positivity
  have l := (rhoD e.1).comp 0 (ha.sub_const (2*x))
  have r := (rhoD e.2).comp 0 (ha.add_const (2*x))
  have m := (rhoD f).comp 0 ha
  have a := (hasDerivAt_id' (0:ℝ)).const_mul h |>.const_mul 2
  have il := (rhoD (show 0 < h^2+S 0-2*(h*0) by simpa using g)).comp 0 (hb.sub a)
  have ir := (rhoD (show 0 < h^2+S 0+2*(h*0) by simpa using g)).comp 0 (hb.add a)
  have k : HasDerivAt (fun z => rawW h (S z) x 0 z) 0 0 := by
    convert (((l.add r).add (m.add m)).add (il.add ir)) using 1
    · simp [rawW,pair,Function.comp_def]
    simp

  have d : HasDerivAt (fun z => diff (1+S z) x) 0 0 := by
    simpa [diff,Function.comp_def] using l.sub r
  have b : HasDerivAt (fun z => z*rawW h (S z) x 0 z-h*diff (h^2+S z) (h*z)) 0 0 := by
    convert ((hasDerivAt_id' 0).mul k).sub ((il.sub ir).const_mul h) using 1
    have s0 : S 0 = x^2 := by simp [S]
    simp only [s0,w,mul_zero,one_mul,mul_one,zero_sub,sub_zero,add_zero]
    unfold J
    field_simp
    ring
  have l1 : HasDerivAt (fun z => x*rawW h (S z) x 0 z-diff (1+S z) x) 0 0 := by
    simpa using (k.const_mul x).sub d
  have y0 : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const _ _
  simpa only [singularDirection,Flat,line,field,diff,rad,S,mul_zero,zero_mul,
    zero_pow (by decide : 2 ≠ 0),zero_add,add_zero,mul_one,sub_zero,sub_self]
      using And.intro l1 (And.intro y0 b)

lemma cutPJ (c : Cut H t) : P t = J H t := by
  have a := c.tp
  have p := c.pos
  have w := Nformula a.le (show t < 1 by linarith [c.tb])
  rw [c.zero,c.eq,powrho (by positivity)] at w
  unfold J
  rw [show H/(H+t)*rho (H+t) = rho (H+t)-t*(rho (H+t)/(H+t)) by field_simp;ring]
  linarith

theorem boundary (p : 0 < h) (c : Cut (h^2) (x^2)) :
    regularAt h x 0 0 ∧ field h x 0 0 = 0 ∧ singularDirection h x 0 0 0 0 1 := by
  have hp := c.pos
  have a := c.tp
  have b : x^2 < 1 := by linarith [c.tb]
  have e := cutPJ c
  have m := Rstart hp a b e
  have pr : 0 < 3*P (x^2) := by
    unfold P
    exact mul_pos (by norm_num) (div_pos (by positivity) (pow_pos (by linarith) _))
  have k : R (h^2) (x^2) (U0 (x^2)) 0 = 1 := by
    rw [c.eq,sub_self] at m
    exact (sub_eq_zero.mp ((mul_eq_zero.mp m).resolve_left pr.ne')).symm
  have i := U0lt a b
  have eq : K (h^2) (x^2) = f (U0 (x^2)) := by rw [KJ hp a,fU a b,e]
  have wt : total (h^2) (x^2) (U0 (x^2)) 0 0 = K (h^2) (x^2) := by
    rw [total₂ _ _ _ _ i,f0,mul_one,← eq,k]
    ring
  have o : regularAt h x 0 0 := by
    apply (valid p).mpr
    simpa [Ordinary,rad,normX,normZ,U0,show (0:ℝ)<1/4 by norm_num] using i
  have w := (convertW (x:=x) (y:=0) (z:=0) p a.le i (by simp [normX])
    (by simp [normZ])).1
  have w' : scaleF (x^2)*rawW h (x^2) x 0 0 = K (h^2) (x^2) := by
    rw [w,show normX (x^2) 0 = 0 by simp [normX],
      show normZ (h^2) (x^2) 0 = 0 by simp [normZ]]
    exact wt
  have r : 0 < scaleF (x^2) := by unfold scaleF; positivity
  refine ⟨o,?_,equatorFlat h x p o ?_⟩
  · have z : F (h^2) x 0 0 = 0 := by
      have y : normX (x^2) x = U0 (x^2) := rfl
      simp only [F,rad,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,
        y,show normX (x^2) 0 = 0 by simp [normX],
        show normZ (h^2) (x^2) 0 = 0 by simp [normZ],wt,← eq,sub_self,mul_zero,zero_mul]
      rfl
    rw [field_eq p o,show rad x 0 0 = x^2 by simp [rad]] at z
    exact (smul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr r.ne')
  apply mul_left_cancel₀ r.ne'
  rw [w',KJ hp a]
  unfold scaleF
  ring

theorem center : regularAt 1 0 0 0 ∧ field 1 0 0 0 = 0 ∧
    singularDirection 1 0 0 0 0 0 1 := by
  have o : regularAt 1 0 0 0 := by norm_num [regularAt,rad]
  exact ⟨o,by simp [field,diff],equatorFlat 1 0 (by norm_num) o
    (by norm_num [rawW,pair,J])⟩

#print axioms bipyramid
#print axioms boundary
#print axioms center

end Bip
end
