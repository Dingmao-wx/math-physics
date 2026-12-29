import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-!
# Four inverse-square sources at a regular tetrahedron

The main theorem is `Tetra.classification`. The chart is the affine hyperplane
of coordinate sum one. See `Critical` for the potential and domain and
`Diagram` for the counts, including the four exceptional levels.
-/
noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

def g (r : ℝ) := r^3 + r^2 + 2*r - 1
def D (r : ℝ) := (1-r)^2 + 4*g r
def S (r : ℝ) := (r-1 + Real.sqrt (D r))/2
def u (r : ℝ) := r*(r+1)
def v (r : ℝ) := u r + 1 - S r
def F (s : ℝ) := 36*s/(s^2+2*s+3)^2
def G (r : ℝ) := S r * (v r / u r)^2
def P (r : ℝ) := r^6+3*r^5-2*r^3-9*r^2+r+2
def J (s : ℝ) := 3-2*s-3*s^2
def f (r s : ℝ) := s^2+(1-r)*s-g r

lemma gm : StrictMono g := by
  intro x y h
  unfold g
  have m : 0 < y^2+y*x+x^2+y+x+2 := by
    nlinarith [sq_nonneg (y+x+1), sq_nonneg y, sq_nonneg x]
  linarith [mul_pos (sub_pos.mpr h) m]

lemma posD {r : ℝ} (h : 0 < g r) : 0 < D r := by unfold D; positivity
lemma root {r : ℝ} (h : 0 ≤ D r) : f r (S r) = 0 := by
  unfold f S
  have e := Real.sq_sqrt h
  unfold D at *
  linarith
lemma Spos {r : ℝ} (h : 0 < g r) : 0 < S r := by
  have e := Real.sq_sqrt (posD h).le
  have a := Real.sqrt_nonneg (D r)
  unfold S
  unfold D at *
  nlinarith
lemma selectS {r s : ℝ} (hs : 0 < s) (he : f r s = 0) :
    0 < g r ∧ s = S r := by
  unfold f at he
  have hg : 0 < g r := by
    by_cases h : r ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) hs.le]
    · exact lt_trans (by norm_num [g] : 0 < g 1) (gm (lt_of_not_ge h))
  have hp := Spos hg
  have hh := root (posD hg).le
  unfold f at hh
  have hz : 0 < s + 1 - r := by nlinarith
  refine ⟨hg, ?_⟩
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (s-S r)*(s+1-r+S r) = 0 by linarith)).resolve_right
    (by linarith)

lemma vpos {r : ℝ} (hr : 0 < r) (hg : 0 < g r) : 0 < v r := by
  have e := root (posD hg).le
  unfold f g at e
  have hp := Spos hg
  have m : v r * (r^2+2+S r) = r^4+2*r^2+3 := by unfold v u; linarith
  exact pos_of_mul_pos_left (by rw [m]; positivity : 0 < v r * (r^2+2+S r)) (by positivity)

lemma dF {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt F (36*J s/(s^2+2*s+3)^3) s := by
  have h := hasDerivAt_id' s
  have b := ((h.pow 2).add ((h.const_mul 2))).add_const 3
  unfold F J
  convert (h.const_mul 36).div (b.pow 2) (by dsimp; positivity) using 1
  dsimp
  field_simp
  ring

lemma dS {r : ℝ} (hg : 0 < g r) :
    HasDerivAt S ((S r+3*r^2+2*r+2)/Real.sqrt (D r)) r := by
  have h := hasDerivAt_id' r
  have dg := (((h.pow 3).add (h.pow 2)).add (h.const_mul 2)).sub_const 1
  have dd := (((h.const_sub 1).pow 2).add (dg.const_mul 4)).sqrt (posD hg).ne'
  have hp := Real.sqrt_pos.2 (posD hg)
  unfold S
  convert ((h.sub_const 1).add dd).div_const 2 using 1
  dsimp [D,g] at *
  field_simp
  ring

lemma identity (r s : ℝ) :
    (s+3*r^2+2*r+2)*u r*(u r+1-3*s)+2*s*(s-1)*(2*r+1)*(2*s+1-r)
    - 3*P r = (4*(2*r+1)*s-3*u r+2*(2*r+1)*(r-3))*f r s := by
  unfold P f g u
  ring

lemma dG {r : ℝ} (hr : 0 < r) (hg : 0 < g r) :
    HasDerivAt G (v r * (3*P r) / (u r^3 * Real.sqrt (D r))) r := by
  have h := hasDerivAt_id' r
  have du : HasDerivAt u (2*r+1) r := by
    unfold u
    convert h.mul (h.add_const 1) using 1
    dsimp
    ring
  have ds := dS hg
  have dv := (du.add_const 1).sub ds
  have hu : 0 < u r := by unfold u; positivity
  have hd := Real.sqrt_pos.2 (posD hg)
  have eq := identity r (S r)
  rw [root (posD hg).le, mul_zero, sub_eq_zero] at eq
  have dt : 2*S r+1-r = Real.sqrt (D r) := by unfold S; ring
  rw [dt] at eq
  unfold G v
  convert ds.mul ((dv.div du hu.ne').pow 2) using 1
  dsimp
  rw [← eq]
  field_simp
  ring

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

lemma jdown : StrictAntiOn J (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  unfold J
  nlinarith

lemma pdown : StrictAntiOn P (Icc (1/3) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold P; fun_prop)
  intro r hr
  rw [interior_Icc] at hr
  obtain ⟨hl,hu⟩ := hr
  have h := hasDerivAt_id' r
  have d : HasDerivAt P (6*r^5+15*r^4-6*r^2-18*r+1) r := by
    unfold P
    convert ((((((h.pow 6).add ((h.pow 5).const_mul 3)).sub
      ((h.pow 3).const_mul 2)).sub ((h.pow 2).const_mul 9)).add h).add_const 2) using 1
    dsimp
    ring
  rw [d.deriv]
  have a : 0 < r := by linarith
  have t : r^2 < r := by nlinarith
  have l : r^4 < r^2 := by nlinarith [show r^4 = (r^2)^2 by ring]
  have k : r^5 < r^4 := by nlinarith [mul_lt_mul_of_pos_right hu (show 0 < r^4 by positivity)]
  linarith

def W (r : ℝ) := P r/r^2
lemma wup : StrictMonoOn W (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro r hr
    change 1 ≤ r at hr
    have a : 0 < r := by linarith
    exact (show ContinuousAt W r by unfold W P; fun_prop (disch := positivity)).continuousWithinAt
  intro r hr
  rw [interior_Ici] at hr
  change 1 < r at hr
  have a : 0 < r := by linarith
  have h := hasDerivAt_id' r
  have d : HasDerivAt W ((4*r^6+9*r^5-2*r^3-r-4)/r^3) r := by
    unfold W P
    convert (((((((h.pow 6).add ((h.pow 5).const_mul 3)).sub
      ((h.pow 3).const_mul 2)).sub ((h.pow 2).const_mul 9)).add h).add_const 2).div
      (h.pow 2) (by dsimp; positivity)) using 1
    dsimp
    field_simp
    ring
  rw [d.deriv]
  apply div_pos _ (by positivity)
  have s : r < r^3 := by nlinarith [mul_lt_mul_of_pos_right (show 1 < r^2 by nlinarith) a]
  have t : r^3 < r^5 := by nlinarith [mul_lt_mul_of_pos_right (show 1 < r^2 by nlinarith) (show 0 < r^3 by positivity)]
  linarith [show 0 < r^6 by positivity]

structure Marks (z a b c : ℝ) : Prop where
  zl : 1/3 < z
  zh : z < 2/5
  gz : g z = 0
  al : 0 < a
  ah : a < 1
  ja : J a = 0
  bl : 1/2 < b
  bh : b < 1
  pb : P b = 0
  cl : 1 < c
  ch : c < 2
  pc : P c = 0

theorem marks : ∃ z a b c, Marks z a b c := by
  obtain ⟨z,⟨zl,zh⟩,gz⟩ := intermediate_value_Icc (show (1:ℝ)/3 ≤ 2/5 by norm_num)
    (show ContinuousOn g _ by unfold g; fun_prop) (show 0 ∈ Icc (g (1/3)) (g (2/5)) by norm_num [g])
  obtain ⟨a,⟨al,ah⟩,ja⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn J _ by unfold J; fun_prop) (show 0 ∈ Icc (J 1) (J 0) by norm_num [J])
  obtain ⟨b,⟨bl,bh⟩,pb⟩ := intermediate_value_Icc' (show (1:ℝ)/2 ≤ 1 by norm_num)
    (show ContinuousOn P _ by unfold P; fun_prop) (show 0 ∈ Icc (P 1) (P (1/2)) by norm_num [P])
  obtain ⟨c,⟨cl,ch⟩,pc⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn P _ by unfold P; fun_prop) (show 0 ∈ Icc (P 1) (P 2) by norm_num [P])
  refine ⟨z,a,b,c,lt_of_le_of_ne zl ?_,lt_of_le_of_ne zh ?_,gz,
    lt_of_le_of_ne al ?_,lt_of_le_of_ne ah ?_,ja,lt_of_le_of_ne bl ?_,lt_of_le_of_ne bh ?_,pb,
    lt_of_le_of_ne cl ?_,lt_of_le_of_ne ch ?_,pc⟩ <;>
    intro he <;> subst_vars <;> norm_num [g,J,P] at *

variable {z a b c : ℝ}

lemma Marks.p1 (m : Marks z a b c) {r : ℝ} (h : z < r) (k : r < b) : 0 < P r := by
  rw [← m.pb]
  exact pdown ⟨by linarith [m.zl],by linarith [m.bh]⟩ ⟨by linarith [m.zl],m.bh.le⟩ k

lemma Marks.p2 (m : Marks z a b c) {r : ℝ} (h : b < r) (k : r < c) : P r < 0 := by
  rcases le_total r 1 with t|t
  · rw [← m.pb]
    exact pdown ⟨by linarith [m.bl],m.bh.le⟩ ⟨by linarith [m.bl],t⟩ h
  · have d := wup t m.cl.le k
    unfold W at d
    rw [m.pc,zero_div] at d
    have e := (div_lt_iff₀ (show 0 < r^2 by nlinarith)).mp d
    simpa using e

lemma Marks.p3 (m : Marks z a b c) {r : ℝ} (h : c < r) : 0 < P r := by
  have d := wup m.cl.le (m.cl.trans h).le h
  unfold W at d
  rw [m.pc,zero_div] at d
  exact (div_pos_iff_of_pos_right (by nlinarith [m.cl] : 0 < r^2)).mp d

lemma contF : ContinuousOn F (Ici 0) := fun _ h => (dF h).continuousAt.continuousWithinAt
lemma contG : ContinuousOn G (Ioi 0) := by
  intro x hx
  change 0 < x at hx
  exact (show ContinuousAt G x by unfold G v u S D g; fun_prop (disch := positivity)).continuousWithinAt

lemma Marks.fa (m : Marks z a b c) : StrictMonoOn F (Icc 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (contF.mono Icc_subset_Ici_self)
  intro r hr
  rw [interior_Icc] at hr
  obtain ⟨l,h⟩ := hr
  have jp := jdown l.le m.al.le h
  rw [m.ja] at jp
  rw [(dF l.le).deriv]
  positivity

lemma Marks.fb (m : Marks z a b c) : StrictAntiOn F (Ici a) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (contF.mono (Ici_subset_Ici.mpr m.al.le))
  intro r hr
  rw [interior_Ici] at hr
  change a < r at hr
  have t := m.al.trans hr
  have jp := jdown m.al.le t.le hr
  rw [m.ja] at jp
  rw [(dF t.le).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) jp) (by positivity)

lemma Marks.zp (m : Marks z a b c) : 0 < z := by linarith [m.zl]
lemma Marks.gzp (m : Marks z a b c) {r : ℝ} (h : z < r) : 0 < g r := by
  rw [← m.gz]; exact gm h
lemma gp {r : ℝ} (hr : 0 < r) (hg : 0 < g r) (p : 0 < P r) : 0 < deriv G r := by
  rw [(dG hr hg).deriv]
  have := vpos hr hg
  have := posD hg
  have hu : 0 < u r := by unfold u; positivity
  positivity
lemma Marks.gb (m : Marks z a b c) : StrictMonoOn G (Icc z b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (contG.mono (fun _ h => m.zp.trans_le h.1))
  intro r hr
  rw [interior_Icc] at hr
  exact gp (m.zp.trans hr.1) (m.gzp hr.1) (m.p1 hr.1 hr.2)
lemma Marks.zb (m : Marks z a b c) : z < b := by linarith [m.zh,m.bl]
lemma Marks.gc (m : Marks z a b c) : StrictAntiOn G (Icc b c) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (contG.mono (fun _ h => (m.zp.trans m.zb).trans_le h.1))
  intro r hr
  rw [interior_Icc] at hr
  have rg := m.gzp (m.zb.trans hr.1)
  have rp := m.zp.trans (m.zb.trans hr.1)
  have hu : 0 < u r := by unfold u; positivity
  have := posD rg
  rw [(dG rp rg).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (vpos rp rg)
    (mul_neg_of_pos_of_neg (by norm_num) (m.p2 hr.1 hr.2))) (by positivity)
lemma Marks.gd (m : Marks z a b c) : StrictMonoOn G (Ici c) := by
  have t := m.zb.trans (m.bh.trans m.cl)
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (contG.mono (fun _ h => (m.zp.trans t).trans_le h))
  intro r hr
  change r ∈ interior (Ici c) at hr
  rw [interior_Ici] at hr
  exact gp (m.zp.trans (t.trans hr)) (m.gzp (t.trans hr)) (m.p3 hr)

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

variable {z a b c : ℝ}
lemma Marks.start (m : Marks z a b c) : G z = 0 := by
  have h : S z = 0 := by
    unfold S D
    rw [m.gz, mul_zero,add_zero, Real.sqrt_sq (by linarith [m.zh])]
    ring
  unfold G
  rw [h,zero_mul]

lemma junction : S 1 = Real.sqrt 3 ∧ G 1 = F (S 1) ∧ G 1 < 1 := by
  have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)
  have h := (selectS (r:=1) hp (by unfold f g; linarith)).2.symm
  refine ⟨h, ?_, ?_⟩
  · unfold F G v u
    rw [h,t]
    have eq : (1*(1+1)+1-Real.sqrt 3)/(1*(1+1)) = 6/(3+2*Real.sqrt 3+3) := by
      field_simp
      linarith
    rw [eq,div_pow]
    ring
  · unfold G v u
    rw [h]
    nlinarith [congrArg (fun x : ℝ => x*Real.sqrt 3) t, show Real.sqrt 3 < 7/4 by nlinarith]

lemma topG : 6/5 < G (1/2) := by
  have hg : 0 < g (1/2) := by norm_num [g]
  have e := root (posD hg).le
  unfold f g at e
  have hp := Spos hg
  have hl : 2/5 < S (1/2) := by nlinarith
  have hh : S (1/2) < 21/50 := by nlinarith
  have hv : 133/75 < v (1/2) / u (1/2) := by unfold v u; norm_num; linarith
  have hw : (133/75:ℝ)^2 < (v (1/2) / u (1/2))^2 := by nlinarith
  unfold G
  exact lt_trans (by norm_num : (6:ℝ)/5 < 2/5 * (133/75)^2)
    (mul_lt_mul hl hw.le (by norm_num) hp.le)

lemma Marks.order (m : Marks z a b c) :
    0 < G c ∧ G c < G 1 ∧ G 1 < F a ∧ F a < G b := by
  have cp := m.zp.trans (m.zb.trans (m.bh.trans m.cl))
  have hg := m.gzp (m.zb.trans (m.bh.trans m.cl))
  have ap := m.al
  have t : F a < 6/5 := by
    unfold F
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (a-9/10),show 0 < a^4 by positivity,show 0 < a^3 by positivity]
  have w : F 1 < F a := m.fb (left_mem_Ici) m.ah.le m.ah
  have y : F 1 = 1 := by norm_num [F]
  refine ⟨?_, m.gc ⟨m.bh.le,m.cl.le⟩ ⟨m.bh.le.trans m.cl.le,le_rfl⟩ m.cl,
    by linarith [junction.2.2], t.trans (topG.trans (m.gb ⟨by linarith [m.zh],m.bl.le⟩
      ⟨m.zb.le,le_rfl⟩ m.bl))⟩
  have sp := Spos hg
  have vp := vpos cp hg
  unfold G
  have : 0 < u c := by unfold u; positivity
  positivity

lemma Ftail {q a : ℝ} (hq : 0 < q) : ∃ x, a < x ∧ F x < q := by
  obtain ⟨x,hx⟩ := exists_gt (max a (max 1 (36/q)))
  simp only [max_lt_iff] at hx
  have xp : 0 < x := by linarith [hx.2.1]
  have h : 36 < x*q := (div_lt_iff₀ hq).mp hx.2.2
  refine ⟨x,hx.1,?_⟩
  unfold F
  apply (div_lt_iff₀ (by positivity)).2
  have b : x^2 < (x^2+2*x+3)^2 := by nlinarith [sq_nonneg (x^2+2*x+3-x)]
  nlinarith [mul_lt_mul_of_pos_left b hq, mul_lt_mul_of_pos_left h xp]

lemma Gtail (q c : ℝ) : ∃ x, c < x ∧ q < G x := by
  obtain ⟨x,hx⟩ := exists_gt (max c (max 8 (16*q)))
  simp only [max_lt_iff] at hx
  have a := hx.2.1
  have xp : 0 < x := by linarith
  have hg := lt_trans (by norm_num [g] : 0 < g 8) (gm a)
  have e := root (posD hg).le
  have sp := Spos hg
  unfold f g at e
  have l : x < S x := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h sp.le,show 0 < x^3 by positivity]
  have k : 2*S x < x^2 := by
    by_contra! h
    have i : x^2 ≤ 2*S x := h
    have j : 8*x^3 < x^4 := by nlinarith [mul_lt_mul_of_pos_right a (show 0 < x^3 by positivity)]
    have w : 4*x < S x := by nlinarith
    have y : x^4 ≤ 4*(S x)^2 := by nlinarith [mul_self_le_mul_self (sq_nonneg x) i]
    nlinarith [mul_lt_mul_of_pos_right w sp, mul_lt_mul_of_pos_right a (sq_pos_of_pos xp)]
  have up : 0 < u x := by unfold u; positivity
  have b : 1/2 < v x/u x := by
    apply (lt_div_iff₀ up).2
    unfold v u
    linarith
  have d : 1/4 < (v x/u x)^2 := by nlinarith
  refine ⟨x,hx.1,?_⟩
  unfold G
  linarith [mul_lt_mul_of_pos_left d sp,hx.2.2]

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

abbrev Pt := ℝ × ℝ × ℝ × ℝ
def B (x y z t : ℝ) := 1+x^2+y^2+z^2+t^2
def energy (q x y z t : ℝ) :=
  let w := B x y z t
  1/(w-2*x)+1/(w-2*y)+1/(w-2*z)+q/(w-2*t)
def plane (x y z t : ℝ) := x+y+z+t = 1
def regular (w x y z t : ℝ) :=
  0 < w-2*x ∧ 0 < w-2*y ∧ 0 < w-2*z ∧ 0 < w-2*t
/-- Stationarity in every direction tangent to the affine hyperplane. -/
def Critical (q : ℝ) (p : Pt) :=
  let (x,y,z,t) := p
  plane x y z t ∧ regular (B x y z t) x y z t ∧
    ∀ i j k l : ℝ, i+j+k+l = 0 →
      HasDerivAt (fun h : ℝ => energy q (x+h*i) (y+h*j) (z+h*k) (t+h*l)) 0 0

def L (w x : ℝ) := x*(w-2*x)^2
def Bal (q x y z t : ℝ) :=
  let w := B x y z t
  plane x y z t ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
    L w x = L w y ∧ L w x = L w z ∧ L w t = q*L w x

lemma lineD {q x y z t : ℝ} (h : regular (B x y z t) x y z t) (i j k l : ℝ) :
    let w := B x y z t
    let a := 1/(w-2*x)^2
    let b := 1/(w-2*y)^2
    let c := 1/(w-2*z)^2
    let d := q/(w-2*t)^2
    HasDerivAt (fun h : ℝ => energy q (x+h*i) (y+h*j) (z+h*k) (t+h*l))
      (2*(a*i+b*j+c*k+d*l-(a+b+c+d)*(x*i+y*j+z*k+t*l))) 0 := by
  obtain ⟨hx,hy,hz,ht⟩ := h
  have e (u v : ℝ) : HasDerivAt (fun h : ℝ => u+h*v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add u)
  have de : HasDerivAt (fun h : ℝ => B (x+h*i) (y+h*j) (z+h*k) (t+h*l))
      (2*(x*i+y*j+z*k+t*l)) 0 := by
    unfold B
    convert (((((e x i).pow 2).const_add 1).add ((e y j).pow 2)).add
      ((e z k).pow 2)).add ((e t l).pow 2) using 1
    simp
    ring
  have de' (u v w : ℝ) (hu : 0 < B x y z t-2*u) :
      HasDerivAt (fun h : ℝ => w/(B (x+h*i) (y+h*j) (z+h*k) (t+h*l) - 2*(u+h*v)))
      (w/(B x y z t-2*u)^2 * (2*v-2*(x*i+y*j+z*k+t*l))) 0 := by
    convert (hasDerivAt_const (0:ℝ) w).div (de.sub ((e u v).const_mul 2))
      (by simpa using hu.ne') using 1
    simp
    ring
  dsimp only [energy]
  convert (((de' x i 1 hx).add (de' y j 1 hy)).add (de' z k 1 hz)).add
    (de' t l q ht) using 1
  ring

lemma tangent {a b c d x y z t : ℝ} (hp : plane x y z t) :
    (∀ i j k l : ℝ, i+j+k+l = 0 →
       2*(a*i+b*j+c*k+d*l-(a+b+c+d)*(x*i+y*j+z*k+t*l)) = 0) ↔
    x*(a+b+c+d) = a ∧ y*(a+b+c+d) = b ∧ z*(a+b+c+d) = c ∧ t*(a+b+c+d) = d := by
  constructor
  · intro h
    have i := h 1 0 0 (-1) (by norm_num)
    have j := h 0 1 0 (-1) (by norm_num)
    have k := h 0 0 1 (-1) (by norm_num)
    unfold plane at hp
    have p := congrArg (fun u => u*(a+b+c+d)) hp
    dsimp at p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨e,f,g,h⟩ i j k l _
    linear_combination -2*i*e - 2*j*f - 2*k*g - 2*l*h

lemma positiveReg {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
    regular (B x y z t) x y z t := by
  unfold regular B
  have a := sq_pos_of_pos hx
  have b := sq_pos_of_pos hy
  have c := sq_pos_of_pos hz
  have d := sq_pos_of_pos ht
  exact ⟨by nlinarith [sq_nonneg (1-x)], by nlinarith [sq_nonneg (1-y)],
    by nlinarith [sq_nonneg (1-z)], by nlinarith [sq_nonneg (1-t)]⟩

lemma equilibrate {q x y z t w : ℝ} (hq : 0 < q) (hp : plane x y z t)
    (hr : regular w x y z t) :
    let a := 1/(w-2*x)^2
    let b := 1/(w-2*y)^2
    let c := 1/(w-2*z)^2
    let d := q/(w-2*t)^2
    (x*(a+b+c+d) = a ∧ y*(a+b+c+d) = b ∧ z*(a+b+c+d) = c ∧ t*(a+b+c+d) = d) ↔
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
    L w x = L w y ∧ L w x = L w z ∧ L w t = q*L w x := by
  obtain ⟨hx,hy,hz,ht⟩ := hr
  intro a b c d
  have pa : 0 < a := by unfold a; positivity
  have pb : 0 < b := by unfold b; positivity
  have pc : 0 < c := by unfold c; positivity
  have pd : 0 < d := by unfold d; positivity
  let K := a+b+c+d
  have pk : 0 < K := by unfold K; positivity
  have ea : L w x*a = x := by unfold L a; field_simp
  have eb : L w y*b = y := by unfold L b; field_simp
  have ec : L w z*c = z := by unfold L c; field_simp
  have ed : L w t*d = q*t := by unfold L d; field_simp; ring
  constructor
  · rintro ⟨(ax : x*K = a),(ay : y*K = b),(az : z*K = c),(at' : t*K = d)⟩
    have px := pos_of_mul_pos_left (ax.symm ▸ pa : 0 < x*K) pk.le
    have py := pos_of_mul_pos_left (ay.symm ▸ pb : 0 < y*K) pk.le
    have pz := pos_of_mul_pos_left (az.symm ▸ pc : 0 < z*K) pk.le
    have pt := pos_of_mul_pos_left (at'.symm ▸ pd : 0 < t*K) pk.le
    have i : L w x*K = 1 := by apply mul_left_cancel₀ px.ne'; linear_combination ea + L w x*ax
    have j : L w y*K = 1 := by apply mul_left_cancel₀ py.ne'; linear_combination eb + L w y*ay
    have k : L w z*K = 1 := by apply mul_left_cancel₀ pz.ne'; linear_combination ec + L w z*az
    have l : L w t*K = q := by apply mul_left_cancel₀ pt.ne'; linear_combination ed + L w t*at'
    refine ⟨px,py,pz,pt,mul_right_cancel₀ pk.ne' (i.trans j.symm),
      mul_right_cancel₀ pk.ne' (i.trans k.symm),mul_right_cancel₀ pk.ne' ?_⟩
    rw [mul_assoc,i,mul_one,l]
  · rintro ⟨px,py,pz,pt,xy,xz,tx⟩
    rw [← xy] at eb
    rw [← xz] at ec
    rw [tx,mul_assoc] at ed
    have et := mul_left_cancel₀ hq.ne' ed
    have p : 0 < L w x := by unfold L; positivity
    have one : L w x*(a+b+c+d) = 1 := by
      rw [mul_add,mul_add,mul_add,ea,eb,ec,et]; exact hp
    refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ p.ne' <;>
      rw [mul_left_comm,one,mul_one] <;> first | exact ea.symm | exact eb.symm | exact ec.symm | exact et.symm

theorem reduction {q x y z t : ℝ} (hq : 0 < q) :
    Critical q (x,y,z,t) ↔ Bal q x y z t := by
  constructor
  · rintro ⟨hp,hr,h⟩
    refine ⟨hp,(equilibrate hq hp hr).mp ((tangent hp).mp ?_)⟩
    intro i j k l e
    exact (lineD (q:=q) hr i j k l).unique (h i j k l e)
  · rintro ⟨hp,h⟩
    have hr := positiveReg h.1 h.2.1 h.2.2.1 h.2.2.2.1
    refine ⟨hp,hr,?_⟩
    intro i j k l e
    have he := (tangent hp).mpr ((equilibrate hq hp hr).mpr h) i j k l e
    have hd := lineD (q:=q) hr i j k l
    dsimp only at hd
    rw [he] at hd
    exact hd

lemma repeated {q x y z t : ℝ} (h : Bal q x y z t) :
    x = y ∨ x = z ∨ y = z := by
  obtain ⟨hp,hx,hy,hz,ht,e,j,_⟩ := h
  by_contra! n
  let w := B x y z t
  have factor (a b : ℝ) (hne : a ≠ b) (he : L w a = L w b) :
      w^2-4*w*(a+b)+4*(a^2+a*b+b^2) = 0 := by
    apply (mul_eq_zero.mp (show (a-b)*(w^2-4*w*(a+b)+4*(a^2+a*b+b^2)) = 0 by
      unfold L at he; linarith)).resolve_left (sub_ne_zero.mpr hne)
  have a := factor x y n.1 e
  have b := factor x z n.2.1 j
  have d : w = x+y+z := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (y-z)*(w-(x+y+z)) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr n.2.2)
  unfold plane at hp
  unfold w B at d
  nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t]

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

open Classical
def Count {α : Type} (s : Set α) (n : ℕ) := s.Finite ∧ s.ncard = n
def hit (p : Prop) := if p then 1 else 0
lemma Count.add {α : Type} {s t : Set α} {n m : ℕ} (a : Count s n) (b : Count t m)
    (h : Disjoint s t) : Count (s ∪ t) (n+m) :=
  ⟨a.1.union b.1,by rw [ncard_union_eq h a.1 b.1,a.2,b.2]⟩
lemma Count.map {α β : Type} {s : Set α} {n : ℕ} (a : Count s n) {f : α → β}
    (h : InjOn f s) : Count (f '' s) n :=
  ⟨a.1.image f,(ncard_image_of_injOn h).trans a.2⟩

def fiber (f : ℝ → ℝ) (q : ℝ) (s : Set ℝ) := {r | r ∈ s ∧ f r = q}
lemma fiber_count {s : Set ℝ} {f : ℝ → ℝ} {p : Prop} {q : ℝ}
    (h : InjOn f s) (e : q ∈ f '' s ↔ p) : Count (fiber f q s) (hit p) := by
  by_cases t : p
  · obtain ⟨x,hx,ex⟩ := e.mpr t
    have he : fiber f q s = {x} := by
      ext y
      exact ⟨fun z => h z.1 hx (z.2.trans ex.symm),fun z => by
        rw [show y = x from z]; exact ⟨hx,ex⟩⟩
    rw [he]
    exact ⟨finite_singleton _,by simp [hit,t]⟩
  · have he : fiber f q s = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (t (e.mp ⟨x,hx.1,hx.2⟩))
      · intro hx
        exact False.elim hx
    rw [he]
    exact ⟨finite_empty,by simp [hit,t]⟩

lemma Count.join {s t : Set ℝ} {f : ℝ → ℝ} {q : ℝ} {n m : ℕ}
    (a : Count (fiber f q s) n) (b : Count (fiber f q t) m) (h : Disjoint s t) :
    Count (fiber f q (s ∪ t)) (n+m) := by
  have he : fiber f q (s ∪ t) = fiber f q s ∪ fiber f q t := by
    ext x
    simp [fiber,or_and_right]
  rw [he]
  exact a.add b (disjoint_left.mpr fun _ i j => disjoint_left.mp h i.1 j.1)

variable {a b q : ℝ} {f : ℝ → ℝ}
lemma up_piece (h : a < b) (m : StrictMonoOn f (Icc a b)) (d : ContinuousOn f (Icc a b)) :
    Count (fiber f q (Ioc a b)) (hit (f a < q ∧ q ≤ f b)) := by
  apply fiber_count (m.injOn.mono Ioc_subset_Icc_self)
  constructor
  · rintro ⟨x,⟨l,r⟩,rfl⟩
    exact ⟨m ⟨le_rfl,h.le⟩ ⟨l.le,r⟩ l, m.monotoneOn ⟨l.le,r⟩ ⟨h.le,le_rfl⟩ r⟩
  · rintro ⟨l,r⟩
    obtain ⟨x,⟨i,j⟩,e⟩ := intermediate_value_Icc h.le d (show q ∈ Icc (f a) (f b) from ⟨l.le,r⟩)
    exact ⟨x,⟨i.lt_of_ne (by intro u; subst x; exact l.ne e),j⟩,e⟩

lemma down_piece (h : a < b) (m : StrictAntiOn f (Icc a b)) (d : ContinuousOn f (Icc a b)) :
    Count (fiber f q (Ioc a b)) (hit (f b ≤ q ∧ q < f a)) ∧
    Count (fiber f q (Ioo a b)) (hit (f b < q ∧ q < f a)) := by
  constructor
  · apply fiber_count (m.injOn.mono Ioc_subset_Icc_self)
    constructor
    · rintro ⟨x,⟨l,r⟩,rfl⟩
      exact ⟨m.antitoneOn ⟨l.le,r⟩ ⟨h.le,le_rfl⟩ r, m ⟨le_rfl,h.le⟩ ⟨l.le,r⟩ l⟩
    · rintro ⟨l,r⟩
      obtain ⟨x,⟨i,j⟩,e⟩ := intermediate_value_Icc' h.le d (show q ∈ Icc (f b) (f a) from ⟨l,r.le⟩)
      exact ⟨x,⟨i.lt_of_ne (by intro u; subst x; exact r.ne e.symm),j⟩,e⟩
  · apply fiber_count (m.injOn.mono Ioo_subset_Icc_self)
    constructor
    · rintro ⟨x,⟨l,r⟩,rfl⟩
      exact ⟨m ⟨l.le,r.le⟩ ⟨h.le,le_rfl⟩ r, m ⟨le_rfl,h.le⟩ ⟨l.le,r.le⟩ l⟩
    · rintro ⟨l,r⟩
      obtain ⟨x,⟨i,j⟩,e⟩ := intermediate_value_Icc' h.le d (show q ∈ Icc (f b) (f a) from ⟨l.le,r.le⟩)
      exact ⟨x,⟨i.lt_of_ne (by intro u; subst x; exact r.ne e.symm),
        j.lt_of_ne (by intro u; subst x; exact l.ne e)⟩,e⟩


def axisRoots (q : ℝ) := fiber F q (Ioi 0)
def offRoots (z q : ℝ) := fiber G q {r | z < r ∧ r ≠ 1}
def axisN (a q : ℝ) := hit (q ≤ F a) + hit (q < F a)
def offN (b c q : ℝ) := hit (q ≤ G b) + hit (G 1 < q ∧ q < G b) +
  hit (G c ≤ q ∧ q < G 1) + hit (G c < q)
variable {z c : ℝ}

lemma Marks.axisCount (m : Marks z a b c) (hq : 0 < q) :
    Count (axisRoots q) (axisN a q) := by
  have l := up_piece (q:=q) m.al m.fa (contF.mono Icc_subset_Ici_self)
  rw [show F 0 = 0 by norm_num [F], and_iff_right hq] at l
  have r : Count (fiber F q (Ioi a)) (hit (q < F a)) := by
    apply fiber_count (m.fb.injOn.mono Ioi_subset_Ici_self)
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact m.fb left_mem_Ici (mem_Ici.mpr (le_of_lt hx)) hx
    · intro h
      obtain ⟨x,ax,hx⟩ := Ftail (a:=a) hq
      have d : ContinuousOn F (Icc a x) := contF.mono fun _ u => m.al.le.trans u.1
      obtain ⟨y,⟨i,_⟩,e⟩ := intermediate_value_Icc' ax.le d (show q ∈ Icc (F x) (F a) from ⟨hx.le,h.le⟩)
      exact ⟨y,i.lt_of_ne (by intro u; subst y; exact h.ne e.symm),e⟩
  have e : Ioi (0:ℝ) = Ioc 0 a ∪ Ioi a := by
    ext x
    exact ⟨fun hx => (le_or_gt x a).imp (fun h => ⟨hx,h⟩) id,fun h =>
      h.elim (fun k => k.1) (fun k => m.al.trans k)⟩
  unfold axisRoots axisN
  rw [e]
  exact l.join r (disjoint_left.mpr fun _ i j => (not_lt_of_ge i.2) j)

lemma Marks.offCount (m : Marks z a b c) (hq : 0 < q) :
    Count (offRoots z q) (offN b c q) := by
  have bp := m.zp.trans m.zb
  have cp := bp.trans (m.bh.trans m.cl)
  have i := up_piece (q:=q) m.zb m.gb (contG.mono fun _ h => m.zp.trans_le h.1)
  rw [m.start,and_iff_right hq] at i
  have j := (down_piece (q:=q) m.bh (m.gc.mono fun _ h => ⟨h.1,h.2.trans m.cl.le⟩)
    (contG.mono fun _ h => bp.trans_le h.1)).2
  have k := (down_piece (q:=q) m.cl (m.gc.mono fun _ h => ⟨m.bh.le.trans h.1,h.2⟩)
    (contG.mono fun _ h => (bp.trans m.bh).trans_le h.1)).1
  have l : Count (fiber G q (Ioi c)) (hit (G c < q)) := by
    apply fiber_count (m.gd.injOn.mono Ioi_subset_Ici_self)
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact m.gd left_mem_Ici (mem_Ici.mpr (le_of_lt hx)) hx
    · intro h
      obtain ⟨x,cx,hx⟩ := Gtail q c
      have d : ContinuousOn G (Icc c x) := contG.mono fun _ u => cp.trans_le u.1
      obtain ⟨y,⟨t,_⟩,e⟩ := intermediate_value_Icc cx.le d (show q ∈ Icc (G c) (G x) from ⟨h.le,hx.le⟩)
      exact ⟨y,t.lt_of_ne (by intro u; subst y; exact h.ne e),e⟩
  have e : {r | z < r ∧ r ≠ 1} = Ioc z b ∪ Ioo b 1 ∪ Ioc 1 c ∪ Ioi c := by
    ext x
    simp only [mem_setOf_eq,mem_union,mem_Ioc,mem_Ioo,mem_Ioi]
    constructor
    · rintro ⟨t,n⟩
      rcases le_or_gt x b with h|h
      · exact .inl (.inl (.inl ⟨t,h⟩))
      rcases lt_or_gt_of_ne n with u|u
      · exact .inl (.inl (.inr ⟨h,u⟩))
      exact (le_or_gt x c).imp (fun v => .inr ⟨u,v⟩) id
    · rintro (((h|h)|h)|h) <;> constructor <;> linarith [m.zb,m.bh,m.cl]
  unfold offRoots offN
  rw [e]
  have ij := i.join j (disjoint_left.mpr fun _ h t => not_lt_of_ge h.2 t.1)
  have ijk := ij.join k (disjoint_left.mpr (by
    rintro x (h|h) t
    · exact not_lt_of_ge (h.2.trans m.bh.le) t.1
    · exact not_lt_of_ge h.2.le t.1))
  exact ijk.join l (disjoint_left.mpr (by
    rintro x ((h|h)|h) t
    · exact not_lt_of_ge (h.2.trans (m.bh.trans m.cl).le) t
    · exact not_lt_of_ge (h.2.trans m.cl).le t
    · exact not_lt_of_ge h.2 t))

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

def Y (r s : ℝ) := 1/(r^2+2+s)
def shape (r s : ℝ) : Pt := (r^2*Y r s,Y r s,Y r s,s*Y r s)
def A1 (s : ℝ) := s^2+2*s+3
def A2 (r s : ℝ) := r^4+r^2+1+s^2+(r^2+1)*s
def A4 (r : ℝ) := r^4+2*r^2+3

lemma shape_iff {q r s : ℝ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    Critical q (shape r s) ↔
      ((1-r)*f r s = 0 ∧ q = s*(A4 r/A2 r s)^2) := by
  let y := Y r s
  have yp : 0 < y := by unfold y Y; positivity
  have m : (r^2+2+s)*y = 1 := by unfold y Y; field_simp
  have hp : plane (r^2*y) y y (s*y) := by unfold plane; linarith
  let w := B (r^2*y) y y (s*y)
  have i : w-2*(r^2*y) = 2*y^2*A1 s := by
    unfold w B A1
    linear_combination -((r^2+2+s)*y + 1 - 2*r^2*y) * m
  have j : w-2*y = 2*y^2*A2 r s := by
    unfold w B A2
    linear_combination -((r^2+2+s)*y + 1 - 2*y) * m
  have k : w-2*(s*y) = 2*y^2*A4 r := by
    unfold w B A4
    linear_combination -((r^2+2+s)*y + 1 - 2*s*y) * m
  have pi : 0 < A1 s := by unfold A1; positivity
  have pj : 0 < A2 r s := by unfold A2; positivity
  have e : L w (r^2*y) = L w y ↔ (1-r)*f r s = 0 := by
    unfold L
    rw [i,j]
    have id : A2 r s - r*A1 s = (1-r)*f r s := by unfold A2 A1 f g; ring
    rw [← id]
    constructor
    · intro h
      exact (mul_eq_zero.mp (show (A2 r s-r*A1 s)*(4*y^5*(A2 r s+r*A1 s)) = 0 by
        linarith)).resolve_right (by positivity)
    · intro h
      rw [sub_eq_zero.mp h]; ring
  have t : L w (s*y) = q*L w y ↔ q = s*(A4 r/A2 r s)^2 := by
    unfold L
    rw [k,j,div_pow,← mul_div_assoc,eq_div_iff (by positivity)]
    constructor
    · intro h
      apply mul_left_cancel₀ (show 4*y^5 ≠ 0 by positivity)
      linarith
    · intro h
      linear_combination -4*y^5*h
  unfold shape
  rw [reduction hq]
  change Bal q (r^2*y) y y (s*y) ↔ _
  constructor
  · rintro ⟨_,_,_,_,_,a,_,b⟩
    rw [a] at b
    exact ⟨e.mp a,t.mp b⟩
  · rintro ⟨a,b⟩
    refine ⟨hp,by positivity,yp,yp,by positivity,e.mpr a,e.mpr a,?_⟩
    change L w (s*y) = q * L w (r^2*y)
    rw [e.mpr a]; exact t.mpr b

lemma qG {r : ℝ} (hr : 0 < r) (hg : 0 < g r) :
    S r*(A4 r/A2 r (S r))^2 = G r := by
  have e := root (posD hg).le
  unfold f g at e
  have j : A2 r (S r) = u r*(r^2+2+S r) := by unfold A2 u; linarith
  have k : A4 r = v r*(r^2+2+S r) := by unfold A4 v u; linarith
  have hp := Spos hg
  unfold G
  rw [j,k,mul_div_mul_right _ _ (by positivity)]

lemma axis_iff {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    Critical q (shape 1 s) ↔ F s = q := by
  rw [shape_iff hq (by norm_num) hs,sub_self,zero_mul,and_iff_right rfl]
  have h : s*(A4 1/A2 1 s)^2 = F s := by
    unfold F A4 A2
    rw [div_pow]
    ring
  rw [h,eq_comm]

lemma off_iff {q r s : ℝ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hn : r ≠ 1) :
    Critical q (shape r s) ↔ 0 < g r ∧ s = S r ∧ G r = q := by
  rw [shape_iff hq hr hs]
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨hg,rfl⟩ := selectS hs ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hn.symm))
    exact ⟨hg,rfl,(qG hr hg).symm.trans h.symm⟩
  · rintro ⟨hg,rfl,h⟩
    rw [root (posD hg).le,mul_zero,qG hr hg,h]
    exact ⟨rfl,rfl⟩

lemma recover {x y t : ℝ} (hp : plane x y y t) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    ∃ r s, 0 < r ∧ 0 < s ∧ shape r s = (x,y,y,t) := by
  let r := Real.sqrt (x/y)
  have e : r^2 = x/y := Real.sq_sqrt (by positivity)
  have h : Y r (t/y) = y := by
    unfold Y
    rw [e]
    unfold plane at hp
    field_simp
    linarith
  refine ⟨r,t/y,by unfold r; positivity,by positivity,?_⟩
  unfold shape
  rw [h,e,div_mul_cancel₀ _ hy.ne',div_mul_cancel₀ _ hy.ne']

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

def rot (p : Pt) : Pt := (p.2.2.1,p.1,p.2.1,p.2.2.2)
lemma rot3 (p : Pt) : rot (rot (rot p)) = p := rfl
lemma rotInj : Function.Injective rot := by
  intro p t h
  exact congrArg (fun x => rot (rot x)) h
lemma rotate {q : ℝ} (hq : 0 < q) {p : Pt} (h : Critical q p) :
    Critical q (rot p) := by
  obtain ⟨x,y,z,t⟩ := p
  obtain ⟨hp,hx,hy,hz,ht,e,j,k⟩ := (reduction hq).mp h
  unfold rot
  apply (reduction hq).mpr
  dsimp only [Bal]
  rw [show B z x y t = B x y z t by unfold B; ring]
  exact ⟨by unfold plane at *; linarith,hz,hx,hy,ht,j.symm,j.symm.trans e,by rw [← j,k]⟩

def Ax (q : ℝ) := shape 1 '' axisRoots q
def Side (z q : ℝ) := (fun r => shape r (S r)) '' offRoots z q
def allPoints (z q : ℝ) :=
  Ax q ∪ Side z q ∪ (rot '' Side z q) ∪ (rot '' (rot '' Side z q))

variable {z a b c q : ℝ}
lemma fixedAx {p : Pt} (h : p ∈ Ax q) : rot p = p := by
  obtain ⟨s,_,rfl⟩ := h
  simp [shape,rot]

lemma closedRot {p : Pt} (h : p ∈ allPoints z q) : rot p ∈ allPoints z q := by
  rcases h with ((h|h)|h)|h
  · rw [fixedAx h]; exact .inl (.inl (.inl h))
  · exact .inl (.inr ⟨p,h,rfl⟩)
  · exact .inr ⟨p,h,rfl⟩
  · obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := h
    exact .inl (.inl (.inr hx))

lemma Marks.special (m : Marks z a b c) (hq : 0 < q) {x y t : ℝ}
    (h : Critical q (x,y,y,t)) : (x,y,y,t) ∈ allPoints z q := by
  obtain ⟨hp,hx,hy,_,ht,_⟩ := (reduction hq).mp h
  obtain ⟨r,s,hr,hs,e⟩ := recover hp hx hy ht
  rw [← e] at h ⊢
  by_cases n : r = 1
  · subst r
    exact .inl (.inl (.inl ⟨s,⟨hs,(axis_iff hq hs).mp h⟩,rfl⟩))
  · obtain ⟨hg,rfl,hgq⟩ := (off_iff hq hr hs n).mp h
    have t' : z < r := gm.lt_iff_lt.mp (m.gz.symm ▸ hg : g z < g r)
    exact .inl (.inl (.inr ⟨r,⟨⟨t',n⟩,hgq⟩,rfl⟩))

theorem Marks.exhaust (m : Marks z a b c) (hq : 0 < q) :
    {p | Critical q p} = allPoints z q := by
  have side : ∀ p ∈ Side z q, Critical q p := by
    rintro p ⟨r,⟨⟨l,n⟩,h⟩,rfl⟩
    exact (off_iff hq (m.zp.trans l) (Spos (m.gzp l)) n).mpr ⟨m.gzp l,rfl,h⟩
  ext p
  constructor
  · intro h
    change Critical q p at h
    obtain ⟨x,y,w,t⟩ := p
    rcases repeated ((reduction hq).mp h) with e|e|e
    · subst y
      exact closedRot (closedRot (m.special hq (x:=w) (y:=x) (t:=t) (rotate (p:=(x,x,w,t)) hq h)))
    · subst w
      exact closedRot (m.special hq (x:=y) (y:=x) (t:=t) (rotate (p:=(x,x,y,t)) hq (rotate (p:=(x,y,x,t)) hq h)))
    · subst w
      exact m.special hq h
  · rintro (((h|h)|h)|h)
    · obtain ⟨s,⟨hs,e⟩,rfl⟩ := h
      exact (axis_iff hq hs).mpr e
    · exact side _ h
    · obtain ⟨x,hx,rfl⟩ := h
      exact rotate hq (side x hx)
    · obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := h
      exact rotate hq (rotate hq (side x hx))


lemma axEq {p : Pt} (h : p ∈ Ax q) : p.1 = p.2.1 ∧ p.2.1 = p.2.2.1 := by
  obtain ⟨s,_,rfl⟩ := h
  simp [shape]

lemma Marks.sideEq (m : Marks z a b c) {p : Pt} (h : p ∈ Side z q) :
    p.1 ≠ p.2.1 ∧ p.2.1 = p.2.2.1 := by
  obtain ⟨r,⟨⟨hr,n⟩,_⟩,rfl⟩ := h
  have hp := m.zp.trans hr
  have sp := Spos (m.gzp hr)
  have yp : 0 < Y r (S r) := by unfold Y; positivity
  refine ⟨?_,rfl⟩
  change r^2*Y r (S r) ≠ Y r (S r)
  intro h
  have e := mul_right_cancel₀ yp.ne' (h.trans (one_mul _).symm)
  apply n
  nlinarith

lemma Marks.number (m : Marks z a b c) (hq : 0 < q) :
    Count {p | Critical q p} (axisN a q + 3 * offN b c q) := by
  rw [m.exhaust hq]
  have ax : Count (Ax q) (axisN a q) := by
    apply (m.axisCount hq).map
    intro x hx y hy he
    have p : 0 < x := hx.1
    have t : 0 < Y 1 x := by unfold Y; positivity
    simp only [shape, Prod.mk.injEq] at he
    exact mul_right_cancel₀ t.ne' (he.2.2.2.trans (congrArg (fun r => y*r) he.2.1.symm))
  have sd : Count (Side z q) (offN b c q) := by
    apply (m.offCount hq).map
    intro x hx y hy he
    have p := m.zp.trans hx.1.1
    have v := m.zp.trans hy.1.1
    have sp := Spos (m.gzp hx.1.1)
    have t : 0 < Y x (S x) := by unfold Y; positivity
    simp only [shape, Prod.mk.injEq] at he
    have eq : x^2 = y^2 := mul_right_cancel₀ t.ne'
      (he.1.trans (congrArg (fun r => y^2*r) he.2.1.symm))
    nlinarith
  have s1 := sd.map rotInj.injOn
  have s2 := s1.map rotInj.injOn
  have left := ax.add sd (disjoint_left.mpr fun _ i j => (m.sideEq j).1 (axEq i).1)
  have mid := left.add s1 (disjoint_left.mpr (by
    rintro p h ⟨x,t,rfl⟩
    have e : x.1 = x.2.1 := h.elim (fun i => (axEq i).2) (fun i => (m.sideEq i).2)
    exact (m.sideEq t).1 e))
  have whole := mid.add s2 (disjoint_left.mpr (by
    rintro p h ⟨_,⟨x,t,rfl⟩,rfl⟩
    have d := m.sideEq t
    rcases h with (h|h)|h
    · exact d.1 ((axEq h).2.symm.trans d.2.symm)
    · exact d.1 ((m.sideEq h).2.symm.trans d.2.symm)
    · obtain ⟨y,i,e⟩ := h
      have a' : y = rot x := rotInj e
      subst y
      exact d.1 (m.sideEq i).2))
  rw [show axisN a q + 3 * offN b c q =
      axisN a q + offN b c q + offN b c q + offN b c q by ring]
  exact whole

end Tetra
end

noncomputable section
open Set
namespace Tetra
set_option maxHeartbeats 1000000

/-- Number of distinct equilibria in each of the nine strata. -/
def Diagram (a b c q : ℝ) : Prop :=
    (q < G c → Count {p | Critical q p} 5) ∧
    (q = G c → Count {p | Critical q p} 8) ∧
    (G c < q ∧ q < G 1 → Count {p | Critical q p} 11) ∧
    (q = G 1 → Count {p | Critical q p} 8) ∧
    (G 1 < q ∧ q < F a → Count {p | Critical q p} 11) ∧
    (q = F a → Count {p | Critical q p} 10) ∧
    (F a < q ∧ q < G b → Count {p | Critical q p} 9) ∧
    (q = G b → Count {p | Critical q p} 6) ∧
    (G b < q → Count {p | Critical q p} 3)

theorem Marks.table {z a b c q : ℝ} (m : Marks z a b c) (hq : 0 < q) :
    Diagram a b c q := by
  obtain ⟨_,l,d,h⟩ := m.order
  have n := m.number hq
  have go (k : ℕ) (he : axisN a q + 3 * offN b c q = k) :
      Count {p | Critical q p} k := he ▸ n
  unfold Diagram
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_pos (show q < F a by linarith),
        if_pos (show q ≤ G b by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_neg (show ¬ (G c < q) by linarith)]

  · intro i
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_pos (show q < F a by linarith),
        if_pos (show q ≤ G b by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c ≤ q ∧ q < G 1 by constructor <;> linarith),
        if_neg (show ¬ (G c < q) by linarith)]

  · rintro ⟨i,j⟩
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_pos (show q < F a by linarith),
        if_pos (show q ≤ G b by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c ≤ q ∧ q < G 1 by constructor <;> linarith),
        if_pos (show G c < q by linarith)]

  · intro i
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_pos (show q < F a by linarith),
        if_pos (show q ≤ G b by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]

  · rintro ⟨i,j⟩
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_pos (show q < F a by linarith),
        if_pos (show q ≤ G b by linarith),
        if_pos (show G 1 < q ∧ q < G b by constructor <;> linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]

  · intro i
    apply go
    unfold axisN offN hit
    rw [if_pos (show q ≤ F a by linarith),
        if_neg (show ¬ (q < F a) by linarith),
        if_pos (show q ≤ G b by linarith),
        if_pos (show G 1 < q ∧ q < G b by constructor <;> linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]

  · rintro ⟨i,j⟩
    apply go
    unfold axisN offN hit
    rw [if_neg (show ¬ (q ≤ F a) by linarith),
        if_neg (show ¬ (q < F a) by linarith),
        if_pos (show q ≤ G b by linarith),
        if_pos (show G 1 < q ∧ q < G b by constructor <;> linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]

  · intro i
    apply go
    unfold axisN offN hit
    rw [if_neg (show ¬ (q ≤ F a) by linarith),
        if_neg (show ¬ (q < F a) by linarith),
        if_pos (show q ≤ G b by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]

  · intro i
    apply go
    unfold axisN offN hit
    rw [if_neg (show ¬ (q ≤ F a) by linarith),
        if_neg (show ¬ (q < F a) by linarith),
        if_neg (show ¬ (q ≤ G b) by linarith),
        if_neg (show ¬ (G 1 < q ∧ q < G b) by rintro ⟨u,v⟩; linarith),
        if_neg (show ¬ (G c ≤ q ∧ q < G 1) by rintro ⟨u,v⟩; linarith),
        if_pos (show G c < q by linarith)]


/-- The four thresholds in increasing order are G c, G 1, F a and G b.
The images in allPoints are disjoint and the singular ratio 1 is omitted. -/
theorem classification :
    ∃ z a b c, Marks z a b c ∧
      (0 < G c ∧ G c < G 1 ∧ G 1 < F a ∧ F a < G b) ∧
      (S 1 = Real.sqrt 3 ∧ G 1 = F (S 1) ∧ G 1 < 1) ∧
      StrictMonoOn F (Icc 0 a) ∧ StrictAntiOn F (Ici a) ∧
      StrictMonoOn G (Icc z b) ∧ StrictAntiOn G (Icc b c) ∧ StrictMonoOn G (Ici c) ∧
      (∀ q, 0 < q → {p | Critical q p} = allPoints z q ∧ Diagram a b c q) := by
  obtain ⟨z,a,b,c,m⟩ := marks
  exact ⟨z,a,b,c,m,m.order,junction,m.fa,m.fb,m.gb,m.gc,m.gd,
    fun _ h => ⟨m.exhaust h,m.table h⟩⟩

#print axioms classification
#print axioms Marks.number
#print axioms Marks.exhaust
end Tetra
end