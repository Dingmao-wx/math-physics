import Check
import Mathlib.Data.Complex.ExponentialBounds
open Real Set
noncomputable section
namespace Rect.Cert

def slopeGoal (b x : ℝ) := Good (alpha b x) (j b x)
    (ell b x*(1-ell b x)-3*q b x*(1-q b x)) (jz b x)
def coord (b x : ℝ) := r b x / T (b*x)

structure Data (t : Values) (h : Diff) (y : ℝ) : Prop where
  v : Valid t.v (th y)
  c : Valid t.c (T y/th y)
  B : Valid t.b (beta y)
  l : Valid t.l (th y/y)
  g : Valid t.g (G y)
  H : Fits h (Rect.H y)

variable {b x : ℝ}
theorem dpos (hb : 0 < b) (hx : x ∈ domain b) :
    0 < coord b x := div_pos hx.2 (T_pos (mul_pos hb hx.1))

theorem xSmall (hx : x ∈ domain b) : x < th (b*x) := sub_pos.mp hx.2

theorem nForm (hb : 0 < b) (hx : x ∈ domain b) :
    n b x = 1/(1+X x*coord b x) ∧ w b x = coord b x/(1+X x*coord b x) := by
  have ty := T_pos (mul_pos hb hx.1)
  have rx : 0 < r b x := hx.2
  have xx : 0 < X x := div_pos (T_pos hx.1) (p_pos hx.1)
  unfold n w part Y coord
  constructor <;> field_simp <;> ring_nf <;> simp

theorem inspectOK (hb : 0 < b) (hx : x ∈ domain b) {d : Box} {a : Values} {h : Diff}
    (hd : Valid d (coord b x)) (ha : Data a h (b*x)) (pass : inspect d a h = true) :
    slopeGoal b x := by
  have xp : 0 < x := hx.1
  have yp := mul_pos hb xp
  have vv := th_pos yp
  have ty := T_pos yp
  have dp := dpos hb hx
  have rp : 0 < r b x := hx.2
  have pp := p_pos xp
  have xf := xSmall hx
  have xc := xf.trans (th_lt_one _)
  have xy := xf.trans (show th (b*x)<b*x from sub_pos.mp (p_pos yp))
  have fx : 1-T (b*x)/th (b*x)*coord b x=x/th (b*x) := by
    unfold coord r
    field_simp
    <;> ring
  have ff := div_pos xp vv
  have hf := oneV.minusV (ha.c.timesV hd)
    (show T (b*x)/th (b*x)*coord b x ≤ 1 by linarith)
  rw [fx] at hf
  let f := minus (num 1) (times a.c d)
  let t := cap (times a.v f)
  have xt : Valid t x := by
    have e := ha.v.timesV hf
    rw [mul_div_cancel₀ _ vv.ne'] at e
    exact e.capV xc.le
  have ht : t.hi ≤ 8*base := (min_le_right _ base).trans (by decide)
  have bnd := rangeOK xt xp ht
  have hu := (bnd.u.timesV ha.B).timesV hf.cubeV
  have ue : p x/x^3*beta (b*x)*(x/th (b*x))^3=p x/T (b*x) := by
    unfold beta
    field_simp <;> ring
  rw [ue] at hu
  have up := div_pos pp ty
  have hq := hu.shareV hd (add_pos up dp)
  have qe : p x/T (b*x)/(p x/T (b*x)+coord b x)=q b x := by
    unfold q part coord
    field_simp
    <;> ring
  rw [qe] at hq
  have hl := (hu.timesV hf).timesV ha.l
  have le : p x/T (b*x)*(x/th (b*x))*(th (b*x)/(b*x))=p x/(b*T (b*x)) := by
    field_simp <;> ring
  rw [le] at hl
  have he := hl.shareV hd (add_pos (div_pos pp (mul_pos hb ty)) dp)
  have ee : p x/(b*T (b*x))/(p x/(b*T (b*x))+coord b x)=ell b x := by
    unfold ell part coord
    field_simp
    <;> ring
  rw [ee] at he
  have xx : 0 < X x := div_pos (T_pos xp) pp
  have den := oneV.plusV (bnd.X.timesV hd)
  have pos := mul_pos xx dp
  have quarter : 1/4 ≤ 1+X x*coord b x := by linarith
  have hn := oneV.ratioV den quarter
  have hw := hd.ratioV den quarter
  obtain ⟨en,ew⟩ := nForm hb hx
  rw [← en] at hn
  rw [← ew] at hw
  have n1 : n b x ≤ 1 := by rw [en,div_le_iff₀ (by linarith : 0<1+X x*coord b x)];linarith
  have l1 : ell b x ≤ 1 := (div_le_one (add_pos pp (mul_pos hb rp))).mpr
    (le_add_of_nonneg_right (mul_pos hb rp).le)
  have fp : 0 < f.hi := Nat.cast_pos (α:=ℝ) |>.mp
    ((mul_pos ff base_pos).trans_le hf.2)
  simp only [inspect,Bool.or_eq_true,beq_iff_eq] at pass
  exact finishOK hq he (hn.capV n1) hw bnd.g ha.g (HOK xt bnd) ha.H
    (q_bounds hx).2.le l1 n1 (Ganti xp yp xy.le) (Gbound xp) (pass.resolve_left fp.ne')

theorem far (hb : 0 < b) (hx : x ∈ domain b) (large : 2 ≤ coord b x) : slopeGoal b x := by
  have hp := p_pos hx.1
  have hr : 0 < r b x := hx.2
  have xp : 0 < x := hx.1
  have yp := mul_pos hb xp
  have xc := (xSmall hx).trans (th_lt_one _)
  have tx := T_pos xp
  have ty := T_pos yp
  have x1 : 1 < X x := by
    obtain ⟨t,ht,e,_⟩ := tRatio.value xp
    change X x = _ at e
    have hsc : sinh 1*cosh 1 < 2 := by
      have h1 : exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [sinh_eq,cosh_eq]
      nlinarith [exp_pos 1,sq_nonneg (exp (-1))]
    have h := invAnti ht.1 (show (1:ℝ) ∈ Ioi 0 by simp) (ht.2.trans xc).le
    have h2 := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2)
      (mul_pos (sinh_pos_iff.mpr one_pos) (cosh_pos 1))).mpr
      (show (1:ℝ)*(sinh 1*cosh 1)<1*2 by linarith)
    rw [e,mul_div_assoc]
    linarith [show 1/(sinh 1*cosh 1) ≤ t/(sinh t*cosh t) from h]
  have dp := dpos hb hx
  have n3 : n b x < 1/3 := by
    rw [(nForm hb hx).1]
    rw [div_lt_div_iff₀ (by nlinarith : 0 < 1+X x*coord b x) (by norm_num : (0:ℝ)<3)]
    nlinarith
  have q3 : q b x < 1/3 := by
    have e : 2*T (b*x) ≤ r b x := (le_div_iff₀ ty).mp large
    have txy : T x < T (b*x) := by
      have m : StrictMonoOn T (Ioi 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioi _)
          (fun u _ => (dT u).continuousAt.continuousWithinAt)
        intro u hu
        have u0 := interior_subset hu
        rw [(dT u).deriv]
        exact div_pos (mul_pos (mul_pos (by norm_num) u0) (th_pos u0)) (pow_pos (cosh_pos _) 2)
      exact m xp yp ((xSmall hx).trans (show th (b*x)<b*x from sub_pos.mp (p_pos yp)))
    have tp : p x < T x := (one_lt_div hp).mp x1
    change p x/(p x+r b x) < 1/3
    rw [div_lt_iff₀ (add_pos hp hr)]
    linarith
  have lp : 0 < ell b x := div_pos hp (add_pos hp (mul_pos hb hr))
  have np : 0 < n b x := by rw [(nForm hb hx).1];positivity
  have kp : 0 ≤ k b x := mul_nonneg (posW hb hx).le (by
    linarith [mul_le_mul_of_nonneg_left (Gbound xp) (show 0 ≤ 1-n b x by linarith),
      mul_le_mul_of_nonneg_left (Gbound yp) np.le])
  apply goodPlus
  · unfold alpha; linarith
  · unfold j; linarith
end Rect.Cert
open Real Set
noncomputable section
namespace Rect.Cert

theorem tailHRange {s : ℝ} (h : 8 ≤ s) :
    0 ≤ H s ∧ H s ≤ 18*G 8 := by
  have est : ∀ u : ℝ, 8 ≤ u → G u ≤ H u := by
    intro u hu
    have up : 0 < u := by linarith
    have half : 1/2 ≤ th u := by
      apply le_trans _ (thMono (show 1 ≤ u by linarith))
      rw [th,le_div_iff₀ (cosh_pos _),cosh_eq,sinh_eq]
      have h1 : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      have h2 : exp 1 > 2 := by linarith [exp_one_gt_d9]
      have h3 : exp (-1) < 1/2 := by
        rw [exp_neg,inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) h2
      linarith
    have t : u/(sinh u*cosh u) ≤ 1 := by
      apply (div_le_one (mul_pos (sinh_pos_iff.mpr up) (cosh_pos _))).mpr
      exact (self_le_sinh_iff.mpr up.le).trans
        (le_mul_of_one_le_right (sinh_pos_iff.mpr up).le (one_le_cosh _))
    unfold H
    apply le_mul_of_one_le_right (Gpos up).le
    nlinarith [Gpos up,mul_le_mul_of_nonneg_left half up.le]
  have m : AntitoneOn (fun t => t*G t) (Ici 8) := by
    have hd : ∀ t ∈ Ici (8:ℝ), HasDerivAt (fun v => v*G v) (G t-H t) t := by
      intro t ht
      have tp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<8) ht
      convert (hasDerivAt_id' t).mul (dG tp) using 1
      field_simp
      <;> ring
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact sub_nonpos.mpr (est t (interior_subset ht))
  have sp : 0 < s := by linarith
  have gp := Gpos sp
  have ge := Ganti (by norm_num : (8:ℝ) ∈ Ioi 0) sp h
  have sg : s*G s ≤ 8*G 8 := m (by simp) h h
  refine ⟨gp.le.trans (est s h),?_⟩
  have h1 : G s - 2 - s/(sinh s*cosh s)+2*s*th s ≤ 1+2*s := by
    have hi := div_pos sp (mul_pos (sinh_pos_iff.mpr sp) (cosh_pos s))
    nlinarith [Gbound sp,th_lt_one s]
  unfold H
  linarith [mul_le_mul_of_nonneg_left h1 gp.le,Gpos (by norm_num : (0:ℝ)<8)]

theorem tailData {s : ℝ} (h : 8 ≤ s) : Data tailFields tailH s := by
  have hs : 0 < s := by linarith
  have hp : (8:ℝ) ∈ Ioi 0 := by norm_num
  have h8 := atBoxOK (show Valid (num 8) 8 by simpa using Valid.numV 8)
    (by norm_num) le_rfl
  have ht := th_pos hs
  have b := betaBounds hs
  have v := h8.v.betweenV oneV (thMono h) (th_lt_one s).le
  have c' : T s/th s ≤ 1 := (div_le_one ht).mpr
    (sub_le_self _ (div_pos hs (pow_pos (cosh_pos s) 2)).le)
  have g : Valid tailFields.g (G s) :=
    zeroV.betweenV h8.g (Gpos hs).le (Ganti hp hs h)
  refine ⟨v,h8.c.betweenV oneV (cMono hp hs h) c',
    oneV.betweenV h8.b b.1 (betaAnti hp hs h),
    zeroV.betweenV h8.l (div_pos ht hs).le (thOver hp hs h),g,?_⟩
  apply Fits.up
  obtain ⟨lo,hi⟩ := tailHRange h
  constructor
  · simpa only [scale,tailFields,between,num,point,Nat.zero_mul,Nat.mul_zero,Nat.cast_zero] using
      mul_nonneg lo base_pos.le
  · have va := h8.g.scaleV 18
    have e : 18*G 8*base ≤ ((scale 18 (atBox (num 8)).g).hi:ℝ) := va.2
    exact (mul_le_mul_of_nonneg_right hi base_pos.le).trans e

end Rect.Cert
namespace Rect.Cert

theorem splitV {a : Box} {x : ℝ} (h : Valid a x) : Valid (left a) x ∨ Valid (right a) x := by
  rcases le_total (x*base) (mid a:ℝ) with e|e
  · exact Or.inl ⟨h.1,e⟩
  exact Or.inr ⟨e,h.2⟩

def InY (tail : Bool) (y : Box) (z : ℝ) : Prop :=
  if tail then 8 ≤ z else Valid y z ∧ y.hi ≤ 8*base

variable {b x : ℝ} {d y : Box} {tail : Bool}
theorem testOK (hb : 0 < b) (hx : x ∈ domain b)
    (hd : Valid d (coord b x)) (hy : InY tail y (b*x)) (p : test d y tail = true) :
    slopeGoal b x := by
  cases tail
  · change Valid y (b*x) ∧ y.hi ≤ 8*base at hy
    have e := rangeOK hy.1 (mul_pos hb hx.1) hy.2
    exact inspectOK hb hx hd (a:=rangeV y) (h:=HB y (rangeV y))
      ⟨e.v,e.c,e.b,e.l,e.g,HOK hy.1 e⟩ p
  · exact inspectOK hb hx hd (tailData hy) p

theorem verifyOK (hb : 0 < b) (hx : x ∈ domain b)
    (hd : Valid d (coord b x)) (hy : InY tail y (b*x))
    {k : ℕ} (p : verify tail d y k = true) : slopeGoal b x := by
  induction k generalizing d y with
  | zero => exact testOK hb hx hd hy (by simpa only [verify] using p)
  | succ k ih =>
    rw [verify, Bool.or_eq_true] at p
    rcases p with pass|p
    · exact testOK hb hx hd hy pass
    split at p
    · obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp p
      rcases splitV hd with h|h
      · exact ih h hy l
      · exact ih h hy r
    · next cond =>
      have eq : tail = false := by
        cases tail
        · rfl
        · simp at cond
      subst tail
      change Valid y (b*x) ∧ y.hi ≤ 8*base at hy
      obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp p
      have m : mid y ≤ y.hi := by
        have h : y.lo ≤ y.hi := by exact_mod_cast hy.1.1.trans hy.1.2
        unfold mid
        omega
      rcases splitV hy.1 with h|h
      · exact ih hd (y:=left y) (show Valid (left y) (b*x) ∧ (left y).hi ≤ 8*base from
          ⟨h,m.trans hy.2⟩) l
      · exact ih hd (y:=right y) (show Valid (right y) (b*x) ∧ (right y).hi ≤ 8*base from
          ⟨h,hy.2⟩) r

theorem dValid (hb : 0 < b) (hx : x ∈ domain b) (h : coord b x ≤ 2) :
    Valid ⟨0,2*base⟩ (coord b x) := zeroV.betweenV twoV (dpos hb hx).le h

theorem strip {k : ℕ} (i : ℕ) (p : verify false ⟨0,2*base⟩ ⟨i*base,(i+1)*base⟩ k = true)
    (hi : i < 8) (hb : 0 < b) (hx : x ∈ domain b) (h : coord b x ≤ 2)
    (lo : i ≤ b*x) (hu : b*x ≤ (i:ℝ)+1) : slopeGoal b x := by
  apply verifyOK hb hx (dValid hb hx h) _ p
  change Valid ⟨i*base,(i+1)*base⟩ (b*x) ∧ (i+1)*base ≤ 8*base
  refine ⟨⟨?_,?_⟩,Nat.mul_le_mul_right base hi⟩
  · simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_right lo base_pos.le
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using mul_le_mul_of_nonneg_right hu base_pos.le

end Rect.Cert

