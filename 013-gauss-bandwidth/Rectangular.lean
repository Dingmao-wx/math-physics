import CoreRect
import Mathlib.Data.Complex.ExponentialBounds
open Real Set Filter Topology
noncomputable section
namespace Rect

def axis (D b z : ℝ) := density D b (0,D*z)
def axisF (D b z : ℝ) := log z-log (1-z)-2*log b+
    L 1 0 (D*z)-L b 0 (D-D*z)
def c (b z : ℝ) := b*(1-z)+z
def axisS (D b z : ℝ) := D^2*z*(1-z)*c b z
def axisH (b z : ℝ) := 1/z-1/(1-z)+(1-b)/c b z

variable {D b x : ℝ}

theorem cpos (hb : 0 < b) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < c b x :=
  add_pos (mul_pos hb (sub_pos.mpr hx.2)) hx.1

theorem dc (b x : ℝ) : HasDerivAt (c b) (1-b) x := by
  convert (((hasDerivAt_id' x).const_sub 1).const_mul b).add (hasDerivAt_id' x) using 1
  ring

theorem dAxisH (hb : 0 < b) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (axisH b) (-1/x^2-1/(1-x)^2-(1-b)^2/(c b x)^2) x := by
  have id := hasDerivAt_id' x
  have t := hasDerivAt_const x (1:ℝ)
  convert ((t.div id hx.1.ne').sub
    (t.div (id.const_sub 1) (sub_pos.mpr hx.2).ne')).add
    ((hasDerivAt_const x (1-b)).div (dc b x) (cpos hb hx).ne') using 1
  ring

theorem dAxisS (D : ℝ) (hb : 0 < b) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (axisS D b) (axisS D b x * axisH b x) x := by
  have h1 : 0 < x := hx.1
  have h2 := sub_pos.mpr hx.2
  have h3 := cpos hb hx
  have id := hasDerivAt_id' x
  convert (((id.const_mul (D^2)).mul (id.const_sub 1)).mul (dc b x)) using 1
  unfold axisH axisS
  field_simp
  <;> ring

theorem dAxisF (D b : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (axisF D b) ((1-axisS D b x)/(x*(1-x))) x := by
  have h1 : 0 < x := hx.1
  have h2 := sub_pos.mpr hx.2
  have id := hasDerivAt_id' x
  have d0 := hasDerivAt_const x (0:ℝ)
  have du := dscale D x
  convert ((((id.log h1.ne').sub ((id.const_sub 1).log h2.ne')).sub_const (2*log b)).add
    (rowDeriv 1 d0 du)).sub (rowDeriv b d0 (du.const_sub D)) using 1
  unfold axisS c
  simp only [mul_zero,zero_sub]
  field_simp
  <;> ring

theorem axisStep (hD : 0 < D) (hb : 0 < b) (hx : x ∈ Ioo (0:ℝ) 1)
    (he : deriv (axis D b) x = 0) : axisF D b x = 0 := by
  have d := (denDeriv D b (hasDerivAt_const x (0:ℝ)) (dscale D x)).deriv
  unfold axis at he
  rw [d] at he
  have eq : exp (L 1 0 (D*x))*x = b^2*exp (L b 0 (D-D*x))*(1-x) := by
    apply mul_left_cancel₀ (pow_pos hD 2).ne'
    linear_combination -he
  have h := congrArg Real.log eq
  rw [log_mul (exp_pos _).ne' hx.1.ne',
      log_mul (mul_pos (pow_pos hb 2) (exp_pos _)).ne' (sub_pos.mpr hx.2).ne',
      log_mul (pow_pos hb 2).ne' (exp_pos _).ne',log_pow,log_exp,log_exp] at h
  norm_num at h
  unfold axisF
  linarith

theorem axisChain (hD : 0 < D) (hb : 0 < b) :
    Chain (Ioo 0 1) (axis D b) (axisF D b) (axisS D b) (axisH b) where
  seg := fun ha hb _ hy => ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩
  cf := fun x _ => (denDeriv D b (hasDerivAt_const x (0:ℝ)) (dscale D x)).continuousAt
  cF := fun _ hx => (dAxisF D b hx).continuousAt
  cS := fun _ hx => (dAxisS D hb hx).continuousAt
  cH := fun _ hx => (dAxisH hb hx).continuousAt
  step₁ := fun _ hx => axisStep hD hb hx
  step₂ := by
    intro x hx e
    rw [(dAxisF D b hx).deriv] at e
    have h := (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right h)).symm
  step₃ := by
    intro x hx e
    rw [(dAxisS D hb hx).deriv] at e
    have h : 0 < axisS D b x := mul_pos
      (mul_pos (mul_pos (pow_pos hD 2) hx.1) (sub_pos.mpr hx.2)) (cpos hb hx)
    exact (mul_eq_zero.mp e).resolve_left h.ne'
  down := by
    intro x hx _
    refine ⟨_,?_,dAxisH hb hx⟩
    have t1 : -1/x^2 < 0 := div_neg_of_neg_of_pos (by norm_num) (pow_pos hx.1 _)
    have t2 := one_div_pos.mpr (pow_pos (sub_pos.mpr hx.2) 2)
    have t3 := div_nonneg (sq_nonneg (1-b)) (sq_nonneg (c b x))
    linarith

theorem noRight (hD : 0 < D) (hb : 0 < b) (le : b ≤ 1) (hx : 0 < x) (u : ℝ)
    (hm : IsLocalMax (density D b) (x,u)) : False := by
  have hr : 0 < th (b*x)-x := (onCurve hD hb hx hm).1.2
  have hp : 0 < b*x-th (b*x) := p_pos (mul_pos hb hx)
  linarith [mul_le_mul_of_nonneg_right le hx.le]

theorem improveRight {f g : ℝ → ℝ} {a v : ℝ} (ha : 0 < a)
    (df : ∀ t, HasDerivAt f (g t) t) (g0 : g 0 = 0)
    (dg : HasDerivAt g v 0) (hv : 0 < v) : ∃ t ∈ Ioo 0 a, f 0 < f t := by
  have lim := (hasDerivAt_iff_tendsto_slope.mp dg).mono_left (nhdsGT_le_nhdsNE 0)
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope g 0 t := lim.eventually (lt_mem_nhds hv)
  obtain ⟨d,hd,hd'⟩ := (nhdsGT_basis 0).eventually_iff.mp ev
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min ha hd)
  refine ⟨t,⟨ht,lt_of_lt_of_le ht' (min_le_left _ _)⟩,?_⟩
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f g ht
    (fun z _ => (df z).continuousAt.continuousWithinAt) (fun z _ => df z)
  have e := hd' (show u ∈ Ioo 0 d from
    ⟨hu.1,hu.2.trans (ht'.trans_le (min_le_right _ _))⟩)
  rw [slope_def_field,g0,sub_zero,sub_zero] at e
  have gu : 0 < g u := (div_pos_iff.mp e).resolve_right
    (by intro z; exact not_lt.mpr hu.1.le z.2) |>.1
  rw [h] at gu
  exact sub_pos.mp ((div_pos_iff.mp gu).resolve_right
    (by intro z; exact not_lt.mpr (sub_pos.mpr ht).le z.2) |>.1)

theorem axisRise (D u : ℝ) (hb : 1 < b) {a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Ioo 0 a, density D b (0,u) < density D b (t,u) := by
  let g := fun t => -exp (L 1 t u)*p t + b^2*exp (L b t (D-u))*r b t
  have df : ∀ t, HasDerivAt (fun z => density D b (z,u)) (g t) t := by
    intro t
    simpa only [g,mul_one,mul_zero,add_zero] using
      denDeriv D b (hasDerivAt_id' t) (hasDerivAt_const t u)
  have dg : HasDerivAt g (b^2*exp (L b 0 (D-u))*(b-1)) 0 := by
    have id := hasDerivAt_id' (0:ℝ)
    have d1 := (rowDeriv 1 id (hasDerivAt_const 0 u)).exp
    have d2 := (rowDeriv b id (hasDerivAt_const 0 (D-u))).exp
    have dr := ((dth (b*0)).comp 0 (dscale b 0)).sub id
    convert (d1.neg.mul (dp 0)).add ((d2.const_mul (b^2)).mul dr) using 1
    simp [r,p,th]
  have hb' : 0 < b := lt_trans zero_lt_one hb
  exact improveRight ha df (by simp [g,p,r,th]) dg
    (mul_pos (mul_pos (pow_pos hb' _) (exp_pos _)) (sub_pos.mpr hb))

theorem noAxis (D u : ℝ) (hb : 1 < b) (hm : IsLocalMax (density D b) (0,u)) : False := by
  have hv : IsLocalMax (fun t => density D b (t,u)) 0 :=
    hm.comp_continuous (g:=fun t => (t,u)) (by fun_prop)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), density D b (t,u) ≤ density D b (0,u) :=
    (show ∀ᶠ t in 𝓝 (0:ℝ), density D b (t,u) ≤ density D b (0,u) from hv).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨a, ha, he⟩ := (nhdsGT_basis 0).eventually_iff.mp h
  obtain ⟨t,ht,hi⟩ := axisRise D u hb ha
  exact not_le.mpr hi (he ht)

end Rect
open Real Set Filter Topology
noncomputable section
namespace Rect

theorem coverTwo {P : ℝ → Prop}
    (h : ∀ a b c, a < b → b < c → P a → P b → P c → False) :
    ∃ x y, ∀ z, P z → z = x ∨ z = y := by
  by_cases ex : ∃ x y : ℝ, x < y ∧ P x ∧ P y
  · obtain ⟨x,y,xy,px,py⟩ := ex
    refine ⟨x,y,?_⟩
    intro z pz
    rcases lt_trichotomy z x with l|e|r
    · exact (h z x y l xy pz px py).elim
    · exact Or.inl e
    rcases lt_trichotomy z y with l|e|r'
    · exact (h x z y r l px pz py).elim
    · exact Or.inr e
    exact (h x y z xy r' px py pz).elim
  by_cases px : ∃ x, P x
  · obtain ⟨x,hx⟩ := px
    refine ⟨x,x,?_⟩
    intro z hz
    rcases lt_trichotomy x z with l|e|r
    · exact (ex ⟨x,z,l,hx,hz⟩).elim
    · exact Or.inl e.symm
    exact (ex ⟨z,x,r,hz,hx⟩).elim
  exact ⟨0,0,fun z hz => (px ⟨z,hz⟩).elim⟩

theorem Chain.cover {s : Set ℝ} {f A B C : ℝ → ℝ} (h : Chain s f A B C) :
    ∃ x y : ℝ, ∀ z ∈ s, IsLocalMax f z → z = x ∨ z = y := by
  obtain ⟨x,y,e⟩ := coverTwo (P:=fun z => z ∈ s ∧ IsLocalMax f z)
    (fun _ _ _ ab bc a b c => h.noTriple a.1 b.1 c.1 ab bc a.2 b.2 c.2)
  exact ⟨x,y, fun z hz hm => e z ⟨hz,hm⟩⟩

def flip (z : ℝ × ℝ) := (-z.1,z.2)

theorem reflect {D b : ℝ} {z : ℝ × ℝ} (hm : IsLocalMax (density D b) z) :
    IsLocalMax (density D b) (flip z) := by
  have cf : ContinuousAt flip (flip z) := by unfold flip; fun_prop
  have hm' : IsLocalMax (density D b) (flip (flip z)) := by simpa [flip] using hm
  have eq : density D b ∘ flip = density D b := by
    funext t
    simp [Function.comp,flip,density,L,mul_neg]
  rw [← eq]
  exact hm'.comp_continuous cf

theorem mirror {D b x y : ℝ} (hm : IsLocalMax (density D b) (x,y)) :
    IsLocalMax (density D b) (-x,y) := by
  have h := reflect (D:=D) (b:=b) (z:=(x,y)) hm
  simpa only [flip] using h

theorem wideCover {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (le : b ≤ 1) :
    ∃ A B : ℝ × ℝ, ∀ z, IsLocalMax (density D b) z → z = A ∨ z = B := by
  obtain ⟨x,y,h⟩ := (axisChain hD hb).cover
  refine ⟨(0,D*x),(0,D*y),?_⟩
  rintro ⟨t,u⟩ hm
  rcases lt_trichotomy t 0 with l|e|r
  · exact (noRight hD hb le (neg_pos.mpr l) u (mirror (D:=D) (b:=b) (x:=t) (y:=u) hm)).elim
  · subst t
    obtain ⟨hu,hu',_⟩ := inRows hD hb hm
    have h0 : D*(u/D)=u := by field_simp
    have hm' : IsLocalMax (density D b) (0,D*(u/D)) := by rwa [h0]
    have mx : IsLocalMax (axis D b) (u/D) :=
      hm'.comp_continuous (g:=fun t => (0,D*t)) (by fun_prop)
    rcases h (u/D) ⟨div_pos hu hD,(div_lt_one hD).mpr hu'⟩ mx with a|a
    · left; rw [← a,h0]
    · right; rw [← a,h0]
  exact (noRight hD hb le r u hm).elim

theorem fourCover (shape : Shape) {D b : ℝ} (hD : 0 < D) (hb : 0 < b) :
    ∃ A B C E : ℝ × ℝ, ∀ z, IsLocalMax (density D b) z →
      z = A ∨ z = B ∨ z = C ∨ z = E := by
  rcases le_or_gt b 1 with le|gt
  · obtain ⟨A,B,h⟩ := wideCover hD hb le
    exact ⟨A,B,A,B,fun z hz => Or.inr (Or.inr (h z hz))⟩
  obtain ⟨x,y,h⟩ := (positiveChain shape hD hb).cover
  have cover : ∀ t u, 0 < t → IsLocalMax (density D b) (t,u) →
      (t,u) = curve D b x ∨ (t,u) = curve D b y := by
    intro t u ht hm
    obtain ⟨hs,hu⟩ := onCurve hD hb ht hm
    subst u
    have hc : ContinuousAt (curve D b) t :=
      continuousAt_id.prodMk (((qRate hb hs).deriv.const_mul D).continuousAt)
    have m : IsLocalMax (profile D b) t := by
      have hmc : IsLocalMax (density D b) (curve D b t) := by simpa only [curve] using hm
      exact IsLocalMax.comp_continuous (f:=density D b) (g:=curve D b) (b:=t) hmc hc
    rcases h t hs m with a|a
    · left; subst t; rfl
    · right; subst t; rfl
  refine ⟨curve D b x,curve D b y,flip (curve D b x), flip (curve D b y),?_⟩
  rintro ⟨t,u⟩ hm
  rcases lt_trichotomy t 0 with l|e|r
  · right; right
    rcases cover (-t) u (neg_pos.mpr l) (mirror (D:=D) (b:=b) (x:=t) (y:=u) hm) with a|a
    · left; rw [← a]; simp [flip]
    · right; rw [← a]; simp [flip]
  · subst t; exact (noAxis D u gt hm).elim
  rcases cover t u r hm with a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)

end Rect
open Real Set Filter Topology
noncomputable section
namespace Rect

theorem betterR {f : ℝ → ℝ} {a b v : ℝ} (ab : a < b)
    (df : HasDerivAt f v a) (hv : 0 < v) : ∃ z ∈ Ioo a b, f a < f z := by
  have hl := (hasDerivAt_iff_tendsto_slope.mp df).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨z,az,zb,h⟩ := rightWitness ab (hl.eventually (lt_mem_nhds hv))
  rw [slope_def_field] at h
  exact ⟨z,⟨az,zb⟩,sub_pos.mp ((div_pos_iff.mp h).resolve_right
    (by intro w; exact not_lt.mpr (sub_pos.mpr az).le w.2) |>.1)⟩

theorem betterL {f : ℝ → ℝ} {a b v : ℝ} (ab : a < b)
    (df : HasDerivAt f v b) (hv : v < 0) : ∃ z ∈ Ioo a b, f b < f z := by
  have ev : ∀ᶠ t in 𝓝[<] b, slope f b t < 0 :=
    (df.hasDerivWithinAt (s := Iio b)).limsup_slope_le' (lt_irrefl b) hv
  obtain ⟨z,zb,az,h⟩ := leftWitness ab ev
  rw [slope_def_field] at h
  exact ⟨z,⟨az,zb⟩,sub_pos.mp ((div_neg_iff.mp h).resolve_right
    (by intro w; exact not_lt.mpr (sub_neg.mpr zb).le w.2) |>.1)⟩

theorem continuousDen (D b : ℝ) : Continuous (density D b) := by
  unfold density L
  have aux (c : ℝ) : Continuous (fun z : ℝ × ℝ => log (cosh (c*z.1))) :=
    (continuous_cosh.comp (continuous_const.mul continuous_fst)).log
      (fun z => (cosh_pos _).ne')
  have h1 : Continuous (fun z : ℝ × ℝ => L 1 z.1 z.2) :=
    (aux 1).sub (by fun_prop)
  have h2 : Continuous (fun z : ℝ × ℝ => L b z.1 (D-z.2)) :=
    (aux b).sub (by fun_prop)
  exact h1.rexp.add (continuous_const.mul h2.rexp)

def verticalSlope (x u : ℝ) :=
  -exp (L 1 x u)*u+4*exp (L 2 x (4-u))*(4-u)

theorem slopeV (x u : ℝ) :
    HasDerivAt (fun z => density 4 2 (x,z)) (verticalSlope x u) u := by
  convert denDeriv 4 2 (hasDerivAt_const u x) (hasDerivAt_id' u) using 1
  unfold verticalSlope
  ring

theorem boxPeak {a b : ℝ} (ab : a < b)
    (ha : ∀ x ∈ Icc (0:ℝ) 1, 0 < verticalSlope x a)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, verticalSlope x b < 0) :
    ∃ x ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo a b, IsLocalMax (density 4 2) (x,u) := by
  obtain ⟨⟨x,u⟩,⟨hx,hu⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (show (Icc (0:ℝ) 1 ×ˢ Icc a b).Nonempty from
        ⟨(0,a),left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr ab.le⟩)
      (continuousDen 4 2).continuousOn
  change x ∈ Icc (0:ℝ) 1 at hx
  change u ∈ Icc a b at hu
  have mx : ∀ t ∈ Ioo (0:ℝ) 1, density 4 2 (t,u) ≤ density 4 2 (x,u) :=
    fun t ht => (isMaxOn_iff.mp hm) (t,u) ⟨Ioo_subset_Icc_self ht,hu⟩
  have mu : ∀ t ∈ Ioo a b, density 4 2 (x,t) ≤ density 4 2 (x,u) :=
    fun t ht => (isMaxOn_iff.mp hm) (x,t) ⟨hx,Ioo_subset_Icc_self ht⟩
  have xl : 0 < x := by
    rcases hx.1.eq_or_lt with e|e
    · subst x
      obtain ⟨t,ht,h⟩ := axisRise 4 u (show (1:ℝ) < 2 by norm_num) zero_lt_one
      exact (not_le.mpr h (mx t ht)).elim
    exact e
  have xr : x < 1 := by
    rcases hx.2.eq_or_lt with e|e
    · subst x
      have der := denDeriv 4 2 (hasDerivAt_id' 1) (hasDerivAt_const 1 u)
      simp only [mul_zero,add_zero,mul_one] at der
      have hr : r 2 1 < 0 := sub_neg.mpr (th_lt_one _)
      obtain ⟨t,ht,h⟩ := betterL zero_lt_one der
        (add_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) (p_pos zero_lt_one))
          (mul_neg_of_pos_of_neg (by positivity) hr))
      exact (not_le.mpr h (mx t ht)).elim
    exact e
  have ul : a < u := by
    rcases hu.1.eq_or_lt with e|e
    · subst u
      obtain ⟨t,ht,h⟩ := betterR ab (slopeV x a) (ha x hx)
      exact (not_le.mpr h (mu t ht)).elim
    exact e
  have ur : u < b := by
    rcases hu.2.eq_or_lt with e|e
    · subst u
      obtain ⟨t,ht,h⟩ := betterL ab (slopeV x b) (hb x hx)
      exact (not_le.mpr h (mu t ht)).elim
    exact e
  exact ⟨x,⟨xl,xr⟩,u,⟨ul,ur⟩,hm.isLocalMax
    (prod_mem_nhds (Icc_mem_nhds xl xr) (Icc_mem_nhds ul ur))⟩

theorem rowBounds {b x u : ℝ} (hb : 0 < b) (hx : x ∈ Icc (0:ℝ) 1) :
    -b*((2+u^2)/2) ≤ L b x u ∧ L b x u ≤ -b*(u^2/2) := by
  have h1 := log_nonneg (one_le_cosh (b*x))
  have hc : log (cosh (b*x)) ≤ b*x := by
    apply (log_le_iff_le_exp (cosh_pos _)).mpr
    rw [cosh_eq]
    have hh := mul_nonneg hb.le hx.1
    linarith [exp_le_exp.mpr (show -(b*x) ≤ b*x by linarith)]
  unfold L
  constructor
  · have ht : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    linarith [mul_le_mul_of_nonneg_left ht hb.le]
  · linarith [mul_nonneg hb.le (sq_nonneg (x-1))]

theorem twoBoxes :
    (∃ x ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (-1:ℝ) 1, IsLocalMax (density 4 2) (x,u)) ∧
    (∃ x ∈ Ioo (0:ℝ) 1, ∃ u ∈ Ioo (3:ℝ) 5, IsLocalMax (density 4 2) (x,u)) := by
  constructor
  · apply boxPeak (by norm_num)
    · intro x _
      unfold verticalSlope
      norm_num
      <;> linarith [exp_pos (L 1 x (-1)),exp_pos (L 2 x 5)]
    intro x hx
    have l := (rowBounds (u:=1) zero_lt_one hx).1
    have r := (rowBounds (u:=4-1) (show (0:ℝ)<2 by norm_num) hx).2
    have t : 12 < exp (L 1 x 1-L 2 x (4-1)) := by
      calc
        _ < exp ((4:ℕ) * (1:ℝ)) := by
          rw [exp_nat_mul]
          have e : 2 < exp 1 := by linarith [exp_one_gt_d9]
          exact lt_trans (by norm_num : (12:ℝ)<2^4) (pow_lt_pow_left₀ e (by norm_num) (by decide))
        _ ≤ _ := exp_le_exp.mpr (by norm_num at *; linarith)
    rw [exp_sub,lt_div_iff₀ (exp_pos _)] at t
    unfold verticalSlope
    linarith
  apply boxPeak (by norm_num)
  · intro x hx
    have l := (rowBounds (u:=3) zero_lt_one hx).2
    have r := (rowBounds (u:=4-3) (show (0:ℝ)<2 by norm_num) hx).1
    have t : exp (L 1 x 3) < exp (L 2 x (4-3)) := exp_lt_exp.mpr (by norm_num at l r ⊢; linarith)
    unfold verticalSlope
    rw [show (4:ℝ)-3 = 1 by norm_num] at t ⊢
    linarith only [t,exp_pos (L 1 x 3)]
  intro x _
  unfold verticalSlope
  linarith [exp_pos (L 1 x 5),exp_pos (L 2 x (4-5))]

end Rect

open Filter Real Set Topology
noncomputable section
namespace Rect

def turn (a : ℝ) (z : ℝ × ℝ) := (z.1,a-z.2)
def pair (b x u : ℝ) :=
  exp (-b*((x-1)^2+u^2)/2)+exp (-b*((x+1)^2+u^2)/2)

def gauss (a t : ℝ) (z : ℝ × ℝ) :=
  (pair 1 z.1 (z.2-a) + (1/t)*pair (1/t) z.1 (z.2+a))/(8*π)

def Peak (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :=
  IsLocalMax f x ∧ ∀ᶠ y in 𝓝 x, IsLocalMax f y → y=x

theorem pair_eq (b x u : ℝ) : pair b x u = 2*exp (L b x u) := by
  unfold L pair
  rw [sub_eq_add_neg (log (cosh (b*x))),exp_add,exp_log (cosh_pos _),cosh_eq]
  rw [show -b*((x-1)^2+u^2)/2=b*x+ -(b*((1+x^2+u^2)/2)) by ring,
      show -b*((x+1)^2+u^2)/2= -(b*x)+ -(b*((1+x^2+u^2)/2)) by ring,
      exp_add,exp_add]
  ring

theorem turnTurn (a : ℝ) (z : ℝ × ℝ) : turn a (turn a z) = z := by simp [turn]
theorem turnDen (a t : ℝ) (z : ℝ × ℝ) :
    gauss a t z = density (2*a) (1/t) (turn a z)/(4*π) := by
  unfold gauss density turn
  rw [pair_eq,pair_eq]
  change (2*exp (L 1 z.1 (z.2-a)) + 1/t*(2*exp (L (1/t) z.1 (z.2+a))))/(8*π) =
    (exp (L 1 z.1 (a-z.2)) + 1/t*exp (L (1/t) z.1 (2*a-(a-z.2))))/(4*π)
  rw [show 2*a-(a-z.2)=z.2+a by ring]
  unfold L
  rw [show (a-z.2)^2=(z.2-a)^2 by ring]
  ring

theorem maxTurn (a t : ℝ) (z : ℝ × ℝ) :
    IsLocalMax (gauss a t) z ↔ IsLocalMax (density (2*a) (1/t)) (turn a z) := by
  have pos : 0 < 4*π := by positivity
  constructor
  · intro h
    have hc : ContinuousAt (turn a) (turn a z) := by unfold turn; fun_prop
    have h' : IsLocalMax (gauss a t) (turn a (turn a z)) := by rwa [turnTurn]
    have e : ∀ᶠ w in 𝓝 (turn a z), gauss a t (turn a w) ≤ gauss a t (turn a (turn a z)) :=
      h'.comp_continuous hc
    exact e.mono fun w hw => by
      rw [turnDen,turnDen,turnTurn,turnTurn] at hw
      exact (div_le_div_iff_of_pos_right pos).mp hw
  · intro h
    have hc : ContinuousAt (turn a) z := by unfold turn; fun_prop
    have e : ∀ᶠ w in 𝓝 z, density (2*a) (1/t) (turn a w) ≤ density (2*a) (1/t) (turn a z) :=
      h.comp_continuous hc
    exact e.mono fun w hw => by
      change gauss a t w ≤ gauss a t z
      rw [turnDen,turnDen]
      exact div_le_div_of_nonneg_right hw pos.le

theorem upperFromShape (shape : Shape) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ∃ A B C E : ℝ × ℝ, ∀ z, IsLocalMax (gauss a t) z →
      z = A ∨ z = B ∨ z = C ∨ z = E := by
  obtain ⟨A,B,C,E,h⟩ := fourCover shape (show (0:ℝ)<2*a by positivity) (one_div_pos.mpr ht)
  refine ⟨turn a A,turn a B,turn a C,turn a E,?_⟩
  intro z hz
  have aux : ∀ v, turn a z = v → z = turn a v := by
    rintro v rfl
    exact (turnTurn _ _).symm
  exact (h _ ((maxTurn _ _ _).mp hz)).imp (aux A)
    (Or.imp (aux B) (Or.imp (aux C) (aux E)))

theorem isolate (shape : Shape) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    {z : ℝ × ℝ} (hm : IsLocalMax (gauss a t) z) : Peak (gauss a t) z := by
  obtain ⟨A,B,C,E,h⟩ := upperFromShape shape ha ht
  let s : Set (ℝ × ℝ) := {A,B,C,E}
  have hs : s.Finite := (((Set.finite_singleton E).insert C).insert B).insert A
  have closed : IsClosed (s \ {z}) := (hs.diff).isClosed
  have e : (s \ {z})ᶜ ∈ 𝓝 z := closed.isOpen_compl.mem_nhds (by simp)
  refine ⟨hm,?_⟩
  exact Filter.Eventually.mono (show ∀ᶠ y in 𝓝 z, y ∈ (s \ {z})ᶜ from e) fun y hy my =>
    Classical.byContradiction fun hne => hy ⟨(show y ∈ s by
      simpa only [s,mem_insert_iff,mem_singleton_iff] using h y my), hne⟩

theorem sharpFromShape (shape : Shape) :
    ∃ x y u v : ℝ, 0 < x ∧ 0 < y ∧ 0 < u ∧ v < 0 ∧
      Peak (gauss 2 (1/2)) (x,u) ∧ Peak (gauss 2 (1/2)) (-x,u) ∧
      Peak (gauss 2 (1/2)) (y,v) ∧ Peak (gauss 2 (1/2)) (-y,v) := by
  obtain ⟨⟨x,hx,s,hs,m⟩,⟨y,hy,t,ht,n⟩⟩ := twoBoxes
  have lift : ∀ z, IsLocalMax (density 4 2) z → Peak (gauss 2 (1/2)) (turn 2 z) := by
    intro z hm
    apply isolate shape (by norm_num) (by norm_num)
    rw [maxTurn,turnTurn]
    norm_num
    exact hm
  have lm := lift (x,s) m
  have lm' := lift (-x,s) (mirror (x:=x) (y:=s) m)
  have ln := lift (y,t) n
  have ln' := lift (-y,t) (mirror (x:=y) (y:=t) n)
  simp only [turn] at lm lm' ln ln'
  exact ⟨x,y,2-s,2-t,hx.1,hy.1,by linarith [hs.2],by linarith [ht.1],
    lm,lm',ln,ln'⟩

end Rect
