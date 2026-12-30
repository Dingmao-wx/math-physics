import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
noncomputable section
open Real Set Filter Topology
namespace StarGap

def b (x : ℝ) := 1 - 2*x
def ct (a : ℝ) := cos a / sin a
def Sec (α x j k : ℝ) := 2 * ct (k*x) + ct (k*b x-j) + α/k
def Window (x j k : ℝ) := 0 < k*x ∧ k*x < π ∧ 0 < k*b x-j ∧ k*b x-j < π
def Domain (x j : ℝ) := 0 < x ∧ 0 < b x ∧ 0 ≤ j ∧ j*x < π*b x



variable {x j α k l : ℝ}

lemma ct_anti (ha : 0 < k) (hb : l < π) (h : k < l) : ct l < ct k := by
  have h1 := sin_pos_of_pos_of_lt_pi ha (h.trans hb)
  have h2 := sin_pos_of_pos_of_lt_pi (ha.trans h) hb
  rw [ct, ct, div_lt_div_iff₀ h2 h1]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show l-k < π by linarith)
  rw [sin_sub] at hs
  linarith

lemma ct_surj (r : ℝ) : ∃ a : ℝ, 0 < a ∧ a < π ∧ ct a = r := by
  refine ⟨π/2 - arctan r, sub_pos.mpr (arctan_lt_pi_div_two r), ?_, ?_⟩
  · linarith [neg_pi_div_two_lt_arctan r]
  · rw [ct, cos_pi_div_two_sub, sin_pi_div_two_sub, ← tan_eq_sin_div_cos, tan_arctan]

lemma Window.pos (d : Domain x j) (h : Window x j k) : 0 < k :=
  pos_of_mul_pos_left h.1 d.1.le

lemma anti (d : Domain x j) (ha : 0 ≤ α) (hk : Window x j k) (hl : Window x j l)
    (h : k < l) : Sec α x j l < Sec α x j k := by
  have h1 := ct_anti hk.1 hl.2.1 (mul_lt_mul_of_pos_right h d.1)
  have h2 := ct_anti hk.2.2.1 hl.2.2.2
    (sub_lt_sub_right (mul_lt_mul_of_pos_right h d.2.1) j)
  have h3 := div_le_div_of_nonneg_left ha (hk.pos d) h.le
  unfold Sec
  linarith

def lo (x j : ℝ) := j/b x
def hi (x j : ℝ) := min (π/x) ((π+j)/b x)

lemma window_iff (d : Domain x j) : Window x j k ↔ k ∈ Ioo (lo x j) (hi x j) := by
  have hx := d.1
  have hb := d.2.1
  simp only [mem_Ioo, lo, hi, lt_min_iff, div_lt_iff₀ hb, lt_div_iff₀ hx, lt_div_iff₀ hb]
  constructor
  · rintro ⟨_,h,g,f⟩
    exact ⟨by linarith,h,by linarith⟩
  · rintro ⟨h,g,f⟩
    have hp := pos_of_mul_pos_left (d.2.2.1.trans_lt h) hb.le
    exact ⟨mul_pos hp hx,g,by linarith,by linarith⟩

lemma lo_hi (d : Domain x j) : lo x j < hi x j := by
  unfold lo hi
  exact lt_min ((div_lt_div_iff₀ d.2.1 d.1).mpr d.2.2.2)
    ((div_lt_div_iff_of_pos_right d.2.1).mpr (by linarith [pi_pos]))

lemma root_exists (d : Domain x j) (ha : 0 ≤ α) :
    ∃ k, Window x j k ∧ Sec α x j k = 0 := by
  have hx := d.1
  have hb := d.2.1
  obtain ⟨m,hm,hm'⟩ := exists_between (lo_hi d)
  have wm := (window_iff d).mpr ⟨hm,hm'⟩
  have mp := wm.pos d
  obtain ⟨e,ep,el,he⟩ := ct_surj (-2 * ct (m*x))
  obtain ⟨p,lp,pf⟩ := exists_between (lt_min hm
    (show lo x j < (e+j)/b x from (div_lt_div_iff_of_pos_right hb).mpr (by linarith)))
  have pm := (lt_min_iff.mp pf).1
  have wp := (window_iff d).mpr ⟨lp,pm.trans hm'⟩
  have sp : 0 < Sec α x j p := by
    have t := (lt_div_iff₀ hb).mp (lt_min_iff.mp pf).2
    have c := ct_anti wp.2.2.1 el (show p*b x-j < e by linarith)
    have a := ct_anti wp.1 wm.2.1 (mul_lt_mul_of_pos_right pm hx)
    unfold Sec
    linarith [div_nonneg ha (wp.pos d).le]
  obtain ⟨f,fp,fl,hf⟩ := ct_surj ((-ct (m*b x-j) - α/m)/2)
  obtain ⟨g,gp,gl,hg⟩ := ct_surj (-2*ct (m*x) - α/m)
  have choose : ∃ q, m < q ∧ q < hi x j ∧ (f < q*x ∨ g < q*b x-j) := by
    rcases le_total (π/x) ((π+j)/b x) with h|h
    · have heq : hi x j = π/x := min_eq_left h
      obtain ⟨q,u,v⟩ := exists_between (max_lt hm'
        (show f/x < hi x j by rw [heq]; exact (div_lt_div_iff_of_pos_right hx).mpr fl))
      exact ⟨q,(max_lt_iff.mp u).1,v,Or.inl ((div_lt_iff₀ hx).mp (max_lt_iff.mp u).2)⟩
    · have heq : hi x j = (π+j)/b x := min_eq_right h
      obtain ⟨q,u,v⟩ := exists_between (max_lt hm'
        (show (g+j)/b x < hi x j by rw [heq]; exact (div_lt_div_iff_of_pos_right hb).mpr (by linarith)))
      have i := (div_lt_iff₀ hb).mp (max_lt_iff.mp u).2
      exact ⟨q,(max_lt_iff.mp u).1,v,Or.inr (by linarith)⟩
  obtain ⟨q,mq,qh,hq⟩ := choose
  have wq := (window_iff d).mpr ⟨hm.trans mq,qh⟩
  have sq : Sec α x j q < 0 := by
    have a := ct_anti wm.1 wq.2.1 (mul_lt_mul_of_pos_right mq hx)
    have c := ct_anti wm.2.2.1 wq.2.2.2 (sub_lt_sub_right (mul_lt_mul_of_pos_right mq hb) j)
    have i := div_le_div_of_nonneg_left ha mp mq.le
    unfold Sec
    rcases hq with h|h
    · linarith [ct_anti fp wq.2.1 h]
    · linarith [ct_anti gp wq.2.2.2 h]
  have wi : ∀ k ∈ Icc p q, Window x j k := fun _ h =>
    (window_iff d).mpr ⟨lp.trans_le h.1, h.2.trans_lt qh⟩
  have con : ContinuousOn (Sec α x j) (Icc p q) := by
    intro k hk
    have a := wi k hk
    apply ContinuousAt.continuousWithinAt
    have s := (sin_pos_of_pos_of_lt_pi a.1 a.2.1).ne'
    have t := (sin_pos_of_pos_of_lt_pi a.2.2.1 a.2.2.2).ne'
    have u := (a.pos d).ne'
    unfold Sec ct
    fun_prop (disch := assumption)
  obtain ⟨k,hk,h⟩ := intermediate_value_Icc' (pm.trans mq).le con ⟨sq.le,sp.le⟩
  exact ⟨k,wi k hk,h⟩

def freq (α x j : ℝ) : ℝ := by
  classical
  exact if h : Domain x j ∧ 0 ≤ α then (root_exists h.1 h.2).choose else 0

lemma freq_spec (d : Domain x j) (ha : 0 ≤ α) :
    Window x j (freq α x j) ∧ Sec α x j (freq α x j) = 0 := by
  unfold freq
  rw [dif_pos (And.intro d ha)]
  exact (root_exists d ha).choose_spec

lemma freq_eq (d : Domain x j) (ha : 0 ≤ α) (w : Window x j k)
    (s : Sec α x j k = 0) : freq α x j = k := by
  obtain ⟨u,v⟩ := freq_spec d ha
  rcases lt_trichotomy (freq α x j) k with h|h|h
  · linarith [anti d ha u w h]
  · exact h
  · linarith [anti d ha w u h]



lemma domain_open (d : Domain x j) : ∀ᶠ y in 𝓝 x, Domain y j := by
  have c : Continuous b := by unfold b; fun_prop
  have f : Continuous (fun y => π*b y - j*y) := by fun_prop
  filter_upwards [eventually_gt_nhds d.1, c.continuousAt.eventually (eventually_gt_nhds d.2.1),
    (f.continuousAt (x := x)).eventually (eventually_gt_nhds (sub_pos.mpr d.2.2.2))] with y h g i
  exact ⟨h,g,d.2.2.1,sub_pos.mp i⟩

lemma window_open (w : Window x j k) : ∀ᶠ y in 𝓝 x, Window y j k := by
  have c : Continuous (fun y => k*y) := by fun_prop
  have e : Continuous (fun y => k*b y-j) := by unfold b; fun_prop
  filter_upwards [(c.continuousAt (x := x)).eventually
    (Ioo_mem_nhds w.1 w.2.1), (e.continuousAt (x := x)).eventually
    (Ioo_mem_nhds w.2.2.1 w.2.2.2)] with y h g
  exact ⟨h.1,h.2,g.1,g.2⟩

lemma sec_cont (w : Window x j k) (p : 0 < k) :
    ContinuousAt (fun z : ℝ × ℝ => Sec z.1 z.2 j k) (α,x) := by
  have s := (sin_pos_of_pos_of_lt_pi w.1 w.2.1).ne'
  have t := (sin_pos_of_pos_of_lt_pi w.2.2.1 w.2.2.2).ne'
  unfold Sec ct
  unfold b
  fun_prop (disch := first | exact s | exact t | exact p.ne')

set_option maxHeartbeats 450000 in
/-- Bracketing avoids any global inverse-function hypotheses. -/
lemma freq_limit {ι : Type} {L : Filter ι} {a y : ι → ℝ}
    (d : Domain x j) (ha : 0 ≤ α) (ta : Tendsto a L (𝓝 α))
    (ty : Tendsto y L (𝓝 x)) (ea : ∀ᶠ i in L, 0 ≤ a i) :
    Tendsto (fun i => freq (a i) (y i) j) L (𝓝 (freq α x j)) := by
  obtain ⟨w,s⟩ := freq_spec d ha
  have m := (window_iff d).mp w
  have test : ∀ q, Window x j q →
      Tendsto (fun i => Sec (a i) (y i) j q) L (𝓝 (Sec α x j q)) := by
    intro q wq
    have s1 := (sin_pos_of_pos_of_lt_pi wq.1 wq.2.1).ne'
    have s2 := (sin_pos_of_pos_of_lt_pi wq.2.2.1 wq.2.2.2).ne'
    have t1 : Tendsto (fun i => q*y i) L (𝓝 (q*x)) := tendsto_const_nhds.mul ty
    have tb : Tendsto (fun i => b (y i)) L (𝓝 (b x)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul ty)
    have t2 : Tendsto (fun i => q*b (y i)-j) L (𝓝 (q*b x-j)) :=
      (tendsto_const_nhds.mul tb).sub tendsto_const_nhds
    exact ((tendsto_const_nhds.mul (((continuous_cos.tendsto _).comp t1).div ((continuous_sin.tendsto _).comp t1) s1)).add
      (((continuous_cos.tendsto _).comp t2).div ((continuous_sin.tendsto _).comp t2) s2)).add (ta.div tendsto_const_nhds (wq.pos d).ne')
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨q,h,qk⟩ := exists_between (max_lt hr m.1)
    have wq := (window_iff d).mpr ⟨(max_lt_iff.mp h).2,qk.trans m.2⟩
    have hp : 0 < Sec α x j q := by linarith [anti d ha wq w qk]
    have u : Tendsto (fun i => Sec (a i) (y i) j q) L (𝓝 (Sec α x j q)) :=
      test q wq
    filter_upwards [ea,ty.eventually (domain_open d),ty.eventually (window_open wq),
      u.eventually (eventually_gt_nhds hp)] with i ai di qi si
    apply (max_lt_iff.mp h).1.trans
    obtain ⟨wi,ei⟩ := freq_spec di ai
    rcases lt_trichotomy q (freq (a i) (y i) j) with e|e|e
    · exact e
    · rw [e] at si; linarith
    · linarith [anti di ai wi qi e]
  · intro r hr
    obtain ⟨q,kq,h⟩ := exists_between (lt_min hr m.2)
    have wq := (window_iff d).mpr ⟨m.1.trans kq,(lt_min_iff.mp h).2⟩
    have hp : Sec α x j q < 0 := by linarith [anti d ha w wq kq]
    have u : Tendsto (fun i => Sec (a i) (y i) j q) L (𝓝 (Sec α x j q)) :=
      test q wq
    filter_upwards [ea,ty.eventually (domain_open d),ty.eventually (window_open wq),
      u.eventually (eventually_lt_nhds hp)] with i ai di qi si
    apply lt_trans _ (lt_min_iff.mp h).1
    obtain ⟨wi,ei⟩ := freq_spec di ai
    rcases lt_trichotomy (freq (a i) (y i) j) q with e|e|e
    · exact e
    · rw [← e] at si; linarith
    · linarith [anti di ai qi wi e]


lemma ct_deriv (a : ℝ) (h : sin a ≠ 0) :
    HasDerivAt ct (-(1+ct a^2)) a := by
  unfold ct
  convert (hasDerivAt_cos a).div (hasDerivAt_sin a) h using 1
  field_simp
  nlinarith [sin_sq_add_cos_sq a]

def U (x k : ℝ) := -k*ct (k*x)
def V (x j k : ℝ) := k*ct (k*b x-j)
def A (x k : ℝ) := k^2 + U x k ^ 2
def D (x j k : ℝ) := V x j k ^ 2 - U x k ^ 2
def T (α x j k : ℝ) := A x k + α + b x * D x j k

lemma v_eq (h : Sec α x j k = 0) (kp : 0 < k) :
    V x j k = 2 * U x k - α := by
  unfold Sec at h
  field_simp at h
  unfold V U
  linarith

lemma t_alt : T α x j k = 2*x*A x k + b x * (k^2 + V x j k ^ 2) + α := by
  unfold T A D b
  ring

lemma t_pos (d : Domain x j) (ha : 0 ≤ α) (kp : 0 < k) :
    0 < T α x j k := by
  rw [t_alt]
  have := d.1
  have := d.2.1
  unfold A
  positivity

lemma ct_sl (a : ℝ) (h : sin a ≠ 0) :
    Tendsto (dslope ct a) (𝓝 a) (𝓝 (-(1+ct a^2))) := by
  have c := ct_deriv a h
  have v := (continuousAt_dslope_same.mpr c.differentiableAt).tendsto
  rwa [dslope_same,c.deriv] at v



lemma implicit_step {y β : ℝ} (kp : 0 < k) (lp : 0 < l)
    (s : Sec α x j k = 0) (t : Sec β y j l = 0) :
    let u := dslope ct (k*x) (l*y)
    let v := dslope ct (k*b x-j) (l*b y-j)
    (l-k)*(2*y*u + b y*v - α/(l*k)) =
      (y-x)*(2*k*(v-u)) - (β-α)/l := by
  have u := sub_smul_dslope ct (k*x) (l*y)
  have v := sub_smul_dslope ct (k*b x-j) (l*b y-j)
  simp only [smul_eq_mul] at u v
  have a : (l-k)*(α/(l*k)) = α/k - α/l := by field_simp; ring
  dsimp only
  rw [mul_sub, a, sub_div]
  unfold Sec at s t
  unfold b at *
  linarith only [u,v,s,t]

lemma freq_deriv {a y : ℝ → ℝ} {r da dy : ℝ}
    (d : Domain (y r) j) (ha : 0 ≤ a r) (ea : ∀ᶠ i in 𝓝 r, 0 ≤ a i)
    (hα : HasDerivAt a da r) (hy : HasDerivAt y dy r) :
    let k := freq (a r) (y r) j
    HasDerivAt (fun i => freq (a i) (y i) j)
      ((dy*2*k*D (y r) j k + da*k)/T (a r) (y r) j k) r := by
  let f := fun i => freq (a i) (y i) j
  let K := f r
  let X := y r
  let C := a r
  have tf : Tendsto f (𝓝 r) (𝓝 K) :=
    freq_limit d ha hα.continuousAt hy.continuousAt ea
  obtain ⟨w,s⟩ := freq_spec d ha
  have kp : 0 < K := w.pos d
  have tp : 0 < T C X j K := t_pos d ha kp
  let R := -(1 + ct (K*X)^2)
  let S := -(1 + ct (K*b X-j)^2)
  let u := fun i => dslope ct (K*X) (f i*y i)
  let v := fun i => dslope ct (K*b X-j) (f i*b (y i)-j)
  have ty : Tendsto y (𝓝 r) (𝓝 X) := hy.continuousAt
  have tb : Tendsto (fun i => b (y i)) (𝓝 r) (𝓝 (b X)) := by
    unfold b
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ty)
  have tu : Tendsto u (𝓝 r) (𝓝 R) :=
    (ct_sl _ (sin_pos_of_pos_of_lt_pi w.1 w.2.1).ne').comp (tf.mul ty)
  have tv : Tendsto v (𝓝 r) (𝓝 S) :=
    (ct_sl _ (sin_pos_of_pos_of_lt_pi w.2.2.1 w.2.2.2).ne').comp
      ((tf.mul tb).sub tendsto_const_nhds)
  let den := fun i => 2*y i*u i+b (y i)*v i-C/(f i*K)
  let M := 2*X*R+b X*S-C/(K*K)
  have td : Tendsto den (𝓝 r) (𝓝 M) :=
    (((tendsto_const_nhds.mul ty).mul tu).add (tb.mul tv)).sub
      (tendsto_const_nhds.div (tf.mul tendsto_const_nhds) (mul_pos kp kp).ne')
  have eM : M = -T C X j K/K^2 := by
    unfold M R S
    rw [t_alt]
    unfold A U V
    field_simp
    ring
  have nz : M ≠ 0 := by rw [eM]; exact div_ne_zero (neg_ne_zero.mpr tp.ne') (pow_ne_zero _ kp.ne')
  have c := (((hasDerivAt_iff_tendsto_slope.mp hy).mul
    (tendsto_const_nhds (x := 2*K) |>.mul ((tv.sub tu).mono_left nhdsWithin_le_nhds))).sub
    ((hasDerivAt_iff_tendsto_slope.mp hα).div (tf.mono_left nhdsWithin_le_nhds) kp.ne')).div
    (td.mono_left nhdsWithin_le_nhds) nz
  have res : (dy*(2*K*(S-R))-da/K)/M = (dy*2*K*D X j K+da*K)/T C X j K := by
    rw [eM]
    unfold D U V S R
    field_simp
    ring
  change HasDerivAt f ((dy*2*K*D X j K+da*K)/T C X j K) r
  rw [← res, hasDerivAt_iff_tendsto_slope]
  apply c.congr'
  filter_upwards [self_mem_nhdsWithin, (ea.and ((ty.eventually (domain_open d)).and
    (td.eventually (eventually_ne_nhds nz)))).filter_mono nhdsWithin_le_nhds] with i h g
  have ir : i-r ≠ 0 := sub_ne_zero.mpr (show i ≠ r from h)
  obtain ⟨wi,si⟩ := freq_spec g.2.1 g.1
  have fi : 0 < f i := wi.pos g.2.1
  have eq : (f i-K)*den i = (y i-X)*(2*K*(v i-u i)) - (a i-C)/f i :=
    implicit_step kp fi s si
  change (slope y r i * (2*K*(v i-u i)) - slope a r i/f i)/den i = slope f r i
  rw [div_eq_iff g.2.2,slope_def_field,slope_def_field,slope_def_field]
  change (y i-X)/(i-r)*(2*K*(v i-u i))-(a i-C)/(i-r)/f i = (f i-K)/(i-r)*den i
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_right_comm,← sub_div,eq]

end StarGap




namespace StarGap
variable {f : ℝ → ℝ} {a b : ℝ}

def Up (f : ℝ → ℝ) (a : ℝ) := ∃ d, 0 < d ∧ HasDerivAt f d a

lemma Up.right (h : Up f a) (e : f a = 0) :
    ∀ᶠ x in 𝓝[>] a, 0 < f x := by
  obtain ⟨d,p,hd⟩ := h
  have u := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[>] a ≤ 𝓝[≠] a from nhdsWithin_mono _ (fun _ hx => ne_of_gt hx)))
  filter_upwards [u.eventually (eventually_gt_nhds p),self_mem_nhdsWithin] with x h hx
  rw [slope_def_field, e, sub_zero] at h
  exact ((div_pos_iff.mp h).resolve_right (fun v => not_lt_of_ge (sub_pos.mpr (show a < x from hx)).le v.2)).1

lemma Up.left (h : Up f a) (e : f a = 0) :
    ∀ᶠ x in 𝓝[<] a, f x < 0 := by
  obtain ⟨d,p,hd⟩ := h
  have u := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (show 𝓝[<] a ≤ 𝓝[≠] a from nhdsWithin_mono _ (fun _ hx => ne_of_lt hx)))
  filter_upwards [u.eventually (eventually_gt_nhds p),self_mem_nhdsWithin] with x h hx
  rw [slope_def_field, e, sub_zero] at h
  exact (div_pos_iff.mp h).resolve_left (fun v => not_lt_of_ge (sub_neg.mpr (show x < a from hx)).le v.2) |>.1

lemma no_fall (ab : a < b) (ha : 0 ≤ f a) (hb : f b ≤ 0)
    (hf : ContinuousOn f (Icc a b)) (hu : ∀ x ∈ Icc a b, f x = 0 → Up f x) : False := by
  have ini : ∃ y ∈ Ico a b, 0 < f y := by
    rcases ha.eq_or_lt with e|h
    · obtain ⟨y,p,q,r⟩ := (((hu a ⟨le_rfl,ab.le⟩ e.symm).right e.symm).and
        ((show ∀ᶠ t in 𝓝[>] a, a < t from self_mem_nhdsWithin).and (eventually_lt_nhds ab |>.filter_mono nhdsWithin_le_nhds))).exists
      exact ⟨y,⟨le_of_lt q,r⟩,p⟩
    · exact ⟨a,⟨le_rfl,ab⟩,h⟩
  obtain ⟨y,⟨ay,yb⟩,py⟩ := ini
  have hy := hf.mono (Icc_subset_Icc ay le_rfl)
  let Z := Icc y b ∩ f ⁻¹' {0}
  have c : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨z,wz,ez⟩ := intermediate_value_Icc' yb.le hy ⟨hb,py.le⟩
  obtain ⟨u,⟨wu,eu⟩,low⟩ := c.exists_isLeast ⟨z,wz,ez⟩
  change f u = 0 at eu
  have yu : y < u := wu.1.lt_of_ne (by rintro rfl; linarith)
  have r := (hu u ⟨ay.trans wu.1,wu.2⟩ eu).left eu
  obtain ⟨v,pv,vu,yv⟩ := (r.and ((show ∀ᶠ t in 𝓝[<] u, t < u from self_mem_nhdsWithin).and
    ((eventually_gt_nhds yu).filter_mono nhdsWithin_le_nhds))).exists
  have vb := (show v < u from vu).le.trans wu.2
  obtain ⟨t,wt,et⟩ := intermediate_value_Icc' yv.le
    (hy.mono (Icc_subset_Icc le_rfl vb)) ⟨pv.le,py.le⟩
  exact not_le_of_gt (wt.2.trans_lt vu) (low (show t ∈ Z from ⟨⟨wt.1,wt.2.trans vb⟩,et⟩))

theorem unique_up (hf : ContinuousOn f (Ioo a b))
    (hu : ∀ x ∈ Ioo a b, f x = 0 → Up f x)
    (ini : ∃ u ∈ Ioo a b, f u < 0) (fin : ∃ v ∈ Ioo a b, 0 < f v) :
    ∃ p ∈ Ioo a b, f p = 0 ∧ (∀ x ∈ Ioo a p, f x < 0) ∧
      (∀ x ∈ Ioo p b, 0 < f x) := by
  have h : ∀ u v, a < u → v < b → u < v → 0 ≤ f u → f v ≤ 0 → False := by
    intro u v au vb uv pu nv
    have sub : Icc u v ⊆ Ioo a b := fun _ h => ⟨au.trans_le h.1,h.2.trans_lt vb⟩
    exact no_fall uv pu nv (hf.mono sub) (fun x hx => hu x (sub hx))
  obtain ⟨u,h1,n⟩ := ini
  obtain ⟨v,h2,p⟩ := fin
  have uv : u < v := by
    rcases lt_trichotomy u v with e|e|e
    · exact e
    · subst v; linarith
    · exact (h v u h2.1 h1.2 e p.le n.le).elim
  have sub : Icc u v ⊆ Ioo a b := fun _ q => ⟨h1.1.trans_le q.1,q.2.trans_lt h2.2⟩
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc uv.le (hf.mono sub) ⟨n.le,p.le⟩
  exact ⟨z,sub hz,ez,fun x hx => lt_of_not_ge (fun g =>
    h x z hx.1 (sub hz).2 hx.2 g ez.le),fun x hx => lt_of_not_ge (fun g =>
    h z x (sub hz).1 hx.2 hx.1 ez.ge g)⟩
end StarGap




namespace StarGap

variable {x j α k : ℝ}

def energy (α j x : ℝ) := freq α x j ^ 2
def speed (α j x : ℝ) :=
  4 * energy α j x * D x j (freq α x j) / T α x j (freq α x j)
def gap (α x : ℝ) :=
  (if x < 1/3 then energy α π x else (π/x)^2) - energy α 0 x

lemma dom0 (h : x ∈ Ioo (0:ℝ) (1/2)) : Domain x 0 := by
  have p : 0 < b x := by unfold b; linarith [h.2]
  exact ⟨h.1,p,le_rfl,by rw [zero_mul]; exact mul_pos pi_pos p⟩

lemma domπ (h : x ∈ Ioo (0:ℝ) (1/3)) : Domain x π := by
  have p : x < b x := by unfold b; linarith [h.2]
  exact ⟨h.1,h.1.trans p,pi_pos.le,mul_lt_mul_of_pos_left p pi_pos⟩

lemma left_dom (h : x ∈ Ioo (0:ℝ) (1/3)) : Domain x 0 :=
  dom0 ⟨h.1,by linarith [h.2]⟩

lemma ordering (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    freq α x 0 < freq α x π := by
  have g := (freq_spec (left_dom h) ha).1.2.2.2
  have f := (freq_spec (domπ h) ha).1.2.2.1
  exact lt_of_mul_lt_mul_right (show freq α x 0 * b x < freq α x π * b x by linarith)
    (domπ h).2.1.le

lemma energy_deriv (ha : 0 ≤ α) (d : Domain x j) :
    HasDerivAt (energy α j) (speed α j x) x := by
  have v := freq_deriv (a := fun _ => α) (y := fun t => t) (r := x) d ha
    (Eventually.of_forall fun _ => ha) (hasDerivAt_const x α) (hasDerivAt_id' x)
  convert v.pow 2 using 1
  unfold speed energy
  dsimp
  ring

lemma energy_α (ha : 0 < α) (d : Domain x j) :
    HasDerivAt (fun t => energy t j x)
      (2*energy α j x / T α x j (freq α x j)) α := by
  have v := freq_deriv (a := fun t => t) (y := fun _ => x) (r := α) d ha.le
    ((eventually_gt_nhds ha).mono fun _ h => h.le) (hasDerivAt_id' α) (hasDerivAt_const α x)
  convert v.pow 2 using 1
  unfold energy
  dsimp
  ring

lemma gap_pos (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2)) : 0 < gap α x := by
  have w := (freq_spec (dom0 h) ha).1
  have p := w.pos (dom0 h)
  unfold gap
  split
  next hl =>
    have u := ordering ha ⟨h.1,hl⟩
    unfold energy
    nlinarith
  next =>
    have u := (lt_div_iff₀ h.1).mpr w.2.1
    unfold energy
    nlinarith

lemma left_gap (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    HasDerivAt (gap α) (speed α π x - speed α 0 x) x := by
  apply ((energy_deriv ha (domπ h)).sub (energy_deriv ha (left_dom h))).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds h.2] with y hy
  simp only [gap, if_pos hy, Pi.sub_apply]

lemma right_gap (ha : 0 ≤ α) (h : x ∈ Ioo (1/3:ℝ) (1/2)) :
    deriv (gap α) x < 0 := by
  have xp : 0 < x := by linarith [h.1]
  have d := dom0 ⟨xp,h.2⟩
  have w := (freq_spec d ha).1
  have k := w.pos d
  have tp := t_pos d ha k
  have hd : HasDerivAt (fun y : ℝ => (π/y)^2) (-2*(π/x)^2/x) x := by
    convert ((hasDerivAt_const x π).div (hasDerivAt_id' x) xp.ne').pow 2 using 1
    dsimp
    field_simp
    ring
  have hdg : HasDerivAt (gap α) (-2*(π/x)^2/x-speed α 0 x) x := by
    apply (hd.sub (energy_deriv ha d)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h.1] with y hy
    simp only [gap, if_neg (not_lt_of_ge hy.le), Pi.sub_apply]
  rw [hdg.deriv, sub_neg]
  have g := gap_pos ha ⟨xp,h.2⟩
  rw [gap,if_neg (not_lt_of_ge h.1.le),sub_pos] at g
  have aux : 0 < T α x 0 (freq α x 0) + 2*x*D x 0 (freq α x 0) := by
    rw [show T α x 0 (freq α x 0) + 2*x*D x 0 (freq α x 0) =
      freq α x 0 ^ 2 + V x 0 (freq α x 0)^2 + α by unfold T A D b; ring]
    positivity
  have ep : 0 < energy α 0 x := pow_pos k _
  unfold speed
  rw [div_lt_div_iff₀ xp tp]
  linarith only [mul_pos ep aux,mul_lt_mul_of_pos_right g tp]

theorem right_decrease (ha : 0 ≤ α) :
    StrictAntiOn (gap α) (Ioo (1/3:ℝ) (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x h
    exact (differentiableAt_of_deriv_ne_zero (right_gap ha h).ne).continuousAt.continuousWithinAt
  · intro x h
    exact right_gap ha (interior_subset h)
end StarGap



namespace StarGap

variable {x j α k : ℝ}

lemma dom_smooth (d : Domain x j) (ha : 0 ≤ α) :
    HasDerivAt (fun t => freq α t j) (2*freq α x j*D x j (freq α x j) / T α x j (freq α x j)) x := by
  have v := freq_deriv (a := fun _ => α) (y := fun t => t) (r := x) d ha
    (Eventually.of_forall fun _ => ha) (hasDerivAt_const x α) (hasDerivAt_id' x)
  simpa only [one_mul,zero_mul,add_zero] using v

def u (α j x : ℝ) := U x (freq α x j)
def disc (α u : ℝ) := (3*u-α)*(u-α)
def weight (α j x : ℝ) :=
  (energy α j x + u α j x ^2 + α)/disc α (u α j x)
def Q (α z u : ℝ) := (3*z-1)*u-2*α*z
def H (b z : ℝ) := z*(z+1)/(z+b)
def m (α z u E : ℝ) := 1-(α-2*u/(z+1))/(E+u^2+α)

lemma disc_eq (d : Domain x j) (ha : 0 ≤ α) :
    D x j (freq α x j) = disc α (u α j x) := by
  obtain ⟨w,s⟩ := freq_spec d ha
  unfold D disc u
  rw [v_eq s (w.pos d)]
  ring

lemma U_deriv (d : Domain x j) (ha : 0 ≤ α) :
    HasDerivAt (u α j)
      (A x (freq α x j) + (x*A x (freq α x j)+u α j x)*speed α j x/(2*energy α j x)) x := by
  have h := dom_smooth d ha
  have w := (freq_spec d ha).1
  have p := w.pos d
  have t := t_pos d ha p
  have c := ct_deriv _ (sin_pos_of_pos_of_lt_pi w.1 w.2.1).ne'
  convert h.neg.mul (c.comp x (h := fun y => freq α y j * y) (h.mul (hasDerivAt_id' x))) using 1
  dsimp only
  unfold A u speed energy U
  field_simp
  ring

lemma first_low (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    3*u α 0 x < α := by
  have d := left_dom h
  obtain ⟨w,s⟩ := freq_spec d ha
  have p := w.pos d
  have l : x < b x := by unfold b; linarith [h.2]
  have q := ct_anti w.1 w.2.2.2
    (show freq α x 0*x < freq α x 0*b x-0 by rw [sub_zero]; exact mul_lt_mul_of_pos_left l p)
  have e := v_eq s p
  unfold V at e
  unfold u U
  unfold U at e
  linarith [mul_lt_mul_of_pos_left q p]

lemma speed_pos (ha : 0 ≤ α) (d : Domain x j) (g : 0 < disc α (u α j x)) :
    0 < speed α j x := by
  have p := (freq_spec d ha).1.pos d
  have t := t_pos d ha p
  unfold speed energy
  rw [disc_eq d ha]
  positivity

lemma first_speed (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    0 < speed α 0 x := by
  have l := first_low ha h
  exact speed_pos ha (left_dom h) (mul_pos_of_neg_of_neg (by linarith) (by linarith))

lemma between_negative (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (a : α ≤ 3*u α π x) (g : u α π x ≤ α) :
    deriv (gap α) x < 0 := by
  rw [(left_gap ha h).deriv,sub_neg]
  apply lt_of_le_of_lt _ (first_speed ha h)
  have d := domπ h
  have p := (freq_spec d ha).1.pos d
  unfold speed energy
  rw [disc_eq d ha]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr a) (sub_nonpos.mpr g)))
    (t_pos d ha p).le

lemma weight_pos (ha : 0 ≤ α) (d : Domain x j) (g : 0 < disc α (u α j x)) :
    0 < weight α j x := by
  have p := (freq_spec d ha).1.pos d
  unfold weight energy
  positivity

lemma speed_eq (ha : 0 ≤ α) (d : Domain x j) (g : 0 < disc α (u α j x)) :
    speed α j x = 4*energy α j x/(weight α j x+b x) := by
  have p := (freq_spec d ha).1.pos d
  have t := t_pos d ha p
  have y := add_pos (weight_pos ha d g) d.2.1
  unfold speed
  rw [div_eq_div_iff t.ne' y.ne']
  unfold T A weight energy u
  rw [disc_eq d ha]
  unfold u
  unfold u at g
  field_simp
  ring

lemma Q_sq (E a z t : ℝ) (h : z*disc a t = E+t^2+a) :
    Q a z t ^ 2 = a^2*z*(z+1)+(3*z-1)*(E+a) := by
  unfold Q
  unfold disc at h
  have e : E = z*((3*t-a)*(t-a))-t^2-a := by linarith
  rw [e]
  ring

end StarGap





