import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local splitting in a strained triangular vortex field

The stream function is written in two angular charts in definition phi.
The parameter order for Plane is (strain, radius) for a profile and
(strain, circulation) for its level equation. The main results are
Strain.splitting and Strain.Branch.positions. Branch contains the
stationary-point equivalence Graph and the uniform count in Diagram.
-/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scalar elimination with parameters. -/
theorem eliminate (f : E × ℝ → ℝ) (x : E) (y b : ℝ)
    (hf : ContDiffAt ℝ ω f (x,y)) (hz : f (x,y) = 0)
    (hd : HasDerivAt (fun r => f (x,r)) b y) (hb : b ≠ 0) :
    ∃ w : E → ℝ, ContDiffAt ℝ ω w x ∧ w x = y ∧
      (∀ᶠ p in 𝓝 x, f (p,w p) = 0) ∧
      (∀ᶠ p in 𝓝 (x,y), f p = 0 ↔ p.2 = w p.1) := by
  let L := fderiv ℝ f (x,y)
  have df : HasFDerivAt f L (x,y) := (hf.differentiableAt (by simp)).hasFDerivAt
  have val : L (0,1) = b := by
    have h := df.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
    exact h.unique hd
  have vert (z : ℝ) : L (0,z) = z*b := by
    rw [← val, ← smul_eq_mul, ← map_smul]
    simp
  have formula (a : E) (z : ℝ) : L (a,z) = L (a,0) + z*b := by
    rw [← vert, ← map_add]; simp
  let F : E × ℝ → E × ℝ := fun p => (p.1,f p)
  let M : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    { toLinearMap := (ContinuousLinearMap.fst ℝ E ℝ).prod L |>.toLinearMap
      invFun := fun p => (p.1,(p.2 - L (p.1,0))/b)
      left_inv := by
        rintro ⟨a,z⟩
        change (a,(L (a,z) - L (a,0))/b) = (a,z)
        rw [formula, add_comm, add_sub_cancel_right, mul_div_cancel_right₀ _ hb]
      right_inv := by
        rintro ⟨a,z⟩
        change (a,L (a,(z-L (a,0))/b)) = (a,z)
        rw [formula, div_mul_cancel₀ _ hb, show L (a,0) + (z - L (a,0)) = z by ring]
      continuous_toFun := (continuous_fst.prodMk L.continuous)
      continuous_invFun := by fun_prop }
  have sm : ContDiffAt ℝ ω F (x,y) := contDiffAt_fst.prodMk hf
  have dF : HasFDerivAt F (M : (E × ℝ) →L[ℝ] (E × ℝ)) (x,y) :=
    hasFDerivAt_fst.prodMk df
  have one : (1 : WithTop ℕ∞) ≤ ω := by simp
  let I := sm.localInverse dF one
  have base : F (x,y) = (x,0) := by simp [F,hz]
  have inv : I (x,0) = (x,y) := base ▸ sm.localInverse_apply_image dF one
  have si : ContDiffAt ℝ ω I (x,0) := base ▸ sm.to_localInverse dF one
  have sl := sm.hasStrictFDerivAt' dF one
  have left : ∀ᶠ p in 𝓝 (x,y), I (F p) = p := sl.eventually_left_inverse
  have right : ∀ᶠ p in 𝓝 (x,0), F (I p) = p := base ▸ sl.eventually_right_inverse
  refine ⟨fun a => (I (a,0)).2, (si.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd,
    congrArg Prod.snd inv, ?_, ?_⟩
  · have ct : Tendsto (fun a : E => (a,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) := continuousAt_id.prodMk continuousAt_const
    filter_upwards [ct.eventually right] with a ha
    obtain ⟨h1,h2⟩ := Prod.mk.inj ha
    exact (congrArg (fun v => f (v,(I (a,0)).2)) h1.symm).trans h2
  · have ct : Tendsto (fun p : E × ℝ => (p.1,(0:ℝ))) (𝓝 (x,y)) (𝓝 (x,0)) := continuousAt_fst.prodMk continuousAt_const
    filter_upwards [left, ct.eventually right] with p hp hq
    constructor
    · intro h
      change p.2 = (I (p.1,0)).2
      rw [← h]
      exact congrArg Prod.snd hp.symm
    · intro h
      obtain ⟨h1,h2⟩ := Prod.mk.inj hq
      have hh : I (p.1,0) = p := Prod.ext h1 (Eq.symm h)
      change f (I (p.1,0)) = 0 at h2
      rw [hh] at h2
      exact h2
end Strain

end
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

/-- A local two / one / zero diagram, with both roots specified by order. -/
def Counts (f : ℝ → ℝ) (l m h g : ℝ) : Prop :=
  (g < f m → (∃! r, r ∈ Ioo l m ∧ f r = g) ∧ (∃! r, r ∈ Ioo m h ∧ f r = g)) ∧
  (g = f m → ∀ r ∈ Icc l h, f r = g ↔ r = m) ∧
  (f m < g → ∀ r ∈ Icc l h, f r ≠ g)

structure Cap (f v a : ℝ → ℝ) (l m h : ℝ) : Prop where
  mid : m ∈ Ioo l h
  df : ∀ r ∈ Icc l h, HasDerivAt f (v r) r
  dv : ∀ r ∈ Icc l h, HasDerivAt v (a r) r
  neg : ∀ r ∈ Icc l h, a r < 0
  zero : v m = 0

variable {f v a : ℝ → ℝ} {l m h : ℝ}

theorem Cap.signs (p : Cap f v a l m h) :
    (∀ r ∈ Ico l m, 0 < v r) ∧ (∀ r ∈ Ioc m h, v r < 0) := by
  have s : StrictAntiOn v (Icc l h) := strictAntiOn_of_deriv_neg (convex_Icc l h)
    (fun r hr => (p.dv r hr).continuousAt.continuousWithinAt) (by
      intro r hr
      have hr' := interior_subset hr
      rw [(p.dv r hr').deriv]
      exact p.neg r hr')
  have hm := Ioo_subset_Icc_self p.mid
  constructor
  · intro r hr
    exact p.zero ▸ s ⟨hr.1,(hr.2.trans p.mid.2).le⟩ hm hr.2
  · intro r hr
    exact p.zero ▸ s hm ⟨(p.mid.1.trans hr.1).le,hr.2⟩ hr.1

theorem Cap.sides (p : Cap f v a l m h) :
    StrictMonoOn f (Icc l m) ∧ StrictAntiOn f (Icc m h) := by
  have hL := Icc_subset_Icc_right (a := l) p.mid.2.le
  have hR := Icc_subset_Icc_left (b := h) p.mid.1.le
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc l m)
      (fun x hx => (p.df x (hL hx)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(p.df x (hL (Ioo_subset_Icc_self hx))).deriv]
    exact p.signs.1 x ⟨hx.1.le,hx.2⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc m h)
      (fun x hx => (p.df x (hR hx)).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    rw [(p.df x (hR (Ioo_subset_Icc_self hx))).deriv]
    exact p.signs.2 x ⟨hx.1,hx.2.le⟩

theorem Cap.peak (p : Cap f v a l m h) (r : ℝ) (hr : r ∈ Icc l h) (hne : r ≠ m) :
    f r < f m := by
  rcases lt_or_gt_of_ne hne with hl | hg
  · exact p.sides.1 ⟨hr.1,hl.le⟩ (right_mem_Icc.mpr p.mid.1.le) hl
  · exact p.sides.2 (left_mem_Icc.mpr p.mid.2.le) ⟨hg.le,hr.2⟩ hg

theorem Cap.count (p : Cap f v a l m h) {g : ℝ} (hl : f l < g) (hh : f h < g) :
    Counts f l m h g := by
  have cf : ContinuousOn f (Icc l h) := fun r hr => (p.df r hr).continuousAt.continuousWithinAt
  refine ⟨?_,?_,?_⟩
  · intro hg
    constructor
    · obtain ⟨x,hx,he⟩ := intermediate_value_Icc p.mid.1.le
        (cf.mono (Icc_subset_Icc_right p.mid.2.le)) (show g ∈ Icc (f l) (f m) from ⟨hl.le,hg.le⟩)
      refine ⟨x,⟨⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩,?_⟩
      · rintro rfl; exact hl.ne he
      · rintro rfl; exact hg.ne he.symm
      · rintro y ⟨hy,ey⟩
        exact p.sides.1.injOn (Ioo_subset_Icc_self hy) hx (ey.trans he.symm)
    · obtain ⟨x,hx,he⟩ := intermediate_value_Icc' p.mid.2.le
        (cf.mono (Icc_subset_Icc_left p.mid.1.le)) (show g ∈ Icc (f h) (f m) from ⟨hh.le,hg.le⟩)
      refine ⟨x,⟨⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,he⟩,?_⟩
      · rintro rfl; exact hg.ne he.symm
      · rintro rfl; exact hh.ne he
      · rintro y ⟨hy,ey⟩
        exact p.sides.2.injOn (Ioo_subset_Icc_self hy) hx (ey.trans he.symm)
  · rintro rfl r hr
    exact ⟨fun he => Classical.byContradiction fun hn => (p.peak r hr hn).ne he, fun he => congrArg f he⟩
  · intro hg r hr
    by_cases he : r = m
    · exact he.symm ▸ hg.ne
    exact ((p.peak r hr he).trans hg).ne

/-- A Lagrange remainder, keeping the intermediate point between the roots
of the segment, for either ordering of the endpoints. -/
theorem Cap.quadratic (p : Cap f v a l m h) (x : ℝ) (hx : x ∈ Icc l h) :
    ∃ y ∈ Icc (min x m) (max x m), f m - f x = (-a y / 2) * (x-m)^2 := by
  let F := fun s => f s + (x-s)*v s
  let V := fun s => (x-s)*a s
  let B := fun s => (x-s)^2
  let W := fun s => -2*(x-s)
  have dF : ∀ s ∈ Icc l h, HasDerivAt F (V s) s := by
    intro s hs
    convert (p.df s hs).add (((hasDerivAt_const s x).sub (hasDerivAt_id' s)).mul
      (p.dv s hs)) using 1
    dsimp [V]; ring
  have dB : ∀ s : ℝ, HasDerivAt B (W s) s := by
    intro s
    convert ((hasDerivAt_const s x).sub (hasDerivAt_id' s)).pow 2 using 1
    dsimp [W]; ring
  have aux (b e : ℝ) (be : b < e) (hb : l ≤ b) (he : e ≤ h) :
      ∃ y ∈ Ioo b e, (B e - B b)*V y = (F e - F b)*W y := by
    have sub := Icc_subset_Icc hb he
    exact exists_ratio_hasDerivAt_eq_ratio_slope F V be
      (fun s hs => (dF s (sub hs)).continuousAt.continuousWithinAt)
      (fun s hs => dF s (sub (Ioo_subset_Icc_self hs))) B W
      (fun s _ => (dB s).continuousAt.continuousWithinAt) (fun s _ => dB s)
  rcases lt_trichotomy x m with lt | eq | gt
  · obtain ⟨y,hy,hy'⟩ := aux x m lt hx.1 p.mid.2.le
    rw [min_eq_left lt.le,max_eq_right lt.le]
    refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy.1.ne)
    dsimp [B,V,F,W] at hy'
    rw [p.zero] at hy'
    linear_combination hy' / 2
  · subst x; exact ⟨m,by simp,by ring⟩
  · obtain ⟨y,hy,hy'⟩ := aux m x gt p.mid.1.le hx.2
    rw [min_eq_right gt.le,max_eq_left gt.le]
    refine ⟨y,Ioo_subset_Icc_self hy,?_⟩
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy.2.ne')
    dsimp [B,V,F,W] at hy'
    rw [p.zero] at hy'
    linear_combination -hy' / 2
end Strain

end
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

abbrev Plane := ℝ × ℝ

def dr (F : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ F p (0,1)

theorem smoothDr {F : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ ω F p) :
    ContDiffAt ℝ ω (dr F) p :=
  (hf.fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const

theorem derivR {F : Plane → ℝ} {p : Plane} (hf : ContDiffAt ℝ ω F p) :
    HasDerivAt (fun r => F (p.1,r)) (dr F p) p.2 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

def model (H : ℝ → ℝ) (P : Plane → ℝ) (p : Plane) := H p.2 + p.1 * P p

/-- Derivative along a moving radius. -/
theorem moving {H : ℝ → ℝ} {P : Plane → ℝ} {C : ℝ → ℝ} {c u b : ℝ}
    (hc : C 0 = c) (dc : HasDerivAt C u 0) (dh : HasDerivAt H b c)
    (sp : ContDiffAt ℝ ω P (0,c)) :
    HasDerivAt (fun t => model H P (t,C t)) (b*u + P (0,c)) 0 := by
  rw [← hc] at dh sp ⊢
  have dp := (sp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0:ℝ)).prodMk dc)
  simpa only [one_mul,zero_mul,add_zero,model,Function.comp_def] using
    (dh.comp 0 dc).add ((hasDerivAt_id' (0:ℝ)).mul dp)

theorem radial {H D : ℝ → ℝ} {P : Plane → ℝ} {p : Plane}
    (dh : HasDerivAt H (D p.2) p.2) (sp : ContDiffAt ℝ ω P p) :
    HasDerivAt (fun r => model H P (p.1,r)) (model D (dr P) p) p.2 :=
  dh.add ((derivR sp).const_mul _)

structure Diagram (F : Plane → ℝ) (c G b k d : ℝ) (U : Plane → Prop)
    (C T : ℝ → ℝ) (l h : ℝ) : Prop where
  inside : c ∈ Ioo l h
  critical : C 0 = c
  height : T 0 = G
  sc : ContDiffAt ℝ ω C 0
  st : ContDiffAt ℝ ω T 0
  dc : HasDerivAt C d 0
  dt : HasDerivAt T b 0
  top : ∀ t, T t = F (t,C t)
  shape : ∃ V A : Plane → ℝ, ContDiffAt ℝ ω A (0,c) ∧ A (0,c) = -2*k ∧
    ∀ᶠ z : Plane in 𝓝 (0,G),
      (∀ r ∈ Icc l h, U (z.1,r)) ∧
      Cap (fun r => F (z.1,r)) (fun r => V (z.1,r)) (fun r => A (z.1,r)) l (C z.1) h ∧
      Counts (fun r => F (z.1,r)) l (C z.1) h z.2

theorem fold {H D : ℝ → ℝ} {P : Plane → ℝ} {c k b : ℝ} {U : Plane → Prop}
    (sh : ContDiffAt ℝ ω H c) (sd : ContDiffAt ℝ ω D c)
    (dh : ∀ᶠ r in 𝓝 c, HasDerivAt H (D r) r)
    (dz : D c = 0) (dd : HasDerivAt D (-2*k) c) (hk : 0 < k)
    (sp : ContDiffAt ℝ ω P (0,c)) (dp : HasDerivAt (fun r => P (0,r)) b c)
    (hu : ∀ᶠ p in 𝓝 ((0,c) : Plane), U p) :
    ∃ C T l h, Diagram (model H P) c (H c) (P (0,c)) k (b/(2*k)) U C T l h := by
  let F := model H P
  let V := model D (dr P)
  let A := dr V
  have sf : ContDiffAt ℝ ω F (0,c) :=
    (sh.comp (0,c) contDiffAt_snd).add (contDiffAt_fst.mul sp)
  have sv : ContDiffAt ℝ ω V (0,c) :=
    (sd.comp (0,c) contDiffAt_snd).add (contDiffAt_fst.mul (smoothDr sp))
  have sa : ContDiffAt ℝ ω A (0,c) := smoothDr sv
  have vz : V (0,c) = 0 := by simp [V,model,dz]
  have va : HasDerivAt (fun r => V (0,r)) (-2*k) c := by simpa [V,model] using dd
  have az : A (0,c) = -2*k := (derivR sv).unique va
  have ak : A (0,c) < 0 := by rw [az]; linarith
  obtain ⟨C,sc,hc,hv,_⟩ := eliminate V 0 c (-2*k) sv vz va (by linarith)
  let T := fun t => F (t,C t)
  have ct : ContinuousAt C 0 := sc.continuousAt
  have st : ContDiffAt ℝ ω T 0 := by
    apply ContDiffAt.comp 0 (f := fun t => (t,C t)) (g := F)
    · simpa [hc] using sf
    · exact contDiffAt_id.prodMk sc
  have dc := (sc.differentiableAt (by simp)).hasDerivAt
  have z := (moving hc dc dd (smoothDr sp)).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hv)
  have db : dr P (0,c) = b := (derivR sp).unique dp
  have slopeC : deriv C 0 = b/(2*k) := by
    rw [db] at z
    apply (eq_div_iff (by positivity : 2*k ≠ 0)).2
    linarith
  have slopeT := moving hc dc dh.self_of_nhds sp
  rw [dz,zero_mul,zero_add] at slopeT
  have base : T 0 = H c := by simp [T,F,model,hc]
  have localData : ∀ᶠ p in 𝓝 ((0,c) : Plane), U p ∧
      HasDerivAt (fun r => F (p.1,r)) (V p) p.2 ∧
      HasDerivAt (fun r => V (p.1,r)) (A p) p.2 ∧ A p < 0 ∧ ContinuousAt F p := by
    have ts : Tendsto Prod.snd (𝓝 ((0,c) : Plane)) (𝓝 c) := continuousAt_snd
    filter_upwards [hu,ts.eventually dh,sp.eventually (by simp),sv.eventually (by simp),
      sa.continuousAt.eventually (gt_mem_nhds ak),sf.eventually (by simp)] with p u e s v a f
    exact ⟨u,radial e s,derivR v,a,f.continuousAt⟩
  obtain ⟨s,hs,i,hi,sub⟩ := mem_nhds_prod_iff.mp localData
  obtain ⟨l,h,_,hm,hlh⟩ := exists_Icc_mem_subset_of_mem_nhds hi
  have cm : c ∈ Ioo l h := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hm
  have data (t : ℝ) (ht : t ∈ s) (r : ℝ) (hr : r ∈ Icc l h) :=
    sub (show (t,r) ∈ s ×ˢ i from ⟨ht,hlh hr⟩)
  have fixed (t : ℝ) (ht : t ∈ s) (hc' : C t ∈ Ioo l h) (hz : V (t,C t) = 0) :
      Cap (fun r => F (t,r)) (fun r => V (t,r)) (fun r => A (t,r)) l (C t) h :=
    ⟨hc',fun r hr => (data t ht r hr).2.1,fun r hr => (data t ht r hr).2.2.1,
      fun r hr => (data t ht r hr).2.2.2.1,hz⟩
  have ms := mem_of_mem_nhds hs
  have first := fixed 0 ms (hc.symm ▸ cm) hv.self_of_nhds
  rw [hc] at first
  have edge (x : ℝ) (hx : x ∈ Icc l h) (hne : x ≠ c) :
      ∀ᶠ z : Plane in 𝓝 (0,H c), F (z.1,x) < z.2 := by
    have cf : ContinuousAt (fun z : Plane => F (z.1,x)) (0,H c) :=
      (data 0 ms x hx).2.2.2.2.comp (g := F) (x := ((0,H c) : Plane)) (f := fun z : Plane => (z.1,x)) (continuousAt_fst.prodMk continuousAt_const)
    apply cf.eventually_lt continuousAt_snd
    simpa [F,model] using first.peak x hx hne
  refine ⟨C,T,l,h,cm,hc,base,sc,st,slopeC ▸ dc,slopeT,fun _ => rfl,V,A,sa,az,?_⟩
  have mt : Tendsto Prod.fst (𝓝 ((0,H c) : Plane)) (𝓝 0) := continuousAt_fst
  have cint : ∀ᶠ t in 𝓝 (0:ℝ), C t ∈ Ioo l h :=
    ct.eventually (isOpen_Ioo.mem_nhds (hc.symm ▸ cm))
  have lh := (cm.1.trans cm.2).le
  filter_upwards [mt.eventually (eventually_mem_set.mpr hs),mt.eventually cint, mt.eventually hv,
    edge l (left_mem_Icc.mpr lh) cm.1.ne,edge h (right_mem_Icc.mpr lh) cm.2.ne'] with z e a b' le he
  have cap := fixed z.1 e a b'
  exact ⟨fun r hr => (data _ e r hr).1,cap,cap.count le he⟩
end Strain
end
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

def H (r : ℝ) := (r^2 - 3*r^3/(1+r^3))/(1-r^2)
def L (r : ℝ) := r^2/(1-r^2)
def Q (r : ℝ) := 2 - 9*r + 7*r^3 - 4*r^6
def q (r : ℝ) := -9 + 21*r^2 - 24*r^5
def D (r : ℝ) := r*Q r / ((1-r^2)^2*(1+r^3)^2)
def K (r : ℝ) := -(r*q r) / (2*((1-r^2)^2*(1+r^3)^2))
def J (r : ℝ) := 2*r/(1-r^2)^2

def Critical (c : ℝ) := 0 < c ∧ c < 1/4 ∧ Q c = 0

theorem qder (r : ℝ) : HasDerivAt Q (q r) r := by
  have e := hasDerivAt_id' r
  convert (((hasDerivAt_const r (2:ℝ)).sub (e.const_mul 9)).add
    ((e.pow 3).const_mul 7)).sub ((e.pow 6).const_mul 4) using 1
  dsimp [q]; ring

theorem qneg {r : ℝ} (hr : r ∈ Icc (0:ℝ) (1/2)) : q r < 0 := by
  obtain ⟨hr,h⟩ := hr
  unfold q
  nlinarith [show 0 ≤ r^5 by positivity]

theorem critical : ∃! c, Critical c := by
  have ct : Continuous Q := by unfold Q; fun_prop
  have am : StrictAntiOn Q (Icc 0 (1/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) ct.continuousOn
    intro r hr
    rw [(qder r).deriv]
    exact qneg (interior_subset hr)
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/4)
    ct.continuousOn (show (0:ℝ) ∈ Icc (Q (1/4)) (Q 0) by norm_num [Q])
  refine ⟨c,⟨hc.1.lt_of_ne ?_,hc.2.lt_of_ne ?_,he⟩,?_⟩
  · rintro rfl; norm_num [Q] at he
  · rintro rfl; norm_num [Q] at he
  · rintro y ⟨hy,hy',ey⟩
    exact am.injOn ⟨hy.le,by linarith⟩ ⟨hc.1,by linarith [hc.2]⟩ (ey.trans he.symm)

namespace Critical
variable {c : ℝ} (h : Critical c)
include h

theorem den : 0 < 1-c^2 := by nlinarith [h.1,h.2.1]
theorem cube : 0 < 1+c^3 := by have := h.1; positivity
theorem level : 0 < H c := by
  have a := h.1
  refine div_pos (sub_pos.mpr ((div_lt_iff₀ h.cube).2 ?_)) h.den
  nlinarith [show 0 < c^5 by positivity,mul_pos (sq_pos_of_pos a)
    (show 0 < 1-3*c by linarith [h.2.1])]
theorem curvature : 0 < K c := by
  have a := h.1
  have b := h.den
  have t := qneg (r := c) ⟨a.le,by linarith [h.2.1]⟩
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg a t)) (by positivity)
theorem smH : ContDiffAt ℝ ω H c := by
  have u := h.den.ne'
  have v := h.cube.ne'
  have i : ContDiffAt ℝ ω (fun r : ℝ => r) c := contDiffAt_id
  exact ((i.pow 2).sub ((contDiffAt_const.mul (i.pow 3)).div
    (contDiffAt_const.add (i.pow 3)) v)).div (contDiffAt_const.sub (i.pow 2)) u
theorem smD : ContDiffAt ℝ ω D c := by
  have a := h.den
  have b := h.cube
  have i : ContDiffAt ℝ ω (fun r : ℝ => r) c := contDiffAt_id
  have qd : ContDiffAt ℝ ω Q c :=
    ((contDiffAt_const.sub (contDiffAt_const.mul i)).add
      (contDiffAt_const.mul (i.pow 3))).sub (contDiffAt_const.mul (i.pow 6))
  exact (i.mul qd).div (((contDiffAt_const.sub (i.pow 2)).pow 2).mul
    ((contDiffAt_const.add (i.pow 3)).pow 2)) (by dsimp; positivity)
theorem zero : D c = 0 := by simp [D,h.2.2]
theorem dD : HasDerivAt D (-2*K c) c := by
  have i := hasDerivAt_id' c
  have a := h.den
  have b := h.cube
  have e := (((hasDerivAt_const c (1:ℝ)).sub (i.pow 2)).pow 2).mul
    (((hasDerivAt_const c (1:ℝ)).add (i.pow 3)).pow 2)
  convert (i.mul (qder c)).div e (by dsimp; positivity) using 1
  dsimp [K]
  rw [h.2.2]
  field_simp
  ring
theorem dL : HasDerivAt L (J c) c := by
  have i := hasDerivAt_id' c
  convert (i.pow 2).div ((hasDerivAt_const c (1:ℝ)).sub (i.pow 2)) h.den.ne' using 1
  dsimp [J]; ring

theorem dH : ∀ᶠ r in 𝓝 c, HasDerivAt H (D r) r := by
  filter_upwards [lt_mem_nhds h.1,gt_mem_nhds h.2.1] with r hr hr'
  have a : 0 < 1-r^2 := by nlinarith
  have b : 0 < 1+r^3 := by positivity
  have i := hasDerivAt_id' r
  have o := hasDerivAt_const r (1:ℝ)
  convert ((i.pow 2).sub (((i.pow 3).const_mul 3).div
    (o.add (i.pow 3)) b.ne')).div (o.sub (i.pow 2)) a.ne' using 1
  dsimp [D,Q]
  field_simp
  ring
end Critical

/-- No other positive-level critical radius of the bisector profile. -/
theorem onlyCritical {r : ℝ} (hr : 0 < r) (hh : 0 < H r) (hd : D r = 0) : Critical r := by
  have qz : Q r = 0 := by
    by_contra hn
    have hn1 : 1-r^2 ≠ 0 := by intro he; simp [H,he] at hh
    exact (div_ne_zero (mul_ne_zero hr.ne' hn)
      (mul_ne_zero (pow_ne_zero _ hn1) (by positivity))) hd
  have lim : r < 1/2 := by
    by_contra! h
    by_cases e : r < 1
    · have a : 0 < 1-r^2 := by nlinarith
      have b : 0 < 1+r^3 := by positivity
      have i : 1+r^3 ≤ 3*r := by
        nlinarith [mul_nonneg (show 0 ≤ r by positivity) (show 0 ≤ 1-r^2 by linarith)]
      have le : r^2 ≤ 3*r^3/(1+r^3) := (le_div_iff₀ b).2 (by
        nlinarith [mul_le_mul_of_nonneg_left i (sq_nonneg r)])
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) a.le)) hh
    · unfold Q at qz
      nlinarith [sq_nonneg (r^3-1),sq_nonneg (r^3)]
  have small : r < 1/4 := by
    by_contra! he
    have am : StrictAntiOn Q (Icc 0 (1/2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold Q; fun_prop) ?_
      intro x hx
      rw [(qder x).deriv]
      exact qneg (interior_subset hx)
    have le := am.antitoneOn (show (1:ℝ)/4 ∈ Icc 0 (1/2) by norm_num) ⟨hr.le,lim.le⟩ he
    rw [qz] at le
    norm_num [Q] at le
  exact ⟨hr,small,qz⟩
end Strain

end
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

/-- false is the axial chart, true either reflected chart. u = twice the cosine. -/
def u (j : Bool) (w : ℝ) := if j then 1+w else -2+w^2
def du (j : Bool) (w : ℝ) := if j then 1 else 2*w
def s (j : Bool) (w : ℝ) := (u j w - 1)^2*(u j w + 2)
def k (j : Bool) (w : ℝ) := (u j w)^2/2-1
def distP (j : Bool) (r w : ℝ) := (1+r^3)^2-r^3*s j w
def phi (j : Bool) (t g r w : ℝ) :=
  (1+g)*r^2/2 - g*Real.log r - Real.log (distP j r w)/2 + t*r^2*k j w/2
def Stationary (j : Bool) (t g r w : ℝ) :=
  deriv (fun x => phi j t g x w) r = 0 ∧ deriv (phi j t g r) w = 0

def B (j : Bool) (r w : ℝ) :=
  if j then -(u j w * distP j r w)/(3*r*(u j w + 1)) else 0
def bracket (j : Bool) (t r w : ℝ) :=
  3*r*((u j w)^2-1) + t*u j w*distP j r w
def corr (j : Bool) (r w : ℝ) :=
  3*r^3*(1-r^3)*(u j w+2)/(2*(1-r^2)*distP j r w*(1+r^3))
def coeff (j : Bool) (t r w : ℝ) := L r*k j w + t*(B j r w)^2*corr j r w

@[simp] theorem s_zero (j : Bool) : s j 0 = 0 := by cases j <;> norm_num [s,u]
@[simp] theorem dist_zero (j : Bool) (r : ℝ) : distP j r 0 = (1+r^3)^2 := by simp [distP]
theorem uder (j : Bool) (w : ℝ) : HasDerivAt (u j) (du j w) w := by
  cases j
  · convert (hasDerivAt_const w (-2:ℝ)).add ((hasDerivAt_id' w).pow 2) using 1
    simp [du]
  · simpa [du,u] using ((hasDerivAt_id' w).const_add 1)
theorem sder (j : Bool) (w : ℝ) : HasDerivAt (s j) (3*((u j w)^2-1)*du j w) w := by
  have e := uder j w
  convert ((e.sub_const 1).pow 2).mul (e.add_const 2) using 1
  ring

theorem wder (j : Bool) (t g r w : ℝ) (hd : distP j r w ≠ 0) :
    deriv (phi j t g r) w = r^2/(2*distP j r w) * du j w * bracket j t r w := by
  have d := (hasDerivAt_const w ((1+r^3)^2)).sub ((sder j w).const_mul (r^3))
  have a := (hasDerivAt_const w ((1+g)*r^2/2 - g*Real.log r)).sub
    ((d.log hd).div_const 2)
  have b := (((uder j w).pow 2).div_const 2).sub_const 1
  have e := (a.add ((b.const_mul (t*r^2)).div_const 2)).deriv
  refine e.trans ?_
  unfold bracket
  unfold distP at hd ⊢
  field_simp
  ring

theorem rder (j : Bool) (t g r w : ℝ) (hr : 0 < r) (hd : distP j r w ≠ 0) :
    deriv (fun x => phi j t g x w) r = (1+g)*r - g/r -
      (6*r^2*(1+r^3)-3*r^2*s j w)/(2*distP j r w) + t*r*k j w := by
  have i := hasDerivAt_id' r
  have d := (((i.pow 3).const_add 1).pow 2).sub ((i.pow 3).mul_const (s j w))
  have a := (((i.pow 2).const_mul (1+g)).div_const 2).sub ((i.log hr.ne').const_mul g)
  have e := ((a.sub ((d.log hd).div_const 2)).add
    ((((i.pow 2).const_mul t).mul_const (k j w)).div_const 2)).deriv
  refine e.trans ?_
  unfold distP at hd ⊢
  field_simp
  ring

theorem ang_iff (j : Bool) (t g r w : ℝ) (hr : 0 < r) (hd : distP j r w ≠ 0)
    (hu : u j w + 1 ≠ 0) (ha : j = false → bracket j t r w ≠ 0) :
    deriv (phi j t g r) w = 0 ↔ w - t*B j r w = 0 := by
  rw [wder j t g r w hd]
  have e : r^2/(2*distP j r w) ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hd)
  cases j
  · simp [du,B,mul_eq_zero,e,ha rfl]
  · simp only [du,if_true,mul_one,mul_eq_zero,e,false_or,B]
    have hm : 3*r*(u true w+1) ≠ 0 := mul_ne_zero (by positivity) hu
    have iden : bracket true t r w = 3*r*(u true w+1) *
        (w - t * (-(u true w * distP true r w)/(3*r*(u true w + 1)))) := by
      unfold bracket
      rw [mul_sub (3*r*(u true w+1)), mul_left_comm (3*r*(u true w+1)) t, mul_div_cancel₀ _ hm]
      simp only [u,if_true]
      ring
    rw [iden, mul_eq_zero_iff_left hm]

theorem radial_identity (r a b : ℝ) (h1 : 1-r^2 ≠ 0) (h2 : 1+r^3 ≠ 0)
    (hd : b ≠ 0) (he : b = (1+r^3)^2-r^3*a) :
    r^2-r*(6*r^2*(1+r^3)-3*r^2*a)/(2*b) =
    (1-r^2)*(H r + 3*r^3*(1-r^3)*a/(2*(1-r^2)*b*(1+r^3))) := by
  unfold H
  field_simp
  rw [he]
  ring

theorem rad_iff (j : Bool) (t g r w : ℝ) (hr : 0 < r) (hd : distP j r w ≠ 0)
    (h1 : 1-r^2 ≠ 0) (hw : w - t*B j r w = 0) :
    deriv (fun x => phi j t g x w) r = 0 ↔ H r + t*coeff j t r w = g := by
  have hs : s j w = t^2*(B j r w)^2*(u j w+2) := by
    have eq := sub_eq_zero.mp hw
    cases j
    · simp [B] at eq
      subst w; simp [B]
    · change (1+w-1)^2*(u true w+2) = _
      rw [show 1+w-1 = w by ring,← mul_pow,← eq]
  have e := radial_identity r (s j w) (distP j r w) h1 (by positivity) hd rfl
  rw [rder j t g r w hr hd]
  have fact : r * ((1+g)*r - g/r - (6*r^2*(1+r^3)-3*r^2*s j w)/(2*distP j r w)
      + t*r*k j w) = (1-r^2)*(H r + t*coeff j t r w - g) := by
    have el : (1-r^2)*L r = r^2 := by unfold L; field_simp
    have eg : r*(g/r) = g := by field_simp
    unfold coeff corr
    rw [hs] at e ⊢
    linear_combination e - eg - t*k j w * el
  rw [← mul_eq_zero_iff_left hr.ne',fact,mul_eq_zero,or_iff_right h1,sub_eq_zero]
end Strain

end
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace Strain

abbrev Space := Plane × ℝ

def residual (j : Bool) (x : Space) := x.2 - x.1.1*B j x.1.2 x.2

theorem smoothB (j : Bool) {c : ℝ} (hc : 0 < c) :
    ContDiffAt ℝ ω (fun x : Space => B j x.1.2 x.2) ((0,c),0) := by
  cases j
  · simp [B,contDiffAt_const]
  · have r : ContDiffAt ℝ ω (fun x : Space => x.1.2) ((0,c),0) := contDiffAt_fst.snd
    have a : ContDiffAt ℝ ω (fun x : Space => u true x.2) ((0,c),0) :=
      contDiffAt_const.add contDiffAt_snd
    have d : ContDiffAt ℝ ω (fun x : Space => distP true x.1.2 x.2) ((0,c),0) :=
      ((contDiffAt_const.add (r.pow 3)).pow 2).sub ((r.pow 3).mul
        (((a.sub contDiffAt_const).pow 2).mul (a.add contDiffAt_const)))
    exact (a.mul d).neg.div ((contDiffAt_const.mul r).mul (a.add contDiffAt_const))
      (show 3*c*(u true 0+1) ≠ 0 by norm_num [u]; positivity)

def Valid (j : Bool) (x : Space) :=
    0 < x.1.2 ∧ 1-x.1.2^2 ≠ 0 ∧ distP j x.1.2 x.2 ≠ 0 ∧ u j x.2 + 1 ≠ 0 ∧
    (j = false → bracket j x.1.1 x.1.2 x.2 ≠ 0)

theorem nearby (j : Bool) {c : ℝ} (hc : Critical c) :
    ∀ᶠ x : Space in 𝓝 ((0,c),0), Valid j x := by
  have a := hc.1
  have h1 : Continuous (fun x : Space => 1-x.1.2^2) := by fun_prop
  have h2 : Continuous (fun x : Space => distP j x.1.2 x.2) := by
    cases j <;> simp only [distP,s,u,if_true,Bool.false_eq_true,if_false] <;> fun_prop
  have h3 : Continuous (fun x : Space => u j x.2 + 1) := by
    cases j <;> simp only [u,if_true,Bool.false_eq_true,if_false] <;> fun_prop
  have h4 : Continuous (fun x : Space => bracket false x.1.1 x.1.2 x.2) := by
    simp only [bracket,distP,s,u,Bool.false_eq_true,if_false]; fun_prop
  have e : bracket false 0 c 0 ≠ 0 := by norm_num [bracket,u]; positivity
  have b : u j 0 + 1 ≠ 0 := by cases j <;> norm_num [u]
  have d : distP j c 0 ≠ 0 := by rw [dist_zero]; positivity
  have ht : Tendsto (fun x : Space => x.1.2) (𝓝 ((0,c),0)) (𝓝 c) :=
    (continuous_fst.snd.continuousAt)
  filter_upwards [ht.eventually (lt_mem_nhds a),h1.continuousAt.eventually_ne hc.den.ne',
    h2.continuousAt.eventually_ne d,h3.continuousAt.eventually_ne b,
    h4.continuousAt.eventually_ne e] with x hr h i k' l
  exact ⟨hr,h,i,k',fun eq => eq.symm ▸ l⟩

def Graph (j : Bool) (W P : Plane → ℝ) (I : Set ℝ) (p : Plane) :=
  0 < p.2 ∧ W p ∈ I ∧ W p = p.1*B j p.2 (W p) ∧
    ∀ g w : ℝ, w ∈ I → (Stationary j p.1 g p.2 w ↔
      w = W p ∧ model H P p = g)

def omegaSlope (j : Bool) (c : ℝ) := if j then -((1+c^3)^2)/(6*c) else 0

theorem reduction (j : Bool) {c : ℝ} (hc : Critical c) :
    ∃ W P : Plane → ℝ, ∃ I ∈ 𝓝 (0:ℝ),
      W (0,c) = 0 ∧ ContDiffAt ℝ ω W (0,c) ∧
      ContDiffAt ℝ ω P (0,c) ∧ P (0,c) = L c*k j 0 ∧
      HasDerivAt (fun r => P (0,r)) (J c*k j 0) c ∧
      (∀ᶠ p : Plane in 𝓝 (0,c), Graph j W P I p) ∧
      ∃ R : Plane → ℝ, ContDiffAt ℝ ω R (0,c) ∧ R (0,c) = omegaSlope j c ∧
        ∀ᶠ p : Plane in 𝓝 (0,c), W p = p.1*R p := by
  have sb := smoothB j hc.1
  have sr : ContDiffAt ℝ ω (residual j) ((0,c),0) :=
    contDiffAt_snd.sub (contDiffAt_fst.fst.mul sb)
  have df : HasDerivAt (fun w => residual j ((0,c),w)) 1 0 := by
    simpa [residual] using hasDerivAt_id' (0:ℝ)
  obtain ⟨W,sw,hw,sol,uniq⟩ := eliminate (residual j) (0,c) 0 1 sr
    (by simp [residual]) df one_ne_zero
  let P := fun p : Plane => coeff j p.1 p.2 (W p)
  let R := fun p : Plane => B j p.2 (W p)
  have sg : ContDiffAt ℝ ω (fun p : Plane => (p,W p)) (0,c) := contDiffAt_id.prodMk sw
  have sR : ContDiffAt ℝ ω R (0,c) := by
    have ss : ContDiffAt ℝ ω (fun x : Space => B j x.1.2 x.2) ((0,c),W (0,c)) := by
      rw [hw]; exact sb
    exact ss.comp (0,c) (f := fun p : Plane => (p,W p)) sg
  have rr : R (0,c) = omegaSlope j c := by
    simp only [R,hw,B,dist_zero,omegaSlope]
    cases j <;> norm_num [u]
    ring
  have sp : ContDiffAt ℝ ω P (0,c) := by
    have den := hc.den.ne'
    have cube := hc.cube.ne'
    have pos := hc.1
    have dp : distP j c (W (0,c)) ≠ 0 := by rw [hw,dist_zero]; positivity
    have su : ContDiffAt ℝ ω (fun p : Plane => u j (W p)) (0,c) := by
      cases j
      · exact contDiffAt_const.add (sw.pow 2)
      · exact contDiffAt_const.add sw
    have radius : ContDiffAt ℝ ω (fun p : Plane => p.2) (0,c) := contDiffAt_snd
    have sd : ContDiffAt ℝ ω (fun p : Plane => distP j p.2 (W p)) (0,c) := by
      exact ((contDiffAt_const.add (radius.pow 3)).pow 2).sub ((radius.pow 3).mul
        (((su.sub contDiffAt_const).pow 2).mul (su.add contDiffAt_const)))
    have ed : 2*(1-c^2)*distP j c (W (0,c))*(1+c^3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) den) dp) cube
    change ContDiffAt ℝ ω (fun p : Plane => L p.2*k j (W p) +
      p.1*(R p)^2*corr j p.2 (W p)) (0,c)
    have sl : ContDiffAt ℝ ω (fun p : Plane => L p.2) (0,c) :=
      (radius.pow 2).div (contDiffAt_const.sub (radius.pow 2)) den
    have sk : ContDiffAt ℝ ω (fun p : Plane => k j (W p)) (0,c) :=
      ((su.pow 2).div contDiffAt_const (by norm_num : (2:ℝ) ≠ 0)).sub contDiffAt_const
    have co : ContDiffAt ℝ ω (fun p : Plane => corr j p.2 (W p)) (0,c) :=
      (((contDiffAt_const.mul (radius.pow 3)).mul (contDiffAt_const.sub
        (radius.pow 3))).mul (su.add contDiffAt_const)).div
        (((contDiffAt_const.mul (contDiffAt_const.sub (radius.pow 2))).mul sd).mul
          (contDiffAt_const.add (radius.pow 3))) ed
    exact (sl.mul sk).add ((contDiffAt_fst.mul (sR.pow 2)).mul co)
  have eq : ∀ᶠ p : Plane in 𝓝 (0,c), W p = p.1*R p :=
    sol.mono fun p h => sub_eq_zero.mp h
  have eqP : (fun r => P (0,r)) =ᶠ[𝓝 c] fun r => L r*k j 0 := by
    have t : Tendsto (fun r : ℝ => ((0,r) : Plane)) (𝓝 c) (𝓝 (0,c)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [t.eventually eq] with r hr
    simp [P,coeff,hr]
  obtain ⟨S,hS,I,hI,sub⟩ := mem_nhds_prod_iff.mp (uniq.and (nearby j hc))
  refine ⟨W,P,I,hI,hw,sw,sp,eqP.self_of_nhds,
    (hc.dL.mul_const _).congr_of_eventuallyEq eqP,?_,R,sR,rr,eq⟩
  have wi : ∀ᶠ p : Plane in 𝓝 (0,c), W p ∈ I := sw.continuousAt (hw.symm ▸ hI)
  filter_upwards [eventually_mem_set.mpr hS,wi,eq] with p hp wp ep
  have hpw := sub (show (p,W p) ∈ S ×ˢ I from ⟨hp,wp⟩)
  refine ⟨hpw.2.1,wp,ep,?_⟩
  intro g w hw'
  obtain ⟨un,hr,h1,hd,hu,ha⟩ := sub (show (p,w) ∈ S ×ˢ I from ⟨hp,hw'⟩)
  have ae := ang_iff j p.1 g p.2 w hr hd hu ha
  unfold Stationary
  rw [ae,and_comm]
  change w - p.1*B j p.2 w = 0 ↔ w = W p at un
  rw [un]
  apply and_congr_right
  intro h
  change w = W p at h
  subst w
  exact rad_iff j _ _ _ _ hr hd h1 (sub_eq_zero.mpr ep)

def Branch (c : ℝ) (j : Bool) (T : ℝ → ℝ) :=
  ∃ W P R : Plane → ℝ, ∃ I ∈ 𝓝 (0:ℝ), ∃ C l h,
    W (0,c) = 0 ∧ ContDiffAt ℝ ω W (0,c) ∧
    ContDiffAt ℝ ω R (0,c) ∧ R (0,c) = omegaSlope j c ∧
    (∀ᶠ p : Plane in 𝓝 (0,c), W p = p.1*R p) ∧
    Diagram (model H P) c (H c) (L c*k j 0) (K c)
      (J c*k j 0/(2*K c)) (Graph j W P I) C T l h

theorem branch {c : ℝ} (hc : Critical c) (j : Bool) : ∃ T, Branch c j T := by
  obtain ⟨W,P,I,hi,z,sw,sp,e,d,g,R,sr,r,w⟩ := reduction j hc
  obtain ⟨C,T,l,h,diagram⟩ := fold hc.smH hc.smD hc.dH hc.zero hc.dD hc.curvature sp d g
  rw [e] at diagram
  exact ⟨T,W,P,R,I,hi,C,l,h,z,sw,sr,r,w,diagram⟩

theorem Branch.slope {c : ℝ} {j : Bool} {T : ℝ → ℝ} (b : Branch c j T) :
    T 0 = H c ∧ HasDerivAt T (L c*k j 0) 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,d⟩ := b
  exact ⟨d.height,d.dt⟩

theorem splitting :
    ∃ c, Critical c ∧ (∀ y, Critical y → y = c) ∧ 0 < H c ∧ 0 < K c ∧
    ∃ A S, Branch c false A ∧ Branch c true S ∧
      HasDerivAt A (L c) 0 ∧ HasDerivAt S (-(L c)/2) 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℝ), (0 < t → S t < H c ∧ H c < A t) ∧
        (t < 0 → A t < H c ∧ H c < S t)) := by
  obtain ⟨c,hc,unique⟩ := critical
  obtain ⟨A,ha⟩ := branch hc false
  obtain ⟨S,hs⟩ := branch hc true
  obtain ⟨a,da⟩ := ha.slope
  obtain ⟨s0,ds⟩ := hs.slope
  rw [show L c*k false 0 = L c by norm_num [k,u]] at da
  rw [show L c*k true 0 = -(L c)/2 by norm_num [k,u]; ring] at ds
  refine ⟨c,hc,unique,hc.level,hc.curvature,A,S,ha,hs,da,ds,?_⟩
  have pos : 0 < L c := div_pos (sq_pos_of_pos hc.1) hc.den
  have neg : -(L c)/2 < 0 := by linarith
  filter_upwards [da.tendsto_slope_zero.eventually (lt_mem_nhds pos),
    ds.tendsto_slope_zero.eventually (gt_mem_nhds neg)] with t pt nt
  simp only [zero_add,smul_eq_mul,a,s0] at pt nt
  constructor
  · intro ht
    have h := inv_pos.mpr ht
    constructor <;> nlinarith
  · intro ht
    have h := inv_pos.mpr (neg_pos.mpr ht)
    rw [inv_neg] at h
    constructor <;> nlinarith

/-- Exact two-parameter displacement identities for every local stationary point.
The coefficient of the squared distance is evaluated between the two radii. -/
theorem Branch.positions {c : ℝ} {j : Bool} {T : ℝ → ℝ} (b : Branch c j T) :
    ∃ (C : ℝ → ℝ) (R B₂ : Plane → ℝ) (I : Set ℝ) (l h : ℝ),
      c ∈ Ioo l h ∧ I ∈ 𝓝 (0:ℝ) ∧
      C 0 = c ∧ HasDerivAt C (J c*k j 0/(2*K c)) 0 ∧
      ContDiffAt ℝ ω R (0,c) ∧ R (0,c) = omegaSlope j c ∧
      ContDiffAt ℝ ω B₂ (0,c) ∧ B₂ (0,c) = K c ∧
      ∀ᶠ z : Plane in 𝓝 (0,H c), ∀ r ∈ Icc l h, ∀ w ∈ I,
        Stationary j z.1 z.2 r w →
        w = z.1 * R (z.1,r) ∧
        ∃ y ∈ Icc (min r (C z.1)) (max r (C z.1)),
          T z.1 - z.2 = B₂ (z.1,y)*(r-C z.1)^2 := by
  obtain ⟨W,P,R,I,hi,C,l,h,wz,sw,_,_,_,d⟩ := b
  obtain ⟨V,A,sa,ea,localLaw⟩ := d.shape
  refine ⟨C,(fun p : Plane => B j p.2 (W p)),fun p => -A p/2,I,l,h,d.inside,hi,d.critical,d.dc,?_,?_,
    sa.neg.div contDiffAt_const (by norm_num : (2:ℝ) ≠ 0),by change -A (0,c)/2 = K c; rw [ea]; ring,?_⟩
  · have sc : 0 < c := by
      have h0 := localLaw.self_of_nhds
      exact (h0.1 c (Ioo_subset_Icc_self d.inside)).1
    have sb := smoothB j sc
    have sg : ContDiffAt ℝ ω (fun p : Plane => (p,W p)) (0,c) := contDiffAt_id.prodMk sw
    have ss : ContDiffAt ℝ ω (fun x : Space => B j x.1.2 x.2) ((0,c),W (0,c)) := by
      rw [wz]; exact sb
    exact ss.comp (0,c) (f := fun p : Plane => (p,W p)) sg
  · simp only [wz,B,dist_zero,omegaSlope]
    cases j <;> norm_num [u]
    ring
  filter_upwards [localLaw] with z hz
  intro r hr w hw stat
  obtain ⟨_,_,ew,graph⟩ := hz.1 r hr
  obtain ⟨ww,g⟩ := (graph z.2 w hw).mp stat
  obtain ⟨y,hy,ey⟩ := hz.2.1.quadratic r hr
  refine ⟨ww.trans ew,y,hy,?_⟩
  rw [d.top,← g]
  exact ey
end Strain

#print axioms Strain.splitting
#print axioms Strain.Branch.positions
#print axioms Strain.onlyCritical
#print axioms Strain.Cap.quadratic
