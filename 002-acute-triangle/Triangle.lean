import AnalysisCore
import Geometry
import Mathlib.Tactic.Tauto
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1600000
variable {D t s R : ℝ}
lemma far_neg (h : 2 ≤ s) : test D s < 0 := by
  have hs : 1 ≤ s := by linarith
  apply lt_of_le_of_lt (Fbound hs (wn D s))
  rw [Fzero]
  have hh : 4*s ≤ s^3 := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s^2-4 by nlinarith)]
  exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

lemma large (hD : 0 ≤ D) (R t : ℝ) : ∃ y > t, R < height D y := by
  let y := max (max (t+1) (2*D+30)) (8*R+30)
  have hy := le_max_left (max (t+1) (2*D+30)) (8*R+30)
  have ha : t+1 ≤ y := (le_max_left _ _).trans hy
  have hb : 2*D+30 ≤ y := (le_max_right _ _).trans hy
  have hr : 8*R+30 ≤ y := le_max_right _ _
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hg := gap_nn hD hy1
  have hx := rbound hy1 hg
  rw [gap_eq hD hy1] at hx
  have hw : W D y ≤ 1 := by
    unfold W
    have : gap D y ≤ 1 := by nlinarith
    nlinarith
  have hw0 := wn D y
  have he : 0 < 8*P y (W D y)-y*J y (W D y) := by
    set w := W D y
    have e : 8*P y w-y*J y w =
        4*y^3*(y-30)+y^3*(128-96*w)+4*y^2*(5*(1-w)-3)+
        y*(1-8*w-32*w^2)+8*w+8*w^2 := by
      unfold P J; ring
    rw [e]
    have e1 : 0 ≤ 4*y^3*(y-30) := mul_nonneg (by positivity) (by linarith)
    have e2 : 0 ≤ y^3*(96-96*w) := mul_nonneg (by positivity) (by linarith)
    have e3 : 0 ≤ 4*y^2*(5*(1-w)) := mul_nonneg (by positivity) (by linarith)
    have e4 : 0 ≤ y*(40-8*w-32*w^2) := mul_nonneg hy0.le (by nlinarith)
    have e5 : y^2*30 ≤ y^3 := by nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y-30 by linarith)]
    nlinarith [sq_nonneg w]
  refine ⟨y,by linarith,?_⟩
  unfold height
  have hj := jp hy1 hw0
  rw [lt_div_iff₀ hj]
  nlinarith [mul_pos (show 0 < y-8*R by linarith) hj]

structure Valley (D t : ℝ) : Prop where
  start : base D ≤ t
  down : StrictAntiOn (height D) (Icc (base D) t)
  up : StrictMonoOn (height D) (Ici t)
  stationary : ∀ x, base D < x → (test D x = 0 ↔ x = t)

lemma descent (hD : 0 ≤ D) (hx : base D < s) (hf : 0 < test D s) :
    deriv (height D) s < 0 := by
  have hs := (bone hD).trans_lt hx
  have hw := wn D s
  have ha : W D s < s^2 := by
    have hh := hint hD hx
    unfold H at hh
    nlinarith
  rw [hd hD hs]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith) (by positivity)) hf) (mul_pos (mp hs.le hw) (jp hs.le hw))

lemma ascent (hD : 0 ≤ D) (hx : base D < s) (hf : test D s < 0) :
    0 < deriv (height D) s := by
  have hs := (bone hD).trans_lt hx
  have hw := wn D s
  have ha : W D s < s^2 := by
    have hh := hint hD hx
    unfold H at hh
    nlinarith
  rw [hd hD hs]
  exact div_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by linarith) (by positivity)) hf) (mul_pos (mp hs.le hw) (jp hs.le hw))

lemma valley (hD : 0 ≤ D) : ∃ t, Valley D t := by
  obtain ⟨g,cg,ag,e⟩ := turn hD
  have hb := bone hD
  have ch := (hc hD).mono (Ici_subset_Ici.mpr hb)
  obtain ⟨t,ht,hb',ht'⟩ : ∃ t, base D ≤ t ∧ g t ≤ 0 ∧ (base D < t → g t = 0) := by
    by_cases h : g (base D) ≤ 0
    · exact ⟨_,le_rfl,h,fun ht => (lt_irrefl _ ht).elim⟩
    let r := base D+2
    have hr : base D ≤ r := by unfold r; linarith
    have hn : g r < 0 := (e r).2.1.mpr (far_neg (by unfold r; linarith))
    obtain ⟨t,tm,tz⟩ := intermediate_value_Icc' hr (cg.mono Icc_subset_Ici_self)
      (show 0 ∈ Icc (g r) (g (base D)) from ⟨hn.le,(not_le.mp h).le⟩)
    exact ⟨t,tm.1,tz.le,fun _ => tz⟩
  have pos (x : ℝ) (h : base D < x) (l : x < t) : 0 < test D x := by
    apply (e x).1.mp
    exact (ht' (h.trans l)).symm.trans_lt (ag h.le ht l)
  have neg (x : ℝ) (l : t < x) : test D x < 0 :=
    (e x).2.1.mp ((ag ht (ht.trans l.le) l).trans_le hb')
  refine ⟨t,ht,strictAntiOn_of_deriv_neg (convex_Icc _ _) (ch.mono Icc_subset_Ici_self) ?_,
    strictMonoOn_of_deriv_pos (convex_Ici _) (ch.mono (Ici_subset_Ici.mpr ht)) ?_,?_⟩
  · intro x hx
    rw [interior_Icc,mem_Ioo] at hx
    exact descent hD hx.1 (pos x hx.1 hx.2)
  · intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    exact ascent hD (ht.trans_lt hx) (neg x hx)
  · intro x hx
    constructor
    · intro hz
      rcases lt_trichotomy x t with l|l|l
      · exact ((pos x hx l).ne hz.symm).elim
      · exact l
      · exact ((neg x l).ne hz).elim
    · rintro rfl
      exact (e _).2.2.mp (ht' hx)
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1200000
def closedRoots (D R : ℝ) := {s | base D ≤ s ∧ height D s = R}
def openRoots (D R : ℝ) := {s | base D < s ∧ height D s = R}
def pass (D R : ℝ) := ∃ s, base D < s ∧ test D s = 0 ∧ height D s < R
variable {D t s R : ℝ}
lemma Valley.le_height (v : Valley D t) (hs : base D ≤ s) : height D t ≤ height D s := by
  rcases le_total s t with h|h
  · exact v.down.antitoneOn ⟨hs,h⟩ ⟨v.start,le_rfl⟩ h
  · exact v.up.monotoneOn (mem_Ici.mpr le_rfl) h h

lemma Valley.pass_iff (v : Valley D t) (hR : R ≤ height D (base D)) :
    pass D R ↔ height D t < R := by
  constructor
  · rintro ⟨s,hs,he,hr⟩
    exact (v.le_height hs.le).trans_lt hr
  · intro h
    have ht : base D < t := lt_of_le_of_ne v.start (fun e => by rw [e] at hR; linarith)
    exact ⟨t,ht,(v.stationary t ht).mpr rfl,h⟩

lemma pass_of_lower (hD : 0 ≤ D) (hR : R ≤ height D (base D))
    (hs : base D ≤ s) (hl : height D s < R) : pass D R := by
  obtain ⟨t,v⟩ := valley hD
  exact (v.pass_iff hR).mpr ((v.le_height hs).trans_lt hl)

lemma open_count (hD : 0 ≤ D) (hR : height D (base D) ≤ R) :
    (openRoots D R).encard ≤ 1 ∧
    (height D (base D) < R ∨ pass D R → (openRoots D R).encard = 1) := by
  obtain ⟨t,v⟩ := valley hD
  have hr (x : ℝ) (hx : x ∈ openRoots D R) : t < x := by
    by_contra! h
    exact not_le_of_gt (v.down ⟨le_rfl,v.start⟩ ⟨hx.1.le,h⟩ hx.1) (hR.trans_eq hx.2.symm)
  have sub : (openRoots D R).Subsingleton := by
    intro x hx y hy
    exact v.up.injOn (hr x hx).le (hr y hy).le (hx.2.trans hy.2.symm)
  refine ⟨encard_le_one_iff_subsingleton.mpr sub,?_⟩
  intro h
  have hl : height D t < R := by
    rcases h with h | ⟨s,hs,_,h⟩
    · exact (v.le_height le_rfl).trans_lt h
    · exact (v.le_height hs.le).trans_lt h
  obtain ⟨y,hy,hg⟩ := large hD R t
  have c := (hc hD).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ((bone hD).trans v.start)) :
    Icc t y ⊆ Ici 1)
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hy.le c (show R ∈ Icc (height D t) (height D y) from ⟨hl.le,hg.le⟩)
  have htx : t < x := lt_of_le_of_ne hx.1 (fun e => by rw [e,he] at hl; exact lt_irrefl _ hl)
  have hm : x ∈ openRoots D R := ⟨v.start.trans_lt htx,he⟩
  exact encard_eq_one.mpr ⟨x,Set.ext fun z => ⟨fun hz => sub hz hm,fun hz => (show z=x from hz).symm ▸ hm⟩⟩

lemma closed_count (hD : 0 ≤ D) (hR : R ≤ height D (base D)) :
    (pass D R → (closedRoots D R).encard = 2) ∧
    (¬pass D R → (closedRoots D R).encard ≤ 1) := by
  obtain ⟨t,v⟩ := valley hD
  rw [v.pass_iff hR]
  constructor
  · intro h
    obtain ⟨y,hy,hg⟩ := large hD R t
    have c := (hc hD).mono (Ici_subset_Ici.mpr (bone hD))
    obtain ⟨l,hl,el⟩ := intermediate_value_Icc' v.start (c.mono Icc_subset_Ici_self)
      (show R ∈ Icc (height D t) (height D (base D)) from ⟨h.le,hR⟩)
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc hy.le
      (c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr v.start)))
      (show R ∈ Icc (height D t) (height D y) from ⟨h.le,hg.le⟩)
    have hlt : l < t := lt_of_le_of_ne hl.2 (fun e => by rw [← e,el] at h; exact lt_irrefl _ h)
    refine encard_eq_two.mpr ⟨l,r,(hlt.trans_le hr.1).ne,?_⟩
    ext x
    simp only [closedRoots, mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx,ex⟩
      rcases le_total x t with hxt|hxt
      · exact Or.inl (v.down.injOn ⟨hx,hxt⟩ hl (ex.trans el.symm))
      · exact Or.inr (v.up.injOn hxt hr.1 (ex.trans er.symm))
    · rintro (rfl|rfl)
      · exact ⟨hl.1,el⟩
      · exact ⟨v.start.trans hr.1,er⟩
  · intro h
    have un (x : ℝ) (hx : x ∈ closedRoots D R) : x = t := by
      have e := (v.le_height hx.1).antisymm (hx.2.trans_le (le_of_not_gt h))
      rcases le_total x t with l|l
      · exact v.down.injOn ⟨hx.1,l⟩ ⟨v.start,le_rfl⟩ e.symm
      · exact v.up.injOn l (mem_Ici.mpr le_rfl) e.symm
    exact encard_le_one_iff_subsingleton.mpr fun x hx y hy => (un x hx).trans (un y hy).symm
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1400000

def delta (A B C : ℝ) := (B-C)/(2*A)
def level (A B C : ℝ) := (B+C)/(2*A)
def line (D s : ℝ) : Triple := (1,s-gap D s,s+gap D s)
def phase (A B C : ℝ) := pass (delta A B C) (level A B C)

variable {A B C s d x y z : ℝ}
lemma dn (ha : 0 < A) (h : C ≤ B) : 0 ≤ delta A B C :=
  div_nonneg (sub_nonneg.mpr h) (by positivity)
lemma total (ha : 0 < A) (B C : ℝ) : level A B C + delta A B C = B/A := by
  unfold level delta; field_simp; ring

lemma splitT (s d : ℝ) :
    T 1 (s-d) (s+d) = J s (d^2) ∧
    T (s-d) 1 (s+d) = P s (d^2)+d*K s (d^2) ∧
    T (s+d) 1 (s-d) = P s (d^2)-d*K s (d^2) := by
  unfold T J P K; constructor
  · ring
  constructor <;> ring

lemma chart_eq (ha : 0 < A) (hs : 1 ≤ s) :
    shape A B C 1 (s-d) (s+d) ↔
      ratio s d = delta A B C ∧ P s (d^2)/J s (d^2) = level A B C := by
  obtain ⟨e1,e2,e3⟩ := splitT s d
  have hj := jp hs (sq_nonneg d)
  unfold shape ratio delta level
  rw [e1,e2,e3]
  have h2 : 0 < 2*A := by positivity
  rw [div_eq_div_iff hj.ne' h2.ne',div_eq_div_iff hj.ne' h2.ne']
  constructor
  · rintro ⟨k,_,rfl,rfl,rfl⟩
    constructor <;> ring
  · rintro ⟨e,f⟩
    refine ⟨A/J s (d^2),div_pos ha hj,(div_mul_cancel₀ _ hj.ne').symm,?_,?_⟩
    all_goals rw [div_mul_eq_mul_div,eq_div_iff hj.ne']; linarith only [e,f]

lemma decode (ha : 0 < A) (ho : C ≤ B) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (he : shape A B C 1 y z) :
    ∃ s, base (delta A B C) ≤ s ∧ height (delta A B C) s = level A B C ∧
      (1,y,z) = line (delta A B C) s := by
  let s := (y+z)/2
  let d := (z-y)/2
  have hs : 1 ≤ s := by unfold s; linarith
  have hD := dn ha ho
  have e : s-d=y := by unfold s d; ring
  have f : s+d=z := by unfold s d; ring
  have hh := (chart_eq (B := B) (C := C) (d := d) ha hs).mp (by rwa [e,f])
  have hg : gap (delta A B C) s = d := (rm hs).injective ((gap_eq hD hs).trans hh.1.symm)
  refine ⟨s,?_,?_,?_⟩
  · rw [← edgeMono.le_iff_le (bone hD) hs,beq hD,← hh.1]
    exact (rm hs).monotone (show d ≤ s-1 by linarith)
  · unfold height W; rw [hg]; exact hh.2
  · simp only [line,hg,e,f]

lemma encode (ha : 0 < A) (ho : C ≤ B)
    (hs : base (delta A B C) ≤ s) (he : height (delta A B C) s = level A B C) :
    1 ≤ s-gap (delta A B C) s ∧ s-gap (delta A B C) s ≤ s+gap (delta A B C) s ∧
    shape A B C 1 (s-gap (delta A B C) s) (s+gap (delta A B C) s) := by
  have hD := dn ha ho
  have h := (bone hD).trans hs
  have e := edgeMono.monotoneOn (bone hD) h hs
  rw [beq hD] at e
  have h1 : gap (delta A B C) s ≤ s-1 :=
    (rm h).le_iff_le.mp ((gap_eq hD h).trans_le e)
  exact ⟨by linarith,by linarith [gap_nn hD h],(chart_eq ha h).mpr ⟨gap_eq hD h,he⟩⟩

lemma line_inj (D : ℝ) : Function.Injective (line D) := by
  intro a b h
  simp only [line,Prod.mk.injEq] at h
  linarith [h.2.1,h.2.2]
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1500000
def flip (p : Triple) : Triple := (p.2.1,p.1,p.2.2)
def rot (p : Triple) : Triple := (p.2.1,p.2.2,p.1)

variable {A B C x y z : ℝ}
lemma flip_shape : shape B A C y x z ↔ shape A B C x y z := by
  unfold shape
  rw [show T z y x = T z x y by unfold T; ring]
  exact exists_congr fun _ => by tauto
lemma rot_shape : shape C A B z x y ↔ shape A B C x y z := by
  unfold shape
  rw [show T x z y = T x y z by unfold T; ring, show T y z x = T y x z by unfold T; ring]
  exact exists_congr fun _ => by tauto

def first (A B C : ℝ) := line (delta A B C) '' closedRoots (delta A B C) (level A B C)
def other (A B C : ℝ) := line (delta A B C) '' openRoots (delta A B C) (level A B C)

lemma first_mem (ha : 0 < A) (ho : C ≤ B) :
    (x,y,z) ∈ first A B C ↔ x=1 ∧ 1 ≤ y ∧ 1 ≤ z ∧ shape A B C x y z := by
  constructor
  · rintro ⟨t,⟨ht,he⟩,eq⟩
    obtain ⟨h1,h2,h3⟩ := encode ha ho ht he
    simp only [line,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,h1,h1.trans h2,h3⟩
  · rintro ⟨rfl,hy,hz,he⟩
    obtain ⟨t,ht,hh,eq⟩ := decode ha ho hy hz he
    exact ⟨t,⟨ht,hh⟩,eq.symm⟩

lemma other_mem (ha : 0 < A) (ho : C ≤ B) :
    (x,y,z) ∈ other A B C ↔ x=1 ∧ 1 < y ∧ 1 ≤ z ∧ shape A B C x y z := by
  have hD := dn ha ho
  constructor
  · rintro ⟨t,⟨ht,he⟩,eq⟩
    obtain ⟨h1,h2,h3⟩ := encode ha ho ht.le he
    have h := (interior_iff hD ((bone hD).trans ht.le)).mp ht
    simp only [line,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl⟩
    exact ⟨rfl,by linarith,h1.trans h2,h3⟩
  · rintro ⟨rfl,hy,hz,he⟩
    obtain ⟨t,ht,hh,eq⟩ := decode ha ho hy.le hz he
    refine ⟨t,⟨(interior_iff hD ((bone hD).trans ht)).mpr ?_,hh⟩,eq.symm⟩
    simp only [line,Prod.mk.injEq] at eq
    linarith [eq.2.1]

lemma other_lt (ha : 0 < A) (ho : C ≤ B) (h : (x,y,z) ∈ other A B C) : 1 < z := by
  obtain ⟨t,⟨ht,he⟩,eq⟩ := h
  have hD := dn ha ho
  have hx := gap_nn hD ((bone hD).trans ht.le)
  have h1 := bone hD
  simp only [line,Prod.mk.injEq] at eq
  linarith [eq.2.2]

lemma second_mem (hb : 0 < B) (ho : C ≤ A) :
    (x,y,z) ∈ flip '' other B A C ↔ y=1 ∧ 1 < x ∧ 1 ≤ z ∧ shape A B C x y z := by
  rw [← flip_shape, ← other_mem hb ho]
  constructor
  · rintro ⟨⟨a,b,c⟩,h,e⟩
    simp only [flip,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,h,rfl⟩

lemma third_mem (hc : 0 < C) (ho : B ≤ A) :
    (x,y,z) ∈ rot '' other C A B ↔ z=1 ∧ 1 < x ∧ 1 ≤ y ∧ shape A B C x y z := by
  rw [← rot_shape, ← other_mem hc ho]
  constructor
  · rintro ⟨⟨a,b,c⟩,h,e⟩
    simp only [rot,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,h,rfl⟩

def nc (A B C : ℝ) := (closedRoots (delta A B C) (level A B C)).encard
def no (A B C : ℝ) := (openRoots (delta A B C) (level A B C)).encard

lemma split_count (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A) :
    (equilibria A B C).encard = nc A B C + (no B A C + no C A B) := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  have hca := hcb.trans hba
  have eu : normalizedShapes A B C =
      first A B C ∪ (flip '' other B A C ∪ rot '' other C A B) := by
    ext ⟨x,y,z⟩
    rw [mem_union,mem_union,first_mem ha hcb,second_mem hb hca,third_mem hc hba]
    change (normalized x y z ∧ shape A B C x y z) ↔ _
    constructor
    · rintro ⟨⟨hx,hy,hz,e⟩,h⟩
      rcases hx.eq_or_lt with r|r
      · exact Or.inl ⟨r.symm,hy,hz,h⟩
      rcases e with ex|ey|ez
      · exact (r.ne ex.symm).elim
      · exact Or.inr (Or.inl ⟨ey,r,hz,h⟩)
      · exact Or.inr (Or.inr ⟨ez,r,hy,h⟩)
    · rintro (⟨rfl,hy,hz,h⟩|⟨rfl,hx,hz,h⟩|⟨rfl,hx,hy,h⟩)
      · exact ⟨⟨le_rfl,hy,hz,Or.inl rfl⟩,h⟩
      · exact ⟨⟨hx.le,le_rfl,hz,Or.inr (Or.inl rfl)⟩,h⟩
      · exact ⟨⟨hx.le,hy,le_rfl,Or.inr (Or.inr rfl)⟩,h⟩
  have d1 : Disjoint (first A B C) (flip '' other B A C ∪ rot '' other C A B) := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h k
    rw [first_mem ha hcb] at h
    rw [mem_union,second_mem hb hca,third_mem hc hba] at k
    exact k.elim (fun a => a.2.1.ne h.1.symm) (fun a => a.2.1.ne h.1.symm)
  have d2 : Disjoint (flip '' other B A C) (rot '' other C A B) := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩ h k
    rw [second_mem hb hca] at h
    rw [third_mem hc hba] at k
    have m : (y,x,z) ∈ other B A C := (other_mem hb hca).mpr
      ⟨h.1,h.2.1,h.2.2.1,flip_shape.mpr h.2.2.2⟩
    exact (other_lt hb hca m).ne k.1.symm
  have fi : Function.Injective flip := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [flip,Prod.mk.injEq] at *
    exact ⟨h.2.1,h.1,h.2.2⟩
  have ri : Function.Injective rot := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [rot,Prod.mk.injEq] at *
    exact ⟨h.2.2,h.1,h.2.1⟩
  rw [physical_count,eu,encard_union_eq d1,encard_union_eq d2,fi.encard_image,ri.encard_image]
  simp only [first,other,(line_inj _).encard_image,nc,no]
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1300000
variable {A B C D R : ℝ}

lemma smaller (ha : 0 < A) (ho : C ≤ B) (h : A ≤ B) :
    no A B C ≤ 1 ∧ (A < B ∨ phase A B C → no A B C = 1) := by
  have hd := dn ha ho
  have e := total ha B C
  have h1 : height (delta A B C) (base (delta A B C)) ≤ level A B C := by
    rw [bHeight hd]
    linarith [(one_le_div ha).mpr h]
  obtain ⟨l,r⟩ := open_count hd h1
  refine ⟨l,fun p => r (p.imp_left ?_)⟩
  intro hh
  rw [bHeight hd]
  linarith [(one_lt_div ha).mpr hh]

lemma level_le (ha : 0 < A) (ho : C ≤ B) (h : B ≤ A) :
    level A B C ≤ height (delta A B C) (base (delta A B C)) := by
  rw [bHeight (dn ha ho)]
  linarith [total ha B C,(div_le_one ha).mpr h]

theorem four (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A) :
    (equilibria A B C).encard = 4 ↔ phase A B C := by
  have hb := hc.trans_le hcb
  have ha := hb.trans_le hba
  have hca := hcb.trans hba
  have a := closed_count (dn ha hcb) (level_le ha hcb hba)
  have b := smaller hb hca hba
  have c := smaller hc hba hca
  rw [split_count hc hcb hba]
  constructor
  · intro e
    by_contra hn
    have h := add_le_add (a.2 hn) (add_le_add b.1 c.1)
    unfold nc no at e
    unfold no at h
    rw [e] at h
    norm_num at h
  · intro h
    have h1 : nc A B C = 2 := a.1 h
    have h2 : no B A C = 1 := by
      apply b.2
      rcases hba.eq_or_lt with rfl|l
      · exact Or.inr h
      · exact Or.inl l
    have h3 : no C A B = 1 := by
      apply c.2
      rcases hca.eq_or_lt with rfl|l
      · have := hcb.antisymm hba
        subst B
        exact Or.inr h
      · exact Or.inl l
    rw [h1,h2,h3]
    norm_num

def critical (D s d : ℝ) := 0 ≤ d ∧ d < s-1 ∧ d*K s (d^2) = D*J s (d^2) ∧ F s (d^2) = 0
def discriminant (A B C : ℝ) := ∃ s d : ℝ,
  critical (delta A B C) s d ∧ 2*A*P s (d^2) < (B+C)*J s (d^2)

lemma crit_iff (hD : 0 ≤ D) (s d : ℝ) :
    critical D s d ↔ base D < s ∧ d = gap D s ∧ test D s = 0 := by
  constructor
  · rintro ⟨hd,hi,he,hf⟩
    have hs : 1 ≤ s := by linarith
    have e : d = gap D s := (rm hs).injective
      (((div_eq_iff (jp hs (sq_nonneg d)).ne').mpr he).trans (gap_eq hD hs).symm)
    subst d
    exact ⟨(interior_iff hD hs).mpr hi,rfl,hf⟩
  · rintro ⟨ht,rfl,hf⟩
    have hs := (bone hD).trans ht.le
    exact ⟨gap_nn hD hs,(interior_iff hD hs).mp ht,gap_rel hD hs,hf⟩

theorem crit_unique (hD : 0 ≤ D) {s d t e : ℝ} (h : critical D s d) (k : critical D t e) :
    s=t ∧ d=e := by
  obtain ⟨r,v⟩ := valley hD
  obtain ⟨hs,rfl,fs⟩ := (crit_iff hD _ _).mp h
  obtain ⟨ht,rfl,ft⟩ := (crit_iff hD _ _).mp k
  have a := (v.stationary _ hs).mp fs
  have b := (v.stationary _ ht).mp ft
  rw [a,b]; exact ⟨rfl,rfl⟩

theorem explicit_four (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A) :
    (equilibria A B C).encard = 4 ↔ discriminant A B C := by
  have ha := (hc.trans_le hcb).trans_le hba
  have hd := dn ha hcb
  have e (s : ℝ) (hs : base (delta A B C) < s) :
      height (delta A B C) s < level A B C ↔
        2*A*P s (gap (delta A B C) s ^ 2) < (B+C)*J s (gap (delta A B C) s ^ 2) := by
    unfold height W level
    rw [div_lt_div_iff₀ (jp ((bone hd).trans hs.le) (sq_nonneg _)) (by positivity),mul_comm (P _ _)]
  rw [four hc hcb hba]
  constructor
  · rintro ⟨s,hs,hf,hg⟩
    exact ⟨s,_,(crit_iff hd _ _).mpr ⟨hs,rfl,hf⟩,(e s hs).mp hg⟩
  · rintro ⟨s,d,he,hg⟩
    obtain ⟨hs,rfl,hf⟩ := (crit_iff hd s d).mp he
    exact ⟨s,hs,hf,(e s hs).mpr hg⟩
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1400000
variable {s t A B C : ℝ}
def cubic (s : ℝ) := 2*s^3-3*s-2
lemma cubicMono : StrictMonoOn cubic (Ici 1) := by
  intro x hx y hy h
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  have hh : 0 < 2*(y^2+y*x+x^2)-3 := by nlinarith
  unfold cubic
  linarith only [mul_pos (sub_pos.mpr h) hh]
lemma rootExists : ∃ t : ℝ, 4/3 < t ∧ cubic t=0 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (4:ℝ)/3 ≤ 2 by norm_num)
    h.continuousOn (show (0:ℝ) ∈ Icc (cubic (4/3)) (cubic 2) by
      rw [mem_Icc]; unfold cubic; norm_num)
  exact ⟨x,lt_of_le_of_ne hx.1 (by intro e; rw [← e] at he; unfold cubic at he; norm_num at he),he⟩

def S := rootExists.choose
lemma Sbig : 4/3 < S := rootExists.choose_spec.1
lemma Sone : 1 < S := by linarith [Sbig]
lemma Sc : cubic S = 0 := rootExists.choose_spec.2
def threshold := height 0 S
lemma zero_gap (hs : 1 ≤ s) : gap 0 s = 0 :=
  (rm hs).injective ((gap_eq le_rfl hs).trans (r0 s).symm)
lemma zero_w (hs : 1 ≤ s) : W 0 s = 0 := by simp [W,zero_gap hs]
lemma zero_base : base 0 = 1 := edgeMono.injOn (bone le_rfl) (mem_Ici.mpr le_rfl) ((beq le_rfl).trans edgeOne.symm)
lemma zero_valley : Valley 0 S := by
  obtain ⟨t,v⟩ := valley (D := 0) le_rfl
  have e : test 0 S = 0 := by
    unfold test
    rw [zero_w Sone.le,Fzero,show 2*S^3-3*S-2 = 0 from Sc]
    ring
  have ee := (v.stationary S (by rw [zero_base]; exact Sone)).mp e
  rwa [ee]

lemma threshold_eq : threshold = (S^2+S^3+S^4)/(4*S^3-1) := by
  unfold threshold height
  rw [zero_w Sone.le]
  unfold P J
  ring
lemma threshold_lt : threshold < 1 := by
  have h := zero_valley.down ⟨le_rfl,zero_valley.start⟩ ⟨zero_valley.start,le_rfl⟩
    (show base 0 < S by rw [zero_base]; exact Sone)
  simpa only [threshold,bHeight (D := 0) le_rfl,sub_zero] using h
lemma threshold_gt : 1/2 < threshold := by
  have h : 0 < 4*S^3-1 := by simpa [J] using jp Sone.le (show (0:ℝ) ≤ 0 from le_rfl)
  rw [threshold_eq,lt_div_iff₀ h]
  have h1 : 0 < S^2-S+1 := by nlinarith [sq_nonneg (S-1/2)]
  linarith only [mul_nonneg (sq_nonneg S) h1.le,show (0:ℝ) < 1 by norm_num]

lemma edge_S : 1/2 < edge S := by
  rw [eq_edge Sone.le]
  have hr : 5/3 < 2*S-1 := by linarith [Sbig]
  have hr' : 0 < 2*S-1 := by linarith
  have h3 : 4 < (2*S-1)^3 := by

    have h := pow_lt_pow_left₀ hr (by norm_num) (show (3:ℕ) ≠ 0 by decide)
    linarith
  have h : q (2*S-1) < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hr' (by linarith)) (by positivity)
  linarith

lemma height_bound {D : ℝ} (hD : 0 ≤ D) :
    height D S ≤ threshold ∧ (0 < D → height D S < threshold) := by
  have hs := Sone
  have hs' : 0 < S := by linarith
  have w0 := wn D S
  have he : threshold * J S (W D S) - P S (W D S) =
      W D S * (4*S*threshold + (S-1)+2*S^2+12*S^3+(4*S-1)*W D S) := by
    have a : threshold * J S 0 = P S 0 := by
      unfold threshold height
      rw [zero_w hs.le, div_mul_cancel₀ _ (jp hs.le le_rfl).ne']
    unfold J P at *
    linarith only [a]
  have h := jp hs.le w0
  have ht : 0 < threshold := by linarith [threshold_gt]
  have h1 : 0 < S-1 := by linarith
  have h2 : 0 < 4*S-1 := by linarith
  have hx : 0 < 4*S*threshold + (S-1)+2*S^2+12*S^3+(4*S-1)*W D S := by positivity
  unfold height
  rw [div_le_iff₀ h,div_lt_iff₀ h]
  refine ⟨by linarith only [he,mul_nonneg w0 hx.le],?_⟩
  intro hd
  have hg : 0 < gap D S := by
    rw [← (rm hs.le).lt_iff_lt,r0,gap_eq hD hs.le]
    exact hd
  have hw : 0 < W D S := sq_pos_of_pos hg
  linarith only [he,mul_pos hw hx]

lemma sufficient (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A)
    (h : threshold < level A B C ∨ (threshold = level A B C ∧ C < B)) :
    (equilibria A B C).encard = 4 := by
  have ha := (hc.trans_le hcb).trans_le hba
  have hD := dn ha hcb
  have ht : delta A B C < 1/2 := by
    unfold delta
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs : base (delta A B C) < S :=
    (edgeMono.lt_iff_lt (bone hD) Sone.le).mp ((beq hD).trans_lt (ht.trans edge_S))
  rw [four hc hcb hba]
  apply pass_of_lower hD (level_le ha hcb hba) hs.le
  rcases h with h|⟨h,e⟩
  · exact (height_bound hD).1.trans_lt h
  · exact ((height_bound hD).2 (div_pos (sub_pos.mpr e) (by positivity))).trans_eq h
end Tri
noncomputable section
namespace Tri
open Set
set_option maxHeartbeats 1200000
variable {A B C : ℝ}
-- Squared cosine is strictly decreasing on acute angles.
def cosSq (A B C : ℝ) := (A+B-C)^2 / (4*A*B)
def limitSq := 1 / (4*threshold)
def acute (A B C : ℝ) := 0 < C ∧ C ≤ B ∧ B ≤ A ∧ A < B+C

lemma comparison (h : acute A B C) :
    1/(4*level A B C) ≤ cosSq A B C ∧
    (C < B → 1/(4*level A B C) < cosSq A B C) := by
  obtain ⟨hc,hcb,hba,ha⟩ := h
  have hb := hc.trans_le hcb
  have hp := hb.trans_le hba
  have h1 : 1/(4*level A B C) = A/(2*(B+C)) := by
    unfold level; field_simp; ring
  have h2 : 0 < (2*A+B-C)*(B+C)-A^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcb) (show 0 ≤ B+C by positivity),
      mul_pos hp (sub_pos.mpr ha)]
  have h3 : (A+B-C)^2*(2*(B+C))-A*(4*A*B) =
      2*(B-C)*((2*A+B-C)*(B+C)-A^2) := by ring
  have hl : 0 < 2*(B+C) := by positivity
  have hr : 0 < 4*A*B := by positivity
  unfold cosSq
  rw [h1,div_le_div_iff₀ hl hr,div_lt_div_iff₀ hl hr]
  constructor
  · linarith only [h3,mul_nonneg (sub_nonneg.mpr hcb) h2.le]
  · intro hx
    linarith only [h3,mul_pos (sub_pos.mpr hx) h2]

theorem optimal_strict (h : acute A B C) (ht : cosSq A B C < limitSq) :
    (equilibria A B C).encard = 4 := by
  have he := (comparison h).1.trans_lt ht
  obtain ⟨hc,hcb,hba,_⟩ := h
  have hb := hc.trans_le hcb
  have hp := hb.trans_le hba
  have hl : 0 < level A B C := by unfold level; positivity
  have hr : 0 < threshold := by linarith [threshold_gt]
  apply sufficient hc hcb hba
  unfold limitSq at he
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at he
  exact Or.inl (by linarith)

theorem optimal_closed (h : acute A B C) (ht : cosSq A B C ≤ limitSq)
    (hne : B ≠ A*threshold ∨ C ≠ A*threshold) :
    (equilibria A B C).encard = 4 := by
  have e := comparison h
  obtain ⟨hc,hcb,hba,_⟩ := h
  have hb := hc.trans_le hcb
  have hp := hb.trans_le hba
  have hl : 0 < level A B C := by unfold level; positivity
  have hr : 0 < threshold := by linarith [threshold_gt]
  apply sufficient hc hcb hba
  have he := e.1.trans ht
  unfold limitSq at he ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at he
  have h1 : threshold ≤ level A B C := by linarith
  rcases h1.eq_or_lt with heq|hlt
  · right
    refine ⟨heq,lt_of_le_of_ne hcb ?_⟩
    intro eq
    subst C
    have hh : B = A*threshold := by
      unfold level at heq
      rw [eq_div_iff (by positivity)] at heq
      linarith
    exact hne.elim (fun k => k hh) (fun k => k hh)
  · exact Or.inl hlt

lemma symmetric_levels (hp : 0 < A) :
    delta A (A*threshold) (A*threshold) = 0 ∧
    level A (A*threshold) (A*threshold) = threshold ∧
    cosSq A (A*threshold) (A*threshold) = limitSq := by
  have hr : 0 < threshold := by linarith [threshold_gt]
  unfold delta level cosSq limitSq
  refine ⟨by simp,?_,?_⟩ <;> field_simp <;> ring

theorem sharp_example (hp : 0 < A) :
    acute A (A*threshold) (A*threshold) ∧
    cosSq A (A*threshold) (A*threshold) = limitSq ∧
    (equilibria A (A*threshold) (A*threshold)).encard = 3 := by
  have h1 : 0 < A*threshold := mul_pos hp (by linarith [threshold_gt])
  have h2 : A*threshold < A := by nlinarith [threshold_lt]
  have h3 : A < A*threshold+A*threshold := by nlinarith [threshold_gt]
  obtain ⟨hd,hl,he⟩ := symmetric_levels hp
  refine ⟨⟨h1,le_rfl,h2.le,h3⟩,he,?_⟩
  have a := (smaller h1 h2.le h2.le).2 (Or.inl h2)
  rw [split_count h1 le_rfl h2.le,a]
  unfold nc
  rw [hd,hl]
  have h : (closedRoots 0 threshold).encard = 1 := by
    apply encard_eq_one.mpr
    refine ⟨S,?_⟩
    ext t
    simp only [closedRoots,mem_setOf_eq,mem_singleton_iff]
    constructor
    · rintro ⟨ht,he'⟩
      rcases le_total t S with l|l
      · exact zero_valley.down.injOn ⟨ht,l⟩ ⟨zero_valley.start,le_rfl⟩ he'
      · exact zero_valley.up.injOn l (mem_Ici.mpr le_rfl) he'
    · rintro rfl
      exact ⟨zero_valley.start,rfl⟩
  rw [h]
  norm_num
end Tri
noncomputable section
namespace Tri
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000

-- Fixed univariate elimination in the basis 1,w,w^2.
def g3 (s : ℝ) := 32*s+4
def g2 (s : ℝ) := 12-84*s^2-192*s^3
def g1 (s : ℝ) := 3+48*s+96*s^2-156*s^4-288*s^5
def g0 (s : ℝ) := 4*(1+2*s)*(4*s^3-1)-3*s^2*(1+2*s^2)^2
def mulW (s : ℝ) (v : Triple) : Triple :=
  (g0 s*v.2.2,g3 s*v.1+g1 s*v.2.2,g3 s*v.2.1+g2 s*v.2.2)
def ev (v : Triple) (w : ℝ) := v.1+v.2.1*w+v.2.2*w^2
def k0 (s : ℝ) := 6*s^4-s^2-2*s
def k1 (s : ℝ) := 8*s^2+1
def j0 (s : ℝ) := 4*s^3-1
def low (D s : ℝ) : Triple :=
  (-(D^2*j0 s^2),k0 s^2-8*s*D^2*j0 s,2*k0 s*k1 s-16*s^2*D^2)
def high (s : ℝ) : Triple := (k1 s^2+4*k0 s,4*k1 s,4)
def column (D s : ℝ) : Triple :=
  let l := low D s
  let m := mulW s (mulW s (mulW s (high s)))
  (g3 s^3*l.1+m.1,g3 s^3*l.2.1+m.2.1,g3 s^3*l.2.2+m.2.2)
def det3 (a b c : Triple) := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  b.1*(a.2.1*c.2.2-a.2.2*c.2.1)+c.1*(a.2.1*b.2.2-a.2.2*b.2.1)
def eliminant (D s : ℝ) :=
  let a := column D s
  let b := mulW s a
  (-(det3 a b (mulW s b)))

variable {D s w d A B C : ℝ}
lemma ev_mul (hf : F s w = 0) (v : Triple) :
    ev (mulW s v) w = g3 s*w*ev v w := by
  have e : ev (mulW s v) w - g3 s*w*ev v w = v.2.2*F s w := by
    simp only [ev,mulW,g0,g1,g2,g3,F]; ring
  rw [hf,mul_zero] at e
  exact sub_eq_zero.mp e

lemma ev_column (hf : F s w = 0) (he : w*K s w^2=D^2*J s w^2) :
    ev (column D s) w = 0 := by
  have h : ev (column D s) w = g3 s^3*ev (low D s) w+
      ev (mulW s (mulW s (mulW s (high s)))) w := by
    simp only [column,ev]; ring
  have hh : ev (low D s) w + w^3*ev (high s) w = w*K s w^2-D^2*J s w^2 := by
    simp only [ev,low,high,k0,k1,j0,K,J]; ring
  rw [he,sub_self] at hh
  rw [h,ev_mul hf,ev_mul hf,ev_mul hf]
  linear_combination g3 s^3 * hh

lemma det_zero (a b c : Triple) (ha : ev a w = 0) (hb : ev b w = 0) (hc : ev c w = 0) :
    det3 a b c = 0 := by
  have e (u : Triple) (h : ev u w = 0) : u.1 = -u.2.1*w-u.2.2*w^2 := by
    unfold ev at h; linarith
  unfold det3
  rw [e a ha,e b hb,e c hc]
  ring

theorem eliminate (h : critical D s d) : eliminant D s = 0 := by
  obtain ⟨_,_,he,hf⟩ := h
  have h2 : d^2*K s (d^2)^2=D^2*J s (d^2)^2 := by rw [← mul_pow,he,mul_pow]
  have hz := ev_column hf h2
  have h1 := ev_mul hf (column D s)
  rw [hz,mul_zero] at h1
  have h3 := ev_mul hf (mulW s (column D s))
  rw [h1,mul_zero] at h3
  simp only [eliminant,det_zero _ _ _ hz h1 h3,neg_zero]

theorem nonzero_eliminant (D : ℝ) : 0 < eliminant D 2 := by
  simp only [eliminant,det3,column,mulW,g0,g1,g2,g3,k0,k1,j0,low,high]
  ring_nf
  positivity

theorem side_test (hc : 0 < C) (hcb : C ≤ B) (hba : B ≤ A) :
    (equilibria A B C).encard = 4 ↔ ∃ s : ℝ, eliminant (delta A B C) s = 0 ∧
    ∃ d : ℝ, critical (delta A B C) s d ∧ 2*A*P s (d^2) < (B+C)*J s (d^2) := by
  rw [explicit_four hc hcb hba]
  constructor
  · rintro ⟨s,d,h,e⟩
    exact ⟨s,eliminate h,d,h,e⟩
  · rintro ⟨s,_,d,h,e⟩
    exact ⟨s,d,h,e⟩
end Tri
#print axioms Tri.side_test
#print axioms Tri.nonzero_eliminant
#print axioms Tri.crit_unique
#print axioms Tri.optimal_strict
#print axioms Tri.optimal_closed
#print axioms Tri.sharp_example


