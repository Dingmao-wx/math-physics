import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Real Filter Topology
noncomputable section
namespace Dimer

def H (b x : ℝ) := x * √(b+x^2) / (1+x^2)
def F (b a x : ℝ) := x - a * H b x
def J (b x : ℝ) := (b+(2-b)*x^2) / (√(b+x^2)*(1+x^2)^2)
def P (b t : ℝ) := 3*b*(1-2*b)+(2-10*b+2*b^2)*t-3*(2-b)*t^2
def L (b x : ℝ) := √(b+x^2)^3*(1+x^2)^3
def K (b x : ℝ) := x * P b (x^2) / L b x

variable {b : ℝ}

lemma jp (hb : 0 < b) (h : b ≤ 1) (x : ℝ) : 0 < J b x := by
  have : 0 < 2-b := by linarith
  unfold J
  positivity

lemma lp (hb : 0 < b) (x : ℝ) : 0 < L b x := by
  unfold L
  positivity

lemma hd (hb : 0 < b) (x : ℝ) : HasDerivAt (H b) (J b x) x := by
  have hx : 0 < b+x^2 := by positivity
  have hy := Real.sqrt_pos.2 hx
  have h1 : 0 < 1+x^2 := by positivity
  have ht := (hasDerivAt_id' x).pow 2
  convert ((hasDerivAt_id' x).mul ((ht.const_add b).sqrt hx.ne')).div
    (ht.const_add 1) h1.ne' using 1
  unfold J
  field_simp
  generalize he : √(b+x^2) = y
  have ht' : b = y^2-x^2 := by rw [← he,Real.sq_sqrt hx.le]; ring
  rw [ht']
  ring

lemma jd (hb : 0 < b) (x : ℝ) : HasDerivAt (J b) (K b x) x := by
  have hx : 0 < b+x^2 := by positivity
  have hy := Real.sqrt_pos.2 hx
  have h1 : 0 < 1+x^2 := by positivity
  have ht := (hasDerivAt_id' x).pow 2
  convert ((ht.const_mul (2-b)).const_add b).div
    (((ht.const_add b).sqrt hx.ne').mul ((ht.const_add 1).pow 2))
    (mul_pos hy (pow_pos h1 2)).ne' using 1
  unfold K L P
  field_simp
  generalize he : √(b+x^2) = y
  have ht' : b = y^2-x^2 := by rw [← he,Real.sq_sqrt hx.le]; ring
  rw [ht']
  ring

lemma fd (hb : 0 < b) (a x : ℝ) : HasDerivAt (F b a) (1-a*J b x) x :=
  (hasDerivAt_id' x).sub ((hd hb x).const_mul a)

@[simp] lemma fzero (b a : ℝ) : F b a 0 = 0 := by simp [F,H]
lemma oddF (b a x : ℝ) : F b a (-x) = -F b a x := by
  simp [F,H]
  ring

lemma high (hb : 0 < b) (h : b ≤ 1) (a d : ℝ) : ∃ x, 0 < x ∧ d < F b a x := by
  let x := |a| + |d| + 1
  have xp : 0 < x := by unfold x; positivity
  have hh : 0 ≤ H b x := by unfold H; positivity
  have hl : H b x ≤ 1 := by
    rw [H, div_le_iff₀ (by positivity : 0 < 1+x^2)]
    have ht := Real.sq_sqrt (by positivity : 0 ≤ b+x^2)
    nlinarith [sq_nonneg (x - √(b+x^2))]
  have ha := mul_le_mul (le_abs_self a) hl hh (abs_nonneg a)
  exact ⟨x,xp, by unfold F; linarith [le_abs_self d, show x = |a| + |d| + 1 from rfl]⟩
end Dimer

namespace Dimer

variable {b c : ℝ}

structure Peak (b c : ℝ) : Prop where
  nn : 0 ≤ c
  weak : c = 0 ↔ 1 ≤ 2*b
  root : 0 < c → P b (c^2) = 0
  up : StrictMonoOn (J b) (Icc 0 c)
  down : StrictAntiOn (J b) (Ici c)

lemma weakP (h : b ≤ 1) (hw : 1 ≤ 2*b) {t : ℝ} (ht : 0 < t) : P b t < 0 := by
  have hb : 0 < b := by linarith
  have he : 0 < 2-b := by linarith
  have hn : 2-10*b+2*b^2 < 0 := by nlinarith
  unfold P
  exact sub_neg.mpr (lt_trans (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    (mul_neg_of_neg_of_pos hn ht)) (by positivity))

def Q (b c t : ℝ) := 3*b*(1-2*b)+3*(2-b)*c^2*t

lemma qpos (hb : 0 < b) (hs : 2*b < 1) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < Q b c t := by
  have : 0 < 1-2*b := by linarith
  have : 0 < 2-b := by linarith
  unfold Q
  positivity

lemma factorP (hr : P b (c^2) = 0) (t : ℝ) :
    c^2 * P b t = (c^2-t)*Q b c t := by
  calc
    _ = (c^2-t)*Q b c t + t * P b (c^2) := by unfold P Q; ring
    _ = _ := by rw [hr]; ring

lemma peak_exists (hb : 0 < b) (h : b ≤ 1) : ∃ c, Peak b c := by
  have jc : Continuous (J b) := continuous_iff_continuousAt.mpr fun x => (jd hb x).continuousAt
  by_cases hw : 1 ≤ 2*b
  · refine ⟨0, le_rfl, iff_of_true rfl hw, fun z => (lt_irrefl _ z).elim, ?_, ?_⟩
    · intro x hx y hy hxy
      exact (not_lt.mpr (hy.2.trans hx.1) hxy).elim
    apply strictAntiOn_of_deriv_neg (convex_Ici _) jc.continuousOn
    rw [interior_Ici]
    intro x hx
    change 0 < x at hx
    rw [(jd hb x).deriv,K]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx (weakP h hw (by positivity))) (lp hb x)
  have hs := lt_of_not_ge hw
  have hp : 0 < P b 0 := by
    have : 0 < 1-2*b := by linarith
    simpa [P] using mul_pos (by positivity : 0 < 3*b) this
  have hn : P b 1 < 0 := by unfold P; nlinarith
  have pc : Continuous (P b) := by unfold P; fun_prop
  obtain ⟨t,ht,hr⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    pc.continuousOn (show (0:ℝ) ∈ Icc (P b 1) (P b 0) from ⟨hn.le,hp.le⟩)
  have tp := ht.1.lt_of_ne (by intro e; rw [← e] at hr; linarith)
  let c := √t
  have cp : 0 < c := Real.sqrt_pos.2 tp
  have hroot : P b (c^2) = 0 := by rwa [show c^2 = t from Real.sq_sqrt tp.le]
  refine ⟨c,cp.le,iff_of_false cp.ne' hw,fun _ => hroot, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) jc.continuousOn
    rw [interior_Icc]
    intro x hx
    obtain ⟨hx,hxc⟩ := hx
    rw [(jd hb x).deriv,K]
    apply div_pos _ (lp hb x)
    apply mul_pos hx
    apply pos_of_mul_pos_right _ (sq_nonneg c)
    rw [factorP hroot]
    exact mul_pos (by nlinarith) (qpos hb hs c (sq_nonneg x))
  apply strictAntiOn_of_deriv_neg (convex_Ici _) jc.continuousOn
  rw [interior_Ici]
  intro x hx
  change c < x at hx
  rw [(jd hb x).deriv,K]
  apply div_neg_of_neg_of_pos _ (lp hb x)
  apply mul_neg_of_pos_of_neg (cp.trans hx)
  apply neg_of_mul_neg_right _ (sq_nonneg c)
  rw [factorP hroot]
  exact mul_neg_of_neg_of_pos (by nlinarith) (qpos hb hs c (sq_nonneg x))
end Dimer

namespace Dimer

structure Arcs (f : ℝ → ℝ) (u v : ℝ) : Prop where
  left : 0 ≤ u
  right : u ≤ v
  first : StrictMonoOn f (Icc 0 u)
  middle : StrictAntiOn f (Icc u v)
  last : StrictMonoOn f (Ici v)

variable {b c a : ℝ}

lemma arcs (hb : 0 < b) (h : b ≤ 1) (pk : Peak b c) (a : ℝ) :
    ∃ u v, Arcs (F b a) u v ∧
      (v = 0 ↔ a*J b c ≤ 1) ∧
      (0 < u ↔ 1 < a*J b c ∧ a*J b 0 < 1) ∧
      (0 < u → a*J b u = 1 ∧ u < c) ∧
      (0 < v → a*J b v = 1 ∧ c < v) := by
  have fc : Continuous (F b a) := continuous_iff_continuousAt.mpr fun x => (fd hb a x).continuousAt
  have jc : Continuous (fun x => a*J b x) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (jd hb x).continuousAt)
  have cn := pk.nn
  by_cases low : a*J b c ≤ 1
  · refine ⟨0,0,⟨le_rfl,le_rfl,?_,?_,?_⟩,iff_of_true rfl low,
      iff_of_false (lt_irrefl _) (fun e => not_lt.mpr low e.1),
      fun e => (lt_irrefl _ e).elim,fun e => (lt_irrefl _ e).elim⟩
    · intro x hx y hy hxy
      exact (not_lt.mpr (hy.2.trans hx.1) hxy).elim
    · intro x hx y hy hxy
      exact (not_lt.mpr (hy.2.trans hx.1) hxy).elim
    have good : ∀ x, 0 ≤ x → x ≠ c → 0 < deriv (F b a) x := by
      intro x hx hn
      rw [(fd hb a x).deriv, sub_pos]
      rcases le_or_gt a 0 with ha|ha
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ha (jp hb h x).le) zero_lt_one
      apply lt_of_lt_of_le _ low
      apply mul_lt_mul_of_pos_left _ ha
      rcases lt_or_gt_of_ne hn with lt|gt
      · exact pk.up ⟨hx,lt.le⟩ ⟨cn,le_rfl⟩ lt
      exact pk.down (mem_Ici.mpr le_rfl) gt.le gt
    have l : StrictMonoOn (F b a) (Icc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) fc.continuousOn
      rw [interior_Icc]
      exact fun x hx => good x hx.1.le hx.2.ne
    have r : StrictMonoOn (F b a) (Ici c) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) fc.continuousOn
      rw [interior_Ici]
      exact fun x hx => good x (cn.trans (le_of_lt hx)) (ne_of_gt hx)
    intro x hx y hy hxy
    rcases le_or_gt y c with yl|yg
    · exact l ⟨hx,hxy.le.trans yl⟩ ⟨hy,yl⟩ hxy
    rcases le_or_gt c x with xl|xg
    · exact r xl (xl.trans hxy.le) hxy
    exact (l ⟨hx,xg.le⟩ ⟨cn,le_rfl⟩ xg).trans (r (mem_Ici.mpr le_rfl) yg.le yg)
  have big := lt_of_not_ge low
  have ap : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans big) (jp hb h c).le
  have ex : ∃ w, c < w ∧ a*J b w < 1 := by
    classical
    apply Classical.byContradiction
    intro no
    have hn : ∀ x, c < x → 1 ≤ a*J b x :=
      fun x hx => le_of_not_gt fun ht => no ⟨x,hx,ht⟩
    have dec : AntitoneOn (F b a) (Ici c) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) fc.continuousOn
      · exact fun x _ => (fd hb a x).differentiableAt.differentiableWithinAt
      rw [interior_Ici]
      intro x hx
      rw [(fd hb a x).deriv,sub_nonpos]
      exact hn x hx
    obtain ⟨x,hx,hf⟩ := high hb h a (max c (F b a c))
    have xg : c < x := lt_of_le_of_lt (le_max_left _ _) (hf.trans_le
      (sub_le_self _ (mul_nonneg ap.le (by unfold H; positivity))))
    exact (not_lt.mpr (dec (mem_Ici.mpr le_rfl) xg.le xg.le)) ((le_max_right _ _).trans_lt hf)
  obtain ⟨w,wg,wl⟩ := ex
  obtain ⟨v,hv,vr⟩ := intermediate_value_Icc' wg.le jc.continuousOn
    (show (1:ℝ) ∈ Icc (a*J b w) (a*J b c) from ⟨wl.le,big.le⟩)
  change a*J b v = 1 at vr
  have vg := hv.1.lt_of_ne (by intro e; rw [← e] at vr; linarith)
  have vp := cn.trans_lt vg
  have last : StrictMonoOn (F b a) (Ici v) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) fc.continuousOn
    rw [interior_Ici]
    intro x hx
    change v < x at hx
    rw [(fd hb a x).deriv,sub_pos,← vr]
    exact mul_lt_mul_of_pos_left (pk.down vg.le (vg.trans hx).le hx) ap
  have mid : ∀ u, 0 ≤ u → u ≤ c → 1 ≤ a*J b u → StrictAntiOn (F b a) (Icc u v) := by
    intro u hu uc ur
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) fc.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(fd hb a x).deriv,sub_neg]
    rcases le_or_gt x c with xl|xg
    · exact ur.trans_lt (mul_lt_mul_of_pos_left
        (pk.up ⟨hu,uc⟩ ⟨hu.trans hx.1.le,xl⟩ hx.1) ap)
    exact vr.ge.trans_lt (mul_lt_mul_of_pos_left (pk.down xg.le vg.le hx.2) ap)
  rcases lt_or_ge (a*J b 0) 1 with sm|lg
  · obtain ⟨u,hu,ur⟩ := intermediate_value_Icc cn jc.continuousOn
      (show (1:ℝ) ∈ Icc (a*J b 0) (a*J b c) from ⟨sm.le,big.le⟩)
    change a*J b u = 1 at ur
    have up := hu.1.lt_of_ne (by intro e; rw [← e] at ur; linarith)
    have uc := hu.2.lt_of_ne (by intro e; rw [e] at ur; linarith)
    refine ⟨u,v,⟨up.le,(uc.trans vg).le,?_,mid u up.le uc.le ur.ge,last⟩,
      iff_of_false vp.ne' low,iff_of_true up ⟨big,sm⟩,fun _ => ⟨ur,uc⟩,fun _ => ⟨vr,vg⟩⟩
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) fc.continuousOn
    rw [interior_Icc]
    intro x hx
    rw [(fd hb a x).deriv,sub_pos,← ur]
    exact mul_lt_mul_of_pos_left (pk.up ⟨hx.1.le,(hx.2.trans uc).le⟩ hu hx.2) ap
  refine ⟨0,v,⟨le_rfl,vp.le,?_,mid 0 le_rfl cn lg,last⟩,
    iff_of_false vp.ne' low,iff_of_false (lt_irrefl _) (fun e => not_lt.mpr lg e.2),
    fun e => (lt_irrefl _ e).elim,fun _ => ⟨vr,vg⟩⟩
  intro x hx y hy hxy
  exact (not_lt.mpr (hy.2.trans hx.1) hxy).elim
end Dimer

namespace Dimer

def roots (f : ℝ → ℝ) (d : ℝ) := {x | f x = d}
def bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0
def side (M m d : ℝ) : ℕ :=
  bit (0 < d ∧ d ≤ M) + bit (m ≤ d ∧ d < M) + bit (m < d)
def number (M m d : ℝ) : ℕ := bit (d = 0) + side M m d + side M m (-d)

lemma onepiece {s : Set ℝ} {p : Prop} [Decidable p]
    (hi : s.Subsingleton) (he : s.Nonempty ↔ p) : s.encard = ↑(bit p) := by
  by_cases hp : p
  · obtain ⟨x,hx⟩ := he.mpr hp
    have : s = {x} := Set.ext fun y => ⟨fun hy => hi hy hx, fun hy => by
      rw [mem_singleton_iff.mp hy]; exact hx⟩
    simp [this,bit,hp]
  have : s = ∅ := not_nonempty_iff_eq_empty.mp (mt he.mp hp)
  simp [this,bit,hp]

variable {f : ℝ → ℝ} {u v : ℝ}

lemma side_count (ar : Arcs f u v) (fc : Continuous f) (fz : f 0 = 0)
    (hi : ∀ d, ∃ x, 0 < x ∧ d < f x) (d : ℝ) :
    (Ioi 0 ∩ roots f d).encard = ↑(side (f u) (f v) d) := by
  let s := Ioc 0 u ∩ roots f d
  let t := Ioc u v ∩ roots f d
  let w := Ioi v ∩ roots f d
  have hu := ar.left
  have hv := ar.right
  have h1 : s.encard = ↑(bit (0 < d ∧ d ≤ f u)) := by
    apply onepiece
    · exact fun x hx y hy => ar.first.injOn ⟨hx.1.1.le,hx.1.2⟩ ⟨hy.1.1.le,hy.1.2⟩
        (Eq.trans hx.2 (Eq.symm hy.2))
    constructor
    · rintro ⟨x,⟨hx,xu⟩,rflx⟩
      change f x = d at rflx
      rw [← rflx, ← fz]
      exact ⟨ar.first ⟨le_rfl,hu⟩ ⟨hx.le,xu⟩ hx,
        ar.first.monotoneOn ⟨hx.le,xu⟩ ⟨hu,le_rfl⟩ xu⟩
    rintro ⟨hd,du⟩
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu fc.continuousOn
      (show d ∈ Icc (f 0) (f u) from ⟨fz.le.trans hd.le,du⟩)
    exact ⟨x,⟨hx.1.lt_of_ne (by intro e; rw [← e] at he; linarith),hx.2⟩,he⟩
  have h2 : t.encard = ↑(bit (f v ≤ d ∧ d < f u)) := by
    apply onepiece
    · exact fun x hx y hy => ar.middle.injOn ⟨hx.1.1.le,hx.1.2⟩ ⟨hy.1.1.le,hy.1.2⟩
        (Eq.trans hx.2 (Eq.symm hy.2))
    constructor
    · rintro ⟨x,⟨hx,xv⟩,he⟩
      change f x = d at he
      rw [← he]
      exact ⟨ar.middle.antitoneOn ⟨hx.le,xv⟩ ⟨hv,le_rfl⟩ xv,
        ar.middle ⟨le_rfl,hv⟩ ⟨hx.le,xv⟩ hx⟩
    rintro ⟨hd,du⟩
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hv fc.continuousOn
      (show d ∈ Icc (f v) (f u) from ⟨hd,du.le⟩)
    exact ⟨x,⟨hx.1.lt_of_ne (by intro e; rw [← e] at he; linarith),hx.2⟩,he⟩
  have h3 : w.encard = ↑(bit (f v < d)) := by
    apply onepiece
    · exact fun x hx y hy => ar.last.injOn (mem_Ici.mpr (mem_Ioi.mp hx.1).le) (mem_Ici.mpr (mem_Ioi.mp hy.1).le)
        (Eq.trans hx.2 (Eq.symm hy.2))
    constructor
    · rintro ⟨x,hx,he⟩
      change f x = d at he
      exact (ar.last (mem_Ici.mpr le_rfl) (mem_Ici.mpr (mem_Ioi.mp hx).le) hx).trans_eq he
    intro hd
    obtain ⟨y,hy,hyf⟩ := hi (max d (f u))
    have vy : v < y := by
      apply lt_of_not_ge
      intro yv
      have : f y ≤ f u := by
        rcases le_total y u with s1|s2
        · exact ar.first.monotoneOn ⟨hy.le,s1⟩ ⟨hu,le_rfl⟩ s1
        exact ar.middle.antitoneOn ⟨le_rfl,hv⟩ ⟨s2,yv⟩ s2
      exact not_lt.mpr this ((le_max_right _ _).trans_lt hyf)
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc vy.le fc.continuousOn
      (show d ∈ Icc (f v) (f y) from ⟨hd.le,(le_max_left _ _).trans hyf.le⟩)
    exact ⟨x,hx.1.lt_of_ne (by intro e; rw [← e] at he; linarith),he⟩
  have eq : Ioi 0 ∩ roots f d = s ∪ t ∪ w := by
    ext x
    simp only [s,t,w,mem_union,mem_inter_iff,mem_Ioi,mem_Ioc]
    constructor
    · rintro ⟨hx,he⟩
      rcases le_or_gt x u with l|l
      · exact Or.inl (Or.inl ⟨⟨hx,l⟩,he⟩)
      rcases le_or_gt x v with r|r
      · exact Or.inl (Or.inr ⟨⟨l,r⟩,he⟩)
      exact Or.inr ⟨r,he⟩
    rintro ((⟨⟨hx,_⟩,he⟩|⟨⟨hx,_⟩,he⟩)|⟨hx,he⟩)
    · exact ⟨hx,he⟩
    · exact ⟨hu.trans_lt hx,he⟩
    exact ⟨(hu.trans hv).trans_lt hx,he⟩
  have dst : Disjoint s t := disjoint_left.mpr fun x hx hy => not_lt.mpr hx.1.2 hy.1.1
  have dw : Disjoint (s ∪ t) w := by
    apply disjoint_left.mpr
    rintro x (hx|hx) hy
    · exact (not_lt.mpr (hx.1.2.trans hv)) hy.1
    exact (not_lt.mpr hx.1.2) hy.1
  rw [eq,encard_union_eq dw,encard_union_eq dst,h1,h2,h3,side,Nat.cast_add,Nat.cast_add]

lemma count (ar : Arcs f u v) (fc : Continuous f) (fz : f 0 = 0)
    (fo : ∀ x, f (-x) = -f x) (hi : ∀ d, ∃ x, 0 < x ∧ d < f x) (d : ℝ) :
    (roots f d).ncard = number (f u) (f v) d := by
  let z := {0} ∩ roots f d
  let p := Ioi 0 ∩ roots f d
  let n := (fun x : ℝ => -x) '' (Ioi 0 ∩ roots f (-d))
  have hz : z.encard = ↑(bit (d = 0)) := by
    by_cases hd : d = 0
    · subst d
      have ez : z = {0} := by ext x; simp [z,roots]; exact fun h => h ▸ fz
      simp [ez,bit]
    have e : z = ∅ := by ext x; simp [z,roots]; rintro rfl; exact fun e => hd (e.symm.trans fz)
    simp [e,bit,hd]
  have hn : n = Iio 0 ∩ roots f d := by
    ext x
    simp only [n,roots,mem_image,mem_inter_iff,mem_Iio,mem_Ioi,mem_setOf_eq]
    constructor
    · rintro ⟨y,⟨hy,he⟩,rfl⟩
      exact ⟨neg_lt_zero.mpr hy, by rw [fo,he,neg_neg]⟩
    rintro ⟨hx,he⟩
    exact ⟨-x,⟨neg_pos.mpr hx, by rw [fo,he]⟩,neg_neg x⟩
  have eq : roots f d = z ∪ p ∪ n := by
    rw [hn]
    ext x
    simp only [z,p,mem_union,mem_inter_iff,mem_Iio,mem_Ioi,mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with h|h|h
      · exact Or.inr ⟨h,hx⟩
      · exact Or.inl (Or.inl ⟨h,hx⟩)
      exact Or.inl (Or.inr ⟨h,hx⟩)
    rintro ((⟨_,hx⟩|⟨_,hx⟩)|⟨_,hx⟩) <;> exact hx
  have dz : Disjoint z p := disjoint_left.mpr fun x hx hy =>
    (ne_of_gt hy.1) (mem_singleton_iff.mp hx.1)
  have dn : Disjoint (z ∪ p) n := by
    rw [hn]
    apply disjoint_left.mpr
    rintro x (hx|hx) hy
    · exact (ne_of_lt hy.1) (mem_singleton_iff.mp hx.1)
    exact not_lt.mpr (mem_Ioi.mp hx.1).le (mem_Iio.mp hy.1)
  have nc : n.encard = _ := (show Function.Injective (fun x : ℝ => -x) from neg_injective).encard_image (Ioi 0 ∩ roots f (-d))
  have pc := side_count ar fc fz hi
  rw [ncard_def,eq,encard_union_eq dn,encard_union_eq dz,hz,nc,pc]
  rw [pc,← Nat.cast_add,← Nat.cast_add,ENat.toNat_coe]
  rfl
end Dimer

namespace Dimer

lemma test (M m d : ℝ) : number M m d = 5 ↔ |d| < M ∧ m < -|d| := by
  have bounds (P : Prop) [Decidable P] : bit P ≤ 1 := by unfold bit; split <;> decide
  have half (x : ℝ) (hx : 0 ≤ x) :
      number M m x = 5 ↔ x < M ∧ m < -x := by
    unfold number side
    rw [show bit (0 < -x ∧ -x ≤ M) = 0 by simp [bit,not_lt.mpr (neg_nonpos.mpr hx)]]
    have h : bit (x = 0) + bit (0 < x ∧ x ≤ M) ≤ 1 := by
      by_cases e : x = 0
      · simp [bit,e]
      simpa [bit,e] using bounds (0 < x ∧ x ≤ M)
    constructor
    · intro eq
      have h1 := bounds (m ≤ x ∧ x < M)
      have h2 := bounds (m < x)
      have h3 := bounds (m ≤ -x ∧ -x < M)
      have h4 := bounds (m < -x)
      have b1 : bit (m ≤ x ∧ x < M) = 1 := by omega
      have b2 : bit (m < -x) = 1 := by omega
      simp [bit] at b1 b2
      exact ⟨b1.2,b2⟩
    rintro ⟨h1,h2⟩
    have h3 : m < x := by linarith
    have h4 : -x < M := by linarith
    rcases hx.eq_or_lt with e|e
    · subst x; simp [bit,h1,h2,h3,h4,h1.le,h3.le]
    simp [bit,h1,h2,h3,h4,h1.le,h3.le,h2.le,e,e.ne']
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]; exact half d h
  rw [abs_of_nonpos h,← half (-d) (neg_nonneg.mpr h)]
  unfold number
  rw [neg_neg,show bit (-d = 0) = bit (d = 0) by simp [bit]]
  omega

lemma two_points {f : ℝ → ℝ} {u v : ℝ} (ar : Arcs f u v) (fz : f 0 = 0) (d : ℝ) :
    (|d| < f u ∧ f v < -|d|) ↔
    ∃ x y, 0 < x ∧ x < y ∧ |d| < f x ∧ f y < -|d| := by
  have hu := ar.left
  have hv := ar.right
  have hn := abs_nonneg d
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨u,v,hu.lt_of_ne (by intro e; rw [← e] at h1; linarith),
      hv.lt_of_ne (by intro e; rw [e] at h1; linarith),h1,h2⟩
  rintro ⟨x,y,hx,xy,h1,h2⟩
  have xv : x < v := by
    apply lt_of_not_ge
    intro vx
    have := ar.last vx (vx.trans xy.le) xy
    linarith
  have uy : u < y := by
    apply lt_of_not_ge
    intro yu
    have := ar.first ⟨hx.le,xy.le.trans yu⟩ ⟨(hx.trans xy).le,yu⟩ xy
    linarith
  constructor
  · apply h1.trans_le
    rcases le_total x u with l|l
    · exact ar.first.monotoneOn ⟨hx.le,l⟩ ⟨hu,le_rfl⟩ l
    exact ar.middle.antitoneOn ⟨le_rfl,hv⟩ ⟨l,xv.le⟩ l
  apply lt_of_le_of_lt _ h2
  rcases le_total y v with r|r
  · exact ar.middle.antitoneOn ⟨uy.le,r⟩ ⟨hv,le_rfl⟩ r
  exact ar.last.monotoneOn (mem_Ici.mpr le_rfl) r r

def N (b a d : ℝ) := (roots (F b a) d).ncard

lemma five {b : ℝ} (hb : 0 < b) (h : b ≤ 1) (a d : ℝ) :
    N b a d = 5 ↔ ∃ x y, 0 < x ∧ x < y ∧ |d| < F b a x ∧ F b a y < -|d| := by
  obtain ⟨c,pk⟩ := peak_exists hb h
  obtain ⟨u,v,ar,_⟩ := arcs hb h pk a
  have fc : Continuous (F b a) := continuous_iff_continuousAt.mpr fun x => (fd hb a x).continuousAt
  rw [N,count ar fc (fzero b a) (oddF b a) (high hb h a),test,two_points ar (fzero b a)]
end Dimer

namespace Dimer

def R (b u v : ℝ) := (u*H b v-v*H b u)/(H b u+H b v)

variable {b u v : ℝ}
lemma hp (hb : 0 ≤ b) (hu : 0 < u) : 0 < H b u := by unfold H; positivity

theorem reach (hb : 0 < b) (h : b ≤ 1) (d : ℝ) :
    (∃ a, N b a d = 5) ↔ ∃ u v, 0 < u ∧ u < v ∧ |d| < R b u v := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨u,v,hu,uv,h1,h2⟩ := (five hb h a d).mp ha
    have pu := hp hb.le hu
    have pv := hp hb.le (hu.trans uv)
    refine ⟨u,v,hu,uv,?_⟩
    rw [R,lt_div_iff₀ (add_pos pu pv)]
    unfold F at h1 h2
    linarith only [mul_lt_mul_of_pos_right h1 pv,mul_lt_mul_of_pos_right h2 pu]
  rintro ⟨u,v,hu,uv,hd⟩
  have pu := hp hb.le hu
  have pv := hp hb.le (hu.trans uv)
  rw [R,lt_div_iff₀ (add_pos pu pv)] at hd
  have he : (v+|d|)/H b v < (u-|d|)/H b u := (div_lt_div_iff₀ pv pu).mpr (by linarith)
  obtain ⟨a,la,ra⟩ := exists_between he
  refine ⟨a,(five hb h a d).mpr ⟨u,v,hu,uv,?_,?_⟩⟩
  · unfold F; linarith [(lt_div_iff₀ pu).mp ra]
  unfold F; linarith [(div_lt_iff₀ pv).mp la]

lemma stronger {e : ℝ} (he : 0 ≤ e) (eb : e < b) (hu : 0 < u) (uv : u < v) :
    R b u v < R e u v := by
  have hv := hu.trans uv
  have hb := he.trans eb.le
  have ht : √(b+v^2)*√(e+u^2) < √(e+v^2)*√(b+u^2) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_lt_sqrt (by positivity)
    linarith only [mul_pos (sub_pos.mpr eb) (show 0 < v^2-u^2 by nlinarith)]
  have hcross : H b v*H e u < H e v*H b u := by
    unfold H
    rw [div_mul_div_comm,div_mul_div_comm]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith only [mul_lt_mul_of_pos_left ht (mul_pos hu hv)]
  rw [R,R,div_lt_div_iff₀ (add_pos (hp hb hu) (hp hb hv)) (add_pos (hp he hu) (hp he hv))]
  linarith only [mul_lt_mul_of_pos_left hcross (add_pos hu hv)]

def G (p w : ℝ) := p*(1-p)*w/(w^2+2*p*(1+p))
lemma limitR (hu : 0 < u) (uv : u < v) : R 0 u v = G (u*v) (v-u) := by
  have hv := hu.trans uv
  have h1 := add_pos (hp (le_refl 0) hu) (hp (le_refl 0) hv)
  rw [R,G,div_eq_div_iff h1.ne' (by positivity)]
  simp only [H,zero_add,Real.sqrt_sq hu.le,Real.sqrt_sq hv.le]
  field_simp
  ring

def p0 := (√17-3)/4
lemma p0facts : 0 < p0 ∧ p0 < 1/2 ∧ 2*p0^2+3*p0-1 = 0 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17)
  have hn := Real.sqrt_nonneg 17
  unfold p0
  constructor
  · nlinarith
  constructor <;> nlinarith

def B (p : ℝ) := p*(1-p)^2/(8*(1+p))
def C := √(B p0)

lemma bestB {p : ℝ} (hp' : 0 < p) (hl : p < 1) : B p ≤ B p0 := by
  obtain ⟨h0,h1,he⟩ := p0facts
  rw [B,B,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
  have h2 : 0 < 2-2*p0-p := by linarith
  calc
    _ ≤ 8*(p-p0)^2*(1+p0)*(2-2*p0-p) +
          8*(1-p0)*(p-p0)*(2*p0^2+3*p0-1) := by rw [he]; simp; positivity
    _ = _ := by ring

lemma gbound {p w : ℝ} (hp' : 0 < p) (hw : 0 < w) : G p w ≤ C := by
  by_cases hl : p < 1
  · have hh : (G p w)^2 ≤ B p := by
      rw [G,B,div_pow,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
      calc
        _ ≤ p*(1-p)^2*(w^2-2*p*(1+p))^2 := by positivity
        _ = _ := by ring
    exact Real.le_sqrt_of_sq_le (hh.trans (bestB hp' hl))
  exact le_trans (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp'.le
    (sub_nonpos.mpr (le_of_not_gt hl))) hw.le) (by positivity : 0 ≤ w^2+2*p*(1+p)))
    (Real.sqrt_nonneg _)

theorem sharp_upper (hb : 0 < b) (h : b ≤ 1) {a d : ℝ} (ha : N b a d = 5) : |d| < C := by
  obtain ⟨x,y,hx,xy,hr⟩ := (reach hb h d).mp ⟨a,ha⟩
  have ht := hr.trans (stronger le_rfl hb hx xy)
  rw [limitR hx xy] at ht
  exact ht.trans_le (gbound (mul_pos hx (hx.trans xy)) (sub_pos.mpr xy))
end Dimer

namespace Dimer

lemma optimum : ∃ u v, 0 < u ∧ u < v ∧ R 0 u v = C := by
  obtain ⟨hp,hs,_⟩ := p0facts
  let w := √(2*p0*(1+p0))
  have hw : 0 < w := by unfold w; positivity
  have hw2 : w^2 = 2*p0*(1+p0) := Real.sq_sqrt (by positivity)
  let z := √(w^2+4*p0)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = w^2+4*p0 := Real.sq_sqrt (by positivity)
  let u := (z-w)/2
  have hu : 0 < u := by unfold u; nlinarith
  have uv : u < u+w := by linarith
  have prod : u*(u+w) = p0 := by unfold u; nlinarith
  refine ⟨u,u+w,hu,uv,?_⟩
  rw [limitR hu uv,prod,add_sub_cancel_left,C]
  have h : 0 < 1-p0 := by linarith
  have hg : 0 < G p0 w := by unfold G; positivity
  have e : (G p0 w)^2 = B p0 := by
    rw [G,B,div_pow,mul_pow,hw2]
    field_simp
    ring
  rw [← e,Real.sqrt_sq hg.le]

theorem attainable {d : ℝ} (hd : |d| < C) :
    ∀ᶠ b : ℝ in 𝓝 0, 0 < b → b ≤ 1 → ∃ a, N b a d = 5 := by
  obtain ⟨u,v,hu,uv,e⟩ := optimum
  have hc (x : ℝ) : Continuous (fun b => H b x) := by
    unfold H
    exact (continuous_const.mul (continuous_id.add continuous_const).sqrt).div_const _
  have hr : ContinuousAt (fun b => R b u v) 0 := by
    unfold R
    exact ((continuous_const.mul (hc v)).sub (continuous_const.mul (hc u))).continuousAt.div
      ((hc u).add (hc v)).continuousAt (add_pos (hp le_rfl hu) (hp le_rfl (hu.trans uv))).ne'
  have hh := hr.eventually (Ioi_mem_nhds (hd.trans_eq e.symm))
  exact hh.mono fun b h hb h1 => (reach hb h1 d).mpr ⟨u,v,hu,uv,h⟩

theorem nesting {b e d : ℝ} (he : 0 < e) (eb : e < b) (h : b ≤ 1)
    (ha : ∃ a, N b a d = 5) : ∃ a, N e a d = 5 := by
  obtain ⟨u,v,hu,uv,hd⟩ := (reach (he.trans eb) h d).mp ha
  exact (reach he (eb.le.trans h) d).mpr ⟨u,v,hu,uv,hd.trans (stronger he.le eb hu uv)⟩
end Dimer

namespace Dimer

lemma rpos {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (xy : x < y) :
    0 < R b x y ↔ 0 < 1-2*b-b*(x^2+y^2)-x^2*y^2 := by
  have hy := hx.trans xy
  rw [R,lt_div_iff₀ (add_pos (hp hb.le hx) (hp hb.le hy)),zero_mul,sub_pos]
  unfold H
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < y^2-x^2 := by nlinarith
  rw [show y*(x*√(b+x^2))*(1+y^2) = y*x*(√(b+x^2)*(1+y^2)) by ring,
      show x*(y*√(b+y^2))*(1+x^2) = y*x*(√(b+y^2)*(1+x^2)) by ring,
      mul_lt_mul_left (mul_pos hy hx),
      ← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have e : (b+y^2)*(1+x^2)^2-(b+x^2)*(1+y^2)^2 =
      (y^2-x^2)*(1-2*b-b*(x^2+y^2)-x^2*y^2) := by ring
  rw [← sub_pos,e]
  exact mul_pos_iff_of_pos_left h

theorem threshold {b : ℝ} (hb : 0 < b) (h : b ≤ 1) :
    (∃ a d, N b a d = 5) ↔ 2*b < 1 := by
  constructor
  · rintro ⟨a,d,ha⟩
    obtain ⟨u,v,hu,uv,hr⟩ := (reach hb h d).mp ⟨a,ha⟩
    have ht := (rpos hb hu uv).mp ((abs_nonneg d).trans_lt hr)
    linarith [show 0 ≤ b*(u^2+v^2) by positivity,show 0 ≤ u^2*v^2 by positivity]
  intro hs
  let y := √(1-2*b)
  have yp : 0 < y := sqrt_pos.mpr (by linarith)
  have y2 : y^2 = 1-2*b := Real.sq_sqrt (by linarith)
  have hx : 0 < y/2 := by positivity
  have xy : y/2 < y := by linarith
  have ht : 0 < R b (y/2) y := by
    rw [rpos hb hx xy]
    have eq : 1-2*b-b*((y/2)^2+y^2)-(y/2)^2*y^2 = (1-b)*(y^2-(y/2)^2) := by
      rw [div_pow,y2]; ring
    rw [eq]
    exact mul_pos (by linarith) (by nlinarith)
  obtain ⟨a,ha⟩ := (reach hb h 0).mpr ⟨y/2,y,hx,xy,by rwa [abs_zero]⟩
  exact ⟨a,0,ha⟩
end Dimer

namespace Dimer

def contact (f : ℝ → ℝ) (x : ℝ) (n : ℕ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousAt g x ∧ g x ≠ 0 ∧
    ∀ y, deriv (deriv f) y = (y-x)^n*g y

variable {b c a x : ℝ}

lemma second (hb : 0 < b) (a x : ℝ) : deriv (deriv (F b a)) x = -a*K b x := by
  have e : deriv (F b a) = fun y => 1-a*J b y := funext fun y => (fd hb a y).deriv
  rw [e,(((jd hb x).const_mul a).const_sub 1).deriv]
  ring

lemma multiplicity (hb : 0 < b) (h : b ≤ 1) (pk : Peak b c)
    (crit : deriv (F b a) x = 0) :
    a*J b x = 1 ∧ -J b x ≠ 0 ∧
    (if x = 0 then
      if 2*b = 1 then contact (F b a) x 3 else contact (F b a) x 1
     else if x^2 = c^2 then contact (F b a) x 1 else contact (F b a) x 0) := by
  rw [(fd hb a x).deriv,sub_eq_zero] at crit
  have ap : 0 < a := pos_of_mul_pos_left (by rw [← crit]; norm_num : 0 < a*J b x) (jp hb h x).le
  have lc : Continuous (L b) := by unfold L; fun_prop
  have pc : Continuous (P b) := by unfold P; fun_prop
  refine ⟨crit.symm,neg_ne_zero.mpr (jp hb h x).ne',?_⟩
  by_cases hx : x = 0
  · subst x
    rw [if_pos rfl]
    by_cases he : 2*b = 1
    · rw [if_pos he]
      have e : b = 1/2 := by linarith
      refine ⟨fun y => -a*(-5/2-9/2*y^2)/L b y, ?_, ?_, ?_⟩
      · exact ContinuousAt.div (by fun_prop) lc.continuousAt (lp hb 0).ne'
      · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr ap.ne') (by norm_num)) (lp hb 0).ne'
      intro y
      rw [second hb,K,P,e]
      ring
    rw [if_neg he]
    refine ⟨fun y => -a*P b (y^2)/L b y, ?_, ?_, ?_⟩
    · exact ContinuousAt.div (by unfold P; fun_prop) lc.continuousAt (lp hb 0).ne'
    · apply div_ne_zero _ (lp hb 0).ne'
      apply mul_ne_zero (neg_ne_zero.mpr ap.ne')
      simpa [P] using mul_ne_zero (by positivity : 3*b ≠ 0) (sub_ne_zero.mpr (Ne.symm he))
    intro y
    rw [second hb,K]
    ring
  rw [if_neg hx]
  have hx2 := sq_pos_of_ne_zero hx
  by_cases hc : x^2 = c^2
  · rw [if_pos hc]
    have cp : 0 < c := pk.nn.lt_of_ne (by intro e; rw [← e] at hc; nlinarith)
    have hs : 2*b < 1 := lt_of_not_ge (fun hw => cp.ne' (pk.weak.mpr hw))
    have rt : P b (x^2) = 0 := by rw [hc]; exact pk.root cp
    refine ⟨fun y => a*y*(y+x)*Q b x (y^2)/(x^2*L b y), ?_, ?_, ?_⟩
    · exact ContinuousAt.div (by unfold Q; fun_prop) (by unfold L; fun_prop)
        (mul_pos hx2 (lp hb x)).ne'
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ap.ne' hx)
        (by intro e; apply hx; linarith)) (qpos hb hs x (sq_nonneg x)).ne')
        (mul_pos hx2 (lp hb x)).ne'
    intro y
    have e : P b (y^2) = (x^2-y^2)*Q b x (y^2)/x^2 :=
      (eq_div_iff hx2.ne').mpr (by rw [mul_comm]; exact factorP rt _)
    rw [second hb,K,e]
    ring
  rw [if_neg hc]
  have nz : P b (x^2) ≠ 0 := by
    rcases le_or_gt 1 (2*b) with hw|hs
    · exact (weakP h hw hx2).ne
    have cp : 0 < c := pk.nn.lt_of_ne (fun e => not_le.mpr hs (pk.weak.mp e.symm))
    intro he
    have ht := factorP (pk.root cp) (x^2)
    rw [he,mul_zero] at ht
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hc)) (qpos hb hs c hx2.le).ne' ht.symm
  refine ⟨fun y => -a*K b y, ?_, ?_, ?_⟩
  · unfold K L P
    fun_prop (disch := exact (lp hb x).ne')
  · exact mul_ne_zero (neg_ne_zero.mpr ap.ne') (div_ne_zero (mul_ne_zero hx nz) (lp hb x).ne')
  intro y
  simp [second hb]
end Dimer

namespace Dimer

def sat (s : ℝ) := 4*(1+s)/(2+s)^2
def gain (s g : ℝ) := 2*g/((2+s)^2*√(sat s))
def modes (s g d : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1^2+p.2^2=1 ∧ ∃ l : ℝ,
    l*p.1=p.2+(d+g*p.1^2/(1+s*p.1^2))*p.1 ∧
    l*p.2=p.1+(-d+g*p.2^2/(1+s*p.2^2))*p.2}

def coord (b u v : ℝ) := √b*(u^2-v^2)/(2*u*v)

variable {s g d u v b : ℝ}
lemma satRange (hs : 0 ≤ s) : 0 < sat s ∧ sat s ≤ 1 := by
  unfold sat
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

lemma circle (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=1) (hb : 0 < b) :
    √(b+(coord b u v)^2) = √b/(2*u*v) := by
  have e : (u^2-v^2)^2+(2*u*v)^2=1 := by
    rw [show (u^2-v^2)^2+(2*u*v)^2=(u^2+v^2)^2 by ring,hn]; norm_num
  have eq : b+(coord b u v)^2 = (√b/(2*u*v))^2 := by
    rw [coord,div_pow,mul_pow,div_pow,Real.sq_sqrt hb.le]
    field_simp
    linarith only [congrArg (fun z => b*z) e]
  rw [eq,Real.sqrt_sq (by positivity)]

lemma inverseZ (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=1) (hb : 0 < b) :
    coord b u v / √(b+(coord b u v)^2) = u^2-v^2 := by
  rw [circle hu hv hn hb,coord]
  field_simp

lemma onto (hb : 0 < b) (x : ℝ) :
    ∃ u v, 0 < u ∧ 0 < v ∧ u^2+v^2=1 ∧ coord b u v=x := by
  let r := √(b+x^2)
  have rp : 0 < r := by unfold r; positivity
  have r2 : r^2 = b+x^2 := Real.sq_sqrt (by positivity)
  have h1 : 0 < (1+x/r)/2 := by
    have : -1 < x/r := (lt_div_iff₀ rp).mpr (by nlinarith)
    linarith
  have h2 : 0 < (1-x/r)/2 := by
    have : x/r < 1 := (div_lt_iff₀ rp).mpr (by nlinarith)
    linarith
  let u := √((1+x/r)/2)
  let v := √((1-x/r)/2)
  have hu : 0 < u := Real.sqrt_pos.mpr h1
  have hv : 0 < v := Real.sqrt_pos.mpr h2
  have u2 : u^2=(1+x/r)/2 := Real.sq_sqrt h1.le
  have v2 : v^2=(1-x/r)/2 := Real.sq_sqrt h2.le
  have eq : 2*u*v*r = √b := by
    have ht : (2*u*v*r)^2=b := by
      rw [mul_pow,mul_pow,mul_pow,u2,v2]
      field_simp
      nlinarith
    rw [← ht,Real.sqrt_sq (by positivity)]
  refine ⟨u,v,hu,hv,by linarith,?_⟩
  rw [coord,← eq,u2,v2]
  field_simp
  ring
end Dimer
namespace Dimer
variable {s g d u v b : ℝ}

lemma scaling (hs : 0 ≤ s) (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=1) :
    H (sat s) (coord (sat s) u v) =
    (1+s)*(u^2-v^2)/((1+s*u^2)*(1+s*v^2)) := by
  have hb := (satRange hs).1
  have he : (1+s*u^2)*(1+s*v^2) = (1+s)*(u^2-v^2)^2+(2+s)^2*u^2*v^2 := by
    calc
      _ = (1+s)*(u^2-v^2)^2+(2+s)^2*u^2*v^2 +
          (1-u^2-v^2)*(1+(1+s)*(u^2+v^2)) := by ring
      _ = _ := by rw [show 1-u^2-v^2=0 by linarith]; ring
  rw [H,circle hu hv hn hb,coord,div_pow,mul_pow,Real.sq_sqrt hb.le,
      div_mul_div_comm,show √(sat s)*(u^2-v^2)*√(sat s)=sat s*(u^2-v^2) by
        rw [mul_right_comm,← sq,Real.sq_sqrt hb.le]]
  rw [div_eq_div_iff (by positivity) (by positivity),he,sat]
  field_simp
  ring

lemma equation (hs : 0 ≤ s) (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=1) (g d : ℝ) :
    (u,v) ∈ modes s g d ↔
    F (sat s) (gain s g) (coord (sat s) u v) = √(sat s)*d := by
  let r := √(sat s)
  have hr : 0 < r := Real.sqrt_pos.mpr (satRange hs).1
  let m := v/u + (d+g*u^2/(1+s*u^2))
  let n := u/v + (-d+g*v^2/(1+s*v^2))
  have em : ∀ l : ℝ, l*u=v+(d+g*u^2/(1+s*u^2))*u ↔ l=m := by
    intro l
    have t : m*u = v+(d+g*u^2/(1+s*u^2))*u := by
      unfold m
      rw [add_mul,div_mul_cancel₀ _ hu.ne']
    rw [← t]
    exact ⟨fun h => mul_right_cancel₀ hu.ne' h,fun e => by rw [e]⟩
  have en : ∀ l : ℝ, l*v=u+(-d+g*v^2/(1+s*v^2))*v ↔ l=n := by
    intro l
    have t : n*v = u+(-d+g*v^2/(1+s*v^2))*v := by
      unfold n
      rw [add_mul,div_mul_cancel₀ _ hv.ne']
    rw [← t]
    exact ⟨fun h => mul_right_cancel₀ hv.ne' h,fun e => by rw [e]⟩
  have step : (u,v) ∈ modes s g d ↔ m=n := by
    constructor
    · rintro ⟨_,_,_,l,h1,h2⟩
      exact ((em l).mp h1).symm.trans ((en l).mp h2)
    exact fun e => ⟨hu,hv,hn,m,(em m).mpr rfl,(en m).mpr e⟩
  have r2 : r^2=4*(1+s)/(2+s)^2 := Real.sq_sqrt (satRange hs).1.le
  have coeff : gain s g * (1+s) = r*g/2 := by
    change 2*g/((2+s)^2*r)*(1+s) = r*g/2
    rw [div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
    field_simp at r2
    linarith only [congrArg (fun z => g*z) r2]
  have eq : F (sat s) (gain s g) (coord (sat s) u v) - r*d = r/2*(n-m) := by
    rw [F,scaling hs hu hv hn,← mul_div_assoc,← mul_assoc,coeff,coord]
    change r*(u^2-v^2)/(2*u*v) - r*g/2*(u^2-v^2)/_ - r*d = _
    unfold n m
    field_simp
    ring
  rw [step,← sub_eq_zero (a := F _ _ _),eq,mul_eq_zero,or_iff_right (by positivity : r/2 ≠ 0),
    sub_eq_zero,eq_comm]

theorem physical (hs : 0 ≤ s) (g d : ℝ) :
    (modes s g d).ncard = N (sat s) (gain s g) (√(sat s)*d) := by
  have hb := (satRange hs).1
  apply Set.ncard_congr (fun p _ => coord (sat s) p.1 p.2)
  · intro p h
    exact (equation hs h.1 h.2.1 h.2.2.1 g d).mp h
  · rintro ⟨u,v⟩ ⟨w,z⟩ ⟨hu,hv,hn,_⟩ ⟨hw,hz,hm,_⟩ e
    change coord (sat s) u v = coord (sat s) w z at e
    change 0 < u at hu
    change 0 < v at hv
    change 0 < w at hw
    change 0 < z at hz
    change u^2+v^2=1 at hn
    change w^2+z^2=1 at hm
    have h1 := inverseZ hu hv hn hb
    rw [e,inverseZ hw hz hm hb] at h1
    exact Prod.ext (show u=w by nlinarith) (show v=z by nlinarith)
  intro x hx
  obtain ⟨u,v,hu,hv,hn,e⟩ := onto hb x
  refine ⟨(u,v),(equation hs hu hv hn g d).mpr ?_,e⟩
  rw [e]
  exact hx

lemma transfer (hs : 0 ≤ s) (a D : ℝ) :
    ∃ g d, (modes s g d).ncard = N (sat s) a D := by
  have hr := Real.sqrt_pos.mpr (satRange hs).1
  refine ⟨a*((2+s)^2*√(sat s))/2,D/√(sat s),?_⟩
  rw [physical hs,mul_div_cancel₀ _ hr.ne',show gain s (a*((2+s)^2*√(sat s))/2) = a by
    unfold gain; field_simp]

end Dimer
namespace Dimer
variable {s : ℝ}

theorem five_modes (hs : 0 ≤ s) :
    (∃ g d, (modes s g d).ncard = 5) ↔ 2+2*√2 < s := by
  obtain ⟨hb,h⟩ := satRange hs
  have e : 2*sat s < 1 ↔ 2+2*√2 < s := by
    have t := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have f : 0 < s-2+2*√2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [sat,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    constructor
    · intro h1
      apply lt_of_not_ge
      intro h2
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) f.le]
    intro h1
    nlinarith [mul_pos (sub_pos.mpr h1) f]
  rw [← e,← threshold hb h]
  constructor
  · rintro ⟨g,d,hd⟩
    rw [physical hs] at hd
    exact ⟨_,_,hd⟩
  rintro ⟨a,d,hd⟩
  obtain ⟨g,t,ht⟩ := transfer hs a d
  exact ⟨g,t,ht.trans hd⟩

theorem physical_bound (hs : 0 ≤ s) (g d : ℝ) (h : (modes s g d).ncard = 5) :
    √(sat s)*|d| < C := by
  rw [physical hs] at h
  have z := sharp_upper (satRange hs).1 (satRange hs).2 h
  rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at z

end Dimer
namespace Dimer

lemma bounded (M m d : ℝ) (hm : m ≤ M) : 1 ≤ number M m d ∧ number M m d ≤ 5 := by
  have aux (x : ℝ) (hx : 0 ≤ x) : 1 ≤ number M m x ∧ number M m x ≤ 5 := by
    unfold number side
    have bnd (p : Prop) [Decidable p] : bit p ≤ 1 := by unfold bit; split <;> decide
    have h1 := bnd (m ≤ x ∧ x < M)
    have h2 := bnd (m < x)
    have h3 := bnd (m ≤ -x ∧ -x < M)
    have h4 := bnd (m < -x)
    have h5 := bnd (0 < x ∧ x ≤ M)
    rw [show bit (0 < -x ∧ -x ≤ M) = 0 by simp [bit,not_lt.mpr (neg_nonpos.mpr hx)]]
    rcases hx.eq_or_lt with e|e
    · rw [show bit (x = 0) = 1 by simp [bit,e],show bit (0 < x ∧ x ≤ M) = 0 by simp [bit,← e]]
      omega
    rw [show bit (x = 0) = 0 by simp [bit,e.ne']]
    rcases le_or_gt x M with l|l
    · rw [show bit (0 < x ∧ x ≤ M) = 1 by simp [bit,e,l]]
      omega
    rcases lt_or_ge m x with r|r
    · rw [show bit (m < x) = 1 by simp [bit,r]]
      omega
    exact False.elim (not_lt.mpr (r.trans hm) l)
  rcases le_total 0 d with h|h
  · exact aux d h
  have t := aux (-d) (neg_nonneg.mpr h)
  unfold number at *
  rw [neg_neg,show bit (-d = 0) = bit (d = 0) by simp [bit]] at t
  omega
end Dimer
namespace Dimer

theorem sharpness {D : ℝ} (hd : |D| < C) :
    ∀ᶠ s : ℝ in atTop, ∃ g d, √(sat s)*d = D ∧ (modes s g d).ncard = 5 := by
  have lim : Tendsto sat atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [eventually_ge_atTop (4/ε)] with s hs
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hp := (satRange hs0.le).1
    rw [Real.dist_eq,sub_zero,abs_of_pos hp,sat]
    have h1 : 4 < ε*(2+s) := by linarith [(div_le_iff₀ he).mp hs]
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2+s)]
  filter_upwards [lim.eventually (attainable hd),eventually_ge_atTop (0:ℝ)] with s hs hs0
  obtain ⟨hb,h⟩ := satRange hs0
  obtain ⟨a,ha⟩ := hs hb h
  have hr := Real.sqrt_pos.mpr hb
  refine ⟨a*((2+s)^2*√(sat s))/2,D/√(sat s),mul_div_cancel₀ _ hr.ne',?_⟩
  rw [physical hs0,mul_div_cancel₀ _ hr.ne',show gain s (a*((2+s)^2*√(sat s))/2) = a by
    unfold gain; field_simp]
  exact ha

theorem diagram {s : ℝ} (hs : 0 ≤ s) (g : ℝ) :
    let b := sat s
    let a := gain s g
    ∃ c u v, Peak b c ∧ Arcs (F b a) u v ∧
      (v = 0 ↔ a*J b c ≤ 1) ∧
      (0 < u ↔ 1 < a*J b c ∧ a*J b 0 < 1) ∧
      (0 < u → a*J b u = 1 ∧ u < c) ∧
      (0 < v → a*J b v = 1 ∧ c < v) ∧
      ∀ d, (modes s g d).ncard = number (F b a u) (F b a v) (√b*d) := by
  intro b a
  obtain ⟨hb,h⟩ := satRange hs
  obtain ⟨c,pk⟩ := peak_exists hb h
  obtain ⟨u,v,ar,h1,h2,h3,h4⟩ := arcs hb h pk a
  refine ⟨c,u,v,pk,ar,h1,h2,h3,h4,fun d => ?_⟩
  rw [physical hs]
  have fc : Continuous (F b a) := continuous_iff_continuousAt.mpr fun x => (fd hb a x).continuousAt
  exact count ar fc (fzero b a) (oddF b a) (high hb h a) _

theorem discriminant {b : ℝ} (hb : 0 < b) (h : b ≤ 1) (a d x : ℝ) :
    F b a x = d ∧ deriv (F b a) x = 0 ↔
      a = 1/J b x ∧ d = x-H b x/J b x := by
  rw [(fd hb a x).deriv,sub_eq_zero,eq_div_iff (jp hb h x).ne']
  unfold F
  have j := jp hb h x
  constructor
  · rintro ⟨e1,e2⟩
    refine ⟨e2.symm,?_⟩
    rw [← e1,show a = 1/J b x from (eq_div_iff j.ne').mpr e2.symm]
    ring
  rintro ⟨e1,e2⟩
  rw [(eq_div_iff j.ne').mpr e1,e2]
  exact ⟨by ring,by field_simp⟩

end Dimer

#print axioms Dimer.diagram
#print axioms Dimer.discriminant
#print axioms Dimer.multiplicity
#print axioms Dimer.five_modes
#print axioms Dimer.reach
#print axioms Dimer.nesting
#print axioms Dimer.physical_bound
#print axioms Dimer.sharpness
#print axioms Dimer.bounded
#print axioms Dimer.physical
