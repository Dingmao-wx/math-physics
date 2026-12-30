import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Real Set
namespace Dipole
variable {a b : ℕ} {s : Prop} {x y D w : ℝ}

def Good (s : Prop) (z : ℝ) := 0 ≤ z ∧ (s → 0 < z)
def Box (x : ℝ) := -(π/2) ≤ x ∧ x ≤ π + π/2
def Arm (s : Prop) (a : ℕ) (x : ℝ) := Box x ∧ (2 ≤ a → Good s (sin x))
def Scalar (s : Prop) (a b : ℕ) (D w : ℝ) :=
  ∃ x y, Arm s a x ∧ Arm s b y ∧ b*y-a*x = D ∧ cos x + cos y = w ∧
    Good s (b*sin x + a*sin y)

def Energy (X u : Fin a → ℝ) := ∑ i, sin (X i) * u i ^ 2
def Stable (s : Prop) (X : Fin a → ℝ) (Y : Fin b → ℝ) :=
  ∀ u v, (∑ i, u i) = ∑ j, v j → (u ≠ 0 ∨ v ≠ 0) →
    Good s (Energy X u + Energy Y v)

/-- Edge form, with coordinates pi/2 minus each source-to-sink phase drop. -/
def Lock (s : Prop) (a b : ℕ) (q : ℤ) (w : ℝ) :=
  ∃ (X : Fin a → ℝ) (Y : Fin b → ℝ),
    (∀ i, Box (X i)) ∧ (∀ j, Box (Y j)) ∧
    (∀ i j, cos (X i) + cos (Y j) = w) ∧
    (∑ i, (π/2 - X i)) - (∑ j, (π/2 - Y j)) = 2*π*q ∧ Stable s X Y

theorem flip {X : Fin a → ℝ} {Y : Fin b → ℝ} (h : Stable s X Y) : Stable s Y X :=
  fun u v e ne => by rw [add_comm]; exact h v u e.symm ne.symm

theorem inside (hx : Box x) (h : 0 ≤ sin x) : x ∈ Icc 0 π := by
  constructor
  · by_contra! hn
    exact (not_lt.mpr h) (sin_neg_of_neg_of_neg_pi_lt hn (by linarith [hx.1, pi_pos]))
  · by_contra! hn
    have z := sin_pos_of_pos_of_lt_pi (show 0 < x - π by linarith) (by linarith [hx.2, pi_pos])
    rw [sin_sub_pi] at z
    linarith

theorem along {X : Fin a → ℝ} {Y : Fin b → ℝ} (h : Stable s X Y)
    (hc : ∀ i j, cos (X i) = cos (X j)) (ha : 2 ≤ a) (hb : 0 < b)
    (i : Fin a) : Good s (sin (X i)) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin a, j ≠ i := by
    by_cases e : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro hh; have := congrArg Fin.val hh; simp [e] at this⟩
    · exact ⟨⟨0,by omega⟩,fun eq => e (congrArg Fin.val eq.symm)⟩
  let k : Fin b := ⟨0,hb⟩
  have test (r : ℝ) (hr : 0 ≤ r) :
      Good s (sin (X i)*(1+r)^2 + sin (X j) + sin (Y k)*r^2) := by
    let u := fun m => (if m = i then 1+r else 0) + (if m = j then (-1:ℝ) else 0)
    let v := fun m => if m = k then r else 0
    have ne : u ≠ 0 := by
      intro eq
      have := congrFun eq i
      simp [u,hj.symm] at this
      linarith
    have eq : (∑ m, u m) = ∑ m, v m := by simp [u,v,Finset.sum_add_distrib]
    have hu : Energy X u = sin (X i)*(1+r)^2 + sin (X j) := by
      have key (m : Fin a) : sin (X m)*u m^2 =
          (if m = i then sin (X i)*(1+r)^2 else 0) + (if m = j then sin (X j) else 0) := by
        by_cases hi : m = i
        · subst m; simp [u,hj.symm]
        by_cases he : m = j
        · subst m; simp [u,hj]
        simp [u,hi,he]
      simp [Energy,key,Finset.sum_add_distrib]
    have hv : Energy Y v = sin (Y k)*r^2 := by simp [Energy,v,ite_pow]
    rw [← hu, ← hv]
    exact h u v eq (.inl ne)
  have sq : sin (X i)^2 = sin (X j)^2 := by rw [sin_sq, sin_sq, hc i j]
  have z := test 0 le_rfl
  simp only [add_zero, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero] at z
  have hn : 0 ≤ sin (X i) := by
    by_contra! hn
    have le : sin (X j) ≤ -sin (X i) := by nlinarith
    have e := (test (-sin (X i)) (by linarith)).1
    nlinarith only [e,le,mul_le_mul_of_nonneg_right (sin_le_one (Y k)) (sq_nonneg (sin (X i))),
      mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hn.ne),sq_pos_of_ne_zero hn.ne]
  exact ⟨hn,fun hs => by nlinarith [z.2 hs]⟩

theorem uniform {X : Fin a → ℝ} {Y : Fin b → ℝ} (h : Stable s X Y)
    (hx : ∀ i, Box (X i)) (hc : ∀ i j, cos (X i) = cos (X j))
    (ha : 0 < a) (hb : 0 < b) : ∃ x, Arm s a x ∧ X = fun _ => x := by
  let i : Fin a := ⟨0,ha⟩
  refine ⟨X i, ⟨hx i, fun h2 => along h hc h2 hb i⟩, ?_⟩
  funext j
  by_cases h2 : 2 ≤ a
  · have mem (k) := inside (hx k) (along h hc h2 hb k).1
    exact strictAntiOn_cos.injOn (mem j) (mem i) (hc j i)
  · have : j = i := Fin.ext (by omega)
    rw [this]

theorem arm_energy (ha : 0 < a) (hx : Arm s a x) (u : Fin a → ℝ) :
    sin x * (∑ i, u i)^2 ≤ a * Energy (fun _ => x) u ∧
    (s → u ≠ 0 → (∑ i, u i) = 0 → 0 < Energy (fun _ => x) u) := by
  by_cases h : 2 ≤ a
  · have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun _ => (1:ℝ))
    simp at c
    unfold Energy
    rw [← Finset.mul_sum]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left c (hx.2 h).1]
    · intro hs ne _
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
      exact mul_pos ((hx.2 h).2 hs) (Finset.sum_pos' (fun i _ => sq_nonneg _)
        ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hj⟩)
  · have : a = 1 := by omega
    subst a
    simp only [Energy, Fin.sum_univ_one,Nat.cast_one,one_mul,le_refl,true_and]
    intro _ ne eq
    exact False.elim (ne (funext fun i => by rw [Subsingleton.elim i 0]; exact eq))

theorem constant_iff (ha : 0 < a) (hb : 0 < b) (hx : Arm s a x) (hy : Arm s b y) :
    Stable s (fun _ : Fin a => x) (fun _ : Fin b => y) ↔ Good s (b*sin x+a*sin y) := by
  have A : (0:ℝ) < a := by exact_mod_cast ha
  have B : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · intro h
    have ne : (fun _ : Fin a => (b:ℝ)) ≠ 0 := fun e => B.ne' (congrFun e ⟨0,ha⟩)
    have H := h _ (fun _ => (a:ℝ)) (by simp [mul_comm]) (.inl ne)
    simp only [Energy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    refine ⟨le_of_mul_le_mul_left ?_ (mul_pos A B),fun hs => lt_of_mul_lt_mul_left ?_ (mul_pos A B).le⟩
    · nlinarith only [H.1]
    · nlinarith only [H.2 hs]
  · intro h u v eq ne
    obtain ⟨p,p'⟩ := arm_energy ha hx u
    obtain ⟨r,r'⟩ := arm_energy hb hy v
    rw [← eq] at r
    have l := mul_le_mul_of_nonneg_left p B.le
    have m := mul_le_mul_of_nonneg_left r A.le
    by_cases z : (∑ i, u i) = 0
    · rw [z] at p r
      have e : 0 ≤ Energy (fun _ => x) u := nonneg_of_mul_nonneg_right (by simpa using p) A
      have f : 0 ≤ Energy (fun _ => y) v := nonneg_of_mul_nonneg_right (by simpa using r) B
      refine ⟨add_nonneg e f,fun hs => ?_⟩
      rcases ne with un|vn
      · exact add_pos_of_pos_of_nonneg (p' hs un z) f
      · exact add_pos_of_nonneg_of_pos e (r' hs vn (eq.symm.trans z))
    · refine ⟨le_of_mul_le_mul_left ?_ (mul_pos A B),fun hs => lt_of_mul_lt_mul_left ?_ (mul_pos A B).le⟩
      · nlinarith only [l,m,mul_nonneg h.1 (sq_nonneg (∑ i, u i))]
      · nlinarith only [l,m,mul_pos (h.2 hs) (sq_pos_of_ne_zero z)]

def offset (a b : ℕ) (q : ℤ) : ℝ := (4*(q:ℝ)+b-a)*π/2

theorem reduce (ha : 0 < a) (hb : 0 < b) (q : ℤ) :
    Lock s a b q w ↔ Scalar s a b (offset a b q) w := by
  let i : Fin a := ⟨0,ha⟩
  let j : Fin b := ⟨0,hb⟩
  constructor
  · rintro ⟨X,Y,hx,hy,hc,he,hs⟩
    obtain ⟨x,ax,rfl⟩ := uniform hs hx (fun k l => add_right_cancel ((hc k j).trans (hc l j).symm)) ha hb
    obtain ⟨y,ay,rfl⟩ := uniform (flip hs) hy (fun k l => add_left_cancel ((hc i k).trans (hc i l).symm)) hb ha
    refine ⟨x,y,ax,ay,?_,hc i j,(constant_iff ha hb ax ay).mp hs⟩
    simp at he
    unfold offset
    linarith
  · rintro ⟨x,y,ax,ay,he,hc,hs⟩
    refine ⟨fun _ => x,fun _ => y,fun _ => ax.1,fun _ => ay.1,fun _ _ => hc,?_,
      (constant_iff ha hb ax ay).mpr hs⟩
    simp
    unfold offset at he
    linarith

end Dipole
end


noncomputable section
open Real Set
namespace Dipole

def cap (b : ℝ) := π / 2 / b
def g (b t r : ℝ) := b * sin r - sin (t - r/b)
def F (b t r : ℝ) := cos r + cos (t - r/b)
def root (b t : ℝ) := Classical.epsilon fun r => r ∈ Ioo 0 (cap b) ∧ g b t r = 0
def bonus (a : ℕ) (t : ℝ) := a = 1 ∧ 0 < t ∧ t < π
open Classical in
def T (a b : ℕ) (t : ℝ) := if bonus a t then F b t (root b t) else 1 + cos t

variable {b t r : ℝ}

theorem cap_bounds (h : 2 ≤ b) : 0 < cap b ∧ cap b ≤ π/4 ∧ 1 < b*sin (cap b) := by
  have B : 0 < b := by linarith
  have p : 0 < cap b := div_pos pi_div_two_pos B
  have u : cap b ≤ π/4 := (div_le_iff₀ B).mpr (by nlinarith [pi_pos])
  have j := mul_lt_sin p (by linarith [pi_pos])
  have e : b*(2/π*cap b) = 1 := by
    unfold cap
    field_simp [pi_pos.ne',B.ne']
    ring
  exact ⟨p,u,e ▸ (show b*(2/π*cap b) < b*sin (cap b) from mul_lt_mul_of_pos_left j B)⟩

theorem rising (h : 2 ≤ b) (t : ℝ) : StrictMonoOn (g b t) (Icc 0 (cap b)) := by
  have B : 0 < b := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold g; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  have d := ((hasDerivAt_sin x).const_mul b).sub
    (((hasDerivAt_id' x).div_const b).const_sub t).sin
  rw [show deriv (g b t) x = _ from d.deriv]
  have c := cos_le_cos_of_nonneg_of_le_pi hx.1.le
    (show π/3 ≤ π by linarith [pi_pos]) (by linarith [hx.2,(cap_bounds h).2.1,pi_pos])
  rw [cos_pi_div_three] at c
  have u : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h
  nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_cos (t-x/b)) (show 0 ≤ 1/b by positivity)]

theorem fold_spec (h : 2 ≤ b) (ht : t ∈ Ioo 0 π) :
    root b t ∈ Ioo 0 (cap b) ∧ g b t (root b t) = 0 := by
  refine Classical.epsilon_spec (show ∃ r, r ∈ Ioo 0 (cap b) ∧ g b t r = 0 from ?_)
  have c := cap_bounds h
  have z : g b t 0 < 0 := by simpa [g] using sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have e : 0 < g b t (cap b) := sub_pos.mpr ((sin_le_one _).trans_lt c.2.2)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc c.1.le
    (show ContinuousOn (g b t) _ by unfold g; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨z.le,e.le⟩)
  exact ⟨r,⟨hr.1.lt_of_ne (by rintro rfl; linarith),hr.2.lt_of_ne (by rintro rfl; linarith)⟩,he⟩

theorem folded (h : 2 ≤ b) (ht : t ∈ Ioo 0 π) :
    StrictMonoOn (F b t) (Icc 0 (root b t)) := by
  have B : 0 < b := by linarith
  obtain ⟨p,e⟩ := fold_spec h ht
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold F; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  have d := (hasDerivAt_cos x).add (((hasDerivAt_id' x).div_const b).const_sub t).cos
  rw [show deriv (F b t) x = _ from d.deriv]
  have l := rising h t ⟨hx.1.le,(hx.2.trans p.2).le⟩ ⟨p.1.le,p.2.le⟩ hx.2
  rw [e] at l
  unfold g at l
  generalize sin (t - x / b) = y at l ⊢
  field_simp
  linarith

theorem gain (h : 2 ≤ b) (ht : t ∈ Ioo 0 π) :
    1 + cos t < F b t (root b t) := by
  have p := (fold_spec h ht).1.1
  simpa [F] using folded h ht (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p

theorem fold_angle (h : 2 ≤ b) (ht : t ∈ Ioo 0 π) (hr : r ∈ Icc 0 (root b t)) :
    t-r/b ∈ Ioo 0 π := by
  have B : 0 < b := by linarith
  obtain ⟨p,e⟩ := fold_spec h ht
  have u : root b t < π := by linarith [p.2,(cap_bounds h).2.1,pi_pos]
  have v : root b t / b < π := (div_lt_iff₀ B).mpr (by nlinarith [pi_pos])
  have z := mul_pos B (sin_pos_of_pos_of_lt_pi p.1 u)
  unfold g at e
  have q : 0 < t-root b t/b := by
    by_contra! hn
    linarith [sin_nonpos_of_nonnpos_of_neg_pi_le hn (by linarith [ht.1])]
  exact ⟨by linarith [div_le_div_of_nonneg_right hr.2 B.le],
    by linarith [ht.2,div_nonneg hr.1 B.le]⟩

end Dipole
end

noncomputable section
open Real Set
namespace Dipole
variable {a b : ℕ} {s : Prop} {x y w t : ℝ}

theorem stray (ha : 0 < a) (hn : 3 ≤ a+b) (ax : Arm s a x) (ay : Arm s b y)
    (hw : 0 ≤ cos x + cos y) (hs : 0 ≤ b*sin x+a*sin y) (neg : sin x < 0) :
    a = 1 ∧ x < 0 ∧ y ∈ Ioo 0 π ∧ (b:ℝ)*y-a*x ∈ Ioo 0 (b*π) := by
  have e : a = 1 := by
    by_contra he
    exact (not_lt.mpr (ax.2 (by omega)).1) neg
  subst a
  have B : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  simp only [Nat.cast_one,one_mul] at hs ⊢
  have l : -sin x < sin y := by nlinarith
  have p : 0 < sin y := by linarith
  obtain ⟨u,v⟩ := inside ay.1 p.le
  have mem : y ∈ Ioo 0 π := by
    exact ⟨u.lt_of_ne (by rintro rfl; simp at p),v.lt_of_ne (by rintro rfl; simp at p)⟩
  have sq : cos y ^ 2 < cos x ^ 2 := by rw [cos_sq',cos_sq']; nlinarith
  have c : 0 < cos x := by by_contra! z; nlinarith
  have nx : x < 0 := by
    by_contra! z
    have r : x < π/2 := lt_of_not_ge fun he =>
      (not_lt.mpr (cos_nonpos_of_pi_div_two_le_of_le he ax.1.2)) c
    exact (not_lt.mpr (sin_nonneg_of_nonneg_of_le_pi z (by linarith [pi_pos]))) neg
  have cy : -cos x < cos y := by nlinarith
  have yy : y < π+x := by
    by_contra! z
    have m := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π+x by linarith [ax.1.1,pi_pos]) v z
    rw [add_comm π,cos_add_pi] at m
    linarith
  have k := mul_lt_mul_of_pos_left yy (show (0:ℝ) < b by linarith)
  exact ⟨trivial,nx,mem,by nlinarith [mem.1],by nlinarith⟩

theorem negative_bound (hb : 2 ≤ b) (ht : t ∈ Ioo 0 π) (nx : x < 0)
    (box : Box x) (eq : (b:ℝ)*y-x=b*t)
    (hs : Good s (b*sin x + sin y)) :
    Good s (F b t (root b t) - (cos x + cos y)) := by
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have ey : t-(-x)/b = y := by field_simp; linarith
  have gs : Good s (-g b t (-x)) := by
    unfold g
    rw [ey,sin_neg, show -(b * -sin x - sin y) = (b:ℝ)*sin x + sin y by ring]
    exact hs
  have c := cap_bounds B
  have u : -x < cap b := by
    by_contra! z
    have v := sin_le_sin_of_le_of_le_pi_div_two (show -(π/2) ≤ cap b by linarith [c.1,pi_pos])
      (by linarith [box.1]) z
    rw [sin_neg] at v
    nlinarith [c.2.2,hs.1,sin_le_one y]
  obtain ⟨p,e⟩ := fold_spec B ht
  have i : -x ∈ Icc 0 (cap b) := ⟨by linarith,u.le⟩
  have j : root b t ∈ Icc 0 (cap b) := ⟨p.1.le,p.2.le⟩
  have l : -x ≤ root b t := by
    by_contra! z
    linarith [rising B t j i z,gs.1]
  have m : -x ∈ Icc 0 (root b t) := ⟨i.1,l⟩
  have k := right_mem_Icc.mpr p.1.le
  rw [show cos x + cos y = F b t (-x) by unfold F; rw [ey,cos_neg]]
  refine ⟨sub_nonneg.mpr ((folded B ht).monotoneOn m k l),fun h =>
    sub_pos.mpr (folded B ht m k (l.lt_of_ne ?_))⟩
  intro he
  have := gs.2 h
  rw [he,e] at this
  linarith

theorem base_le (hn : 3 ≤ a+b) (t : ℝ) :
    1 + cos t ≤ T a b t ∧ (bonus a t → 1 + cos t < T a b t) := by
  classical
  unfold T
  split
  · next h =>
      have B : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by have := h.1; omega)
      exact ⟨(gain B h.2).le,fun _ => gain B h.2⟩
  · next h => exact ⟨le_rfl,fun he => (h he).elim⟩

theorem upper (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (h : Scalar s a b (b*t) w) :
    t ≤ π ∧ Good s (T a b t - w) := by
  classical
  obtain ⟨x,y,ax,ay,eq,rfl,hs⟩ := h
  have A : (0:ℝ) < a := by exact_mod_cast ha
  have B : (0:ℝ) < b := by exact_mod_cast hb
  by_cases nx : sin x < 0
  · obtain ⟨e,u,_,r⟩ := stray ha hn ax ay hw hs.1 nx
    rw [eq] at r
    have p : t ∈ Ioo 0 π := ⟨pos_of_mul_pos_right r.1 B.le,lt_of_mul_lt_mul_left r.2 B.le⟩
    subst a
    simp only [Nat.cast_one, one_mul] at eq hs
    rw [T,if_pos (show bonus 1 t from ⟨rfl,p⟩)]
    exact ⟨p.2.le,negative_bound (by omega) p u ax.1 eq hs⟩
  have ny : 0 ≤ sin y := by
    by_contra! neg
    have r := (stray hb (by omega : 3 ≤ b+a) ay ax (by linarith) (by linarith [hs.1]) neg).2.2.2.1
    nlinarith
  obtain ⟨u,v⟩ := inside ax.1 (le_of_not_gt nx)
  obtain ⟨_,z⟩ := inside ay.1 ny
  have l : t ≤ y := le_of_mul_le_mul_left (by nlinarith) B
  have c := cos_le_cos_of_nonneg_of_le_pi ht z l
  obtain ⟨base,gain'⟩ := base_le hn t
  refine ⟨l.trans z,sub_nonneg.mpr (by linarith [cos_le_one x]),fun strict => sub_pos.mpr ?_⟩
  rcases u.eq_or_lt with e|p
  · subst x
    rw [sin_zero,mul_zero,zero_add] at hs
    have ea : a = 1 := by
      by_contra ne
      have := (ax.2 (by omega)).2 strict
      simp at this
    have et : y = t := mul_left_cancel₀ B.ne' (by simpa using eq)
    subst y
    have pos := pos_of_mul_pos_right (hs.2 strict) A.le
    have hh : t ∈ Ioo 0 π := ⟨ht.lt_of_ne (by rintro rfl; simp at pos),
      z.lt_of_ne (by rintro rfl; simp at pos)⟩
    rw [cos_zero]
    exact gain' ⟨ea,hh⟩
  · have r := cos_lt_cos_of_nonneg_of_le_pi le_rfl v p
    rw [cos_zero] at r
    linarith
end Dipole
end

noncomputable section
open Real Set
namespace Dipole
variable {a b : ℕ} {s : Prop} {x y w t : ℝ}

theorem box_of_mem (h : x ∈ Icc 0 π) : Box x :=
  ⟨by linarith [h.1,pi_pos],by linarith [h.2,pi_pos]⟩

theorem regular (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 π) (hw : 0 ≤ w)
    (h : w ≤ 1+cos t) (st : s → w < 1+cos t) : Scalar s a b (b*t) w := by
  have A : (0:ℝ) < a := by exact_mod_cast ha
  have B : (0:ℝ) < b := by exact_mod_cast hb
  let L := (π-t)*b/(a+b)
  let Y := fun r : ℝ => t+a*r/b
  let f := fun r : ℝ => cos r + cos (Y r)
  have l : 0 ≤ L := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) B.le) (add_pos A B).le
  have e : Y L = π-L := by
    dsimp [Y,L]
    field_simp [B.ne',(add_pos A B).ne']
    ring
  have z : f L = 0 := by simp [f,e,cos_pi_sub]
  have z' : f 0 = 1 + cos t := by simp [f,Y]
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' l
    (show ContinuousOn f _ by unfold f Y; fun_prop)
    (show w ∈ Icc (f L) (f 0) by rw [z,z']; exact ⟨hw,h⟩)
  have mr : 0 ≤ a*r/b := div_nonneg (mul_nonneg A.le hr.1) B.le
  have u : 0 ≤ Y r := add_nonneg ht.1 mr
  have v : Y r ≤ π-r := by
    have m : Y r ≤ Y L := add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 A.le) B.le)
    linarith [hr.2]
  have p : s → 0 < r := fun hs => hr.1.lt_of_ne (by
    intro eq
    rw [← eq,z'] at er
    linarith [st hs])
  have q : s → 0 < Y r := fun hs =>
    add_pos_of_nonneg_of_pos ht.1 (div_pos (mul_pos A (p hs)) B)
  have j : r ∈ Icc 0 π := ⟨hr.1,by linarith⟩
  have k : Y r ∈ Icc 0 π := ⟨u,by linarith [hr.1]⟩
  have jr : Good s (sin r) := ⟨sin_nonneg_of_nonneg_of_le_pi j.1 j.2,
    fun hs => sin_pos_of_pos_of_lt_pi (p hs) (by linarith [q hs])⟩
  have ky : Good s (sin (Y r)) := ⟨sin_nonneg_of_nonneg_of_le_pi k.1 k.2,
    fun hs => sin_pos_of_pos_of_lt_pi (q hs) (by linarith [p hs])⟩
  refine ⟨r,Y r,⟨box_of_mem j,fun _ => jr⟩,⟨box_of_mem k,fun _ => ky⟩,?_,er,
    add_nonneg (mul_nonneg B.le jr.1) (mul_nonneg A.le ky.1),
    fun hs => add_pos (mul_pos B (jr.2 hs)) (mul_pos A (ky.2 hs))⟩
  unfold Y
  field_simp
  ring

theorem extension_range (hb : 2 ≤ b) (ht : t ∈ Ioo 0 π) (hw : 1+cos t ≤ w)
    (h : Good s (F b t (root b t) - w)) : Scalar s 1 b (b*t) w := by
  have B : (2:ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  obtain ⟨p,e⟩ := fold_spec B ht
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc p.1.le
    (show ContinuousOn (F b t) _ by unfold F; fun_prop)
    (show w ∈ Icc (F b t 0) (F b t (root b t)) from
      ⟨by simpa [F] using hw,sub_nonneg.mp h.1⟩)
  have y := fold_angle B ht hr
  have l : r ∈ Icc 0 (cap b) := ⟨hr.1,hr.2.trans p.2.le⟩
  have j : root b t ∈ Icc 0 (cap b) := ⟨p.1.le,p.2.le⟩
  have z := rising B t
  have v : Good s (-g b t r) := by
    refine ⟨by linarith [z.monotoneOn l j hr.2],fun hs => ?_⟩
    have u := hr.2.lt_of_ne (by intro eq; rw [eq] at er; linarith [h.2 hs])
    linarith [z l j u]
  have ay := sin_pos_of_pos_of_lt_pi y.1 y.2
  refine ⟨-r,t-r/b,⟨⟨by linarith [l.2,(cap_bounds B).2.1,pi_pos],
    by linarith [hr.1,pi_pos]⟩,by omega⟩,
    ⟨box_of_mem ⟨y.1.le,y.2.le⟩,fun _ => ⟨ay.le,fun _ => ay⟩⟩,?_,?_,?_⟩
  · push_cast
    field_simp
    ring
  · rw [cos_neg]; exact er
  · rw [sin_neg,Nat.cast_one,one_mul,show b * -sin r + sin (t-r/b) = -g b t r by unfold g; ring]
    exact v

theorem spectrum (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (ht : 0 ≤ t)
    (hw : 0 ≤ w) :
    Scalar s a b (b*t) w ↔ t ≤ π ∧ Good s (T a b t - w) := by
  classical
  refine ⟨upper ha hb hn ht hw,?_⟩
  rintro ⟨le,h⟩
  by_cases c : bonus a t
  · rcases lt_or_ge w (1+cos t) with l|l
    · exact regular ha hb ⟨ht,le⟩ hw l.le (fun _ => l)
    rw [T,if_pos c] at h
    obtain ⟨rfl,p⟩ := c
    exact extension_range (by omega) p l h
  · rw [T,if_neg c] at h
    exact regular ha hb ⟨ht,le⟩ hw (sub_nonneg.mp h.1) (fun hs => sub_pos.mp (h.2 hs))

end Dipole
end

noncomputable section
open Real Set
namespace Dipole

structure Cell where
  a : ℕ
  b : ℕ
  k : ℤ
  ha : 0 < a
  hb : 0 < b
  hn : 3 ≤ a+b
  hk : 0 ≤ k

namespace Cell
def size (p : Cell) := p.a + p.b
def angle (p : Cell) : ℝ := (p.k:ℝ)*π/2/p.b
def corrected (p : Cell) := bonus p.a p.angle
def value (p : Cell) := T p.a p.b p.angle
theorem pos (p : Cell) : (0:ℝ) < p.b := by exact_mod_cast p.hb
theorem angle_nn (p : Cell) : 0 ≤ p.angle := by
  have z : (0:ℝ) ≤ p.k := by exact_mod_cast p.hk
  unfold angle
  positivity
theorem eq (p : Cell) : p.b * p.angle = (p.k:ℝ)*π/2 := mul_div_cancel₀ _ p.pos.ne'

theorem gap {p q : Cell} (l : p.angle < q.angle) (h : p.b ≤ q.b) :
    p.angle + cap q.b / q.b ≤ q.angle := by
  have B := q.pos
  have A := p.pos
  have u : (p.k:ℝ)*q.b < (q.k:ℝ)*p.b := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    nlinarith only [mul_lt_mul_of_pos_left l (mul_pos A B),
      congrArg (fun r : ℝ => r*q.b) p.eq,congrArg (fun r : ℝ => r*p.b) q.eq]
  have v : p.k*q.b + 1 ≤ q.k*p.b := Int.add_one_le_of_lt (by exact_mod_cast u)
  have w : (p.k:ℝ)*q.b + 1 ≤ (q.k:ℝ)*p.b := by exact_mod_cast v
  have c : (p.b:ℝ) ≤ q.b := by exact_mod_cast h
  have d : cap q.b ≤ cap p.b := div_le_div_of_nonneg_left pi_div_two_pos.le A c
  apply le_trans (add_le_add (le_refl p.angle) (div_le_div_of_nonneg_right d B.le))
  apply le_of_mul_le_mul_left _ B
  rw [mul_add, mul_div_cancel₀ _ B.ne', q.eq]
  apply le_of_mul_le_mul_left _ A
  have e : p.b * cap p.b = π/2 := mul_div_cancel₀ _ A.ne'
  rw [mul_add, e, mul_left_comm (p.b:ℝ) (q.b:ℝ), p.eq]
  nlinarith only [mul_le_mul_of_nonneg_right w pi_pos.le]

theorem ordered {p q : Cell} (n : p.size = q.size) (u : q.angle ≤ π)
    (l : p.angle < q.angle) : q.value < p.value := by
  classical
  apply lt_of_lt_of_le _ (base_le p.hn p.angle).1
  unfold value T
  split
  · next h =>
      have a := h.1
      have m := q.hn
      have B : (2:ℝ) ≤ q.b := by exact_mod_cast (show 2 ≤ q.b by omega)
      have r := (fold_spec B h.2).1
      have z := gap l (by unfold size at n; have := p.ha; omega)
      have j : p.angle < q.angle - root q.b q.angle / q.b := by
        linarith [div_lt_div_of_pos_right r.2 q.pos]
      have y := fold_angle B h.2 (right_mem_Icc.mpr r.1.le)
      exact add_lt_add_of_le_of_lt (cos_le_one _) (cos_lt_cos_of_nonneg_of_le_pi p.angle_nn y.2.le j)
  · exact add_lt_add_of_le_of_lt le_rfl (cos_lt_cos_of_nonneg_of_le_pi p.angle_nn u l)

theorem tie {p q : Cell} (n : p.size = q.size) (e : p.angle = q.angle) :
    q.value ≤ p.value ↔ (q.corrected → p.corrected) := by
  classical
  have v (r : Cell) (z : ¬r.corrected) : r.value = 1 + cos r.angle := if_neg z
  constructor
  · intro le z
    by_contra neg
    rw [v p neg,e] at le
    exact (not_lt.mpr le) ((base_le q.hn q.angle).2 z)
  · intro h
    by_cases z : q.corrected
    · have a := z.1
      have b := (h z).1
      have eqb : q.b = p.b := by unfold size at n; omega
      unfold value
      rw [a,b,eqb,e]
    · rw [v q z,← e]
      exact (base_le p.hn p.angle).1

theorem ranking {p q : Cell} (n : p.size = q.size) (u : p.angle ≤ π) (v : q.angle ≤ π) :
    (q.value < p.value ↔ p.angle < q.angle ∨ p.angle = q.angle ∧ p.corrected ∧ ¬q.corrected) ∧
    (q.value = p.value ↔ p.angle = q.angle ∧ (p.corrected ↔ q.corrected)) := by
  rcases lt_trichotomy p.angle q.angle with l|e|l
  · have h := ordered n v l
    simp [h,l,l.ne,h.ne]
  · rw [lt_iff_le_not_le,show q.value = p.value ↔ q.value ≤ p.value ∧ p.value ≤ q.value from le_antisymm_iff,tie n e,tie n.symm e.symm]
    rw [show (p.angle < q.angle) = False from eq_false (by rw [e]; exact lt_irrefl _)]
    simp only [e,true_and,false_or]
    tauto
  · have h := ordered n.symm u l
    simp [not_lt.mpr h.le,not_lt.mpr l.le,l.ne',h.ne']
end Cell
end Dipole
end


noncomputable section
open Real Set
namespace Dipole

variable {a b : ℕ} {s : Prop} {w : ℝ}

def index (a b : ℕ) (q : ℤ) : ℤ := 4*q + b - a

def normalize (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (q : ℤ) : Cell :=
  if h : 0 ≤ index a b q then ⟨a,b,index a b q,ha,hb,hn,h⟩
  else ⟨b,a,-index a b q,hb,ha,by omega,by omega⟩

theorem reversed {D : ℝ} : Scalar s a b D w ↔ Scalar s b a (-D) w := by
  constructor
  · rintro ⟨x,y,u,v,e,r,h⟩
    exact ⟨y,x,v,u,by linarith,by linarith,by rw [add_comm]; exact h⟩
  · rintro ⟨x,y,u,v,e,r,h⟩
    exact ⟨y,x,v,u,by linarith,by linarith,by rw [add_comm]; exact h⟩

theorem admissible (p : Cell) :
    p.angle ≤ π ↔ p.k ≤ 2*(p.b:ℤ) := by
  rw [← mul_le_mul_iff_of_pos_left p.pos,p.eq,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  rw [show (p.b:ℝ)*π*2 = (2*p.b)*π by ring,mul_le_mul_iff_of_pos_right pi_pos]
  norm_cast

theorem parameters (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (q : ℤ) :
    (normalize ha hb hn q).size = a+b ∧
    ((normalize ha hb hn q).angle ≤ π ↔ 4*|q| ≤ (a:ℤ)+b) := by
  constructor
  · unfold Cell.size normalize
    split
    · rfl
    · exact Nat.add_comm _ _
  rw [admissible]
  unfold normalize
  split <;> rename_i hz <;> unfold index at hz <;> simp only [index] <;>
    constructor <;> intro he <;>
    rcases le_total 0 q with e|e <;>
    first | (rw [abs_of_nonneg e] at *; omega) | (rw [abs_of_nonpos e] at *; omega)

theorem threshold (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (q : ℤ) (hw : 0 ≤ w) :
    Lock s a b q w ↔ 4*|q| ≤ (a:ℤ)+b ∧ Good s ((normalize ha hb hn q).value - w) := by
  let p := normalize ha hb hn q
  have eq : Scalar s a b (offset a b q) w ↔ Scalar s p.a p.b (p.b*p.angle) w := by
    rw [p.eq]
    unfold p normalize
    split
    · simp [offset,index]
    · rw [reversed]
      simp [offset,index]
      ring_nf
  rw [reduce ha hb,eq,spectrum p.ha p.hb p.hn p.angle_nn hw,(parameters ha hb hn q).2]
  rfl

theorem critical (p : Cell) (h : p.k = 2*(p.b:ℤ)) : p.value = 0 := by
  classical
  have eq : p.angle = π := by
    apply mul_left_cancel₀ p.pos.ne'
    rw [p.eq,h]
    push_cast
    ring
  simp [Cell.value,T,eq,bonus]

theorem interior_positive (p : Cell) (h : p.angle < π) : 0 < p.value := by
  apply lt_of_lt_of_le _ (base_le p.hn p.angle).1
  have := cos_lt_cos_of_nonneg_of_le_pi p.angle_nn le_rfl h
  rw [cos_pi] at this
  linarith

end Dipole

open Real Set
namespace Dipole

theorem rational_order (p q : Cell) :
    p.angle < q.angle ↔ p.k*q.b < q.k*p.b := by
  unfold Cell.angle
  rw [div_lt_div_iff₀ p.pos q.pos]
  rw [show (p.k:ℝ)*π/2*q.b = (p.k*q.b:ℝ)*(π/2) by ring,
      show (q.k:ℝ)*π/2*p.b = (q.k*p.b:ℝ)*(π/2) by ring,
      mul_lt_mul_iff_of_pos_right pi_div_two_pos]
  norm_cast

theorem endpoint {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (q : ℤ)
    (h : 4*|q| = (a:ℤ)+b) : (normalize ha hb hn q).value = 0 := by
  apply critical
  unfold normalize
  split <;> rename_i hz <;> unfold index at hz <;> simp only [index] <;> rcases le_total 0 q with e|e <;> first | (rw [abs_of_nonneg e] at h; omega) | (rw [abs_of_nonpos e] at h; omega)

theorem strict_angle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b) (q : ℤ)
    (h : 4*|q| < (a:ℤ)+b) : (normalize ha hb hn q).angle < π := by
  let p := normalize ha hb hn q
  have i : p.k < 2*(p.b:ℤ) := by
    unfold p normalize
    split <;> rename_i hz <;> unfold index at hz <;> simp only [index] <;> rcases le_total 0 q with e|e <;> first | (rw [abs_of_nonneg e] at h; omega) | (rw [abs_of_nonpos e] at h; omega)
  have j : (p.k:ℝ) < 2*p.b := by exact_mod_cast i
  apply lt_of_mul_lt_mul_left _ p.pos.le
  change p.b*p.angle < (p.b:ℝ)*π
  rw [p.eq]
  nlinarith [pi_pos]

theorem exact_range {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 3 ≤ a+b)
    (q : ℤ) {w : ℝ} (hw : 0 ≤ w) :
    (Lock True a b q w ↔ 4*|q| < (a:ℤ)+b ∧ w < (normalize ha hb hn q).value) ∧
    (Lock False a b q w ↔ 4*|q| ≤ (a:ℤ)+b ∧ w ≤ (normalize ha hb hn q).value) := by
  rw [threshold ha hb hn q hw, threshold ha hb hn q hw]
  simp only [Good,sub_nonneg,sub_pos,true_implies,false_implies,and_true]
  constructor
  · rintro ⟨h,_,l⟩
    refine ⟨h.lt_of_ne (fun e => ?_),l⟩
    rw [endpoint ha hb hn q e] at l
    linarith
  · exact fun h => ⟨h.1.le,h.2.le,h.2⟩
end Dipole
end


#print axioms Dipole.reduce
#print axioms Dipole.fold_spec
#print axioms Dipole.rising
#print axioms Dipole.parameters
#print axioms Dipole.exact_range
#print axioms Dipole.strict_angle
#print axioms Dipole.interior_positive
#print axioms Dipole.endpoint
#print axioms Dipole.rational_order
#print axioms Dipole.Cell.ranking
