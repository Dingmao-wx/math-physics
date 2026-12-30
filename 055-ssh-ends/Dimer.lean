import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Card

noncomputable section
open Set
structure Chain where
  a : ℝ
  b : ℝ
  D : ℝ
  s : ℝ
  ha : 0 < a
  hb : 0 < b
  hd : 0 < D
  hs : s^2 = 1
  diff : a - b = s * D

namespace Chain
variable (c : Chain) {x y : ℝ}
def den (x : ℝ) := c.b + (c.a - c.b)*x
def q (x : ℝ) := c.D*x / c.den x
def p (x : ℝ) := c.q (1-x)
def energy (x : ℝ) := (c.a-c.b)*(2*x-1)
def level (u : ℝ) := c.s*(u-c.b)/(u+c.b)
def bound (n : ℕ) := (n:ℝ)*c.D/c.a

theorem flip (hx : x ∈ Icc (0:ℝ) 1) : 1-x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
theorem rev (hx : x ∈ Ioo (0:ℝ) 1) : 1-x ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩

theorem den_pos (hx : x ∈ Icc (0:ℝ) 1) : 0 < c.den x := by
  unfold den
  rcases hx.1.eq_or_lt with h|h
  · rw [← h]; simpa using c.hb
  nlinarith only [mul_pos c.ha h, mul_nonneg c.hb.le (flip hx).1]

theorem q0 (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ c.q x :=
  div_nonneg (mul_nonneg c.hd.le hx.1) (c.den_pos hx).le
theorem qpos (hx : x ∈ Ioo (0:ℝ) 1) : 0 < c.q x :=
  div_pos (mul_pos c.hd hx.1) (c.den_pos (Ioo_subset_Icc_self hx))
theorem qm (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x<y) :
    c.q x < c.q y := by
  apply (div_lt_div_iff₀ (c.den_pos hx) (c.den_pos hy)).2
  unfold den
  nlinarith only [mul_pos (mul_pos c.hd c.hb) (sub_pos.mpr h)]

theorem ds : c.D^2 = (c.a-c.b)^2 := by rw [c.diff, mul_pow, c.hs, one_mul]

theorem det (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1-c.p x*c.q x := by
  unfold p q
  rw [div_mul_div_comm, sub_pos, div_lt_iff₀ (mul_pos (c.den_pos (flip hx)) (c.den_pos hx))]
  unfold den
  nlinarith only [mul_pos c.ha c.hb, congrArg (fun z : ℝ => z*x*(1-x)) c.ds]

def z : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => (c.q x + z n x)/(1+c.p x*z n x)

theorem zp (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ c.z k x := by
  induction k with
  | zero => simp [z]
  | succ k ih =>
    rw [z]
    have hp : 0 ≤ c.p x := c.q0 (flip hx)
    exact div_nonneg (add_nonneg (c.q0 hx) ih) (by positivity)

theorem zd (k : ℕ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < 1+c.p x*c.z k x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (c.q0 (flip hx)) (c.zp k hx))

theorem zm (n : ℕ) : StrictMonoOn (c.z (n+1)) (Icc 0 1) := by
  induction n with
  | zero =>
    intro x hx y hy h
    simpa [z] using c.qm hx hy h
  | succ n ih =>
    intro x hx y hy h
    let k := n+1
    have hz : c.z k x < c.z k y := ih hx hy h
    have hp : c.p y < c.p x := c.qm (flip hy) (flip hx) (by linarith)
    conv_lhs => rw [z]
    conv_rhs => rw [z]
    apply (div_lt_div_iff₀ (c.zd k hx) (c.zd k hy)).2
    change (c.q x+c.z k x)*(1+c.p y*c.z k y) < (c.q y+c.z k y)*(1+c.p x*c.z k x)
    have hh := mul_pos (sub_pos.mpr (c.qm hx hy h)) (c.zd k hx)
    have hh' := mul_nonneg (mul_nonneg (sub_pos.mpr hp).le (c.zp k hy))
      (add_nonneg (c.q0 hx) (c.zp k hx))
    nlinarith only [hh,hh', mul_pos (c.det hx) (sub_pos.mpr hz)]

theorem zc (k : ℕ) : ContinuousOn (c.z k) (Icc 0 1) := by
  have hq : ContinuousOn c.q (Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).div (by unfold den; fun_prop)
      (fun _ hx => (c.den_pos hx).ne')
  have hp : ContinuousOn c.p (Icc 0 1) :=
    hq.comp (continuousOn_const.sub continuousOn_id) (fun _ hx => flip hx)
  induction k with
  | zero => simp [show c.z 0 = fun _ => 0 by funext; rw [z], continuousOn_const]
  | succ k ih =>
    rw [show c.z (k+1) = fun x => (c.q x+c.z k x)/(1+c.p x*c.z k x) by funext; rw [z]]
    exact (hq.add ih).div (continuousOn_const.add (hp.mul ih)) (fun _ hx => (c.zd k hx).ne')

@[simp] theorem left (n : ℕ) : c.z n 0 = 0 := by
  induction n <;> simp_all [z,q]

@[simp] theorem right (n : ℕ) : c.z n 1 = c.bound n := by
  induction n with
  | zero => simp [z,bound]
  | succ n ih =>
    rw [z, ih]
    simp [p,q,den,bound]
    ring
end Chain

end


noncomputable section
open Set Function
namespace Chain
variable (c : Chain) {x : ℝ}
abbrev Vec := ℝ × ℝ
def step (E : ℝ) (v : Vec) : Vec :=
  let w := (E*v.1+c.b*v.2)/c.a
  ((c.a*v.1-E*w)/c.b,w)

-- Staggered amplitudes at a cut, with the exterior values fixed by the two end potentials.
def Eigen (n : ℕ) (u E : ℝ) : Prop :=
  let v := (c.step E)^[n] (c.b,-u)
  c.b*v.1+u*v.2=0

theorem step_iff (E : ℝ) (v w : Vec) : c.step E v = w ↔
    c.a*w.2 = E*v.1+c.b*v.2 ∧ c.b*w.1 = c.a*v.1-E*w.2 := by
  constructor
  · rintro rfl
    simp only [step]
    constructor <;> field_simp [c.ha.ne',c.hb.ne']
    ring
  · rintro ⟨h,g⟩
    have h' := (div_eq_iff c.ha.ne').2 (h.symm.trans (mul_comm _ _))
    simp only [step,h']
    exact Prod.ext ((div_eq_iff c.hb.ne').2 (g.symm.trans (mul_comm _ _))) rfl

def rot (v : Vec) : Vec := (v.1-v.2,c.s*(v.1+v.2))
def half (x : ℝ) (v : Vec) : Vec := (v.1+c.p x*v.2, v.2+c.q x*v.1)
def pair (v w : Vec) := v.1*w.2+v.2*w.1

theorem conjugate (hx : x ∈ Icc (0:ℝ) 1) (v : Vec) :
    c.half x (c.half x (c.rot v)) =
      (1-c.p x*c.q x) • c.rot (c.step (c.energy x) v) := by
  have h := c.den_pos hx
  have k := c.den_pos (flip hx)
  have H : c.s*(c.a-c.b) = c.D := by rw [c.diff, ← mul_assoc, ← sq, c.hs, one_mul]
  have I : c.s*c.D = c.a-c.b := c.diff.symm
  have hq : c.q x*c.s = (c.a-c.b)*x/c.den x := by unfold q; rw [← I]; ring
  have hp : c.p x*c.s = (c.a-c.b)*(1-x)/c.den (1-x) := by unfold p q; rw [← I]; ring
  have hy : c.p x*c.q x = (c.a-c.b)^2*x*(1-x)/(c.den x*c.den (1-x)) := by
    unfold p q
    rw [← c.ds]; ring
  have A : (1-c.p x*c.q x) * (c.den x*c.den (1-x)) = c.a*c.b := by
    rw [hy]; field_simp; unfold den; ring
  have J : c.q x = c.s*((c.a-c.b)*x/c.den x) := by rw [← hq]; nlinarith [congrArg (fun z => c.q x*z) c.hs]
  apply Prod.ext
  · simp only [half, rot, step, Prod.smul_fst, smul_eq_mul]
    rw [show ∀ r t : ℝ, c.p x*(c.s*r+c.q x*t) = (c.p x*c.s)*r + (c.p x*c.q x)*t by intros; ring,
      ← mul_assoc, hp, hy]
    unfold energy
    field_simp [c.ha.ne',c.hb.ne']
    unfold den
    ring
  · simp only [half,rot,step,Prod.smul_snd,smul_eq_mul]
    rw [show ∀ r t : ℝ, c.q x*(r+c.p x*(c.s*t)) = c.q x*r + c.p x*c.q x*(c.s*t) by intros; ring, hy,J]
    unfold energy
    field_simp [c.ha.ne',c.hb.ne']
    unfold den
    ring

theorem move (x : ℝ) (v w : Vec) :
    pair v (c.half x w) = pair (c.half x v) w := by simp only [pair,half]; ring

theorem split (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) (v w : Vec) :
    pair v (c.rot ((c.step (c.energy x))^[n] w)) = 0 ↔
    pair ((c.half x)^[n] v) ((c.half x)^[n] (c.rot w)) = 0 := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have J (w : Vec) : pair v (c.rot (c.step (c.energy x) w)) = 0 ↔
        pair (c.half x (c.half x v)) (c.rot w) = 0 := by
      rw [← c.move, ← c.move, c.conjugate hx]
      simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      rw [show ∀ r a b e f : ℝ, a*(r*b)+e*(r*f)=r*(a*b+e*f) by intros; ring,
        mul_eq_zero, or_iff_right (c.det hx).ne']
    rw [J, ih, ← iterate_succ_apply (c.half x) n (c.half x v),
      iterate_succ_apply' (c.half x) n (c.half x v), ← c.move,
      ← iterate_succ_apply (c.half x) n v, ← iterate_succ_apply' (c.half x) n (c.rot w)]

theorem second (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) (v : Vec) :
    ((c.half x)^[n] v).2 = 0 ↔ v.2+c.z n x*v.1=0 := by
  induction n generalizing v with
  | zero => simp [z]
  | succ n ih =>
    rw [iterate_succ_apply,ih,z]
    simp only [half]
    have hd := (c.zd n hx).ne'
    rw [show v.2 + (c.q x+c.z n x)/(1+c.p x*c.z n x)*v.1 =
      (v.2+c.q x*v.1+c.z n x*(v.1+c.p x*v.2))/(1+c.p x*c.z n x) by field_simp; ring,
      div_eq_zero_iff, or_iff_left hd]


theorem first (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) (v : Vec) :
    ((c.half x)^[n] v).1 = 0 ↔ v.1+c.z n (1-x)*v.2=0 := by
  have aux : ((c.half (1-x))^[n] v.swap) = ((c.half x)^[n] v).swap := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [half,p]
  have h := c.second (flip hx) n v.swap
  rw [aux] at h
  exact h

theorem noBoth (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) (t : ℝ)
    (h : c.z n x = t) (k : c.z n (1-x)*t=1) : False := by
  have a := (c.first hx n (1,-t)).2 (by simp; nlinarith)
  have b := (c.second hx n (1,-t)).2 (by simp [h])
  have aux (n : ℕ) : ∀ v : Vec, ((c.half x)^[n] v).1=0 →
      ((c.half x)^[n] v).2=0 → v.1=0 := by
    induction n with
    | zero => exact fun _ g _ => g
    | succ n ih =>
      intro v g f
      rw [iterate_succ_apply'] at g f
      simp only [half] at g f
      have j : ((c.half x)^[n] v).1=0 := by
        apply (mul_eq_zero.mp (show (1-c.p x*c.q x)*((c.half x)^[n] v).1=0 by
          linear_combination g - c.p x * f)).resolve_left (c.det hx).ne'
      rw [j, mul_zero, add_zero] at f
      exact ih v j f
  exact one_ne_zero (aux n (1,-t) a b)

theorem spectral (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    c.Eigen n u (c.energy x) ↔
      c.z n x = c.level u ∨ c.z n (1-x)*c.level u = 1 := by
  have hs : c.s ≠ 0 := by intro h; simpa [h] using c.hs
  have hd : 0 < u+c.b := add_pos_of_nonneg_of_pos hu c.hb
  have j (v : Vec) : c.b*v.1+u*v.2=0 ↔ pair (c.rot (c.b,-u)) (c.rot v)=0 := by
    rw [show pair (c.rot (c.b,-u)) (c.rot v)=2*c.s*(c.b*v.1+u*v.2) by
      simp only [pair,rot]; ring, mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hs)]
  unfold Eigen
  dsimp only
  rw [j, c.split hx]
  rw [show ∀ v : Vec, pair v v=0 ↔ v.2=0 ∨ v.1=0 by
    intro v
    rw [show pair v v=2*(v.2*v.1) by unfold pair; ring]
    simp]
  rw [c.second hx, c.first hx]
  simp only [rot,level]
  apply or_congr
  · rw [eq_div_iff hd.ne']; constructor <;> intro h <;> linarith
  · rw [← mul_div_assoc,div_eq_iff hd.ne']; constructor <;> intro h <;> linarith

theorem reflect (n : ℕ) (u E : ℝ) : c.Eigen n (-u) (-E) ↔ c.Eigen n u E := by
  let f : Vec → Vec := fun v => (v.1,-v.2)
  have aux : (c.step (-E))^[n] (c.b,- -u) = f ((c.step E)^[n] (c.b,-u)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih]
      simp only [step,f,Prod.mk.injEq]
      constructor <;> ring
  unfold Eigen
  rw [aux]
  simp [f]
end Chain



end

noncomputable section
open Set Function
namespace Chain
variable (c : Chain)
def roots (n : ℕ) (t : ℝ) := {x ∈ Ioo (0:ℝ) 1 | c.z n x = t}
def other (n : ℕ) (t : ℝ) := {x ∈ Ioo (0:ℝ) 1 | c.z n (1-x)*t = 1}

theorem size (n : ℕ) (hn : 0<n) (t : ℝ) :
    (c.roots n t).Finite ∧
    (c.roots n t).ncard = if 0<t ∧ t<c.bound n then 1 else 0 := by
  obtain _|n := n
  · contradiction
  have hm := c.zm n
  split
  · rename_i h
    have ht : t ∈ Ioo (c.z (n+1) 0) (c.z (n+1) 1) := by simp [h.1,h.2]
    obtain ⟨x,hx,he⟩ := intermediate_value_Ioo zero_le_one (c.zc (n+1)) ht
    have e : c.roots (n+1) t = {x} := by
      ext y
      exact ⟨fun h => hm.injOn (Ioo_subset_Icc_self h.1) (Ioo_subset_Icc_self hx)
        (h.2.trans he.symm),fun h => by rw [mem_singleton_iff.mp h]; exact ⟨hx,he⟩⟩
    simp [e]
  · rename_i h
    have e : c.roots (n+1) t = ∅ := by
      ext x
      rw [mem_empty_iff_false,iff_false]
      intro hx
      apply h
      have hi := Ioo_subset_Icc_self hx.1
      rw [← hx.2, ← c.right, ← c.left (n+1)]
      exact ⟨hm (left_mem_Icc.mpr zero_le_one) hi hx.1.1,
        hm hi (right_mem_Icc.mpr zero_le_one) hx.1.2⟩
    simp [e]

theorem sizeOther (n : ℕ) (hn : 0<n) (t : ℝ) :
    (c.other n t).Finite ∧
    (c.other n t).ncard = if 1/c.bound n<t then 1 else 0 := by
  have hb : 0 < c.bound n := div_pos (mul_pos (by exact_mod_cast hn) c.hd) c.ha
  by_cases ht : 0<t
  · have e : c.other n t = (fun x : ℝ => 1-x) '' c.roots n (1/t) := by
      ext x
      constructor
      · intro h
        exact ⟨1-x,⟨rev h.1,(eq_div_iff ht.ne').mpr h.2⟩,sub_sub_cancel _ _⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨rev hy.1,by rw [sub_sub_cancel]; exact (eq_div_iff ht.ne').mp hy.2⟩
    have hi : Injective (fun x : ℝ => 1-x) := fun x y h => sub_right_injective h
    rw [e,ncard_image_of_injective _ hi, (c.size n hn (1/t)).2]
    have h : 1/t < c.bound n ↔ 1/c.bound n < t := by
      rw [div_lt_iff₀ ht, div_lt_iff₀ hb, mul_comm]
    simp only [and_iff_right (div_pos one_pos ht),h]
    exact ⟨(c.size n hn (1/t)).1.image _,trivial⟩
  · have e : c.other n t = ∅ := by
      ext x
      rw [mem_empty_iff_false,iff_false]
      intro h
      have := mul_nonpos_of_nonneg_of_nonpos (c.zp n (flip (Ioo_subset_Icc_self h.1))) (le_of_not_gt ht)
      linarith [h.2]
    rw [e, if_neg (not_lt.mpr ((le_of_not_gt ht).trans (div_pos one_pos hb).le))]
    simp

def states (n : ℕ) (u : ℝ) := {E : ℝ | |E|<c.D ∧ c.Eigen n u E}

theorem nonzero : c.a-c.b ≠ 0 := by
  intro h
  have := c.ds
  rw [h] at this
  nlinarith [c.hd]

theorem gap (x : ℝ) : |c.energy x| < c.D ↔ x ∈ Ioo (0:ℝ) 1 := by
  have h : |c.a-c.b| = c.D := by
    rw [← Real.sqrt_sq_eq_abs, ← c.ds, Real.sqrt_sq c.hd.le]
  rw [energy,abs_mul,h,show c.D*|2*x-1| < c.D ↔ |2*x-1| < 1 by
    constructor
    · intro h; by_contra! g; nlinarith [mul_le_mul_of_nonneg_left g c.hd.le]
    · intro h; nlinarith [mul_lt_mul_of_pos_left h c.hd],abs_lt,mem_Ioo]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem countPos (n : ℕ) (hn : 0<n) (u : ℝ) (hu : 0≤u) :
    (c.states n u).Finite ∧ (c.states n u).ncard =
    (if 0<c.level u ∧ c.level u<c.bound n then 1 else 0) +
    (if 1/c.bound n<c.level u then 1 else 0) := by
  let t := c.level u
  have e : c.states n u = c.energy '' (c.roots n t ∪ c.other n t) := by
    ext E
    constructor
    · intro h
      let x := (E/(c.a-c.b)+1)/2
      have he : c.energy x=E := by unfold energy x; field_simp [c.nonzero]; ring
      have hx := (c.gap x).mp (by rw [he]; exact h.1)
      refine ⟨x,?_,he⟩
      rcases (c.spectral (Ioo_subset_Icc_self hx) n hu).mp (by rw [he]; exact h.2) with k|k
      · exact Or.inl ⟨hx,k⟩
      · exact Or.inr ⟨hx,k⟩
    · rintro ⟨x,hx,rfl⟩
      have h : x ∈ Ioo (0:ℝ) 1 := hx.elim (fun k => k.1) (fun k => k.1)
      exact ⟨(c.gap x).mpr h, (c.spectral (Ioo_subset_Icc_self h) n hu).mpr
        (hx.imp (fun k => k.2) (fun k => k.2))⟩
  have hi : Injective c.energy := by
    intro x y h
    have := mul_left_cancel₀ c.nonzero h
    linarith
  have hd : Disjoint (c.roots n t) (c.other n t) :=
    disjoint_left.mpr fun _ h k => c.noBoth (Ioo_subset_Icc_self h.1) n t h.2 k.2
  obtain ⟨f,r⟩ := c.size n hn t
  obtain ⟨g,s⟩ := c.sizeOther n hn t
  rw [e,ncard_image_of_injective _ hi,ncard_union_eq hd f g,r,s]
  exact ⟨(f.union g).image _,rfl⟩

theorem count (n : ℕ) (hn : 0<n) (u : ℝ) :
    (c.states n u).Finite ∧ (c.states n u).ncard =
    (if 0<c.level |u| ∧ c.level |u|<c.bound n then 1 else 0) +
    (if 1/c.bound n<c.level |u| then 1 else 0) := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]; exact c.countPos n hn u h
  have e : c.states n u = Neg.neg '' c.states n (-u) := by
    ext E
    constructor
    · rintro ⟨a,b⟩
      exact ⟨-E,⟨by simpa using a,(c.reflect n u E).mpr b⟩,neg_neg E⟩
    · rintro ⟨y,⟨a,b⟩,rfl⟩
      exact ⟨by simpa using a,by simpa using (c.reflect n (-u) y).mpr b⟩
  rw [e,ncard_image_of_injective _ neg_injective,abs_of_nonpos h]
  obtain ⟨f,g⟩ := c.countPos n hn (-u) (neg_nonneg.mpr h)
  exact ⟨f.image _,g⟩
end Chain
end

noncomputable section
open Set Filter Topology
namespace Chain
variable (c : Chain)
@[simp] theorem ql : c.q 0 = 0 := by simp [q]
@[simp] theorem qr : c.q 1 = c.D/c.a := by simp [q,den]
@[simp] theorem pl : c.p 0 = c.D/c.a := by simp [p]
@[simp] theorem pr : c.p 1 = 0 := by simp [p]

theorem qd {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt c.q (c.D*c.b/(c.den x)^2) x := by
  have f : HasDerivAt c.den (c.a-c.b) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (c.a-c.b)).const_add c.b)
  have g : HasDerivAt (fun y => c.D*y) c.D x := by
    simpa using (hasDerivAt_id' x).const_mul c.D
  convert g.div f (c.den_pos hx).ne' using 1
  unfold den
  ring

theorem pd {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt c.p (-(c.D*c.b/(c.den (1-x))^2)) x := by
  simpa [p, Function.comp_def] using
    (c.qd (flip hx)).comp x ((hasDerivAt_id' x).const_sub (1:ℝ))

def A (n : ℕ) := n*c.D/c.b
def B (n : ℕ) := c.b/(c.D*n)+c.D*((n:ℝ)^2-1)/(3*c.b*n)
def slopeR (n : ℕ) :=
  (n:ℝ)*(c.D*c.b/c.a^2) + n*((n:ℝ)^2-1)/3*(c.D*c.b/c.b^2)*(c.D/c.a)^2

theorem leftD (n : ℕ) : HasDerivAt (c.z n) (c.A n) 0 := by
  induction n with
  | zero =>
    simpa [A,show c.z 0 = fun _ => 0 by funext; rw [z]] using
      (hasDerivAt_const (0:ℝ) (0:ℝ))
  | succ n ih =>
    have h := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
    rw [show c.z (n+1) = fun x => (c.q x+c.z n x)/(1+c.p x*c.z n x) by funext; rw [z]]
    convert ((c.qd h).add ih).div (((c.pd h).mul ih).const_add 1) (c.zd n h).ne' using 1
    simp [den,A]
    field_simp [c.hb.ne']
    ring

theorem rightD (n : ℕ) : HasDerivAt (c.z n) (c.slopeR n) 1 := by
  induction n with
  | zero =>
    simpa [slopeR,show c.z 0 = fun _ => 0 by funext; rw [z]] using
      (hasDerivAt_const (1:ℝ) (0:ℝ))
  | succ n ih =>
    have h := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
    rw [show c.z (n+1) = fun x => (c.q x+c.z n x)/(1+c.p x*c.z n x) by funext; rw [z]]
    convert ((c.qd h).add ih).div (((c.pd h).mul ih).const_add 1) (c.zd n h).ne' using 1
    simp [den,slopeR,bound]
    ring

def upper (n : ℕ) (x : ℝ) := 1/c.z n (1-x)
theorem upperD (n : ℕ) (hn : 0<n) : HasDerivAt (c.upper n) (c.B n) 0 := by
  have h : HasDerivAt (fun x => c.z n (1-x)) (-c.slopeR n) 0 := by
    have d : HasDerivAt (c.z n) (c.slopeR n) (1-0) := by simpa using c.rightD n
    simpa [Function.comp_def] using d.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub (1:ℝ))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < c.bound n := div_pos (mul_pos hn' c.hd) c.ha
  unfold upper
  simp only [one_div]
  convert h.inv (by simpa using hh.ne') using 1
  simp only [sub_zero,right,neg_neg]
  rw [eq_div_iff (pow_ne_zero 2 hh.ne')]
  unfold B slopeR bound
  rw [add_mul]
  congr 1 <;> field_simp [hn'.ne',c.ha.ne',c.hb.ne',c.hd.ne'] <;> ring

def wave (y : ℝ) := Real.log ((1+y)/(1-y))
theorem waveD : HasDerivAt wave 2 0 := by
  have i := hasDerivAt_id' (0:ℝ)
  convert (((i.const_add 1).div (i.const_sub 1) (by norm_num)).log (by norm_num)) using 1
  norm_num
end Chain
end

noncomputable section
open Set Filter Topology
namespace Chain
variable (c : Chain)
def h (x : ℝ) := Real.sqrt (c.p x*c.q x)
def k (x : ℝ) := wave (c.h x)
def xi (x : ℝ) := 1/c.k x
def bulk (x : ℝ) := c.h x/c.p x

theorem hpos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < c.h x :=
  Real.sqrt_pos.2 (mul_pos (c.qpos (rev hx)) (c.qpos hx))

theorem hsq {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : c.h x ^ 2 = c.p x*c.q x :=
  Real.sq_sqrt (mul_pos (c.qpos (rev hx)) (c.qpos hx)).le

theorem hlt {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : c.h x < 1 := by
  nlinarith [c.hsq hx, c.det (Ioo_subset_Icc_self hx)]

theorem kpos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < c.k x := by
  apply Real.log_pos
  rw [lt_div_iff₀ (sub_pos.mpr (c.hlt hx))]
  linarith [c.hpos hx]

theorem small : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

theorem plim : Tendsto c.p (𝓝[>] 0) (𝓝 (c.D/c.a)) := by
  simpa [ContinuousWithinAt] using (c.pd (left_mem_Icc.mpr zero_le_one)).continuousAt.continuousWithinAt
    (s := Ioi 0)

theorem hlim : Tendsto c.h (𝓝[>] 0) (𝓝[>] 0) := by
  have hq : Tendsto c.q (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (c.qd (left_mem_Icc.mpr zero_le_one)).continuousAt.continuousWithinAt
      (s := Ioi 0)
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa [h] using (c.plim.mul hq).sqrt, small.mono fun _ hx => c.hpos hx⟩

theorem ratio {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun x => (f x-f 0)/x) (𝓝[>] 0) (𝓝 d) := by
  simpa only [zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using hf.tendsto_slope_zero_right

theorem klim : Tendsto (fun x => c.k x/c.h x) (𝓝[>] 0) (𝓝 2) := by
  have hh : wave 0=0 := by simp [wave]
  simpa only [hh,sub_zero,Function.comp_def,k] using (ratio waveD).comp c.hlim

def K2 := (2:ℝ)^2 * (c.D/c.a*(c.D/c.b))
theorem Kpos : 0 < c.K2 := by
  have := c.ha
  have := c.hb
  have := c.hd
  unfold K2
  positivity

theorem k2lim : Tendsto (fun x => c.k x ^ 2 / x) (𝓝[>] 0) (𝓝 c.K2) := by
  have hq : Tendsto (fun x => c.q x/x) (𝓝[>] 0) (𝓝 (c.D/c.b)) := by
    have d : HasDerivAt c.q (c.D/c.b) 0 := by
      convert c.qd (left_mem_Icc.mpr zero_le_one) using 1
      simp [den]
      field_simp [c.hb.ne']
      ring
    simpa using ratio d
  apply ((c.klim.pow 2).mul (c.plim.mul hq)).congr'
  filter_upwards [small] with x hx
  rw [← mul_div_assoc, ← c.hsq hx]
  field_simp [(c.hpos hx).ne']

theorem lengthD {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun x => c.xi x ^ 2 * (f x-f 0)) (𝓝[>] 0) (𝓝 (d/c.K2)) := by
  apply ((ratio hf).div c.k2lim c.Kpos.ne').congr'
  filter_upwards [small] with x hx
  dsimp [xi]
  field_simp [hx.1.ne',(c.kpos hx).ne']

theorem finiteLengths (n : ℕ) (hn : 0<n) :
    Tendsto (fun x => c.xi x ^ 2 * c.z n x) (𝓝[>] 0) (𝓝 (c.A n/c.K2)) ∧
    Tendsto (fun x => c.xi x ^ 2 * (c.upper n x-1/c.bound n)) (𝓝[>] 0) (𝓝 (c.B n/c.K2)) := by
  constructor
  · simpa using c.lengthD (c.leftD n)
  · simpa [upper] using c.lengthD (c.upperD n hn)

theorem bulkLength : Tendsto (fun x => c.xi x*c.bulk x) (𝓝[>] 0) (𝓝 (c.a/(2*c.D))) := by
  have hh := mul_pos (show (0:ℝ)<2 by norm_num) (div_pos c.hd c.ha)
  rw [show c.a/(2*c.D) = (2*(c.D/c.a))⁻¹ by field_simp [c.hd.ne',c.ha.ne']]
  apply (c.klim.mul c.plim).inv₀ hh.ne' |>.congr'
  filter_upwards [small] with x hx
  have hp : 0 < c.p x := c.qpos (rev hx)
  dsimp [xi,bulk]
  field_simp [hp.ne',(c.hpos hx).ne',(c.kpos hx).ne']
end Chain
end
noncomputable section
open Set Filter Topology
namespace Chain
variable (c : Chain) {x : ℝ}

def shape (r : ℝ) := (Real.exp r - 1)/(Real.exp r + 1)

theorem shapePos {r : ℝ} (hr : 0 < r) : 0 < shape r :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)) (by positivity)

theorem shapeCont (r : ℝ) : ContinuousAt shape r := by
  unfold shape
  exact (Real.continuous_exp.continuousAt.sub continuousAt_const).div
    (Real.continuous_exp.continuousAt.add continuousAt_const) (by positivity)

theorem shapeAdd (r t : ℝ) :
    shape (r+t) * (1 + shape r * shape t) = shape r + shape t := by
  unfold shape
  rw [Real.exp_add]
  have a : 0 < Real.exp r * Real.exp t + 1 := by positivity
  have b : 0 < Real.exp r + 1 := by positivity
  have d : 0 < Real.exp t + 1 := by positivity
  field_simp
  ring

theorem shapeK (hx : x ∈ Ioo (0:ℝ) 1) : shape (c.k x) = c.h x := by
  have a := sub_pos.mpr (c.hlt hx)
  have b := add_pos one_pos (c.hpos hx)
  rw [shape,k,wave,Real.exp_log (div_pos b a)]
  apply (div_eq_iff (add_pos (div_pos b a) one_pos).ne').mpr
  field_simp
  ring

theorem closedZ (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    c.z n x = c.bulk x * shape (n*c.k x) := by
  have hp : 0 < c.p x := c.qpos (rev hx)
  have e : c.p x*c.bulk x = c.h x := by unfold bulk; field_simp
  have f : c.bulk x*c.h x = c.q x := by
    unfold bulk
    rw [div_mul_eq_mul_div,← sq,c.hsq hx,mul_div_cancel_left₀ _ hp.ne']
  induction n with
  | zero => simp [z,shape]
  | succ n ih =>
    have g := shapeAdd (n*c.k x) (c.k x)
    rw [c.shapeK hx] at g
    rw [z, div_eq_iff (c.zd n (Ioo_subset_Icc_self hx)).ne', ih, Nat.cast_succ,add_mul,one_mul,
        ← mul_assoc (c.p x), e, mul_comm (c.h x), mul_assoc (c.bulk x) (shape _), g, mul_add, f,
        add_comm]

theorem symmetry (x : ℝ) : c.h (1-x) = c.h x := by
  simp [h,p,mul_comm]

theorem closedUpper (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    c.upper n x = c.bulk x / shape (n*c.k x) := by
  have hp : 0 < c.p x := c.qpos (rev hx)
  have hq := c.qpos hx
  have hh := c.hpos hx
  rw [upper,c.closedZ (rev hx),bulk,bulk,k,k,c.symmetry,show c.p (1-x)=c.q x by simp [p]]
  rw [show ∀ a b : ℝ, 1/(a*b)=(1/a)/b by intros; simp [div_eq_mul_inv,mul_comm], one_div, inv_div]
  congr 1
  rw [div_eq_div_iff hh.ne' hp.ne', ← sq,c.hsq hx,mul_comm]

-- The cell matrix in rotated coordinates has the two reciprocal
-- multipliers. The negative slope is the decaying direction.
theorem modes (hx : x ∈ Ioo (0:ℝ) 1) :
    c.half x (1,-c.bulk x) = (1-c.h x) • ((1,-c.bulk x) : Vec) ∧
    c.half x (1,c.bulk x) = (1+c.h x) • ((1,c.bulk x) : Vec) ∧
    (1-c.h x)^2/(1-c.p x*c.q x) = Real.exp (-c.k x) ∧
    (1+c.h x)^2/(1-c.p x*c.q x) = Real.exp (c.k x) := by
  have hp : 0 < c.p x := c.qpos (rev hx)
  have a := sub_pos.mpr (c.hlt hx)
  have b := add_pos one_pos (c.hpos hx)
  have e : c.p x*c.bulk x = c.h x := by unfold bulk; field_simp
  have f : c.bulk x*c.h x = c.q x := by
    unfold bulk
    rw [div_mul_eq_mul_div,← sq,c.hsq hx,mul_div_cancel_left₀ _ hp.ne']
  have m : Real.exp (c.k x) = (1+c.h x)/(1-c.h x) := Real.exp_log (div_pos b a)
  have d : 1-c.p x*c.q x=(1-c.h x)*(1+c.h x) := by rw [← c.hsq hx];ring
  rw [Real.exp_neg,m,d]
  refine ⟨?_,?_,?_,?_⟩
  · apply Prod.ext <;> simp only [half,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  · apply Prod.ext <;> simp only [half,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
  · rw [inv_div];field_simp;ring
  · field_simp;ring

theorem window {X : ℕ → ℝ} {r : ℝ}
    (hx : Tendsto X atTop (𝓝[>] 0)) (hr : 0 < r)
    (hk : Tendsto (fun n : ℕ => (n:ℝ)*c.k (X n)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => (n:ℝ)*c.z n (X n)) atTop (𝓝 (r*(c.a/(2*c.D))*shape r)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*c.upper n (X n)) atTop (𝓝 (r*(c.a/(2*c.D))/shape r)) := by
  have hs := (shapeCont r).tendsto.comp hk
  have hb := hk.mul (c.bulkLength.comp hx)
  constructor
  · apply (hb.mul hs).congr'
    filter_upwards [hx.eventually small] with n h
    simp only [Function.comp_apply,c.closedZ h,xi]
    rw [show (n:ℝ)*c.k (X n)*(1/c.k (X n)*c.bulk (X n)) = n*c.bulk (X n) by
      field_simp [(c.kpos h).ne']; ring]
    ring
  · apply (hb.div hs (shapePos hr).ne').congr'
    filter_upwards [hx.eventually small] with n h
    simp only [Pi.div_apply,Function.comp_apply,c.closedUpper h,xi]
    rw [show (n:ℝ)*c.k (X n)*(1/c.k (X n)*c.bulk (X n)) = n*c.bulk (X n) by
      field_simp [(c.kpos h).ne']; ring]
    ring
end Chain
end


noncomputable section
open Set Filter Topology
namespace Chain
variable (c : Chain)

theorem tune {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    c.level u - c.level v = 2*c.s*c.b*(u-v)/((u+c.b)*(v+c.b)) := by
  have a := add_pos_of_nonneg_of_pos hu c.hb
  have b := add_pos_of_nonneg_of_pos hv c.hb
  unfold level
  field_simp
  ring

theorem tuneD {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt c.level (2*c.s*c.b/(v+c.b)^2) v ∧ 2*c.s*c.b/(v+c.b)^2 ≠ 0 := by
  have a := add_pos_of_nonneg_of_pos hv c.hb
  have hs : c.s ≠ 0 := by intro h; simpa [h] using c.hs
  constructor
  · convert (((hasDerivAt_id' v).sub_const c.b).const_mul c.s).div
      ((hasDerivAt_id' v).add_const c.b) a.ne' using 1
    ring
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) c.hb.ne') (pow_ne_zero _ a.ne')

theorem parameters (a b : ℝ) (ha : 0<a) (hb : 0<b) (h : a≠b) :
    ∃ c : Chain, c.a=a ∧ c.b=b ∧ c.D=|a-b| := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨⟨a,b,b-a,-1,ha,hb,sub_pos.mpr h,by norm_num,by ring⟩,rfl,rfl,
      by dsimp;rw [abs_of_neg (sub_neg.mpr h)];ring⟩
  · exact ⟨⟨a,b,a-b,1,ha,hb,sub_pos.mpr h,by norm_num,by ring⟩,rfl,rfl,
      (abs_of_pos (sub_pos.mpr h)).symm⟩

theorem emptyUniform (a : ℝ) : {E : ℝ | |E| < |a-a|} = ∅ := by
  ext E
  simp [not_lt.mpr (abs_nonneg E)]
end Chain
end

noncomputable section
open Function Set
namespace Chain
variable (c : Chain)

-- Coordinates at cut j are A_j and B_{j-1} in the staggered gauge.
-- The first and last equations specify the ghost sites.
def SiteState (n : ℕ) (u E : ℝ) : Prop :=
  ∃ v : ℕ → Vec,
    c.b*(v 0).2 + u*(v 0).1 = 0 ∧
    c.b*(v n).1 + u*(v n).2 = 0 ∧
    (∀ j < n, c.a*(v (j+1)).2 = E*(v j).1 + c.b*(v j).2 ∧
      c.b*(v (j+1)).1 = c.a*(v j).1 - E*(v (j+1)).2) ∧
    ∃ j < n, (v j).1 ≠ 0 ∨ (v (j+1)).2 ≠ 0

theorem site_iff (n : ℕ) (hn : 0<n) (u E : ℝ) :
    c.SiteState n u E ↔ c.Eigen n u E := by
  constructor
  · rintro ⟨v,h0,hend,he,j,hj,hne⟩
    let r := (v 0).1/c.b
    have init : v 0 = r • ((c.b,-u) : Vec) := by
      apply Prod.ext
      · simp only [Prod.smul_fst,smul_eq_mul,r]
        field_simp [c.hb.ne']
      · simp only [Prod.smul_snd,smul_eq_mul,r]
        field_simp [c.hb.ne']
        linarith
    have hom (w : Vec) : c.step E (r • w) = r • c.step E w := by
      apply Prod.ext <;> simp only [step,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    have path (i : ℕ) (hi : i≤n) : v i = r • ((c.step E)^[i] (c.b,-u)) := by
      induction i with
      | zero => exact init
      | succ i ih =>
        rw [← (c.step_iff _ _ _).mpr (he i hi), ih (Nat.le_of_succ_le hi), hom, iterate_succ_apply']
    have hr : r≠0 := by
      intro h
      rw [path j hj.le,path (j+1) hj,h] at hne
      simp at hne
    rw [path n le_rfl] at hend
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hend
    unfold Eigen
    dsimp only
    apply (mul_eq_zero.mp ?_).resolve_left hr
    linarith
  · intro h
    refine ⟨fun i => (c.step E)^[i] (c.b,-u),?_,h,?_,0,hn,Or.inl c.hb.ne'⟩
    · simp;ring
    · intro j _
      exact (c.step_iff _ _ _).mp (iterate_succ_apply' (c.step E) j (c.b,-u)).symm

theorem siteCount (n : ℕ) (hn : 0<n) (u : ℝ) :
    let S := {E : ℝ | |E|<c.D ∧ c.SiteState n u E}
    S.Finite ∧ S.ncard =
      (if 0<c.level |u| ∧ c.level |u|<c.bound n then 1 else 0) +
      (if 1/c.bound n<c.level |u| then 1 else 0) := by
  simp only [c.site_iff n hn]
  exact c.count n hn u
end Chain
end
#print axioms Chain.parameters
#print axioms Chain.emptyUniform
#print axioms Chain.site_iff
#print axioms Chain.spectral
#print axioms Chain.reflect
#print axioms Chain.noBoth
#print axioms Chain.siteCount
#print axioms Chain.modes
#print axioms Chain.closedZ
#print axioms Chain.closedUpper
#print axioms Chain.finiteLengths
#print axioms Chain.bulkLength
#print axioms Chain.window
#print axioms Chain.tune
#print axioms Chain.tuneD


