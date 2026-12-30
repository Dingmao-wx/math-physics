import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace Lattice
open Filter Topology
def U (q : ℝ) := q + 1/q
def Tail (q : ℝ) (f : ℕ → ℝ) : Prop :=
  (∀ n, f (n+2) = U q * f (n+1) - f n) ∧ ∃ C : ℝ, ∀ n, |f n| ≤ C

lemma noGrowth {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : Tail q f) :
    f 1 ≤ (1/q)*f 0 := by
  by_contra! h
  let d := f 1 - (1/q)*f 0
  have hd : 0 < d := sub_pos.mpr h
  obtain ⟨recf, C, b⟩ := hf
  have hp : 0 < q := by linarith
  have eqn (n : ℕ) : f (n+1) - (1/q)*f n = q^n * d := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [pow_succ, mul_right_comm, ← ih, recf n]
      unfold U
      field_simp
      ring
  rcases hq.eq_or_lt with e|e
  · subst q
    have a (n : ℕ) : f n = f 0 + n*d := by
      induction n with
      | zero => simp
      | succ n ih =>
        have t := eqn n
        simp only [one_pow, one_div, inv_one, one_mul] at t
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((C - f 0)/d)
    linarith [(div_lt_iff₀ hd).mp hn, (le_abs_self _).trans (b n), a n]
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C+(1/q)*C)/d) e
    have l := neg_le_abs (f n) |>.trans (b n)
    have t := mul_le_mul_of_nonneg_left l (show 0 ≤ 1/q by positivity)
    linarith [(div_lt_iff₀ hd).mp hn, eqn n, (le_abs_self _).trans (b (n+1))]

lemma first {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : Tail q f) :
    f 1 = (1/q)*f 0 := by
  have hn : Tail q (fun n => -f n) := by
    obtain ⟨r,C,b⟩ := hf
    exact ⟨fun n => by dsimp; rw [r n]; ring, C, fun n => by simpa using b n⟩
  have a := noGrowth hq hn
  linarith [noGrowth hq hf]

lemma geometric {q : ℝ} (hq : 1 ≤ q) (c : ℝ) :
    Tail q (fun n => (1/q)^n * c) := by
  have hp : 0 < q := by linarith
  refine ⟨fun n => ?_, |c|, fun n => ?_⟩
  · simp only [pow_succ, U]
    field_simp
    ring
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ (1/q)^n by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg c)
      (pow_le_one₀ (by positivity) ((div_le_iff₀ hp).mpr (by linarith)))

lemma form {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : Tail q f) :
    f = fun n => (1/q)^n * f 0 := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using first hq hf
  | more n ih j =>
    rw [hf.1 n, j, ih]
    exact ((geometric hq (f 0)).1 n).symm

def Sq (f : ℕ → ℝ) := Summable (fun n => f n ^ 2)
lemma sqGeom {q : ℝ} (hq : 1 < q) (c : ℝ) :
    Sq (fun n => (1/q)^n * c) := by
  have hp : 0 < q := by linarith
  have hl : 1/q < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have t := summable_geometric_of_lt_one (show 0 ≤ (1/q)^2 by positivity)
    (pow_lt_one₀ (show 0 ≤ 1/q by positivity) hl (by decide : 2 ≠ 0))
  unfold Sq
  simp only [mul_pow, ← pow_mul, Nat.mul_comm _ 2]
  simpa only [← pow_mul] using t.mul_right (c^2)

-- Staggered coordinates. f n, g n are the values at -(n+1), n+1.
def State (q l b r : ℝ) : Prop :=
  ∃ (f g : ℕ → ℝ) (w : ℝ), Tail q f ∧ Tail q g ∧
    (f ≠ 0 ∨ g ≠ 0 ∨ w ≠ 0) ∧
    (U q + l)*f 0 = w + f 1 ∧ (U q + r)*g 0 = w + g 1 ∧
    (U q + b)*w = f 0 + g 0 ∧
    (if q = 1 then ¬ (Sq f ∧ Sq g) else Sq f ∧ Sq g)

theorem matching {q : ℝ} (hq : 1 ≤ q) (l b r : ℝ) :
    State q l b r ↔ (q+l)*(q+r)*(U q+b) = (q+l)+(q+r) := by
  constructor
  · rintro ⟨f,g,w,hf,hg,nz,L,R,B,_⟩
    rw [first hq hf] at L
    rw [first hq hg] at R
    unfold U at L R
    have lf : (q+l)*f 0 = w := by linarith
    have rg : (q+r)*g 0 = w := by linarith
    have ne : f 0 ≠ 0 := by
      intro e
      have ew : w = 0 := by rw [e,mul_zero] at lf; exact lf.symm
      have eg : g 0 = 0 := by rw [ew,e] at B; simpa using B.symm
      have zf := form hq hf
      have zg := form hq hg
      rw [e] at zf
      rw [eg] at zg
      simp [ew, zf, zg, show (fun _ : ℕ => (0:ℝ)) = 0 from rfl] at nz
    apply mul_right_cancel₀ ne
    linear_combination ((q+r)*(U q+b)-1)*lf + (q+r)*B + rg
  · intro e
    let w := q+l
    let k := (U q+b)*w-1
    refine ⟨_,_,w,geometric hq 1, geometric hq k, Or.inl ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      simpa using congrFun z 0
    · simp [w,U]
      ring
    · simp only [pow_zero, one_mul, pow_one]
      have t : (q+r)*k = w := by unfold k w; linear_combination e
      unfold U
      linear_combination t
    · simp [k]
    · split
      next he =>
        subst q
        intro a
        have z := a.1.tendsto_atTop_zero
        simp at z
      next he => exact ⟨sqGeom (lt_of_le_of_ne hq (Ne.symm he)) _,
                         sqGeom (lt_of_le_of_ne hq (Ne.symm he)) _⟩

def Pair (q r h a b : ℝ) :=
  State q (a+h) b (a-h) ∧ State r (-(a+h)) (-b) (-(a-h))

theorem parity {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    State q a b a ↔ q+a = 0 ∨ (q+a)*(U q+b) = 2 := by
  rw [matching hq, ← sub_eq_zero, show (q+a)*(q+a)*(U q+b)-((q+a)+(q+a)) =
      (q+a)*((q+a)*(U q+b)-2) by ring, mul_eq_zero, sub_eq_zero]

theorem simultaneous (a b : ℝ) : Pair 1 1 0 a b ↔
    (a=0 ∧ b=0) ∨ (a= -1 ∧ b=1) ∨ (a=1 ∧ b= -1) := by
  simp only [Pair, add_zero, sub_zero, parity (le_refl _), U]
  norm_num
  constructor
  · rintro ⟨h|h,k|k⟩
    · linarith
    · right; left; exact ⟨by linarith, by nlinarith [congrArg (· * b) h]⟩
    · right; right; exact ⟨by linarith, by nlinarith [congrArg (· * b) k]⟩
    · have t : b = -2*a := by linarith
      rw [t] at h
      have z : a = 0 := by nlinarith [sq_nonneg a]
      exact Or.inl ⟨z, by rw [t,z]; ring⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
def M (q r : ℝ) := (q+r)/2
def K (q r : ℝ) := 2*(q+r)/(U q+U r)
def F (m k H t : ℝ) := t^2 - k*t - (4*m^2-2*k)*H
def T (m H z : ℝ) := m^2+H-z^2
def Works (m k H z : ℝ) := F m k H (T m H z) = 0 ∧ ¬(z=0 ∧ H=m^2)

lemma bounds {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    0 < M q r ∧ 0 < K q r ∧ K q r ≤ (M q r)^2 := by
  have pq : 0 < q := by linarith
  have pr : 0 < r := by linarith
  unfold M K U
  refine ⟨by positivity, by positivity, ?_⟩
  have a : 1 ≤ q*r := one_le_mul_of_one_le_of_one_le hq hr
  have e : 2*(q+r)/(q+1/q+(r+1/r)) = 2*(q*r)/(q*r+1) := by
    field_simp
    ring
  rw [e]
  apply le_trans (b := q*r)
  · rw [div_le_iff₀ (by positivity : 0 < q*r+1)]
    nlinarith [mul_nonneg (show 0 ≤ q*r by positivity) (sub_nonneg.mpr a)]
  · nlinarith [sq_nonneg (q-r)]

def Center (P Q u v A B : ℝ) := if P = 0 then B - 2*v/Q else 2*u/P - A

lemma eliminate (P Q u v A B b : ℝ) (hp : 0 < u+v) :
    (P*(A+b) = 2*u ∧ Q*(B-b) = 2*v) ↔
      (((A+B)*P*Q = 2*(u*Q+v*P) ∧ ¬ (P=0 ∧ Q=0)) ∧
       b = Center P Q u v A B) := by
  unfold Center
  constructor
  · rintro ⟨a,c⟩
    have nz : ¬(P=0 ∧ Q=0) := by
      rintro ⟨rfl,rfl⟩
      linarith
    refine ⟨⟨by linear_combination Q*a + P*c, nz⟩, ?_⟩
    split
    next e =>
      have t : Q ≠ 0 := fun f => nz ⟨e,f⟩
      field_simp
      linarith
    next e =>
      field_simp
      linarith
  · rintro ⟨⟨eq,nz⟩,rfl⟩
    split
    next e =>
      have t : Q ≠ 0 := fun f => nz ⟨e,f⟩
      have z : u=0 := by
        apply mul_right_cancel₀ t
        rw [e] at eq
        linarith
      rw [e,z]
      constructor
      · ring
      · field_simp
    next e =>
      constructor
      · field_simp
        ring
      · apply mul_right_cancel₀ e
        field_simp
        linarith

def recover (q r h a : ℝ) := Center ((q+a)^2-h^2) ((r-a)^2-h^2)
  (q+a) (r-a) (U q) (U r)

lemma nullPair {u v H : ℝ} (hu : 0 < u+v) :
    (u^2-H=0 ∧ v^2-H=0) ↔ ((u-v)/2=0 ∧ H=((u+v)/2)^2) := by
  constructor
  · rintro ⟨e,f⟩
    have t : u=v := by apply mul_right_cancel₀ hu.ne'; linarith
    rw [t]
    exact ⟨by ring, by linarith⟩
  · rintro ⟨e,f⟩
    have t : u=v := by linarith
    rw [t] at f ⊢
    constructor <;> linarith

lemma identity (u v H S k : ℝ) (hk : k*S = 2*(u+v)) :
    S*F ((u+v)/2) k H (T ((u+v)/2) H ((u-v)/2)) =
      S*(u^2-H)*(v^2-H) - 2*(u*(v^2-H)+v*(u^2-H)) := by
  unfold F T
  linear_combination (H-u*v)*hk

theorem inverse {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h a b : ℝ) :
    Pair q r h a b ↔ Works (M q r) (K q r) (h^2) (a+(q-r)/2) ∧ b = recover q r h a := by
  have hp : 0 < q+a+(r-a) := by linarith
  have pq : 0 < q := by linarith
  have pr : 0 < r := by linarith
  have hs : 0 < U q + U r := by unfold U; positivity
  have hk : K q r * (U q+U r) = 2*(q+a+(r-a)) := by
    unfold K
    rw [div_mul_cancel₀ _ hs.ne']
    ring
  have iden := identity (q+a) (r-a) (h^2) _ _ hk
  have nu := nullPair (H:=h^2) hp
  have em : (q+a+(r-a))/2 = M q r := by unfold M; ring
  have ez : (q+a-(r-a))/2 = a+(q-r)/2 := by ring
  rw [em,ez] at iden nu
  unfold Pair Works recover
  rw [matching hq, matching hr,
    show (q+(a+h))*(q+(a-h)) = (q+a)^2-h^2 by ring,
    show (r+ -(a+h))*(r+ -(a-h)) = (r-a)^2-h^2 by ring,
    show q+(a+h)+(q+(a-h))=2*(q+a) by ring,
    show r+ -(a+h)+(r+ -(a-h))=2*(r-a) by ring, ← sub_eq_add_neg (U r) b,
    eliminate _ _ _ _ _ _ _ hp, nu, ← sub_eq_zero, ← iden,
    mul_eq_zero, or_iff_right hs.ne']

def disc (m k H : ℝ) := k^2+4*(4*m^2-2*k)*H
def small (m k H : ℝ) := (k-Real.sqrt (disc m k H))/2
def large (m k H : ℝ) := (k+Real.sqrt (disc m k H))/2
def outer (m k H : ℝ) := m^2+H-small m k H
def inner (m k H : ℝ) := m^2+H-large m k H

lemma roots {m k H : ℝ} (_hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m^2) (hh : 0 ≤ H) :
    0 < outer m k H ∧ inner m k H < outer m k H ∧
    outer m k H * inner m k H = (m^2-H)*(m^2-H-k) ∧
    ∀ z, F m k H (T m H z) = (z^2-outer m k H)*(z^2-inner m k H) := by
  have hd : 0 ≤ disc m k H := by
    unfold disc
    have ht : 0 < 4*m^2-2*k := by linarith
    positivity
  have hs := Real.sq_sqrt hd
  have hl : k ≤ Real.sqrt (disc m k H) := by
    have e : k^2 ≤ disc m k H := by
      unfold disc
      have ht : 0 < 4*m^2-2*k := by linarith
      exact le_add_of_nonneg_right (by positivity)
    nlinarith [Real.sqrt_nonneg (disc m k H)]
  unfold outer inner large small F T
  refine ⟨by linarith, by linarith, ?_, fun z => ?_⟩
  · unfold disc at *
    linear_combination -hs/4
  · unfold disc at *
    linear_combination hs/4

lemma twoSigns {z t : ℝ} (ht : 0 ≤ t) :
    z^2=t ↔ z=Real.sqrt t ∨ z= -Real.sqrt t := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt ht]

def choices (d x y m k H : ℝ) : Finset ℝ :=
  {d+Real.sqrt x, d-Real.sqrt x} ∪
    (if H < m^2-k ∨ m^2 < H then {d+Real.sqrt y, d-Real.sqrt y}
     else if H = m^2-k then {d} else ∅)

def count (m k H : ℝ) : ℕ :=
  if H < m^2-k ∨ m^2 < H then 4 else if H = m^2-k then 3 else 2

lemma classify {m k H : ℝ} (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m^2) (hh : 0 ≤ H)
    (d a : ℝ) :
    Works m k H (a-d) ↔ a ∈ choices d (outer m k H) (inner m k H) m k H := by
  obtain ⟨hx,_,e,f⟩ := roots hm hk hkm hh
  have shift (t : ℝ) (ht : 0 ≤ t) :
      (a-d)^2=t ↔ a=d+Real.sqrt t ∨ a=d-Real.sqrt t := by
    rw [twoSigns ht]
    constructor <;> rintro (h|h) <;> [left;right;left;right] <;> linarith
  have exc : (a-d)^2=outer m k H → ¬(a-d=0 ∧ H=m^2) := by
    rintro t ⟨h,_⟩
    rw [h] at t
    linarith
  unfold Works choices
  rw [f, mul_eq_zero, sub_eq_zero, sub_eq_zero, or_and_right,
    and_iff_left_of_imp exc, shift _ hx.le, Finset.mem_union]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply or_congr Iff.rfl
  split
  next h =>
    have hy : 0 < inner m k H := by
      apply pos_of_mul_pos_right _ hx.le
      rw [e]
      rcases h with h|h
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [and_iff_left_of_imp (by
      rintro t ⟨h0,_⟩
      rw [h0] at t
      linarith), shift _ hy.le]
    simp
  next h =>
    push_neg at h
    split
    next eq =>
      have z : inner m k H = 0 := by
        apply mul_left_cancel₀ hx.ne'
        rw [e, mul_zero, eq]
        ring
      rw [z, Finset.mem_singleton]
      constructor
      · rintro ⟨t,_⟩
        nlinarith [sq_eq_zero_iff.mp t]
      · rintro rfl
        exact ⟨by ring, fun p => by linarith [p.2]⟩
    next ne =>
      rw [show (a ∈ (∅ : Finset ℝ)) ↔ False by simp, iff_false]
      rintro ⟨t,n⟩
      have lt : m^2-k < H := lt_of_le_of_ne h.1 (Ne.symm ne)
      rcases h.2.eq_or_lt with eq|lt'
      · have z : inner m k H = 0 := by
          apply mul_left_cancel₀ hx.ne'
          rw [e, mul_zero, eq]
          ring
        exact n ⟨sq_eq_zero_iff.mp (t.trans z),eq⟩
      · have neg := mul_neg_of_pos_of_neg (sub_pos.mpr lt') (sub_neg.mpr lt)
        rw [show m^2-k-H = m^2-H-k by ring, ← e, ← t] at neg
        exact not_lt_of_ge (mul_nonneg hx.le (sq_nonneg (a-d))) neg

lemma size {m k H : ℝ} (hm : 0 < m) (hk : 0 < k) (hkm : k ≤ m^2) (hh : 0 ≤ H)
    (d : ℝ) :
    (choices d (outer m k H) (inner m k H) m k H).card = count m k H := by
  obtain ⟨hx,hxy,e,_⟩ := roots hm hk hkm hh
  have ax := Real.sqrt_pos.2 hx
  have n : d+Real.sqrt (outer m k H) ≠ d-Real.sqrt (outer m k H) := by linarith
  unfold choices count
  split
  next h =>
    have hy : 0 < inner m k H := by
      apply pos_of_mul_pos_right _ hx.le
      rw [e]
      rcases h with h|h
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ay := Real.sqrt_pos.2 hy
    have lt := Real.sqrt_lt_sqrt hy.le hxy
    have n' : d+Real.sqrt (inner m k H) ≠ d-Real.sqrt (inner m k H) := by linarith
    rw [Finset.card_union_of_disjoint, Finset.card_pair n, Finset.card_pair n']
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro z (a|a) (b|b) <;> linarith
  next h =>
    split
    next he =>
      rw [Finset.card_union_of_disjoint, Finset.card_pair n, Finset.card_singleton]
      · rw [Finset.disjoint_left]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro z (a|a) b <;> linarith
    next he => rw [Finset.union_empty, Finset.card_pair n]

theorem enumeration {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h : ℝ) :
    ∃ S : Finset ℝ, S.card = count (M q r) (K q r) (h^2) ∧
      ∀ a b, Pair q r h a b ↔ a ∈ S ∧ b = recover q r h a := by
  obtain ⟨hm,hk,hkm⟩ := bounds hq hr
  refine ⟨_,size hm hk hkm (sq_nonneg h) (-(q-r)/2),fun a b => ?_⟩
  rw [inverse hq hr, ← classify hm hk hkm (sq_nonneg h), show a- (-(q-r)/2) = a+(q-r)/2 by ring]

def Gap (x : ℝ) := x^2/(1+x)
def Branch (c d x : ℝ) := State (1+x) (c-1) (d-2) (c-1)
def G (c d x : ℝ) := (c+x)*(d+Gap x)
def slope (c d x : ℝ) := d+(c+x)*x/(1+x)

lemma energy {x : ℝ} (hx : 0 ≤ x) : U (1+x) = 2+Gap x := by
  unfold U Gap
  field_simp
  ring

lemma branch {x : ℝ} (hx : 0 ≤ x) (c d : ℝ) :
    Branch c d x ↔ c+x=0 ∨ G c d x = 2 := by
  unfold Branch G
  rw [parity (by linarith : 1 ≤ 1+x), energy hx,
      show 1+x+(c-1)=c+x by ring, show 2+Gap x+(d-2)=d+Gap x by ring]

lemma gap_bound {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Gap x ∧ Gap x ≤ x := by
  unfold Gap
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 1+x)).mpr (by nlinarith)⟩

theorem oddLocal {c d x : ℝ} (hc : |c| < 1/8) (hd : 0 < d) (hu : d < 4)
    (hx : 0 ≤ x) (hb : x < 1/8) :
    Branch c d x ↔ x = -c := by
  obtain ⟨_,t⟩ := abs_lt.mp hc
  obtain ⟨l,r⟩ := gap_bound hx
  have ne : G c d x ≠ 2 := by
    unfold G
    have z := mul_lt_mul_of_pos_right (show c+x < 1/4 by linarith)
      (show 0 < d+Gap x by linarith)
    linarith
  rw [branch hx, or_iff_left ne]
  constructor <;> intro h <;> linarith

theorem oddBirth {c d : ℝ} (hc : |c| < 1/8) (hd : 0 < d) (hu : d < 4) :
    (∃ x, 0 < x ∧ x < 1/8 ∧ Branch c d x) ↔ c < 0 := by
  constructor
  · rintro ⟨x,h,l,b⟩
    linarith [(oddLocal hc hd hu h.le l).mp b]
  · intro h
    have t : -c < 1/8 := by linarith [(abs_lt.mp hc).1]
    exact ⟨-c,neg_pos.mpr h,t,(oddLocal hc hd hu (by linarith) t).mpr rfl⟩

lemma increasing {c d x y : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hx : 0 ≤ x) (hxy : x < y) : G c d x < G c d y := by
  have hy := hx.trans hxy.le
  have t : Gap x ≤ Gap y := by
    unfold Gap
    rw [div_le_div_iff₀ (by positivity : 0 < 1+x) (by positivity : 0 < 1+y)]
    have a : 0 ≤ (y-x)*(x+y+x*y) :=
      mul_nonneg (sub_nonneg.mpr hxy.le) (by positivity)
    linarith
  have u := (gap_bound hx).1
  unfold G
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (show c+x < c+y by linarith)
    (show 0 < d+Gap x by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

lemma Gzero (c d : ℝ) : G c d 0 = c*d := by simp [G,Gap]

theorem evenBirth {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∃! x, 0 < x ∧ Branch c d x) ↔ 0 < 2-c*d := by
  have eq (x : ℝ) (hx : 0 < x) : Branch c d x ↔ G c d x = 2 :=
    (branch hx.le _ _).trans (or_iff_right (by linarith))
  constructor
  · rintro ⟨x,⟨hx,b⟩,_⟩
    have h := increasing hc hd (le_refl 0) hx
    rw [Gzero, (eq x hx).mp b] at h
    linarith
  · intro t
    have p : 0 < 2/d := by positivity
    have big : 2 ≤ G c d (2/d) := by
      unfold G
      have e := mul_nonneg (show 0 ≤ c+2/d by positivity) (gap_bound p.le).1
      have a := div_mul_cancel₀ (2:ℝ) hd.ne'
      nlinarith [mul_pos hc hd]
    have ct : ContinuousOn (G c d) (Set.Icc 0 (2/d)) := by
      unfold G Gap
      exact (continuousOn_const.add continuousOn_id).mul (continuousOn_const.add
        ((continuousOn_id.pow 2).div (continuousOn_const.add continuousOn_id)
          (fun x hx => by dsimp; linarith [hx.1])))
    obtain ⟨x,⟨hx,_⟩,he⟩ := intermediate_value_Icc p.le ct
      (show (2:ℝ) ∈ Set.Icc (G c d 0) (G c d (2/d)) from
        ⟨by rw [Gzero]; linarith,big⟩)
    have hp : 0 < x := hx.lt_of_ne (by rintro rfl; rw [Gzero] at he; linarith)
    refine ⟨x,⟨hp,(eq x hp).mpr he⟩,?_⟩
    rintro y ⟨hy,b⟩
    have f := (eq y hy).mp b
    rcases lt_trichotomy y x with h|h|h
    · linarith [increasing hc hd hy.le h]
    · exact h
    · linarith [increasing hc hd hx h]

theorem evenLaw {c d x : ℝ} (hc : 0 < c) (hd : 0 < d) (hx : 0 ≤ x)
    (b : Branch c d x) :
    2-c*d = x*slope c d x ∧ x ≤ (2-c*d)/d ∧
      Gap x = (2-c*d)^2/((1+x)*(slope c d x)^2) := by
  have p : d ≤ slope c d x := by unfold slope; exact le_add_of_nonneg_right (by positivity)
  have s := hd.trans_le p
  have e := ((branch hx c d).mp b).resolve_left (by linarith)
  have t : 2-c*d = x*slope c d x := by
    rw [← e]
    unfold G Gap slope
    ring
  rw [t]
  refine ⟨rfl,(le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left p hx),?_⟩
  unfold Gap
  field_simp
  ring

theorem evenLimit {c d x : ℕ → ℝ} {C D : ℝ} (hd : 0 < D) (eq : C*D=2)
    (tc : Tendsto c atTop (𝓝 C)) (td : Tendsto d atTop (𝓝 D))
    (sol : ∀ n, 0 < c n ∧ 0 < d n ∧ 0 < x n ∧ Branch (c n) (d n) (x n)) :
    Tendsto x atTop (𝓝 0) ∧
    Tendsto (fun n => Gap (x n)/(2-c n*d n)^2) atTop (𝓝 (1/D^2)) := by
  have law (n : ℕ) := evenLaw (sol n).1 (sol n).2.1 (sol n).2.2.1.le (sol n).2.2.2
  have t : Tendsto (fun n => (2-c n*d n)/d n) atTop (𝓝 0) := by
    simpa [eq] using ((tendsto_const_nhds (x := (2:ℝ))).sub (tc.mul td)).div td hd.ne'
  have tx : Tendsto x atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
      (fun n => (sol n).2.2.1.le) (fun n => (law n).2.1)
  have to1 : Tendsto (fun n => 1+x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add tx
  have ts : Tendsto (fun n => slope (c n) (d n) (x n)) atTop (𝓝 D) := by
    simpa [slope] using td.add (((tc.add tx).mul tx).div to1 one_ne_zero)
  refine ⟨tx,?_⟩
  have u := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).div
    (to1.mul (ts.pow 2)) (by positivity)
  rw [one_mul] at u
  apply u.congr'
  filter_upwards with n
  have p : 0 < 2-c n*d n := by
    rw [(law n).1]
    obtain ⟨a,b,e,_⟩ := sol n
    unfold slope
    positivity
  change 1 / ((1+x n)*slope (c n) (d n) (x n)^2) = _
  rw [(law n).2.2, div_right_comm, div_self (pow_ne_zero _ p.ne')]

theorem oddLimit {c : ℕ → ℝ} (tc : Tendsto c atTop (𝓝 0)) (hc : ∀ n, c n < 0) :
    Tendsto (fun n => Gap (-c n)/(c n)^2) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1+ -c n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add tc.neg
  have t : Tendsto (fun n => 1/(1+ -c n)) atTop (𝓝 1) := by
    simpa only [div_one] using (tendsto_const_nhds (x := (1:ℝ))).div h one_ne_zero
  apply t.congr'
  filter_upwards with n
  unfold Gap
  rw [neg_sq, div_right_comm, div_self (pow_ne_zero _ (hc n).ne)]

-- Physical amplitudes with no alternating sign removed. A = 2 - energy.
def Wave (q A l b r : ℝ) : Prop :=
  ∃ (f g : ℕ → ℝ) (w : ℝ),
    ((∀ n, f (n+2) = A*f (n+1)-f n) ∧ ∃ C : ℝ, ∀ n, |f n| ≤ C) ∧
    ((∀ n, g (n+2) = A*g (n+1)-g n) ∧ ∃ C : ℝ, ∀ n, |g n| ≤ C) ∧
    (f ≠ 0 ∨ g ≠ 0 ∨ w ≠ 0) ∧ (A+l)*f 0 = w+f 1 ∧
    (A+r)*g 0 = w+g 1 ∧ (A+b)*w = f 0+g 0 ∧
    (if q = 1 then ¬ (Sq f ∧ Sq g) else Sq f ∧ Sq g)

def flipRay (f : ℕ → ℝ) (n : ℕ) := (-1:ℝ)^(n+1)*f n

lemma flipSq (f : ℕ → ℝ) : Sq (flipRay f) ↔ Sq f := by
  unfold Sq flipRay
  have e (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  simp only [mul_pow,e,one_mul]

lemma flipTail {A : ℝ} {f : ℕ → ℝ}
    (h : (∀ n, f (n+2) = A*f (n+1)-f n) ∧ ∃ C : ℝ, ∀ n, |f n| ≤ C) :
    (∀ n, flipRay f (n+2) = -A*flipRay f (n+1)-flipRay f n) ∧
      ∃ C : ℝ, ∀ n, |flipRay f n| ≤ C := by
  obtain ⟨r,C,t⟩ := h
  refine ⟨fun n => ?_, C, fun n => ?_⟩
  · unfold flipRay
    rw [r n]
    simp only [pow_succ]
    ring
  · simp [flipRay,abs_mul,abs_pow,t n]

lemma flipNonzero {f : ℕ → ℝ} (h : f ≠ 0) : flipRay f ≠ 0 := by
  intro z
  apply h
  funext n
  simpa [flipRay] using congrFun z n

lemma flipWave {q A l b r : ℝ} (p : Wave q A l b r) : Wave q (-A) (-l) (-b) (-r) := by
  obtain ⟨f,g,w,t,u,nz,e,j,k,s⟩ := p
  refine ⟨_,_,w,flipTail t,flipTail u, nz.imp flipNonzero (Or.imp flipNonzero id),
    ?_,?_,?_,?_⟩
  · norm_num [flipRay]; linarith
  · norm_num [flipRay]; linarith
  · norm_num [flipRay]; linarith
  · simpa only [flipSq] using s

theorem physical (q r h a b : ℝ) :
    (Wave q (U q) (a+h) b (a-h) ∧ Wave r (-U r) (a+h) b (a-h)) ↔ Pair q r h a b := by
  constructor
  · rintro ⟨l,t⟩
    have j := flipWave t
    rw [neg_neg] at j
    exact ⟨l,j⟩
  · rintro ⟨l,t⟩
    have e : Wave r (U r) (-(a+h)) (-b) (-(a-h)) := t
    exact ⟨l,by simpa only [neg_neg] using flipWave e⟩

theorem sqBounded {f : ℕ → ℝ} (h : Sq f) : ∃ C : ℝ, ∀ n, |f n| ≤ C := by
  unfold Sq at h
  refine ⟨(∑' n, f n ^ 2) + 1, fun n => ?_⟩
  have t : f n ^ 2 ≤ ∑' j, f j ^ 2 := h.le_tsum n (fun j _ => sq_nonneg (f j))
  nlinarith [sq_abs (f n), sq_nonneg (|f n|-1)]

theorem increasingU {q r : ℝ} (hq : 1 ≤ q) (hr : q < r) : U q < U r := by
  have h : 1 < q*r := by
    have hp : 0 < r := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hp.le]
  have p : 0 < q := by linarith
  have t : 0 < r := by linarith
  unfold U
  field_simp
  rw [div_lt_div_iff₀ p t]
  linarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr h)]

theorem parametrize {A : ℝ} (ha : 2 ≤ A) : ∃! q, 1 ≤ q ∧ U q = A := by
  have h : 1 ≤ A := by linarith
  have ct : ContinuousOn U (Set.Icc 1 A) := by
    unfold U
    exact continuousOn_id.add (continuousOn_const.div continuousOn_id
      (fun x hx => by dsimp; linarith [hx.1]))
  have p : 0 < A := by linarith
  obtain ⟨q,⟨hq,_⟩,e⟩ := intermediate_value_Icc h ct
    (show A ∈ Set.Icc (U 1) (U A) from ⟨by norm_num [U]; linarith,
      by unfold U; exact le_add_of_nonneg_right (by positivity)⟩)
  refine ⟨q,⟨hq,e⟩,?_⟩
  rintro r ⟨t,f⟩
  rcases lt_trichotomy r q with hr|hr|hr
  · linarith [increasingU t hr]
  · exact hr
  · linarith [increasingU hq hr]

theorem symmetricState (s a b x : ℝ) :
    State (1+x) (s*a) (s*b) (s*a) ↔ Branch (1+s*a) (2+s*b) x := by
  unfold Branch
  rw [show 1+s*a-1 = s*a by ring, show 2+s*b-2=s*b by ring]

theorem physicalCounting {q r : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h : ℝ) :
    ∃ S : Finset ℝ, S.card = count (M q r) (K q r) (h^2) ∧
      ∀ a b, (Wave q (U q) (a+h) b (a-h) ∧ Wave r (-U r) (a+h) b (a-h)) ↔
        a ∈ S ∧ b = recover q r h a := by
  obtain ⟨S,t,p⟩ := enumeration hq hr h
  exact ⟨S,t,fun a b => (physical q r h a b).trans (p a b)⟩

theorem physicalThreshold (a b : ℝ) :
    (Wave 1 2 a b a ∧ Wave 1 (-2) a b a) ↔
    (a=0 ∧ b=0) ∨ (a= -1 ∧ b=1) ∨ (a=1 ∧ b= -1) := by
  simpa only [add_zero,sub_zero,show U 1 = 2 by norm_num [U]] using
    (physical 1 1 0 a b).trans (simultaneous a b)

#print axioms matching
#print axioms physical
#print axioms simultaneous
#print axioms inverse
#print axioms classify
#print axioms size
#print axioms enumeration
#print axioms energy
#print axioms branch
#print axioms oddLocal
#print axioms oddBirth
#print axioms oddLimit
#print axioms evenBirth
#print axioms evenLaw
#print axioms evenLimit
#print axioms sqBounded
#print axioms parametrize
#print axioms symmetricState
#print axioms physicalCounting
#print axioms physicalThreshold
end Lattice
