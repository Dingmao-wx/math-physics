import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Transfer between two pendant sites with equal potential

The site type has two extra points u and v. The real symmetric matrix B is
the interior. The exponential is defined spectrally, using the actual
orthonormal eigenbasis of H. Pair.halfLine identifies the probability
supremum over nonnegative times.

Order m r truncates the diagonal comparison at the first connecting
moment: the latter is m+r. For r = 0 the value of D m may vanish.
Frame records limits along a refining filter. Compactness supplies these
data in frame_exists. The polynomial K controls the high modes.
The lower bound uses a time shift followed by differentiation of the
limiting low-frequency sum. The last section specializes to trees.
-/
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev J (V : Type) := Option (Option V)
abbrev u : J V := none
abbrev v : J V := some none
abbrev mid (i : V) : J V := some (some i)

structure Pair (V : Type) [Fintype V] [DecidableEq V] where
  B : Matrix V V ℝ
  sym : B.IsSymm
  a : V
  b : V

namespace Pair
variable (p : Pair V)

def H (q : ℝ) : Matrix (J V) (J V) ℝ := Matrix.of fun i j =>
  match i,j with
  | none, none | some none, some none => q
  | none, some (some k) | some (some k), none => if k = p.a then 1 else 0
  | some none, some (some k) | some (some k), some none => if k = p.b then 1 else 0
  | some (some k), some (some l) => p.B k l
  | _,_ => 0

theorem herm (q : ℝ) : (p.H q).IsHermitian := by
  apply Matrix.ext
  rintro (_|_|i) (_|_|j) <;> simp [H, Matrix.conjTranspose_apply]
  exact congrFun (congrFun p.sym i) j

def E (q : ℝ) := (p.herm q).eigenvalues
def U (q : ℝ) : Matrix (J V) (J V) ℝ := (p.herm q).eigenvectorUnitary
abbrev x (q : ℝ) (i : J V) := p.U q u i
abbrev y (q : ℝ) (i : J V) := p.U q v i
abbrev z (q : ℝ) (i : J V) (k : V) := p.U q (mid k) i
def w (q : ℝ) (i : J V) := p.x q i * p.y q i

theorem row (q : ℝ) (i j : J V) :
    ∑ k, p.U q i k * p.U q j k = if i = j then 1 else 0 := by
  have h : p.U q * star (p.U q) = 1 := unitary.coe_mul_star_self (p.herm q).eigenvectorUnitary
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun h i) j

theorem col (q : ℝ) (i j : J V) :
    p.x q i * p.x q j + (p.y q i * p.y q j + ∑ k, p.z q i k * p.z q j k) =
      if i = j then 1 else 0 := by
  have h : star (p.U q) * p.U q = 1 := unitary.coe_star_mul_self (p.herm q).eigenvectorUnitary
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_option,
    x,y,z,u,v,mid] using congrFun (congrFun h i) j

theorem eig (q : ℝ) (i j : J V) :
    ∑ k, p.H q j k * p.U q k i = p.E q i * p.U q j i := by
  exact congrFun ((p.herm q).mulVec_eigenvectorBasis i) j

theorem left (q : ℝ) (i : J V) : (p.E q i - q) * p.x q i = p.z q i p.a := by
  have h := p.eig q i u
  simp [H, u, Fintype.sum_option, ite_mul] at h
  unfold x z u mid
  linarith

theorem right (q : ℝ) (i : J V) : (p.E q i - q) * p.y q i = p.z q i p.b := by
  have h := p.eig q i v
  simp [H, v, Fintype.sum_option, ite_mul] at h
  unfold y z v mid
  linarith

def Z (q : ℝ) (i : J V) (n : ℕ) (k : V) := ∑ j, (p.B^n) k j * p.z q i j

@[simp] lemma Zzero (q : ℝ) (i : J V) (k : V) : p.Z q i 0 k = p.z q i k := by
  simp [Z, Matrix.one_apply, ite_mul]

lemma recZ (q : ℝ) (i : J V) (n : ℕ) (k : V) :
    p.E q i * p.Z q i n k = (p.B^n) k p.a * p.x q i +
    (p.B^n) k p.b * p.y q i + p.Z q i (n+1) k := by
  have h (j : V) : p.E q i * p.z q i j =
      (if j = p.a then p.x q i else 0) + (if j = p.b then p.y q i else 0) +
      ∑ l, p.B j l * p.z q i l := by
    simpa [H, mid, Fintype.sum_option, ite_mul, x,y,z,u,v, add_assoc] using
      (p.eig q i (mid j)).symm
  unfold Z
  rw [mul_sum]
  simp_rw [mul_left_comm (p.E q i), h, mul_add, mul_ite, mul_zero,
    sum_add_distrib, sum_ite_eq', mem_univ, if_true, pow_succ, Matrix.mul_apply]
  congr 1
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

def D (n : ℕ) := (p.B^n) p.a p.a - (p.B^n) p.b p.b
def C (n : ℕ) := (p.B^n) p.a p.b
lemma flipC (n : ℕ) : (p.B^n) p.b p.a = p.C n := congrFun (congrFun (p.sym.pow n) p.a) p.b

structure Order (m r : ℕ) : Prop where
  early : ∀ n < m, p.D n = 0
  nz : r ≠ 0 → p.D m ≠ 0
  short : ∀ n < m+r, p.C n = 0
  path : p.C (m+r) = 1

end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]
namespace Pair
variable {p : Pair V} {F : Filter ℝ} [F.NeBot] {R : Matrix (J V) (J V) ℝ}

structure Frame (p : Pair V) (F : Filter ℝ) (R : Matrix (J V) (J V) ℝ) : Prop where
  top : F ≤ atTop
  cv : ∀ j i, Tendsto (fun q => p.U q j i) F (𝓝 (R j i))

theorem frame_exists (p : Pair V) (G : Ultrafilter ℝ) (hg : (G : Filter ℝ) ≤ atTop) :
    ∃ R, Frame p G R := by
  have hc (j i : J V) : ∃ r, Tendsto (fun q => p.U q j i) G (𝓝 r) := by
    obtain ⟨r,_,hr⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).ultrafilter_le_nhds'
      (G.map fun q => p.U q j i) (by
        change {q | p.U q j i ∈ Set.Icc (-1 : ℝ) 1} ∈ (G : Filter ℝ)
        apply Eventually.of_forall
        intro q
        have h := single_le_sum (f := fun k => p.U q j k * p.U q j k)
          (fun k _ => mul_self_nonneg _) (mem_univ i)
        rw [p.row, if_pos rfl] at h
        dsimp at h
        exact ⟨by nlinarith [sq_nonneg (p.U q j i + 1)], by nlinarith [sq_nonneg (p.U q j i - 1)]⟩)
    exact ⟨r,hr⟩
  choose R h using hc
  exact ⟨Matrix.of R,hg,h⟩

def mass (R : Matrix (J V) (J V) ℝ) (i : J V) := R u i ^ 2 + R v i ^ 2

namespace Frame
variable (h : Frame p F R)
include h

lemma col (i j : J V) :
    R u i * R u j + (R v i * R v j + ∑ k, R (mid k) i * R (mid k) j) =
      if i = j then 1 else 0 := by
  have ht := ((h.cv u i).mul (h.cv u j)).add (((h.cv v i).mul (h.cv v j)).add
    (tendsto_finset_sum univ fun k _ => (h.cv (mid k) i).mul (h.cv (mid k) j)))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall
    fun q => (p.col q i j).symm))

lemma row (i j : J V) :
    ∑ k, R i k * R j k = if i = j then 1 else 0 := by
  have ht := tendsto_finset_sum univ fun k _ => (h.cv i k).mul (h.cv j k)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall
    fun q => (p.row q i j).symm))

omit [F.NeBot] in
lemma zlim (i : J V) (n : ℕ) (k : V) :
    Tendsto (fun q => p.Z q i n k) F (𝓝 (∑ j, (p.B^n) k j * R (mid j) i)) :=
  tendsto_finset_sum univ fun j _ => tendsto_const_nhds.mul (h.cv (mid j) i)

omit [F.NeBot] in
lemma lowAux (i : J V) (hi : ∃ k, R (mid k) i ≠ 0) :
    ∃ e, Tendsto (fun q => p.E q i) F (𝓝 e) := by
  obtain ⟨k,hk⟩ := hi
  refine ⟨_, ((((tendsto_const_nhds (x := (p.B^0) k p.a)).mul (h.cv u i)).add
    ((tendsto_const_nhds (x := (p.B^0) k p.b)).mul (h.cv v i))).add
      (h.zlim i 1 k) |>.div (h.cv (mid k) i) hk).congr' ?_⟩
  filter_upwards [(h.cv (mid k) i).eventually_ne hk] with q hq
  simp only [Pi.div_apply]
  change _ / p.z q i k = _
  have ht := p.recZ q i 0 k
  rw [Zzero] at ht
  exact (div_eq_iff hq).mpr ht.symm

omit [F.NeBot] in
lemma inv : Tendsto (fun q : ℝ => q⁻¹) F (𝓝 0) :=
  tendsto_inv_atTop_zero.mono_left h.top

lemma low (i : J V) (hi : mass R i ≠ 1) :
    R u i = 0 ∧ R v i = 0 ∧ (∃ e, Tendsto (fun q => p.E q i) F (𝓝 e)) ∧
    Tendsto (fun q => q^2 * p.w q i) F (𝓝 (R (mid p.a) i * R (mid p.b) i)) := by
  have hn : ∃ k, R (mid k) i ≠ 0 := by
    by_contra! hh
    exact hi (by simpa [mass, sq, hh] using h.col i i)
  obtain ⟨e,he⟩ := h.lowAux i hn
  have hx : Tendsto (fun q => q * p.x q i) F (𝓝 (e * R u i - R (mid p.a) i)) := by
    apply ((he.mul (h.cv u i)).sub (h.cv (mid p.a) i)).congr'
    exact Eventually.of_forall fun q => by
      change p.E q i * p.x q i - p.z q i p.a = _
      rw [← p.left]; ring
  have hy : Tendsto (fun q => q * p.y q i) F (𝓝 (e * R v i - R (mid p.b) i)) := by
    apply ((he.mul (h.cv v i)).sub (h.cv (mid p.b) i)).congr'
    exact Eventually.of_forall fun q => by
      change p.E q i * p.y q i - p.z q i p.b = _
      rw [← p.right]; ring
  have small (f : ℝ → ℝ) (a b : ℝ) (t : Tendsto f F (𝓝 a))
      (s : Tendsto (fun q => q * f q) F (𝓝 b)) : a = 0 := by
    have g := h.inv.mul s
    rw [zero_mul] at g
    apply tendsto_nhds_unique t (g.congr' ?_)
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
    exact inv_mul_cancel_left₀ (ne_of_gt hq) _
  have hu := small _ _ _ (h.cv u i) hx
  have hv := small _ _ _ (h.cv v i) hy
  refine ⟨hu,hv,⟨e,he⟩,?_⟩
  have hw := hx.mul hy
  simp only [hu,hv,mul_zero,zero_sub,neg_mul_neg] at hw
  exact hw.congr' (Eventually.of_forall fun q => by unfold w; ring)


lemma high (i : J V) (hi : mass R i = 1) (k : V) : R (mid k) i = 0 := by
  have hs := single_le_sum (f := fun j => R (mid j) i * R (mid j) i)
    (fun j _ => mul_self_nonneg _) (mem_univ k)
  have t := h.col i i
  rw [if_pos rfl] at t
  unfold mass at hi
  dsimp at hs
  exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (R (mid k) i)])

omit [F.NeBot] in
lemma ratio (i : J V) (hi : mass R i = 1) :
    Tendsto (fun q => p.E q i / q) F (𝓝 1) := by
  have aux (j : J V) (k : V) (hj : R j i ≠ 0)
      (he : ∀ q, (p.E q i - q) * p.U q j i = p.z q i k) :
      Tendsto (fun q => p.E q i / q) F (𝓝 1) := by
    have t := (((h.cv (mid k) i).div (h.cv j i) hj).mul h.inv).add
      (tendsto_const_nhds (x := (1:ℝ)))
    rw [mul_zero,zero_add] at t
    apply t.congr'
    filter_upwards [(h.cv j i).eventually_ne hj, h.top (eventually_gt_atTop (0:ℝ))] with q hq hp
    change p.z q i k / p.U q j i * q⁻¹ + 1 = _
    rw [← he, mul_div_cancel_right₀ _ hq]
    field_simp
  by_cases hu : R u i = 0
  · apply aux v p.b _ (fun q => p.right q i)
    intro hv
    simp [mass,hu,hv] at hi
  exact aux u p.a hu (fun q => p.left q i)

omit [F.NeBot] in
lemma einv (i : J V) (hi : mass R i = 1) :
    Tendsto (fun q => (p.E q i)⁻¹) F (𝓝 0) := by
  have t := h.inv.div (h.ratio i hi) one_ne_zero
  rw [zero_div] at t
  apply t.congr'
  filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
  change q⁻¹ / (p.E q i / q) = _
  rw [div_div_eq_mul_div, inv_mul_cancel₀ (ne_of_gt hq), one_div]

lemma two : ∃ i j : J V, i ≠ j ∧ mass R i = 1 ∧ mass R j = 1 ∧
    ∀ k, k ≠ i → k ≠ j → mass R k ≠ 1 := by
  classical
  let s := univ.filter fun i => mass R i = 1
  have hc : s.card = 2 := by
    have ht : (∑ i, mass R i) = 2 := by
      simp only [mass, sq, sum_add_distrib, h.row, if_true]; norm_num
    have hh : (∑ i, mass R i) = ∑ i ∈ s, (1:ℝ) := by
      unfold s
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : mass R i = 1
      · simp [hi]
      obtain ⟨a,b,_⟩ := h.low i hi
      rw [if_neg hi]
      simp [mass,a,b]
    rw [ht,sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh.symm
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp hc
  have eq (k : J V) : mass R k = 1 ↔ k = i ∨ k = j := by
    have t := Finset.ext_iff.mp hs k
    simpa [s] using t
  exact ⟨i,j,hij,(eq i).mpr (.inl rfl),(eq j).mpr (.inr rfl),
    fun k a b c => (eq k).mp c |>.elim a b⟩
end Frame
end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]
namespace Pair
variable {p : Pair V} {F : Filter ℝ} [F.NeBot] {R : Matrix (J V) (J V) ℝ}

variable {m r : ℕ}

def T (p : Pair V) (q : ℝ) (i : J V) (n : ℕ) :=
  p.Z q i n p.a * p.y q i - p.Z q i n p.b * p.x q i
def K (p : Pair V) (m : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => p.D m
  | n+1 => e * p.K m e n + p.D (m+n+1)

/-- Eliminate the common potential in the interior moment recurrence. -/
lemma step (q : ℝ) (i : J V) (n : ℕ) :
    p.T q i (n+1) = p.E q i * p.T q i n - p.D n * p.w q i +
      p.C n * (p.x q i ^ 2 - p.y q i ^ 2) := by
  unfold T D w
  have b := p.recZ q i n p.b
  rw [p.flipC] at b
  have a := p.recZ q i n p.a
  unfold C at *
  linear_combination p.x q i * b - p.y q i * a

lemma balance (o : p.Order m r) (q : ℝ) (i : J V) :
    p.K m (p.E q i) r * p.w q i =
      p.x q i ^ 2 - p.y q i ^ 2 - p.T q i (m+r+1) := by
  have early (n : ℕ) (hn : n ≤ m) : p.T q i n = 0 := by
    induction n with
    | zero =>
      simp only [T, Zzero, ← p.left, ← p.right]
      ring
    | succ n ih =>
      rw [step,ih (by omega),o.early n (by omega),o.short n (by omega)]
      ring
  have pre (n : ℕ) (hn : n ≤ r) :
      p.E q i * p.T q i (m+n) - p.D (m+n) * p.w q i =
        -(p.K m (p.E q i) n * p.w q i) := by
    induction n with
    | zero => rw [Nat.add_zero,early m le_rfl,K]; ring
    | succ n ih =>
      rw [← Nat.add_assoc, step, ih (by omega), o.short _ (by omega), K]
      ring
  rw [step,pre r le_rfl,o.path]
  ring

namespace Frame
variable (h : Frame p F R)
include h
lemma vanish (i : J V) (hi : mass R i = 1) (n : ℕ) (k : V) :
    Tendsto (fun q => p.Z q i n k) F (𝓝 0) := by
  simpa [h.high i hi] using h.zlim i n k

lemma kn (i : J V) (hi : mass R i = 1) (m r : ℕ) :
    Tendsto (fun q => p.K m (p.E q i) r / q^r) F (𝓝 (p.D m)) := by
  induction r with
  | zero => simp [K]
  | succ n ih =>
    have ht := ((h.ratio i hi).mul ih).add ((tendsto_const_nhds
      (x := p.D (m+n+1))).mul (h.inv.pow (n+1)))
    rw [zero_pow (by omega : n+1 ≠ 0),mul_zero,add_zero,one_mul] at ht
    apply ht.congr'
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
    rw [K,pow_succ,inv_pow]
    field_simp
    ring

lemma mix (o : p.Order m r) (i : J V) (hi : mass R i = 1) :
    Tendsto (fun q => p.K m (p.E q i) r * p.w q i) F (𝓝 (R u i ^ 2 - R v i ^ 2)) := by
  have ht := (((h.cv u i).pow 2).sub ((h.cv v i).pow 2)).sub
    (((h.vanish i hi (m+r+1) p.a).mul (h.cv v i)).sub
    ((h.vanish i hi (m+r+1) p.b).mul (h.cv u i)))
  simp only [zero_mul,sub_zero] at ht
  exact ht.congr fun q => (balance o q i).symm

lemma resonant (o : p.Order m 0) (i : J V) (hi : mass R i = 1) :
    (R u i * R v i)^2 * (p.D m ^ 2 + 4) = 1 := by
  have e : p.D m * (R u i * R v i) = R u i ^ 2 - R v i ^ 2 :=
    tendsto_nhds_unique (tendsto_const_nhds.mul ((h.cv u i).mul (h.cv v i))) (h.mix o i hi)
  unfold mass at hi
  rw [← show (R u i ^ 2 + R v i ^ 2)^2 = 1 by rw [hi,one_pow]]
  linear_combination (p.D m * (R u i * R v i) + (R u i ^ 2 - R v i ^ 2)) * e

lemma off (o : p.Order m r) (hr : r ≠ 0) (i : J V) (hi : mass R i = 1) :
    ∃ c : ℝ, Tendsto (fun q => q^r * p.w q i) F (𝓝 c) ∧ c^2 * (p.D m)^2 = 1 := by
  have ht := (h.mix o i hi).div (h.kn i hi m r) (o.nz hr)
  let c := (R u i ^ 2 - R v i ^ 2) / p.D m
  have hc : Tendsto (fun q => q^r * p.w q i) F (𝓝 c) := by
    apply ht.congr'
    filter_upwards [(h.kn i hi m r).eventually_ne (o.nz hr)] with q hn
    change p.K m (p.E q i) r / q^r ≠ 0 at hn
    have hk := (div_ne_zero_iff.mp hn).1
    simp only [Pi.div_apply,div_div_eq_mul_div]
    field_simp
    ring
  have hw := hc.mul (h.inv.pow r)
  rw [zero_pow hr,mul_zero] at hw
  have hz : R u i * R v i = 0 := by
    apply tendsto_nhds_unique ((h.cv u i).mul (h.cv v i)) (hw.congr' ?_)
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
    unfold w x y
    rw [inv_pow]
    field_simp
  refine ⟨c,hc,?_⟩
  unfold c
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (o.nz hr))]
  unfold mass at hi
  rw [← show (R u i ^ 2 + R v i ^ 2)^2 = 1 by rw [hi,one_pow]]
  linear_combination -4 * R u i * R v i * hz


lemma separate (o : p.Order m r) (i j : J V) (ij : i ≠ j)
    (hi : mass R i = 1) (hj : mass R j = 1) :
    ∀ᶠ q in F, p.E q i ≠ p.E q j := by
  let l := m+r
  have horth : R u i * R u j + R v i * R v j = 0 := by
    simpa [ij,h.high i hi] using h.col i j
  have hd : R v i * R u j - R v j * R u i ≠ 0 := by
    intro he
    unfold mass at hi hj
    have heq : (R v i * R u j - R v j * R u i)^2 +
        (R u i * R u j + R v i * R v j)^2 =
        (R u i ^ 2 + R v i ^ 2) * (R u j ^ 2 + R v j ^ 2) := by ring
    rw [he,horth,hi,hj] at heq
    norm_num at heq
  have ht := (((h.cv v i).mul (h.cv u j)).sub ((h.cv v j).mul (h.cv u i))).add
    (((h.vanish i hi (l+1) p.a).mul (h.cv u j)).sub
    ((h.vanish j hj (l+1) p.a).mul (h.cv u i)))
  simp only [zero_mul,sub_zero,add_zero] at ht
  filter_upwards [ht.eventually_ne hd] with q hq eq
  let A := fun n => p.Z q i n p.a * p.x q j - p.Z q j n p.a * p.x q i
  have recu (n : ℕ) : p.E q i * A n =
      p.C n * (p.y q i * p.x q j - p.y q j * p.x q i) + A (n+1) := by
    have b := p.recZ q j n p.a
    rw [← eq] at b
    unfold A C
    linear_combination p.x q j * p.recZ q i n p.a - p.x q i * b
  have ha (n : ℕ) (hn : n ≤ l) : A n = 0 := by
    induction n with
    | zero =>
      simp only [A,Zzero,← p.left,eq]
      ring
    | succ n ih =>
      have t := recu n
      rw [ih (by omega),o.short n (show n < l from hn),mul_zero,zero_mul,zero_add] at t
      exact t.symm
  have t := recu l
  rw [ha l le_rfl,show p.C l = 1 from o.path,mul_zero,one_mul] at t
  exact hq t.symm
end Frame
end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]

open Complex
def ph (e t : ℝ) := Complex.exp (↑(e*t) * I)
@[simp] lemma phnorm (e t : ℝ) : ‖ph e t‖ = 1 := norm_exp_ofReal_mul_I _
lemma phadd (e s t : ℝ) : ph e (s+t) = ph e s * ph e t := by
  simp [ph,mul_add,add_mul,Complex.exp_add]

namespace Pair
variable (p : Pair V)
def amp (q t : ℝ) := ∑ i, (p.w q i : ℂ) * ph (p.E q i) t
def peak (q : ℝ) := ⨆ t : ℝ, ‖p.amp q t‖
def prob (q : ℝ) := p.peak q ^ 2
lemma ampBound (q t : ℝ) : ‖p.amp q t‖ ≤ ∑ i, |p.w q i| := by
  unfold amp
  simpa [norm_mul] using norm_sum_le (univ : Finset (J V))
    (fun i => (p.w q i : ℂ) * ph (p.E q i) t)
lemma bounded (q t : ℝ) : ‖p.amp q t‖ ≤ p.peak q :=
  le_ciSup (f := fun t => ‖p.amp q t‖)
    ⟨_,Set.forall_mem_range.mpr (p.ampBound q)⟩ t
lemma pos (q : ℝ) : 0 ≤ p.peak q := (norm_nonneg _).trans (p.bounded q 0)

def rest (i j : J V) : Finset (J V) := (univ.erase i).erase j
lemma split {A : Type} [AddCommMonoid A] (i j : J V) (ij : i ≠ j) (f : J V → A) :
    ∑ k, f k = f i + (f j + ∑ k ∈ rest i j, f k) := by
  unfold rest
  rw [add_sum_erase _ _ (show j ∈ univ.erase i by simp [ij.symm]),
    add_sum_erase _ _ (mem_univ i)]

lemma approx (q t : ℝ) (i j : J V) (ij : i ≠ j) :
    ‖p.amp q t - (p.w q i : ℂ) * (ph (p.E q i) t - ph (p.E q j) t)‖ ≤
      2 * ∑ k ∈ rest i j, |p.w q k| := by
  have hw : ∑ k, p.w q k = 0 := by simpa [w,x,y,u,v] using p.row q u v
  rw [split i j ij] at hw
  have hj : (p.w q j : ℂ) = -↑(p.w q i) - ∑ k ∈ rest i j, (p.w q k : ℂ) := by
    rw [← ofReal_sum]; exact_mod_cast (show p.w q j = -p.w q i - ∑ k ∈ rest i j, p.w q k by linarith)
  have ht : p.amp q t - (p.w q i : ℂ) * (ph (p.E q i) t - ph (p.E q j) t) =
      ∑ k ∈ rest i j, (p.w q k : ℂ) * (ph (p.E q k) t - ph (p.E q j) t) := by
    unfold amp
    rw [split i j ij,hj]
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [ht,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_sub_le _ _).trans (by simp; norm_num)

lemma estimate (q : ℝ) (i j : J V) (ij : i ≠ j) (he : p.E q i ≠ p.E q j) :
    abs (p.peak q - 2 * |p.w q i|) ≤ 2 * ∑ k ∈ rest i j, |p.w q k| := by
  let f := fun t => (p.w q i : ℂ) * (ph (p.E q i) t - ph (p.E q j) t)
  have hf (t : ℝ) : |‖p.amp q t‖ - ‖f t‖| ≤ 2 * ∑ k ∈ rest i j, |p.w q k| :=
    (abs_norm_sub_norm_le _ _).trans (p.approx q t i j ij)
  apply abs_le.mpr
  constructor
  · let t := Real.pi / (p.E q i - p.E q j)
    have ht : ph (p.E q i) t = -ph (p.E q j) t := by
      have e : p.E q i * t = Real.pi + p.E q j * t := by
        unfold t
        field_simp [sub_ne_zero.mpr he]
        ring
      simp [ph,e,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    have g := (abs_le.mp (hf t)).1
    have a : ‖f t‖ = 2 * |p.w q i| := by
      unfold f
      rw [ht,show -ph (p.E q j) t - ph (p.E q j) t = -(2:ℂ)*ph (p.E q j) t by ring]
      simp [norm_mul,mul_comm]
    rw [a] at g
    linarith [p.bounded q t]
  · rw [sub_le_iff_le_add]
    apply ciSup_le
    intro t
    have g : ‖f t‖ ≤ 2 * |p.w q i| := by
      unfold f
      rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,mul_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (norm_sub_le _ _).trans (by simp; norm_num)
    linarith [(abs_le.mp (hf t)).2]
end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]
namespace Pair
variable {p : Pair V} {F : Filter ℝ} [F.NeBot] {R : Matrix (J V) (J V) ℝ}

variable {m r : ℕ}

namespace Frame
variable (h : Frame p F R)
include h
lemma scaled (o : p.Order m r) (hr : r < 2) (i j : J V) (ij : i ≠ j)
    (hi : mass R i = 1) (hj : mass R j = 1)
    (hk : ∀ k, k ≠ i → k ≠ j → mass R k ≠ 1)
    (c : ℝ) (hc : Tendsto (fun q => q^r * p.w q i) F (𝓝 c)) :
    Tendsto (fun q => q^(2*r) * p.prob q) F (𝓝 (4*c^2)) := by
  have small (k) (hmem : k ∈ rest i j) :
      Tendsto (fun q => |q^r * p.w q k|) F (𝓝 0) := by
    simp [rest] at hmem
    have ht := ((h.low k (hk k hmem.2 hmem.1)).2.2.2.mul (h.inv.pow (2-r))).abs
    rw [zero_pow (by omega : 2-r ≠ 0), mul_zero, abs_zero] at ht
    apply ht.congr'
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
    rcases (show r = 0 ∨ r = 1 by omega) with e | e <;> rw [e] <;>
      norm_num <;> congr 1 <;> field_simp
    ring
  have t := (tendsto_const_nhds (x := (2:ℝ))).mul (tendsto_finset_sum (rest i j) small)
  simp only [sum_const_zero,mul_zero] at t
  have hd : Tendsto (fun q => q^r * p.peak q - 2 * |q^r * p.w q i|) F (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ t
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ)),h.separate o i j ij hi hj] with q hq he
    have hpos : 0 ≤ q^r := pow_nonneg (le_of_lt hq) _
    have a := mul_le_mul_of_nonneg_left (p.estimate q i j ij he) hpos
    simp only [Function.comp_apply,abs_mul,abs_of_nonneg hpos,← mul_sum]
    rw [show q^r * p.peak q - 2 * (q^r * |p.w q i|) = q^r * (p.peak q - 2 * |p.w q i|) by ring,
      abs_mul,abs_of_nonneg hpos]
    exact a.trans_eq (by ring)
  have ht := (hd.add ((tendsto_const_nhds (x := (2:ℝ))).mul hc.abs)).pow 2
  simp only [sub_add_cancel,zero_add,mul_pow, sq_abs,show (2:ℝ)^2 = 4 by norm_num,
    ← pow_mul, Nat.mul_comm r 2] at ht
  exact ht
end Frame

lemma limitAux (o : p.Order m r) (hr : r < 2) :
    Tendsto (fun q => q^(2*r) * p.prob q) atTop
      (𝓝 (4 / (p.D m ^ 2 + if r = 0 then 4 else 0))) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun G hg => ?_
  obtain ⟨R,h⟩ := frame_exists p G hg
  obtain ⟨i,j,ij,hi,hj,hk⟩ := h.two
  by_cases he : r = 0
  · subst r
    have e := h.resonant o i hi
    rw [if_pos rfl, show 4 / (p.D m ^ 2 + 4) = 4 * (R u i * R v i)^2 from
      (div_eq_iff (by positivity : p.D m ^ 2 + 4 ≠ 0)).mpr (by rw [mul_assoc,e,mul_one])]
    apply h.scaled o hr i j ij hi hj hk
    simpa [w,x,y] using (h.cv u i).mul (h.cv v i)
  obtain ⟨c,t,e⟩ := h.off o he i hi
  rw [if_neg he,add_zero,show 4 / p.D m ^ 2 = 4*c^2 from
    (div_eq_iff (pow_ne_zero 2 (o.nz he))).mpr (by rw [mul_assoc,e,mul_one])]
  exact h.scaled o hr i j ij hi hj hk c t

theorem critical (o : p.Order m 0) :
    Tendsto p.prob atTop (𝓝 (4 / (p.D m ^ 2 + 4))) := by
  simpa using limitAux o (by decide)

theorem first (o : p.Order m 1) :
    Tendsto (fun q => q^2 * p.prob q) atTop (𝓝 (4 / p.D m ^ 2)) := by
  simpa using limitAux o (by decide)

end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]
namespace Pair
variable {p : Pair V} {F : Filter ℝ} [F.NeBot] {R : Matrix (J V) (J V) ℝ}

open Complex
variable {m r : ℕ}
namespace Frame
variable (h : Frame p F R)
include h

lemma weight (o : p.Order m r) (hr : 2 ≤ r) (i : J V) :
    ∃ c, Tendsto (fun q => q^2 * p.w q i) F (𝓝 c) := by
  by_cases hi : mass R i = 1
  · obtain ⟨c,hc,_⟩ := h.off o (by omega) i hi
    refine ⟨_,(hc.mul (h.inv.pow (r-2))).congr' ?_⟩
    filter_upwards [h.top (eventually_gt_atTop (0:ℝ))] with q hq
    rw [inv_pow, show q^r = q^(r-2) * q^2 by rw [← pow_add, Nat.sub_add_cancel hr]]
    field_simp
    ring
  exact ⟨_,(h.low i hi).2.2.2⟩

lemma upper (o : p.Order m r) (hr : 2 ≤ r) :
    ∃ b : ℝ, ∀ᶠ q in F, q^2 * p.peak q ≤ b := by
  choose c hc using h.weight o hr
  have ht := tendsto_finset_sum univ fun i _ => (hc i).abs
  refine ⟨(∑ k, |c k|) + 1,(ht.eventually (gt_mem_nhds (lt_add_one _))).mono fun q hq => ?_⟩
  have ha : p.peak q ≤ ∑ i, |p.w q i| := ciSup_le (p.ampBound q)
  apply (mul_le_mul_of_nonneg_left ha (sq_nonneg q)).trans
  rw [mul_sum]
  simpa only [abs_mul, abs_of_nonneg (sq_nonneg q)] using le_of_lt hq

def coord (p : Pair V) (R : Matrix (J V) (J V) ℝ) (i : J V) :=
  R (mid p.a) i * R (mid p.b) i

lemma moment (e : J V → ℝ)
    (he : ∀ i, mass R i ≠ 1 → Tendsto (fun q => p.E q i) F (𝓝 (e i))) (n : ℕ) :
    ∑ i, e i ^ n * coord p R i = p.C n := by
  have hh (i : J V) (k : V) (l : ℕ) :
      e i ^ l * R (mid k) i = ∑ j, (p.B^l) k j * R (mid j) i := by
    by_cases hi : mass R i = 1
    · simp [h.high i hi]
    obtain ⟨hu,hv,_⟩ := h.low i hi
    induction l with
    | zero => simp [Matrix.one_apply, ite_mul]
    | succ l ih =>
      have ht := (((tendsto_const_nhds (x := (p.B^l) k p.a)).mul (h.cv u i)).add
        ((tendsto_const_nhds (x := (p.B^l) k p.b)).mul (h.cv v i))).add (h.zlim i (l+1) k)
      simp only [hu,hv,mul_zero,zero_add] at ht
      rw [pow_succ',mul_assoc,ih]
      exact tendsto_nhds_unique ((he i hi).mul (h.zlim i l k))
        (ht.congr fun q => (p.recZ q i l k).symm)
  simp only [coord,← mul_assoc,hh,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,h.row,mid,Option.some.injEq]
  simp [C]

omit h [DecidableEq V] in
lemma moments_zero (e a : J V → ℝ)
    (ha : ∀ t : ℝ, ∑ i, (a i : ℂ) * ph (e i) t = 0) (n : ℕ) :
    ∑ i, e i ^ n * a i = 0 := by
  have aux (k : ℕ) (t : ℝ) :
      ∑ i, ((↑(e i ^ k * a i) : ℂ) * ph (e i) t) = 0 := by
    induction k generalizing t with
    | zero => simpa using ha t
    | succ k ih =>
      have hd (i : J V) : HasDerivAt
          (fun s : ℝ => (↑(e i ^ k * a i) : ℂ) * ph (e i) s)
          ((↑(e i ^ k * a i) : ℂ) * (ph (e i) t * (↑(e i) * I))) t := by
        simpa [ph] using ((((hasDerivAt_id' t).const_mul (e i)).ofReal_comp.mul_const I).cexp.const_mul
          (↑(e i ^ k * a i) : ℂ))
      have hd' := HasDerivAt.sum (u := univ) (fun i _ => hd i)
      have hz := hd'.unique (show HasDerivAt (fun s : ℝ =>
          ∑ i, (↑(e i ^ k * a i) : ℂ) * ph (e i) s) 0 t from by
            simp_rw [ih]; exact hasDerivAt_const t (0:ℂ))
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [zero_mul,← hz,sum_mul]
      exact sum_congr rfl fun i _ => by push_cast; ring
  have ht := aux n 0
  simp only [ph,mul_zero,ofReal_zero,zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_sum] at ht
  exact_mod_cast ht


omit h [F.NeBot] in
lemma phaseLimit {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f F (𝓝 a)) (t : ℝ) :
    Tendsto (fun q => ph (f q) t) F (𝓝 (ph a t)) :=
  (show Continuous (fun s => ph s t) by unfold ph; fun_prop).continuousAt.tendsto.comp hf

/-- Adding the signals at t and t + π/q removes the two high frequencies in the limit. -/
lemma nonzero (o : p.Order m r) (hr : 2 ≤ r)
    (hz : Tendsto (fun q => q^2 * p.peak q) F (𝓝 0)) : False := by
  have small (t : ℝ → ℝ) :
      Tendsto (fun q => (↑(q^2 : ℝ) : ℂ) * p.amp q (t q)) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg q)]
    exact mul_le_mul_of_nonneg_left (p.bounded q _) (sq_nonneg q)
  have ex (i : J V) : ∃ e, mass R i ≠ 1 → Tendsto (fun q => p.E q i) F (𝓝 e) := by
    by_cases hi : mass R i = 1
    · exact ⟨0,fun a => (a hi).elim⟩
    obtain ⟨e,t⟩ := (h.low i hi).2.2.1
    exact ⟨e,fun _ => t⟩
  choose e he using ex
  have gone (t : ℝ) : ∑ i, (coord p R i : ℂ) * ph (e i) t = 0 := by
    have term (i : J V) : Tendsto (fun q =>
        (↑(q^2 * p.w q i) : ℂ) * (1 + ph (p.E q i / q) Real.pi) * ph (p.E q i) t) F
        (𝓝 (2 * (coord p R i : ℂ) * ph (e i) t)) := by
      by_cases hi : mass R i = 1
      · obtain ⟨c,hc⟩ := h.weight o hr i
        have ht := (tendsto_ofReal_iff.mpr hc).mul
          ((tendsto_const_nhds (x := (1:ℂ))).add (phaseLimit (h.ratio i hi) Real.pi))
        rw [show ph 1 Real.pi = -1 by simp [ph,Complex.exp_pi_mul_I],add_neg_cancel,mul_zero] at ht
        simp only [coord,h.high i hi,zero_mul,ofReal_zero,mul_zero]
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [norm_mul,phnorm,mul_one]
        simpa [norm_mul] using ht.norm
      have hd := (he i hi).mul h.inv
      simp only [mul_zero,← div_eq_mul_inv] at hd
      have ht := ((tendsto_ofReal_iff.mpr (h.low i hi).2.2.2).mul
        ((tendsto_const_nhds (x := (1:ℂ))).add (phaseLimit hd Real.pi))).mul (phaseLimit (he i hi) t)
      rw [show ph 0 Real.pi = 1 by simp [ph],one_add_one_eq_two,mul_comm _ (2:ℂ)] at ht
      exact ht
    have lim := tendsto_finset_sum univ fun i _ => term i
    have zero := (small (fun _ => t)).add (small (fun q => Real.pi/q+t))
    rw [add_zero] at zero
    have eq : 2 * (∑ i, (coord p R i : ℂ) * ph (e i) t) = 0 := by
      simp only [mul_sum,← mul_assoc]
      apply tendsto_nhds_unique lim (zero.congr ?_)
      intro q
      unfold amp
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [phadd,show ph (p.E q i) (Real.pi / q) = ph (p.E q i / q) Real.pi by
          unfold ph; rw [← mul_div_assoc,div_mul_eq_mul_div]]
      push_cast
      ring
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  have hc := moments_zero e (coord p R) gone (m+r)
  rw [h.moment e he,o.path] at hc
  exact one_ne_zero hc
end Frame
end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]
namespace Pair
variable {p : Pair V} {F : Filter ℝ} [F.NeBot] {R : Matrix (J V) (J V) ℝ}

variable {m r : ℕ}

lemma upperBound (o : p.Order m r) (hr : 2 ≤ r) :
    ∃ b : ℝ, ∀ᶠ q in atTop, q^2 * p.peak q ≤ b := by
  by_contra hn
  have bad (b : ℝ) : ∃ q ≥ b, b < q^2 * p.peak q := by
    by_contra! h
    exact hn ⟨b,(eventually_ge_atTop b).mono fun q hq => h q hq⟩
  choose g hg hb using bad
  have tg : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  obtain ⟨G,hG⟩ := (exists_ultrafilter_iff (f := Filter.map g atTop)).mpr inferInstance
  obtain ⟨R,h⟩ := frame_exists p G (hG.trans tg)
  obtain ⟨b,ht⟩ := h.upper o hr
  have hh : ∀ᶠ q in (G : Filter ℝ), b < q^2 * p.peak q :=
    hG (show ∀ᶠ q in Filter.map g atTop, b < q^2 * p.peak q from
      eventually_map.mpr ((eventually_ge_atTop b).mono fun x hx => hx.trans_lt (hb x)))
  obtain ⟨_,h1,h2⟩ := (ht.and hh).exists
  exact (not_le_of_gt h2) h1

lemma lowerBound (o : p.Order m r) (hr : 2 ≤ r) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ q in atTop, a ≤ q^2 * p.peak q := by
  by_contra hn
  have bad (x : ℝ) : ∃ q ≥ x, q^2 * p.peak q < (|x|+1)⁻¹ := by
    by_contra! h
    exact hn ⟨(|x|+1)⁻¹,by positivity,(eventually_ge_atTop x).mono fun q hq => h q hq⟩
  choose g hg hb using bad
  have tg : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  obtain ⟨G,hG⟩ := (exists_ultrafilter_iff (f := Filter.map g atTop)).mpr inferInstance
  obtain ⟨R,h⟩ := frame_exists p G (hG.trans tg)
  apply h.nonzero o hr
  apply Tendsto.mono_left _ hG
  rw [tendsto_map'_iff]
  apply squeeze_zero (fun x => mul_nonneg (sq_nonneg _) (p.pos _)) (fun x => (hb x).le)
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun x => (le_abs_self x).trans (le_add_of_nonneg_right zero_le_one)) tendsto_id)

theorem sharp (o : p.Order m r) (hr : 2 ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ ∀ᶠ q in atTop, a ≤ q^4 * p.prob q ∧ q^4 * p.prob q ≤ b := by
  obtain ⟨a,ha,ta⟩ := lowerBound o hr
  obtain ⟨b,tb⟩ := upperBound o hr
  refine ⟨a^2,b^2,by positivity,?_⟩
  filter_upwards [ta,tb] with q hq hq'
  rw [show q^4 * p.prob q = (q^2 * p.peak q)^2 by unfold prob; ring]
  exact ⟨pow_le_pow_left₀ ha.le hq _,pow_le_pow_left₀ (ha.le.trans hq) hq' _⟩

theorem extinct (o : p.Order m r) (hr : 0 < r) :
    Tendsto p.prob atTop (𝓝 0) := by
  have aux (n : ℕ) (hn : 0 < n) (b : ℝ) (hb : ∀ᶠ q in atTop, q^n * p.prob q ≤ b) :
      Tendsto p.prob atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := b)).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n)
    rw [zero_pow hn.ne',mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun q => sq_nonneg (p.peak q)) ?_ ht
    filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with q hq hp
    rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hq
  by_cases hh : r = 1
  · subst r
    exact aux 2 (by decide) (4 / p.D m ^ 2 + 1) ((first o).eventually (gt_mem_nhds (lt_add_one _)) |>.mono
      fun _ a => le_of_lt a)
  obtain ⟨_,b,_,t⟩ := sharp o (by omega)
  exact aux 4 (by decide) b (t.mono fun _ h => h.2)
end Pair
end Wells
end
open Filter Topology Finset
noncomputable section
namespace Wells
variable {V : Type} [Fintype V] [DecidableEq V]

open SimpleGraph

variable (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V)
/-- Attach new pendant sites at a and b, allowing a = b. -/
def leaves : Pair V := ⟨G.adjMatrix ℝ,G.isSymm_adjMatrix,a,b⟩

theorem treeOrder (ht : G.IsTree) (m r : ℕ) (hl : G.dist a b = m+r)
    (h0 : ∀ j < m, (leaves G a b).D j = 0)
    (hm : r ≠ 0 → (leaves G a b).D m ≠ 0) :
    (leaves G a b).Order m r := by
  refine ⟨h0,hm,?_,?_⟩
  · intro n hn
    change (G.adjMatrix ℝ ^ n) a b = 0
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    haveI : IsEmpty {p : G.Walk a b | p.length = n} := ⟨fun p =>
      (not_le.mpr hn) (by rw [← hl, ← p.property]; exact dist_le p.val)⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero]
  · rw [← hl]
    change (G.adjMatrix ℝ ^ G.dist a b) a b = 1
    rw [G.adjMatrix_pow_apply_eq_card_walk]
    obtain ⟨w,hw⟩ := ht.isConnected.exists_walk_length_eq_dist a b
    haveI : Unique {p : G.Walk a b | p.length = G.dist a b} :=
      ⟨⟨⟨w,hw⟩⟩, fun p => Subtype.ext ((ht.existsUnique_path a b).unique
        (p.val.isPath_of_length_eq_dist p.property) (w.isPath_of_length_eq_dist hw))⟩
    rw [Fintype.card_unique, Nat.cast_one]

theorem treeLimits (ht : G.IsTree) :
    let p := leaves G a b
    let l := G.dist a b
    ((∀ j < l, p.D j = 0) → Tendsto p.prob atTop (𝓝 (4 / (p.D l ^ 2 + 4)))) ∧
    (∀ m r : ℕ, l = m+r → 0 < r → (∀ j < m, p.D j = 0) → p.D m ≠ 0 →
      Tendsto p.prob atTop (𝓝 0) ∧
      (r = 1 → Tendsto (fun q => q^2 * p.prob q) atTop (𝓝 (4 / p.D m ^ 2))) ∧
      (2 ≤ r → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ q in atTop,
        c ≤ q^4 * p.prob q ∧ q^4 * p.prob q ≤ C)) := by
  dsimp only
  constructor
  · intro he
    exact Pair.critical (treeOrder G a b ht _ 0 rfl he (fun h => (h rfl).elim))
  intro m r hl hr he hm
  have o := treeOrder G a b ht m r hl he (fun _ => hm)
  refine ⟨Pair.extinct o hr,?_,Pair.sharp o⟩
  rintro rfl
  exact Pair.first o

theorem treePerfect (ht : G.IsTree)
    (he : ∀ j ≤ G.dist a b, (leaves G a b).D j = 0) :
    Tendsto (leaves G a b).prob atTop (𝓝 1) := by
  have h := (treeLimits G a b ht).1 fun j hj => he j hj.le
  rw [he _ le_rfl] at h
  norm_num at h
  exact h
end Wells

namespace Wells
open Complex
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V]
theorem Pair.halfLine (p : Pair V) (q : ℝ) :
    IsLUB {z : ℝ | ∃ t ≥ (0:ℝ), ‖p.amp q t‖^2 = z} (p.prob q) := by
  constructor
  · rintro _ ⟨t,_,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (p.bounded q t) 2
  intro b hb
  have ht (t : ℝ) (h : 0 ≤ t) : ‖p.amp q t‖^2 ≤ b := hb ⟨t,h,rfl⟩
  have hb' := (sq_nonneg _).trans (ht 0 le_rfl)
  have hh : p.peak q ≤ Real.sqrt b := by
    apply ciSup_le
    intro t
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hb']
    rcases le_total 0 t with h|h
    · exact ht t h
    have ha : p.amp q (-t) = conj (p.amp q t) := by
      simp [Pair.amp,ph,← Complex.exp_conj]
    simpa [ha] using ht (-t) (neg_nonneg.mpr h)
  exact (pow_le_pow_left₀ (p.pos q) hh 2).trans_eq (Real.sq_sqrt hb')

/-- The two-site edge in the symmetric and antisymmetric spectral basis. -/
def edgeAmp (q t : ℝ) := (ph (q+1) t - ph (q-1) t) / 2

theorem edge (q : ℝ) : IsGreatest {z : ℝ | ∃ t ≥ (0:ℝ), ‖edgeAmp q t‖^2 = z} 1 := by
  constructor
  · refine ⟨Real.pi / 2,by positivity,?_⟩
    have ht : ph (q+1) (Real.pi / 2) = -ph (q-1) (Real.pi / 2) := by
      have e : (q+1)*(Real.pi / 2) = Real.pi + (q-1)*(Real.pi / 2) := by ring
      simp [ph,e,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    unfold edgeAmp
    rw [ht,show ∀ x : ℂ, (-x-x)/2 = -x by intro x; ring]
    simp
  · rintro _ ⟨t,_,rfl⟩
    have h : ‖edgeAmp q t‖ ≤ 1 := by
      unfold edgeAmp
      rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
      exact (norm_sub_le _ _).trans (by simp; norm_num)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow _)
end Wells
#print axioms Wells.treeLimits
#print axioms Wells.treePerfect
#print axioms Wells.Pair.halfLine
#print axioms Wells.edge
