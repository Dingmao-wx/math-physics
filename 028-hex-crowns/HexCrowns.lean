import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Twisted hexagonal crowns

Theorems in namespace HexCrowns. The input to the counting theorem is
Central, expressed in local radial and tangential coordinates.
The final section prints the dependencies of the main results.
-/

/-! ## 1. Certified fixed point arithmetic -/

/- Outward rounded intervals. Every endpoint represents an integer
   multiple of one millionth. All closed checks are kernel reductions. -/
namespace HexCrowns

structure Box where
  lo : ℤ
  hi : ℤ

namespace Box
def N : ℤ := 1000000
noncomputable def val (n : ℤ) : ℝ := (n : ℝ) / 1000000
def Mem (b : Box) (x : ℝ) : Prop := val b.lo ≤ x ∧ x ≤ val b.hi
def pt (n : ℤ) : Box := ⟨n*N, n*N⟩
def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo - b.hi, a.hi - b.lo⟩

def low (a b : Box) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def high (a b : Box) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def mul (a b : Box) : Box := ⟨low a b / N, high a b / N + 1⟩
instance : Add Box := ⟨add⟩
instance : Sub Box := ⟨sub⟩
instance : Mul Box := ⟨mul⟩

variable {a b : Box} {x y : ℝ}

theorem const (i : ℤ) : (pt i).Mem i := by
  simp [Mem, pt, val, N]

theorem Mem.pos (hx : a.Mem x) (h : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (by unfold val; positivity) hx.1

theorem Mem.neg (hx : a.Mem x) (h : a.hi < 0) : x < 0 :=
  lt_of_le_of_lt hx.2 (div_neg_of_neg_of_pos (by exact_mod_cast h) (by norm_num))

theorem Mem.add (hx : a.Mem x) (hy : b.Mem y) : (a+b).Mem (x+y) := by
  change (Box.add a b).Mem _
  simp only [Mem, Box.add, val, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Mem.sub (hx : a.Mem x) (hy : b.Mem y) : (a-b).Mem (x-y) := by
  change (Box.sub a b).Mem _
  simp only [Mem, Box.sub, val, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem corners {l h i j u v : ℝ} (hx : l ≤ x ∧ x ≤ h)
    (hy : i ≤ y ∧ y ≤ j)
    (a : u ≤ l*i ∧ l*i ≤ v) (b : u ≤ l*j ∧ l*j ≤ v)
    (c : u ≤ h*i ∧ h*i ≤ v) (d : u ≤ h*j ∧ h*j ≤ v) :
    u ≤ x*y ∧ x*y ≤ v := by
  have edge (z : ℝ) (p : u ≤ z*i ∧ z*i ≤ v) (q : u ≤ z*j ∧ z*j ≤ v) :
      u ≤ z*y ∧ z*y ≤ v := by
    rcases le_total 0 z with hz | hz
    · exact ⟨p.1.trans (mul_le_mul_of_nonneg_left hy.1 hz),
        (mul_le_mul_of_nonneg_left hy.2 hz).trans q.2⟩
    · exact ⟨q.1.trans (mul_le_mul_of_nonpos_left hy.2 hz),
        (mul_le_mul_of_nonpos_left hy.1 hz).trans p.2⟩
  have L := edge l a b
  have H := edge h c d
  rcases le_total 0 y with hy' | hy'
  · exact ⟨L.1.trans (mul_le_mul_of_nonneg_right hx.1 hy'),
      (mul_le_mul_of_nonneg_right hx.2 hy').trans H.2⟩
  · exact ⟨H.1.trans (mul_le_mul_of_nonpos_right hx.2 hy'),
      (mul_le_mul_of_nonpos_right hx.1 hy').trans L.2⟩

theorem Mem.mul (hx : a.Mem x) (hy : b.Mem y) : (a*b).Mem (x*y) := by
  have bound (i j : ℤ) (p : low a b ≤ i*j) (q : i*j ≤ high a b) :
      val (Box.mul a b).lo ≤ val i * val j ∧ val i * val j ≤ val (Box.mul a b).hi := by
    have hn : 0 < N := by decide
    have hl : (Box.mul a b).lo * N ≤ i*j := (Int.ediv_mul_le _ hn.ne').trans p
    have hu : i*j ≤ (Box.mul a b).hi * N :=
      q.trans (Int.lt_ediv_add_one_mul_self _ hn).le
    have h1 : ((Box.mul a b).lo : ℝ) * 1000000 ≤ (i:ℝ)*j := by
      unfold N at hl; exact_mod_cast hl
    have h2 : (i:ℝ)*j ≤ ((Box.mul a b).hi : ℝ) * 1000000 := by
      unfold N at hu; exact_mod_cast hu
    unfold val
    constructor <;> linarith only [h1, h2]
  apply corners hx hy
  · exact bound _ _ (min_le_of_left_le (min_le_left _ _)) (le_max_of_le_left (le_max_left _ _))
  · exact bound _ _ (min_le_of_left_le (min_le_right _ _)) (le_max_of_le_left (le_max_right _ _))
  · exact bound _ _ (min_le_of_right_le (min_le_left _ _)) (le_max_of_le_right (le_max_left _ _))
  · exact bound _ _ (min_le_of_right_le (min_le_right _ _)) (le_max_of_le_right (le_max_right _ _))

/-- Proposed bounds for 3/q and q^(-3/2). The correctness proof
    only uses the cross-multiplied tests below. -/
def ratio (q : Box) : Box := ⟨3*N^2/q.hi, 3*N^2/q.lo+1⟩
def refineRoot (n : ℕ) : ℕ → ℕ
  | 0 => 1000000
  | j+1 => let r := refineRoot n j; (r + n/r)/2

def guess (k : ℤ) : ℤ := refineRoot ((N^5/k^3).toNat) 10
def weight (q : Box) : Box := ⟨guess q.hi, guess q.lo + 1⟩

def Valid (q : Box) : Prop :=
  0 < q.lo ∧ 0 ≤ q.ratio.lo ∧ 0 ≤ q.ratio.hi ∧
  q.ratio.lo * q.hi ≤ 3*N^2 ∧ 3*N^2 ≤ q.ratio.hi * q.lo ∧
  0 ≤ q.weight.lo ∧ 0 ≤ q.weight.hi ∧
  q.weight.lo^2 * q.hi^3 ≤ N^5 ∧ N^5 ≤ q.weight.hi^2 * q.lo^3

instance (q : Box) : Decidable q.Valid := by unfold Valid; infer_instance

private theorem nn {i : ℤ} (h : 0 ≤ i) : 0 ≤ val i := by unfold val; positivity

theorem Mem.ratio (hx : a.Mem x) (hv : a.Valid) : a.ratio.Mem (3/x) := by
  obtain ⟨hp,hl,hu,h1,h2,_⟩ := hv
  have p := hx.pos hp
  constructor
  · apply (le_div_iff₀ p).2
    apply (mul_le_mul_of_nonneg_left hx.2 (nn hl)).trans
    unfold val
    rw [div_mul_div_comm, div_le_iff₀ (by norm_num : (0:ℝ) < 1000000 * 1000000)]
    unfold N at h1
    rw [← sq]
    exact_mod_cast h1
  · apply (div_le_iff₀ p).2
    apply le_trans _ (mul_le_mul_of_nonneg_left hx.1 (nn hu))
    unfold val
    rw [div_mul_div_comm, le_div_iff₀ (by norm_num : (0:ℝ) < 1000000 * 1000000)]
    unfold N at h2
    rw [← sq]
    exact_mod_cast h2

theorem Mem.weight (hx : a.Mem x) (hv : a.Valid) :
    a.weight.Mem (1 / (Real.sqrt x)^3) := by
  obtain ⟨hp,_,_,_,_,hl,hu,h1,h2⟩ := hv
  have p := hx.pos hp
  have ps : 0 < (Real.sqrt x)^3 := by positivity
  have e : ((Real.sqrt x)^3)^2 = x^3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt p.le]
  have hL : val a.weight.lo ^ 2 * val a.hi ^ 3 ≤ 1 := by
    unfold val
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, div_le_one (by norm_num)]
    unfold N at h1
    exact_mod_cast h1
  have hU : 1 ≤ val a.weight.hi ^ 2 * val a.lo ^ 3 := by
    unfold val
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, one_le_div (by norm_num)]
    unfold N at h2
    exact_mod_cast h2
  constructor
  · apply (le_div_iff₀ ps).2
    apply (sq_le_sq₀ (mul_nonneg (nn hl) ps.le) zero_le_one).mp
    rw [mul_pow, e, one_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le hx.2 3) (sq_nonneg _)).trans hL
  · apply (div_le_iff₀ ps).2
    apply (sq_le_sq₀ zero_le_one (mul_nonneg (nn hu) ps.le)).mp
    rw [mul_pow, e, one_pow]
    exact hU.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (nn hp.le) hx.1 3) (sq_nonneg _))

end Box
end HexCrowns

/-! ## 2. The six angular terms and inversion symmetry -/

noncomputable section
namespace HexCrowns

def P : ℝ := Real.sqrt 3 / 2
def M : ℝ := -(Real.sqrt 3 / 2)
def S : ℝ := 5/4 + Real.sqrt 3 / 3
def Q (c x : ℝ) := (x-c)*(x-c) + (1-c*c)
def w (c x : ℝ) := 1 / (Real.sqrt (Q c x))^3

def f (c x : ℝ) := (x-c)*w c x
def g (c x : ℝ) := (1-x*c)*w c x
def df (c x : ℝ) := ((x-c)*(x-c)*(3/Q c x)-1)*w c x
def d (c x : ℝ) := ((1-x*c)*(1-x*c)*(3/Q c x)-x*c)*w c x
def sixSum (k : ℝ → ℝ → ℝ) (x : ℝ) := 2*k P x + 2*k M x + 2*k 0 x

def F (x : ℝ) := S*x - sixSum f x
def G (x : ℝ) := S - x^3 * sixSum g x
def A (x : ℝ) := x^2 * F x
def F₁ (x : ℝ) := S + sixSum df x
def D (x : ℝ) := sixSum d x
def W (x : ℝ) := (2*F x+x*F₁ x)*G x + x^3*F x*D x

def Root (m x : ℝ) : Prop := 0 < x ∧ A x = m*G x

theorem q_eq (c x : ℝ) : Q c x = 1 + x^2 - 2*x*c := by unfold Q; ring
theorem threeSq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem threeBound : 1.732050 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1.732051 := by
  have := Real.sqrt_nonneg 3
  constructor <;> nlinarith [threeSq]

theorem Spos : 0 < S := by unfold S; positivity

theorem qpos {c x : ℝ} (hc : c < 1) (hx : 0 ≤ x) : 0 < Q c x := by
  rw [q_eq]
  rcases hx.eq_or_lt with he | ht
  · rw [← he]; norm_num
  · nlinarith [sq_nonneg (x-1), mul_pos ht (sub_pos.mpr hc)]

theorem Plt : P < 1 := by unfold P; linarith [threeBound.2]
theorem Mlt : M < 1 := by unfold M; linarith [threeBound.1]

theorem Fzero : F 0 = 0 := by
  norm_num [F,sixSum,f,w,q_eq,P,M]
theorem Azero : A 0 = 0 := by simp [A]
theorem Gzero : G 0 = S := by simp [G]
theorem Aone : A 1 = G 1 := by simp [A,F,G,sixSum,f,g]

theorem w_inv {c x : ℝ} (hx : 0 < x) : w c x⁻¹ = x^3 * w c x := by
  have h : Q c x⁻¹ = Q c x / x^2 := by
    rw [q_eq, q_eq]
    field_simp
    ring
  unfold w
  rw [h, Real.sqrt_div' _ (sq_nonneg x), Real.sqrt_sq hx.le, div_pow]
  rw [one_div, inv_div, one_div, div_eq_mul_inv]

theorem invF {x : ℝ} (hx : 0 < x) : x * F x⁻¹ = G x := by
  have aux (c : ℝ) : x * f c x⁻¹ = x^3*g c x := by
    unfold f g
    rw [w_inv hx]
    field_simp
    ring
  unfold F G sixSum
  rw [mul_sub, ← mul_assoc, mul_comm x S, mul_inv_cancel_right₀ hx.ne']
  linear_combination -2 * aux P - 2 * aux M - 2 * aux 0

theorem swap {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    Root m x ↔ Root m⁻¹ x⁻¹ := by
  have h1 := invF hx
  have h2 := invF (inv_pos.mpr hx)
  rw [inv_inv] at h2
  simp only [Root, hx, inv_pos.mpr hx, true_and, A, ← h2, ← h1]
  field_simp
  constructor <;> intro h <;> linarith

end HexCrowns
end

/-! ## 3. Eleven closed interval certificates -/

namespace HexCrowns

namespace Box

def pB : Box := ⟨866025,866026⟩
def mB : Box := ⟨-866026,-866025⟩
def sB : Box := ⟨1827350,1827351⟩

theorem pmem : pB.Mem P := by
  norm_num [Mem, val, P, pB]
  constructor <;> linarith [threeBound.1, threeBound.2]

theorem mmem : mB.Mem M := by
  norm_num [Mem, val, M, mB]
  constructor <;> linarith [threeBound.1, threeBound.2]

theorem smem : sB.Mem S := by
  norm_num [Mem, val, sB, S]
  constructor <;> linarith [threeBound.1, threeBound.2]

theorem one : (pt 1).Mem 1 := by exact_mod_cast const 1
theorem two : (pt 2).Mem 2 := by exact_mod_cast const 2
theorem zeroMem : (pt 0).Mem 0 := by exact_mod_cast const 0

def q (c a : Box) := (a-c)*(a-c)+(pt 1-c*c)
def fb (c a : Box) := (a-c)*(q c a).weight
def gb (c a : Box) := (pt 1-a*c)*(q c a).weight
def dfb (c a : Box) := ((a-c)*(a-c)*(q c a).ratio-pt 1)*(q c a).weight
def db (c a : Box) := ((pt 1-a*c)*(pt 1-a*c)*(q c a).ratio-a*c)*(q c a).weight
def sixSumB (k : Box → Box → Box) (a : Box) :=
  pt 2*k pB a + pt 2*k mB a + pt 2*k (pt 0) a
def FB (a : Box) := sB*a - sixSumB fb a
def GB (a : Box) := sB - a*a*a*sixSumB gb a
def F₁B (a : Box) := sB + sixSumB dfb a
def DB (a : Box) := sixSumB db a
def WB (a : Box) := (pt 2*FB a+a*F₁B a)*GB a + a*a*a*FB a*DB a

def Good (a : Box) : Prop :=
  (q pB a).Valid ∧ (q mB a).Valid ∧ (q (pt 0) a).Valid
instance (a : Box) : Decidable a.Good := by unfold Good; infer_instance

variable {a b : Box} {x c : ℝ}

theorem Mem.q (hx : a.Mem x) (hc : b.Mem c) : (Box.q b a).Mem (Q c x) :=
  ((hx.sub hc).mul (hx.sub hc)).add (one.sub (hc.mul hc))

theorem Mem.sixSum {k : ℝ → ℝ → ℝ} {kb : Box → Box → Box} (_hx : a.Mem x) (h : a.Good)
    (hterm : ∀ {b : Box} {c : ℝ}, b.Mem c → (Box.q b a).Valid → (kb b a).Mem (k c x)) :
    (sixSumB kb a).Mem (HexCrowns.sixSum k x) :=
  ((two.mul (hterm pmem h.1)).add (two.mul (hterm mmem h.2.1))).add (two.mul (hterm zeroMem h.2.2))

theorem Mem.F (hx : a.Mem x) (h : a.Good) : (FB a).Mem (HexCrowns.F x) := by
  apply (smem.mul hx).sub
  apply hx.sixSum h
  intro b c hc hv
  exact (hx.sub hc).mul ((hx.q hc).weight hv)

theorem Mem.cube (hx : a.Mem x) : (a*a*a).Mem (x^3) := by
  rw [pow_succ, sq]
  exact (hx.mul hx).mul hx

theorem Mem.G (hx : a.Mem x) (h : a.Good) : (GB a).Mem (HexCrowns.G x) := by
  apply smem.sub
  apply hx.cube.mul
  apply hx.sixSum h
  intro b c hc hv
  exact (one.sub (hx.mul hc)).mul ((hx.q hc).weight hv)

theorem Mem.F₁ (hx : a.Mem x) (h : a.Good) : (F₁B a).Mem (HexCrowns.F₁ x) := by
  apply smem.add
  apply hx.sixSum h
  intro b c hc hv
  have u := hx.sub hc
  have r := hx.q hc
  exact (((u.mul u).mul (r.ratio hv)).sub one).mul (r.weight hv)

theorem Mem.D (hx : a.Mem x) (h : a.Good) : (DB a).Mem (HexCrowns.D x) := by
  apply hx.sixSum h
  intro b c hc hv
  have v := one.sub (hx.mul hc)
  have r := hx.q hc
  exact (((v.mul v).mul (r.ratio hv)).sub (hx.mul hc)).mul (r.weight hv)

theorem Mem.W (hx : a.Mem x) (h : a.Good) : (WB a).Mem (HexCrowns.W x) :=
  (((two.mul (hx.F h)).add (hx.mul (hx.F₁ h))).mul (hx.G h)).add
    ((hx.cube.mul (hx.F h)).mul (hx.D h))

end Box

open Box
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem early {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/4) :
    0 < F₁ x ∧ 0 < G x ∧ 0 < D x := by
  let b : Box := ⟨0,250000⟩
  have hx : b.Mem x := by norm_num [b, Mem, val]; constructor <;> linarith
  have h : b.Good ∧ 0 < (F₁B b).lo ∧ 0 < (GB b).lo ∧ 0 < (DB b).lo := by
    unfold b
    decide +kernel
  exact ⟨(hx.F₁ h.1).pos h.2.1, (hx.G h.1).pos h.2.2.1, (hx.D h.1).pos h.2.2.2⟩

private theorem leftBox {x : ℝ} (b : Box) (hx : b.Mem x)
    (h : b.Good ∧ 0 < (WB b).lo ∧ 0 < (FB b).lo) : 0 < W x ∧ 0 < F x :=
  ⟨(hx.W h.1).pos h.2.1, (hx.F h.1).pos h.2.2⟩

private theorem rightBox {x : ℝ} (b : Box) (hx : b.Mem x)
    (h : b.Good ∧ 0 < (WB b).lo ∧ (GB b).hi < 0) : 0 < W x ∧ G x < 0 :=
  ⟨(hx.W h.1).pos h.2.1, (hx.G h.1).neg h.2.2⟩

theorem leftCert {x : ℝ} (hl : 1/4 ≤ x) (hu : x ≤ 3/4) :
    0 < W x ∧ 0 < F x := by
  by_cases h6 : x ≤ 6/16
  · exact leftBox ⟨250000,375000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h8 : x ≤ 8/16
  · exact leftBox ⟨375000,500000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h9 : x ≤ 9/16
  · exact leftBox ⟨500000,562500⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h10 : x ≤ 10/16
  · exact leftBox ⟨562500,625000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h11 : x ≤ 11/16
  · exact leftBox ⟨625000,687500⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  exact leftBox ⟨687500,750000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)

theorem rightCert {x : ℝ} (hl : 3/4 ≤ x) (hu : x ≤ 1) :
    0 < W x ∧ G x < 0 := by
  by_cases h13 : x ≤ 13/16
  · exact rightBox ⟨750000,812500⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h14 : x ≤ 14/16
  · exact rightBox ⟨812500,875000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  by_cases h15 : x ≤ 15/16
  · exact rightBox ⟨875000,937500⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)
  exact rightBox ⟨937500,1000000⟩ (by norm_num [Mem,val]; constructor <;> linarith) (by decide +kernel)

end HexCrowns

/-! ## 4. The differential identity and two monotone ratios -/

namespace HexCrowns
open Set

theorem hw {x c : ℝ} (hc : c < 1) (hx : 0 ≤ x) :
    HasDerivAt (w c) (-(x-c)*(3/Q c x)*w c x) x := by
  have hq : HasDerivAt (Q c) (2*(x-c)) x := by
    have u := (hasDerivAt_id' x).sub_const c
    convert (u.mul u).add_const (1-c*c) using 1
    ring
  have hp := qpos hc hx
  have hs := Real.sqrt_pos.mpr hp
  unfold w
  convert (hasDerivAt_const x (1 : ℝ)).div ((hq.sqrt hp.ne').pow 3)
    (pow_ne_zero 3 hs.ne') using 1
  have e := Real.sq_sqrt hp.le
  field_simp
  generalize Real.sqrt (Q c x) = z at e ⊢
  rw [← e]
  ring

theorem hf {x c : ℝ} (hc : c < 1) (hx : 0 ≤ x) :
    HasDerivAt (f c) (-df c x) x := by
  convert ((hasDerivAt_id' x).sub_const c).mul (hw hc hx) using 1
  unfold df
  ring

noncomputable def g₁ (c x : ℝ) :=
  -c*w c x + (1-x*c)*(-(x-c)*(3/Q c x)*w c x)

theorem hg {x c : ℝ} (hc : c < 1) (hx : 0 ≤ x) :
    HasDerivAt (g c) (g₁ c x) x := by
  convert (((hasDerivAt_id' x).mul_const c).const_sub 1).mul (hw hc hx) using 1
  unfold g₁
  ring

theorem d_eq {x c : ℝ} (hc : c < 1) (hx : 0 ≤ x) :
    d c x = 3*g c x + x*g₁ c x := by
  have hp := qpos hc hx
  unfold d g g₁
  field_simp
  rw [q_eq]
  ring

theorem sixSum_deriv {k k₁ : ℝ → ℝ → ℝ} {x : ℝ}
    (h : ∀ c : ℝ, c < 1 → HasDerivAt (k c) (k₁ c x) x) :
    HasDerivAt (sixSum k) (sixSum k₁ x) x :=
  (((h P Plt).const_mul 2).add ((h M Mlt).const_mul 2)).add ((h 0 (by norm_num)).const_mul 2)

theorem hF {x : ℝ} (hx : 0 ≤ x) : HasDerivAt F (F₁ x) x := by
  have h := sixSum_deriv (k := f) (k₁ := fun c y => -df c y) (x := x)
    (fun _ hc => hf hc hx)
  convert ((hasDerivAt_id' x).const_mul S).sub h using 1
  unfold F₁ sixSum
  ring

theorem hG {x : ℝ} (hx : 0 ≤ x) : HasDerivAt G (-(x^2)*D x) x := by
  have h := sixSum_deriv (k := g) (k₁ := g₁) (x := x) (fun _ hc => hg hc hx)
  convert (((hasDerivAt_id' x).pow 3).mul h).const_sub S using 1
  unfold D sixSum
  rw [d_eq Plt hx, d_eq Mlt hx, d_eq (by norm_num : (0:ℝ) < 1) hx]
  ring

theorem hA {x : ℝ} (hx : 0 ≤ x) : HasDerivAt A (x*(2*F x+x*F₁ x)) x := by
  convert ((hasDerivAt_id' x).pow 2).mul (hF hx) using 1
  ring


abbrev L := Ioc (0:ℝ) (3/4)
abbrev R := Icc (3/4:ℝ) 1

theorem F_start {x : ℝ} (hp : 0 < x) (hu : x ≤ 1/4) : 0 < F x := by
  have h : StrictMonoOn F (Icc 0 (1/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y hy => (hF hy.1).continuousAt.continuousWithinAt
    · intro y hy
      have h := interior_subset hy
      rw [(hF h.1).deriv]
      exact (early h.1 h.2).1
  rw [← Fzero]
  exact h ⟨le_rfl, by norm_num⟩ ⟨hp.le,hu⟩ hp

theorem F_left {x : ℝ} (h : x ∈ L) : 0 < F x := by
  rcases le_total x (1/4) with hx | hx
  · exact F_start h.1 hx
  · exact (leftCert hx h.2).2

theorem A_left {x : ℝ} (h : x ∈ L) : 0 < A x :=
  mul_pos (pow_pos h.1 _) (F_left h)

theorem G_right {x : ℝ} (h : x ∈ R) : G x < 0 := (rightCert h.1 h.2).2

theorem W_pos {x : ℝ} (hp : 0 < x) (hu : x ≤ 1) : 0 < W x := by
  rcases le_total x (1/4) with hx | hx
  · obtain ⟨hf,hg,hd⟩ := early hp.le hx
    have := F_start hp hx
    unfold W
    positivity
  rcases le_total x (3/4) with hy | hy
  · exact (leftCert hx hy).1
  · exact (rightCert hy hu).1

theorem Rpos {x : ℝ} (h : x ∈ R) : 0 < x :=
  lt_of_lt_of_le (by norm_num) h.1

theorem antiL : StrictAntiOn (fun x => G x / A x) L := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    exact ((hG hx.1.le).div (hA hx.1.le) (A_left hx).ne').continuousAt.continuousWithinAt
  · intro x hx
    have h : x ∈ L := interior_subset hx
    rw [((hG h.1.le).div (hA h.1.le) (A_left h).ne').deriv]
    apply div_neg_of_neg_of_pos _ (pow_pos (A_left h) _)
    have e := mul_pos h.1 (W_pos h.1 (h.2.trans (by norm_num)))
    unfold W at e
    unfold A
    linarith only [e]

theorem monoR : StrictMonoOn (fun x => A x / G x) R := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    have p := (Rpos hx).le
    exact ((hA p).div (hG p) (G_right hx).ne).continuousAt.continuousWithinAt
  · intro x hx
    have h : x ∈ R := interior_subset hx
    have p := Rpos h
    rw [((hA p.le).div (hG p.le) (G_right h).ne).deriv]
    apply div_pos _ (sq_pos_of_ne_zero (G_right h).ne)
    have e := mul_pos p (W_pos p h.2)
    unfold W at e
    unfold A
    linarith only [e]

end HexCrowns

/-! ## 5. Existence and uniqueness on the two half-intervals -/

namespace HexCrowns
open Set

theorem cutL : (3/4:ℝ) ∈ L := ⟨by norm_num, le_rfl⟩
theorem cutR : (3/4:ℝ) ∈ R := ⟨le_rfl, by norm_num⟩
theorem endR : (1:ℝ) ∈ R := ⟨by norm_num, le_rfl⟩

theorem endRatio : A 1 / G 1 = 1 := by rw [Aone, div_self (G_right endR).ne]
theorem cutRatio : A (3/4) / G (3/4) < 0 :=
  div_neg_of_pos_of_neg (A_left cutL) (G_right cutR)

theorem leftTarget {t : ℝ} (ht : 0 ≤ t) :
    ∃ a ∈ Ioo (0:ℝ) (3/4), G a / A a = t := by
  let E (x : ℝ) := G x - t * A x
  have cont : ContinuousOn E (Icc 0 (3/4)) := by
    intro x hx
    exact ((hG hx.1).sub ((hA hx.1).const_mul t)).continuousAt.continuousWithinAt
  have hi : E 0 > 0 := by simpa [E,Gzero,Azero] using Spos
  have lo : E (3/4) < 0 :=
    sub_neg.mpr ((G_right cutR).trans_le (mul_nonneg ht (A_left cutL).le))
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 3/4)
    cont (show (0:ℝ) ∈ Icc (E (3/4)) (E 0) from ⟨lo.le,hi.le⟩)
  have ap : 0 < a := ha.1.lt_of_ne (by intro he; subst a; exact hi.ne e.symm)
  have au : a < 3/4 := ha.2.lt_of_ne (by intro he; subst a; exact lo.ne e)
  exact ⟨a,⟨ap,au⟩,(div_eq_iff (A_left ⟨ap,au.le⟩).ne').2 (sub_eq_zero.mp e)⟩

theorem rightTarget {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ a ∈ Ioc (3/4:ℝ) 1, A a / G a = t := by
  have cont : ContinuousOn (fun x => A x / G x) R := by
    intro x hx
    have p := (Rpos hx).le
    exact ((hA p).div (hG p) (G_right hx).ne).continuousAt.continuousWithinAt
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (by norm_num : (3/4:ℝ) ≤ 1)
    cont (show t ∈ Icc (A (3/4) / G (3/4)) (A 1 / G 1) from
      ⟨cutRatio.le.trans ht, by rwa [endRatio]⟩)
  have h : 3/4 < a := ha.1.lt_of_ne (by
    intro he
    have hn := cutRatio
    change A a / G a = t at e
    rw [he, e] at hn
    exact not_lt_of_ge ht hn)
  exact ⟨a, ⟨h,ha.2⟩,e⟩

theorem leftRoot {m x : ℝ} (hm : 0 < m) (hx : x ∈ L) :
    Root m x ↔ G x / A x = m⁻¹ := by
  simp only [Root,hx.1,true_and,div_eq_iff (A_left hx).ne']
  rw [inv_mul_eq_div, eq_div_iff hm.ne', mul_comm (G x), eq_comm]

theorem rightRoot {m x : ℝ} (hx : x ∈ R) :
    Root m x ↔ A x / G x = m := by
  simp only [Root,Rpos hx,true_and,div_eq_iff (G_right hx).ne]

theorem low {m : ℝ} (hm : 0 < m) :
    ∃ a ∈ Ioo (0:ℝ) (3/4), ∀ x ∈ L, Root m x ↔ x = a := by
  obtain ⟨a,ha,e⟩ := leftTarget (inv_pos.mpr hm).le
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [leftRoot hm hx, ← e]
  exact antiL.injOn.eq_iff hx ⟨ha.1,ha.2.le⟩

theorem mid {m : ℝ} (hm : 0 < m) (hu : m ≤ 1) :
    ∃ a ∈ Ioc (3/4:ℝ) 1, ∀ x ∈ R, Root m x ↔ x = a := by
  obtain ⟨a,ha,e⟩ := rightTarget hm.le hu
  refine ⟨a,ha,fun x hx => ?_⟩
  rw [rightRoot hx, ← e]
  exact monoR.injOn.eq_iff hx ⟨ha.1.le,ha.2⟩

theorem noMid {m x : ℝ} (hm : 1 < m) (hx : x ∈ R) : ¬ Root m x := by
  rw [rightRoot hx]
  have h : A x / G x ≤ A 1 / G 1 := monoR.monotoneOn hx endR hx.2
  rw [endRatio] at h
  exact (h.trans_lt hm).ne

end HexCrowns

/-! ## 6. Counting positive roots -/

namespace HexCrowns
open Set

/-- All positive roots, with the mass labels retained. -/
theorem threeRoots {m : ℝ} (hm : 1 < m) :
    ∃ a b c : ℝ, 0 < a ∧ a < 3/4 ∧ 1 < b ∧ b < c ∧
      ∀ x, Root m x ↔ x = a ∨ x = b ∨ x = c := by
  have hp : 0 < m := zero_lt_one.trans hm
  have hq := inv_pos.mpr hp
  have hq1 : m⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm
  obtain ⟨a,ha,ea⟩ := low hp
  obtain ⟨u,hu,eu⟩ := low hq
  obtain ⟨v,hv,ev⟩ := mid hq hq1.le
  have ra := (ea a ⟨ha.1,ha.2.le⟩).2 rfl
  have ru := (eu u ⟨hu.1,hu.2.le⟩).2 rfl
  have vv : v ∈ R := ⟨hv.1.le,hv.2⟩
  have rv := (ev v vv).2 rfl
  have vp := Rpos vv
  have vu : v < 1 := hv.2.lt_of_ne (by
    intro h
    have e := (rightRoot vv).1 rv
    rw [h,endRatio] at e
    exact hq1.ne e.symm)
  refine ⟨a,v⁻¹,u⁻¹,ha.1,ha.2,(one_lt_inv₀ vp).2 vu,
    (inv_lt_inv₀ vp hu.1).2 (hu.2.trans hv.1),fun x => ?_⟩
  constructor
  · intro h
    rcases le_total x (3/4) with hl | hl
    · exact Or.inl ((ea x ⟨h.1,hl⟩).1 h)
    rcases le_total x 1 with hr | hr
    · exact (noMid hm ⟨hl,hr⟩ h).elim
    have k := (swap hp h.1).mp h
    have p : x⁻¹ ≤ 1 := (inv_le_one₀ h.1).2 hr
    rcases le_total x⁻¹ (3/4) with hs | hs
    · right; right
      simpa using congrArg Inv.inv ((eu x⁻¹ ⟨k.1,hs⟩).1 k)
    · right; left
      simpa using congrArg Inv.inv ((ev x⁻¹ ⟨hs,p⟩).1 k)
  · rintro (rfl | rfl | rfl)
    · exact ra
    · simpa using (swap hq vp).mp rv
    · simpa using (swap hq hu.1).mp ru

/-- With equal masses the two non-unit radii form a reciprocal pair. -/
theorem unitRoots :
    ∃ a : ℝ, 0 < a ∧ a < 3/4 ∧ ∀ x, Root 1 x ↔ x = a ∨ x = 1 ∨ x = a⁻¹ := by
  obtain ⟨a,ha,ea⟩ := low (show (0:ℝ) < 1 from zero_lt_one)
  have ra := (ea a ⟨ha.1,ha.2.le⟩).2 rfl
  have half (x : ℝ) (h : Root 1 x) (hu : x ≤ 1) : x = a ∨ x = 1 := by
    rcases le_total x (3/4) with hl | hl
    · exact Or.inl ((ea x ⟨h.1,hl⟩).1 h)
    have hr : x ∈ R := ⟨hl,hu⟩
    exact Or.inr (monoR.injOn hr endR (((rightRoot hr).1 h).trans endRatio.symm))
  refine ⟨a,ha.1,ha.2,fun x => ?_⟩
  constructor
  · intro h
    rcases le_total x 1 with hl | hl
    · rcases half x h hl with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    have k : Root 1 x⁻¹ := by simpa using (swap zero_lt_one h.1).1 h
    rcases half x⁻¹ k ((inv_le_one₀ h.1).2 hl) with e | e
    · right; right; simpa using congrArg Inv.inv e
    · right; left; simpa using congrArg Inv.inv e
  · rintro (rfl | rfl | rfl)
    · exact ra
    · exact ⟨zero_lt_one, by rw [Aone,one_mul]⟩
    · simpa using (swap zero_lt_one ha.1).1 ra

end HexCrowns

/-! ## 7. Newtonian acceleration in vertex coordinates -/

/- Newton's equations in the inward radial and positive tangential
   directions at a vertex. Angles are relative to that vertex. -/
noncomputable section
namespace HexCrowns
open Real

def kernel (r s t : ℝ) := 1 / (√(r^2 + s^2 - 2*r*s*cos t))^3
def rad (r s t : ℝ) := (r - s*cos t)*kernel r s t
def tanForce (r s t : ℝ) := s*sin t*kernel r s t

def pairAt (k : ℝ → ℝ → ℝ → ℝ) (r s t : ℝ) := k r s t + k r s (-t)
def own (k : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :=
  pairAt k r r (π/3) + pairAt k r r (π-π/3) + k r r π
def crossAt (k : ℝ → ℝ → ℝ → ℝ) (r s : ℝ) :=
  pairAt k r s (π/6) + pairAt k r s (π-π/6) + pairAt k r s (π/2)

/-- The five other bodies on the same ring and all six on the other. -/
def Central (m a : ℝ) : Prop :=
  0 < a ∧ ∃ k : ℝ,
    own rad 1 + m * crossAt rad 1 a = k ∧
    own tanForce 1 + m * crossAt tanForce 1 a = 0 ∧
    m * own rad a + crossAt rad a 1 = k * a ∧
    m * own tanForce a + crossAt tanForce a 1 = 0

theorem pairTan (r s t : ℝ) : pairAt tanForce r s t = 0 := by
  simp [pairAt,tanForce,kernel,sin_neg,cos_neg]

theorem crossTan (r s : ℝ) : crossAt tanForce r s = 0 := by simp [crossAt,pairTan]

theorem ownTan (r : ℝ) : own tanForce r = 0 := by
  rw [own,pairTan,pairTan]
  simp [tanForce]

theorem pairRad (r s t : ℝ) : pairAt rad r s t = 2*rad r s t := by
  simp only [pairAt,rad,kernel,cos_neg,two_mul]

theorem cos1 : cos (π/6) = P := cos_pi_div_six
theorem cos3 : cos (π-π/6) = M := by rw [cos_pi_sub,cos1]; rfl

theorem chord (r t : ℝ) (hr : 0 < r) (ht : cos t < 1) :
    pairAt rad r r t = (1 / √(2-2*cos t)) / r^2 := by
  have ht' : 0 < 2-2*cos t := by linarith
  have hs := sqrt_pos.mpr ht'
  rw [pairRad,rad,kernel,show r^2 + r^2 - 2*r*r*cos t = r^2*(2-2*cos t) by ring,
      sqrt_mul (sq_nonneg r), sqrt_sq hr.le,mul_pow,
      pow_succ (√(2-2*cos t)) 2,sq_sqrt ht'.le]
  field_simp
  ring

theorem ownRad {r : ℝ} (hr : 0 < r) : own rad r = S / r^2 := by
  have h : cos (π/3) < 1 := by rw [cos_pi_div_three]; norm_num
  have k : cos (π-π/3) < 1 := by rw [cos_pi_sub,cos_pi_div_three]; norm_num
  have opp := chord r π hr (by rw [cos_pi]; norm_num)
  rw [pairRad,cos_pi,show (2:ℝ)-2*(-1) = 2^2 by norm_num,sqrt_sq (by norm_num)] at opp
  rw [own, chord r _ hr h, chord r _ hr k,cos_pi_sub,cos_pi_div_three,
    show (2:ℝ)-2*(1/2) = 1 by norm_num, sqrt_one,
    show (2:ℝ)-2*(-(1/2)) = 3 by norm_num]
  have he : 1 / √3 = √3 / 3 := by
    apply (div_eq_iff (by positivity : √3 ≠ 0)).mpr
    linarith [threeSq]
  rw [he,S]
  linear_combination opp / 2

theorem rad1 (x t : ℝ) : rad 1 x t = g (cos t) x := by
  unfold rad kernel g w
  rw [q_eq]
  simp

theorem rad2 (x t : ℝ) : rad x 1 t = f (cos t) x := by
  unfold rad kernel f w
  rw [q_eq]
  simp [add_comm]

theorem cross1 (x : ℝ) : crossAt rad 1 x = sixSum g x := by
  rw [crossAt,pairRad,pairRad,pairRad,rad1,rad1,rad1,cos1,cos3,cos_pi_div_two,sixSum]

theorem cross2 (x : ℝ) : crossAt rad x 1 = sixSum f x := by
  rw [crossAt,pairRad,pairRad,pairRad,rad2,rad2,rad2,cos1,cos3,cos_pi_div_two,sixSum]

theorem central_iff (m x : ℝ) : Central m x ↔ Root m x := by
  unfold Central Root
  apply and_congr_right
  intro hp
  simp only [ownRad zero_lt_one,ownRad hp,one_pow,div_one,ownTan,crossTan,
    mul_zero,zero_add,add_zero,and_true,true_and,cross1,cross2,exists_eq_left']
  unfold A F G
  field_simp
  constructor <;> intro h <;> linarith only [h]

end HexCrowns
end

/-! ## 8. Radii and admissibility -/

namespace HexCrowns
open Set

def Admissible (x : ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ Root m x

theorem admInv {x : ℝ} (hx : 0 < x) : Admissible x ↔ Admissible x⁻¹ := by
  constructor
  · rintro ⟨m,hm,h⟩
    exact ⟨m⁻¹,inv_pos.mpr hm,(swap hm hx).1 h⟩
  · rintro ⟨m,hm,h⟩
    exact ⟨m⁻¹,inv_pos.mpr hm,by simpa using (swap hm (inv_pos.mpr hx)).1 h⟩

theorem admL {x : ℝ} (hx : x ∈ L) : Admissible x ↔ 0 < G x / A x := by
  constructor
  · rintro ⟨m,hm,h⟩
    rw [(leftRoot hm hx).1 h]
    exact inv_pos.mpr hm
  · intro h
    exact ⟨_,inv_pos.mpr h,(leftRoot (inv_pos.mpr h) hx).2 (inv_inv _).symm⟩

theorem admR {x : ℝ} (hx : x ∈ R) : Admissible x ↔ 0 < A x / G x := by
  constructor
  · rintro ⟨m,hm,h⟩
    rwa [(rightRoot hx).1 h]
  · intro h
    exact ⟨_,h,(rightRoot hx).2 rfl⟩

theorem halfInverse :
    ∃ p z : ℝ, 0 < p ∧ p < 3/4 ∧ 3/4 < z ∧ z < 1 ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        (F x = 0 ↔ x = z) ∧ (G x = 0 ↔ x = p) ∧
        (Admissible x ↔ x < p ∨ z < x) := by
  obtain ⟨p,hp,ep⟩ := leftTarget (le_refl 0)
  obtain ⟨z,hz,ez⟩ := rightTarget (le_refl 0) zero_le_one
  have pl : p ∈ L := ⟨hp.1,hp.2.le⟩
  have zr : z ∈ R := ⟨hz.1.le,hz.2⟩
  have zu : z < 1 := hz.2.lt_of_ne (by
    intro e
    rw [e,endRatio] at ez
    exact one_ne_zero ez)
  refine ⟨p,z,hp.1,hp.2,hz.1,zu,fun x hx hu => ?_⟩
  rcases le_total x (3/4) with h | h
  · have xl : x ∈ L := ⟨hx,h⟩
    have xz := h.trans_lt hz.1
    refine ⟨iff_of_false (F_left xl).ne' xz.ne,?_,?_⟩
    · have inj : G x / A x = G p / A p ↔ x = p := antiL.injOn.eq_iff xl pl
      simpa [ep,div_eq_zero_iff,(A_left xl).ne'] using inj
    · have e : G p / A p < G x / A x ↔ x < p := antiL.lt_iff_lt pl xl
      rw [admL xl,← ep,e,or_iff_left (not_lt_of_ge xz.le)]
  · have xr : x ∈ R := ⟨h,hu⟩
    have px := hp.2.trans_le h
    refine ⟨?_,iff_of_false (G_right xr).ne px.ne',?_⟩
    · have inj : A x / G x = A z / G z ↔ x = z := monoR.injOn.eq_iff xr zr
      rw [ez] at inj
      simpa [div_eq_zero_iff,(G_right xr).ne,A,hx.ne'] using inj
    · have e : A z / G z < A x / G x ↔ z < x := monoR.lt_iff_lt zr xr
      rw [admR xr,← ez,e,or_iff_right (not_lt_of_ge px.le)]


/-- The two inverse assertions, with the roots in increasing order
    z and 1/p. The poles are p and 1/z. -/
theorem inverseProblem :
    ∃ p z : ℝ, 0 < p ∧ p < 3/4 ∧ 3/4 < z ∧ z < 1 ∧
      ∀ x : ℝ, 0 < x →
        (F x = 0 ↔ x = z ∨ x = p⁻¹) ∧
        (Admissible x ↔ x < p ∨ (z < x ∧ x < z⁻¹) ∨ p⁻¹ < x) := by
  obtain ⟨p,z,hp,pc,cz,zu,e⟩ := halfInverse
  have pu : p < 1 := by linarith
  have zp : 0 < z := by linarith
  have pi := (one_lt_inv₀ hp).2 pu
  have zi := (one_lt_inv₀ zp).2 zu
  refine ⟨p,z,hp,pc,cz,zu,fun x hx => ?_⟩
  rcases le_total x 1 with hl | hl
  · obtain ⟨hf,_,ha⟩ := e x hx hl
    have xp := hl.trans_lt pi
    have xz := hl.trans_lt zi
    simp only [hf,ha,xp.ne,xz,not_lt_of_ge xp.le,and_true,or_false]
  · obtain ⟨_,hg,ha⟩ := e x⁻¹ (inv_pos.mpr hx) ((inv_le_one₀ hx).2 hl)
    have f : F x = 0 ↔ x = p⁻¹ := by
      rw [← invF (inv_pos.mpr hx),inv_inv,mul_eq_zero,or_iff_right (inv_pos.mpr hx).ne'] at hg
      rw [hg]
      constructor <;> intro he <;> simpa using congrArg Inv.inv he
    have a : x⁻¹ < p ↔ p⁻¹ < x := by
      simpa using (inv_lt_inv₀ hp (inv_pos.mpr hx)).symm
    have b : z < x⁻¹ ↔ x < z⁻¹ := by
      simpa using (inv_lt_inv₀ (inv_pos.mpr hx) zp).symm
    have zx := zu.trans_le hl
    have px := pu.trans_le hl
    rw [admInv hx,ha,a,b,f,or_iff_right zx.ne',or_iff_right (not_lt_of_ge px.le),
      and_iff_right zx,or_comm]
    exact ⟨Iff.rfl,Iff.rfl⟩

end HexCrowns

/-! ## 9. Strict positivity of the slope off the poles -/

namespace HexCrowns
open Filter Set

noncomputable def H (x : ℝ) := A x / G x

theorem flip {x : ℝ} (hx : 0 < x) : H x = G x⁻¹ / A x⁻¹ := by
  have hg := invF (inv_pos.mpr hx)
  rw [inv_inv] at hg
  rw [H,← hg,← invF hx,A,A]
  simp only [div_eq_mul_inv,mul_inv,inv_pow,inv_inv]
  field_simp
  ring

noncomputable def Δ (x : ℝ) := deriv A x * G x - A x * deriv G x

theorem A_invert {x : ℝ} (hx : 0 < x) : A x = x^3 * G x⁻¹ := by
  rw [A, ← invF (inv_pos.mpr hx), inv_inv]
  field_simp
  ring

theorem G_invert {x : ℝ} (hx : 0 < x) : G x = x^3 * A x⁻¹ := by
  rw [A, ← invF hx]
  field_simp
  ring

private theorem scaled {x : ℝ} (hx : 0 < x) {U V : ℝ → ℝ}
    (h : ∀ {t : ℝ}, 0 < t → U t = t^3 * V t⁻¹)
    (hv : DifferentiableAt ℝ V x⁻¹) :
    deriv U x = 3*x^2 * V x⁻¹ + x^3 * (deriv V x⁻¹ * (-1 / x^2)) := by
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(1:ℝ)/x^2) x := by
    convert (hasDerivAt_id' x).inv hx.ne' using 1
  have hp : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
    convert (hasDerivAt_id' x).pow 3 using 1
    norm_num
  have he : U =ᶠ[nhds x] (fun y : ℝ => y^3 * (V ∘ fun t : ℝ => t⁻¹) y) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ hy => h hy
  exact ((hp.mul (hv.hasDerivAt.comp x hi)).congr_of_eventuallyEq he).deriv

theorem determinantInv {x : ℝ} (hx : 0 < x) : Δ x = x^4 * Δ x⁻¹ := by
  have hi := (inv_pos.mpr hx).le
  unfold Δ
  rw [scaled hx (U := A) (V := G) (fun h => A_invert h) (hG hi).differentiableAt,
      scaled hx (U := G) (V := A) (fun h => G_invert h) (hA hi).differentiableAt,
      A_invert hx,G_invert hx]
  field_simp
  ring

theorem determinant {x : ℝ} (hx : 0 < x) : 0 < Δ x := by
  have half {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) : 0 < Δ y := by
    have eq : Δ y = y * W y := by
      rw [Δ, (hA hy.le).deriv, (hG hy.le).deriv, W, A]
      ring
    rw [eq]
    exact mul_pos hy (W_pos hy hu)
  rcases le_total x 1 with h | h
  · exact half hx h
  · rw [determinantInv hx]
    exact mul_pos (pow_pos hx _) (half (inv_pos.mpr hx) ((inv_le_one₀ hx).2 h))

theorem positiveSlope {x : ℝ} (hx : 0 < x) (hg : G x ≠ 0) : 0 < deriv H x := by
  unfold H
  rw [((hA hx.le).differentiableAt.hasDerivAt.div
    (hG hx.le).differentiableAt.hasDerivAt hg).deriv]
  exact div_pos (determinant hx) (sq_pos_of_ne_zero hg)

theorem increasing {s : Set ℝ} (hs : Convex ℝ s)
    (h : ∀ x ∈ s, 0 < x ∧ G x ≠ 0) : StrictMonoOn H s := by
  apply strictMonoOn_of_deriv_pos hs
  · intro x hx
    obtain ⟨p,q⟩ := h x hx
    exact ((hA p.le).div (hG p.le) q).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨p,q⟩ := h x (interior_subset hx)
    exact positiveSlope p q

theorem simplePole {x : ℝ} (hx : 0 < x) (h : G x = 0) :
    A x ≠ 0 ∧ deriv G x ≠ 0 := by
  have e := determinant hx
  rw [Δ,h,mul_zero] at e
  constructor <;> intro he <;> simp [he] at e

theorem simpleF {x : ℝ} (hx : 0 < x) (h : F x = 0) : deriv F x ≠ 0 := by
  have e := determinant hx
  rw [Δ,(hA hx.le).deriv,A,h] at e
  rw [(hF hx.le).deriv]
  intro he
  simp [he] at e

theorem simpleRoot {m x : ℝ} (h : Root m x) :
    G x ≠ 0 ∧ H x = m ∧ 0 < deriv H x ∧ deriv (fun y => A y - m * G y) x ≠ 0 := by
  have hg : G x ≠ 0 := fun k => (simplePole h.1 k).1 (by rw [h.2,k,mul_zero])
  refine ⟨hg,(div_eq_iff hg).2 h.2,positiveSlope h.1 hg,?_⟩
  have e := determinant h.1
  rw [Δ,h.2] at e
  rw [((hA h.1.le).differentiableAt.hasDerivAt.sub
    ((hG h.1.le).differentiableAt.hasDerivAt.const_mul m)).deriv]
  intro he
  rw [sub_eq_zero.mp he] at e
  linarith only [e]

end HexCrowns

/-! ## 10. Counting representatives modulo exchange -/

namespace HexCrowns

/-- Equivalence of normalized ratios under similarity and permutation of
    rings of identical masses. -/
def Equivalent (m x y : ℝ) : Prop := x = y ∨ m = 1 ∧ x = y⁻¹

def Crown (m x : ℝ) : Prop := Central m x ∧ (m = 1 → x ≤ 1)

theorem representative {m x : ℝ} (hx : Central m x) :
    ∃! y, Crown m y ∧ Equivalent m x y := by
  have h := (central_iff m x).1 hx
  by_cases hm : m = 1
  · subst m
    rcases le_total x 1 with hl | hl
    · refine ⟨x,⟨⟨hx,fun _ => hl⟩,Or.inl rfl⟩,?_⟩
      rintro y ⟨⟨hy,hu⟩, (e|⟨_,e⟩)⟩
      · exact e.symm
      · have h1 : 1 ≤ y := (inv_le_one₀ hy.1).mp (e ▸ hl : y⁻¹ ≤ 1)
        have hy1 := le_antisymm (hu rfl) h1
        rw [e,hy1,inv_one]
    · have k : Root 1 x⁻¹ := by simpa using (swap zero_lt_one h.1).1 h
      refine ⟨x⁻¹, ⟨⟨(central_iff _ _).2 k, fun _ => (inv_le_one₀ h.1).2 hl⟩,
        Or.inr ⟨rfl,(inv_inv _).symm⟩⟩, ?_⟩
      rintro y ⟨⟨_,hu⟩, (e|⟨_,e⟩)⟩
      · subst y
        rw [le_antisymm (hu rfl) hl,inv_one]
      · rw [e, inv_inv]
  · refine ⟨x,⟨⟨hx,fun e => (hm e).elim⟩,Or.inl rfl⟩,?_⟩
    rintro y ⟨_,(e|⟨he,_⟩)⟩
    · exact e.symm
    · exact (hm he).elim

theorem unequal {m : ℝ} (hm : 1 < m) :
    ∃ a b c : ℝ, 0 < a ∧ a < 3/4 ∧ 1 < b ∧ b < c ∧
      ∀ x, Crown m x ↔ x = a ∨ x = b ∨ x = c := by
  obtain ⟨a,b,c,ha,hb,hc,hd,e⟩ := threeRoots hm
  exact ⟨a,b,c,ha,hb,hc,hd,fun x => by simp [Crown,hm.ne',central_iff,e x]⟩

theorem equal :
    ∃ a : ℝ, 0 < a ∧ a < 3/4 ∧ ∀ x, Crown 1 x ↔ x = a ∨ x = 1 := by
  obtain ⟨a,ha,hu,e⟩ := unitRoots
  refine ⟨a,ha,hu,fun x => ?_⟩
  have h : a < 1 := by linarith
  simp only [Crown,central_iff,e,true_implies]
  constructor
  · rintro ⟨(rfl|rfl|rfl),hx⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (not_le_of_gt h ((inv_le_one₀ ha).1 hx)).elim
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,h.le⟩
    · exact ⟨Or.inr (Or.inl rfl),le_rfl⟩

/-- The two counting assertions of Conjecture 1, for n = 6. -/
theorem counts :
    (∀ m : ℝ, 1 < m → {x | Crown m x}.ncard = 3) ∧ {x | Crown 1 x}.ncard = 2 := by
  constructor
  · intro m hm
    obtain ⟨a,b,c,ha,hb,hc,hd,e⟩ := unequal hm
    have E : {x | Crown m x} = {a,b,c} := by ext x; simp [e x]
    have ab : a ≠ b := by linarith
    have ac : a ≠ c := by linarith
    rw [E]
    simp [ab,ac,hd.ne]
  · obtain ⟨a,ha,hb,e⟩ := equal
    have E : {x | Crown 1 x} = {a,1} := by ext x; simp [e x]
    have h : a ≠ 1 := by linarith
    rw [E]
    simp [h]

end HexCrowns

#print axioms HexCrowns.central_iff
#print axioms HexCrowns.W_pos
#print axioms HexCrowns.positiveSlope
#print axioms HexCrowns.inverseProblem
#print axioms HexCrowns.threeRoots
#print axioms HexCrowns.unitRoots
#print axioms HexCrowns.representative
#print axioms HexCrowns.counts

/-! ## 11. All positive mass ratios, including ratios below one -/

namespace HexCrowns

theorem orderedRoots {m : ℝ} (hm : 0 < m) :
    ∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧
    ∀ x, Root m x ↔ x = a ∨ x = b ∨ x = c := by
  rcases lt_trichotomy m 1 with h | h | h
  · obtain ⟨a,b,c,ha,hu,hb,hc,e⟩ := threeRoots ((one_lt_inv₀ hm).mpr h)
    have pb := zero_lt_one.trans hb
    have pc := pb.trans hc
    refine ⟨c⁻¹,b⁻¹,a⁻¹,inv_pos.mpr pc,(inv_lt_inv₀ pc pb).2 hc,
      (inv_lt_inv₀ pb ha).2 (by linarith),fun x => ?_⟩
    constructor
    · intro hx
      rcases (e _).1 ((swap hm hx.1).1 hx) with ha'|hb'|hc'
      · right; right; simpa using congrArg Inv.inv ha'
      · right; left; simpa using congrArg Inv.inv hb'
      · left; simpa using congrArg Inv.inv hc'
    · rintro (rfl|rfl|rfl)
      · apply (swap hm (inv_pos.mpr pc)).2
        rw [inv_inv,e]
        exact Or.inr (Or.inr rfl)
      · apply (swap hm (inv_pos.mpr pb)).2
        rw [inv_inv,e]
        exact Or.inr (Or.inl rfl)
      · apply (swap hm (inv_pos.mpr ha)).2
        rw [inv_inv,e]
        exact Or.inl rfl
  · subst m
    obtain ⟨a,ha,hu,e⟩ := unitRoots
    have h1 : a < 1 := by linarith
    exact ⟨a,1,a⁻¹,ha,h1,(one_lt_inv₀ ha).mpr h1,e⟩
  · obtain ⟨a,b,c,ha,hu,hb,hc,e⟩ := threeRoots h
    exact ⟨a,b,c,ha,by linarith,hc,e⟩

theorem allMasses {m : ℝ} (hm : 0 < m) :
    {x | Central m x}.ncard = 3 ∧
    {x | Crown m x}.ncard = (if m = 1 then 2 else 3) ∧
    ∀ x, Central m x → G x ≠ 0 ∧ H x = m ∧ 0 < deriv H x ∧
      deriv (fun y => A y - m * G y) x ≠ 0 := by
  obtain ⟨a,b,c,_,hab,hbc,e⟩ := orderedRoots hm
  have n : {x | Central m x}.ncard = 3 := by
    have E : {x | Central m x} = {a,b,c} := by
      ext x
      simp [central_iff,e x]
    rw [E]
    simp [hab.ne,hbc.ne,(hab.trans hbc).ne]
  refine ⟨n,?_,fun x hx => simpleRoot ((central_iff m x).1 hx)⟩
  by_cases h : m = 1
  · subst m
    simpa using counts.2
  · simpa [Crown,h] using n

end HexCrowns

#print axioms HexCrowns.determinant
#print axioms HexCrowns.increasing
#print axioms HexCrowns.simplePole
#print axioms HexCrowns.simpleF
#print axioms HexCrowns.simpleRoot
#print axioms HexCrowns.orderedRoots
#print axioms HexCrowns.allMasses
