import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first positive imaginary-field zero in cyclic triple covers of K₃,₄
The two pairs of columns have K in opposite rows. The third row has J.
All remaining edges have J. In the lift, the third row anchors each column.
The digit 3i+j encodes shifts (0,i,j) on rows (C,A,B). Add 9 for the second pair.
The paired partition functions use positive common rescalings of the
Boltzmann edge weights. All arithmetic certificates use kernel reduction.
-/

set_option exponentiation.threshold 400
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-! ## From field zeros to integer encodings -/

open Set Filter Topology
namespace LY
noncomputable section
def field (t : ℝ) : ℝ := 4 * Real.cos t ^ 2
def First (F : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ F t = 0 ∧ ∀ s, 0 < s → s < t → F s ≠ 0

def Z (P : ℝ → ℝ) (t : ℝ) := 2 * Real.cos t * P (field t)

lemma maxZero {P : ℝ → ℝ} {u : ℝ} (h : Continuous P) (hu : u < 4)
    (hn : P u < 0) (hp : 0 < P 4) :
    ∃ b, u < b ∧ b < 4 ∧ P b = 0 ∧ ∀ r, b < r → r ≤ 4 → P r ≠ 0 := by
  have hcp : IsCompact (Icc u 4 ∩ {r | P r = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq h continuous_const)
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc hu.le h.continuousOn
    (show (0 : ℝ) ∈ Icc (P u) (P 4) from ⟨hn.le,hp.le⟩)
  obtain ⟨b,⟨⟨h1,h2⟩,h3⟩,h4⟩ := hcp.exists_isGreatest ⟨x,hx,hz⟩
  change P b = 0 at h3
  refine ⟨b,h1.lt_of_ne ?_,h2.lt_of_ne ?_,h3,?_⟩
  · intro e
    rw [e,h3] at hn
    exact lt_irrefl _ hn
  · intro e
    rw [e] at h3
    exact hp.ne h3.symm
  · intro r hr hr4 he
    exact (not_le.mpr hr) (h4 (show r ∈ Icc u 4 ∩ {z | P z = 0} from ⟨⟨h1.trans hr.le,hr4⟩,he⟩))

lemma fieldAnti : StrictAntiOn field (Icc 0 (Real.pi/2)) := by
  intro x hx y hy hxy
  have hpi := Real.pi_pos
  have p := Real.strictAntiOn_cos (show x ∈ Icc 0 Real.pi from ⟨hx.1,by linarith [hx.2]⟩)
    (show y ∈ Icc 0 Real.pi from ⟨hy.1,by linarith [hy.2]⟩) hxy
  have q : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1],hy.2⟩
  unfold field
  nlinarith

lemma firstOfRoot {P : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hb' : b < 4)
    (h0 : P b = 0) (hm : ∀ r, b < r → r ≤ 4 → P r ≠ 0) :
    ∃ t, First (Z P) t ∧ t ∈ Icc 0 (Real.pi/2) ∧ field t = b := by
  have hpi := Real.pi_pos
  have hf : Continuous field := continuous_const.mul (Real.continuous_cos.pow 2)
  have f0 : field 0 = 4 := by norm_num [field]
  have fp : field (Real.pi/2) = 0 := by norm_num [field]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ Real.pi/2 by linarith)
    hf.continuousOn (show b ∈ Icc (field (Real.pi/2)) (field 0) by rw [fp,f0];exact ⟨hb.le,hb'.le⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,by simp [Z,he,h0],?_⟩,ht,he⟩
  · intro h
    rw [← h,f0] at he
    linarith
  · intro s hs hst
    have hs' : s ∈ Icc 0 (Real.pi/2) := ⟨hs.le,hst.le.trans ht.2⟩
    have h1 := fieldAnti hs' ht hst
    have h2 := fieldAnti (show (0:ℝ) ∈ Icc 0 (Real.pi/2) from ⟨le_rfl,by linarith⟩) hs' hs
    rw [he] at h1
    rw [f0] at h2
    have hc := Real.cos_pos_of_mem_Ioo (show s ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith, hst.trans_le ht.2⟩)
    exact mul_ne_zero (by positivity : (2:ℝ)*Real.cos s ≠ 0) (hm _ h1 h2.le)

def AtRoot (H : ℝ → ℝ) (r : ℝ) : Prop :=
  H r < 0 ∨ (H r = 0 ∧ ∃ d : ℝ, HasDerivAt H d r ∧ d < 0)

lemma nextNeg {H : ℝ → ℝ} {r : ℝ} (h : AtRoot H r) (hr : r < 4) :
    ∃ u, r ≤ u ∧ u < 4 ∧ H u < 0 := by
  rcases h with hn | ⟨hz,d,hd,hn⟩
  · exact ⟨r,le_rfl,hr,hn⟩
  · have h1 := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 4-r :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : 0 < 4-r))
    obtain ⟨x,hx,hx',hx0⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    change 0 < x at hx0
    refine ⟨r+x, by linarith, by linarith, ?_⟩
    simp only [smul_eq_mul,hz,sub_zero] at hx
    exact neg_of_mul_neg_right hx (inv_nonneg.mpr hx0.le)

theorem compare {G H : ℝ → ℝ} {u : ℝ} (hg : Continuous G) (hh : Continuous H)
    (gp : 0 < G 4) (hp : 0 < H 4) (hu : 0 < u) (hu4 : u < 4) (gn : G u < 0)
    (cert : ∀ b, u < b → G b = 0 → AtRoot H b) :
    ∃ t s, First (Z G) t ∧ First (Z H) s ∧ s < t := by
  obtain ⟨b,hb,hb4,hz,hm⟩ := maxZero hg hu4 gn gp
  obtain ⟨v,hv,hv4,hn⟩ := nextNeg (cert b hb hz) hb4
  obtain ⟨c,hc,hc4,hz',hm'⟩ := maxZero hh hv4 hn hp
  obtain ⟨t,gt,ht,et⟩ := firstOfRoot (hu.trans hb) hb4 hz hm
  have hbc := hv.trans_lt hc
  obtain ⟨s,gs,hs,es⟩ := firstOfRoot ((hu.trans hb).trans hbc) hc4 hz' hm'
  refine ⟨t,s,gt,gs,?_⟩
  by_contra! hts
  have h := fieldAnti.antitoneOn ht hs hts
  rw [es,et] at h
  exact (not_le.mpr hbc) h
end
end LY

namespace LY
set_option maxHeartbeats 1200000
/-- A signed sum of monomials. The last index bounds the l1 mass *before*
cancellation. The two evaluations use respectively the real weights and the radix. -/
inductive Lin (R : ℕ) (p : ℕ → Prop) (f : ℕ → ℝ) : ℝ → ℤ → ℕ → Prop
  | zero : Lin R p f 0 0 0
  | atom (i : ℕ) (hi : p i) : Lin R p f (f i) ((R:ℤ)^i) 1
  | add {a b m n u v} : Lin R p f a m u → Lin R p f b n v →
      Lin R p f (a+b) (m+n) (u+v)
  | neg {a m u} : Lin R p f a m u → Lin R p f (-a) (-m) u
  | weaken {a m u v} : Lin R p f a m u → u ≤ v → Lin R p f a m v

namespace Lin
variable {R : ℕ} {p q s : ℕ → Prop} {f g h : ℕ → ℝ}
  {a b : ℝ} {m n : ℤ} {u v : ℕ}

theorem changeWeights (l : Lin R p f a m u) (sub : ∀ i, p i → q i)
    (eq : ∀ i, p i → f i = g i) : Lin R q g a m u := by
  induction l with
  | zero => exact zero
  | atom i hi => rw [eq i hi]; exact atom _ (sub i hi)
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | weaken _ hle ih => exact ih.weaken hle

theorem mul (x : Lin R p f a m u) (y : Lin R q g b n v)
    (sub : ∀ i j, p i → q j → s (i+j))
    (eq : ∀ i j, p i → q j → f i * g j = h (i+j)) :
    Lin R s h (a*b) (m*n) (u*v) := by
  induction x with
  | zero => simp only [zero_mul];exact zero
  | neg _ ih => simp only [neg_mul];exact ih.neg
  | add _ _ ih jh => simp only [add_mul];exact ih.add jh
  | weaken _ hle ih => exact ih.weaken (Nat.mul_le_mul_right _ hle)
  | atom i hi =>
    induction y with
    | zero => simp only [mul_zero];exact zero
    | neg _ ih => simp only [mul_neg];exact ih.neg
    | add _ _ ih jh => simp only [mul_add];exact ih.add jh
    | weaken _ hle ih => exact ih.weaken (Nat.mul_le_mul_left _ hle)
    | atom j hj =>
      rw [eq i j hi hj, ← pow_add,one_mul]
      exact atom _ (sub _ _ hi hj)

theorem vanish (x : Lin R p f a m u) (hp : ∀ i, ¬p i) : a = 0 ∧ m = 0 := by
  induction x with
  | zero => exact ⟨rfl,rfl⟩
  | atom i hi => exact (hp i hi).elim
  | neg _ ih => simp [ih.1,ih.2]
  | add _ _ ih jh => simp [ih.1,ih.2,jh.1,jh.2]
  | weaken _ _ ih => exact ih

theorem split (x : Lin R p f a m u) (k : ℕ) :
    ∃ a₀ a₁ : ℝ, ∃ m₀ m₁ : ℤ, a = a₀+a₁ ∧ m = m₀+(R:ℤ)^k*m₁ ∧
      Lin R (fun i => p i ∧ i < k) f a₀ m₀ u ∧
      Lin R (fun i => p (k+i)) (fun i => f (k+i)) a₁ m₁ u := by
  induction x with
  | zero => exact ⟨0,0,0,0,by simp,by simp,zero,zero⟩
  | atom i hi =>
    by_cases e : i < k
    · exact ⟨f i,0,(R:ℤ)^i,0,by simp,by simp,atom _ ⟨hi,e⟩,zero.weaken (by decide)⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
      exact ⟨0,f (k+j),0,(R:ℤ)^j,by simp,by simp [pow_add],zero.weaken (by decide),atom j hi⟩
  | neg _ ih =>
    obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := ih
    exact ⟨-a,-b,-c,-d,by ring,by ring,l.neg,r.neg⟩
  | add _ _ ih jh =>
    obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := ih
    obtain ⟨a',b',c',d',rfl,rfl,l',r'⟩ := jh
    exact ⟨a+a',b+b',c+c',d+d',by ring,by ring,l.add l',r.add r'⟩
  | weaken _ le ih =>
    obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := ih
    exact ⟨a,b,c,d,rfl,rfl,l.weaken le,r.weaken le⟩

theorem single (x : Lin R p f a m u) (hp : ∀ i, p i → i = 0) :
    a = (m:ℝ) * f 0 ∧ -(u:ℤ) ≤ m ∧ m ≤ (u:ℤ) := by
  induction x with
  | zero => simp
  | atom i hi => simp [hp i hi]
  | neg _ ih =>
    refine ⟨by rw [ih.1];push_cast;ring,by omega,by omega⟩
  | add _ _ ih jh =>
    refine ⟨by rw [ih.1,jh.1];push_cast;ring,by omega,by omega⟩
  | weaken _ le ih => exact ⟨ih.1,by omega,by omega⟩

theorem peel (x : Lin R p f a m u) :
    ∃ z : ℤ, ∃ a₁ : ℝ, ∃ m₁ : ℤ, a = (z:ℝ)*f 0+a₁ ∧ m = z+(R:ℤ)*m₁ ∧
      -(u:ℤ) ≤ z ∧ z ≤ (u:ℤ) ∧ Lin R (fun i => p (1+i)) (fun i => f (1+i)) a₁ m₁ u := by
  obtain ⟨w,b,z,d,rfl,rfl,l,r⟩ := x.split 1
  obtain ⟨rfl,h1,h2⟩ := l.single (by intro i hi;exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi.2))
  exact ⟨z,b,d,rfl,by rw [pow_one],h1,h2,r⟩
end Lin
end LY
namespace LY
set_option maxHeartbeats 1200000

def mask (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^b + 2^(b+1) * mask b k

lemma mask_step {b k n : ℕ} (h : n &&& mask b (k+1) = 0) :
    n % 2^(b+1) < 2^b ∧ n / 2^(b+1) &&& mask b k = 0 := by
  have hb : 0 < 2^b := by positivity
  have he : 2^(b+1) = 2^b*2 := pow_succ _ _
  have hl : 2^b < 2^(b+1) := by omega
  have hm : mask b (k+1) % 2^(b+1) = 2^b := by
    rw [mask,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
  have hd : mask b (k+1) / 2^(b+1) = mask b k := by
    rw [mask,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hl,zero_add]
  constructor
  · have hz := congrArg (fun t : ℕ => (t % 2^(b+1)).testBit b) h
    dsimp only at hz
    rw [Nat.and_mod_two_pow,hm,Nat.testBit_and,Nat.testBit_to_div_mod,
      Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,Nat.div_self hb] at hz
    simp at hz
    have hl' := Nat.mod_lt n (by positivity : 0 < 2^(b+1))
    have hd' : n % 2^(b+1) / 2^b < 2 :=
      (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    apply (Nat.div_lt_iff_lt_mul hb (y:=1)).mp (by omega) |>.trans_le
    simp
  · rw [← hd, ← Nat.and_div_two_pow, h, Nat.zero_div]

lemma Lin.sign {b k u n : ℕ} {p : ℕ → Prop} {f : ℕ → ℝ} {a : ℝ}
    (l : Lin (2^(b+1)) p f a (n:ℤ) u) (bound : u < 2^b) (hp : ∀ i, p i → i < k)
    (hf : ∀ i, 0 < f i) (h : n &&& mask b k = 0) :
    0 ≤ a ∧ (a = 0 ↔ n = 0) := by
  induction k generalizing p f a n with
  | zero =>
    obtain ⟨ha,hn⟩ := l.vanish (by intro i hi; exact Nat.not_lt_zero _ (hp i hi))
    simp_all only [Int.natCast_eq_zero,le_refl,iff_self, and_self]
  | succ k ih =>
    obtain ⟨hm,hd⟩ := mask_step h
    obtain ⟨z,w,d,hw,he,hz,hz',lr⟩ := l.peel
    have he' := congrArg (fun a : ℕ => (a:ℤ)) (Nat.mod_add_div n (2^(b+1)))
    push_cast only [Nat.cast_add,Nat.cast_mul] at he'
    have hh : (2^(b+1):ℕ) = 2^b*2 := pow_succ _ _
    have ge : (0:ℤ) < ((2^(b+1):ℕ):ℤ) := by positivity
    have dd : d = (↑(n / 2^(b+1) : ℕ):ℤ) := by
      rcases lt_trichotomy d (↑(n / 2^(b+1) : ℕ):ℤ) with hlt|heq|hgt
      · have hj := mul_le_mul_of_nonneg_left (show d+1 ≤ (↑(n / 2^(b+1) : ℕ):ℤ) by omega) ge.le
        rw [mul_add,mul_one] at hj
        omega
      · exact heq
      · have hj := mul_le_mul_of_nonneg_left (show (↑(n / 2^(b+1) : ℕ):ℤ)+1 ≤ d by omega) ge.le
        rw [mul_add,mul_one] at hj
        omega
    rw [dd] at lr he
    have ze : z = (↑(n % 2^(b+1) : ℕ):ℤ) := by omega
    obtain ⟨hwp,hwe⟩ := ih lr (by intro i hi; have := hp (1+i) hi;omega)
      (fun i => hf (1+i)) hd
    rw [hw,ze]
    have h0 := hf 0
    have hn : 0 ≤ ((↑(n % 2^(b+1) : ℕ):ℤ):ℝ) := by positivity
    constructor
    · exact add_nonneg (mul_nonneg hn h0.le) hwp
    · rw [add_eq_zero_iff_of_nonneg (mul_nonneg hn h0.le) hwp,mul_eq_zero,hwe]
      simp only [h0.ne',or_false,Int.cast_eq_zero,Int.natCast_eq_zero]
      constructor
      · rintro ⟨h1,h2⟩
        simpa [h1,h2] using (Nat.mod_add_div n (2^(b+1))).symm
      · intro en; simp [en]
end LY
namespace LY
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def small : ℕ := 2^60
def slot : ℕ := small^325
def factor (w n : ℕ) : ℕ := if n = 0 then w+1 else w
def arm (u v : ℕ) : ℕ :=
  factor small u * (small^13)^v * (1+small^13)^(2-v)

def pixel (a b c t j : ℕ) : ℕ × ℕ :=
  let u := (b / 2^((t+j/3)%3)) % 2
  let v := (c / 2^((t+j%3)%3)) % 2
  let w := (a / 2^t) % 2
  if j < 9 then (u,v+w) else (v,u+w)

def gate (u v : ℕ) := arm u v + slot * arm (1-u) (2-v)
def row (a b c : ℕ) (l : List (ℕ × ℕ)) :=
  (l.map (fun s => let p := pixel a b c s.1 s.2; gate p.1 p.2)).prod
def wires (l : List ℕ) := l.flatMap fun j => [(0,j),(1,j),(2,j)]
def bits (a : ℕ) := a%2 + (a/2)%2 + (a/4)%2
def gen (l : List ℕ) := ((List.range 8).map (fun a =>
  ((List.range 8).map (fun b =>
  ((List.range 8).map (fun c =>
     row a b c (wires l) * slot^(bits a+bits b+bits c))).sum)).sum)).sum
def width : ℕ := 66
def base : ℕ := 2^352
def resize (stride : ℕ) (f : ℕ → ℕ) (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,n => f (n % stride) + step * resize stride f step k (n/stride)
def resize2 (n : ℕ) := resize (small^13) (resize small id base 13) (base^width) 25 n
def chunk (n i : ℕ) := resize2 ((n / slot^i)%slot)
end LY
namespace LY
set_option maxHeartbeats 1000000
inductive Raw (p : ℕ → Prop) (f : ℕ → ℝ) : ℝ → ℕ → ℕ → Prop
  | zero : Raw p f 0 0 0
  | atom (i : ℕ) (hi : p i) : Raw p f (f i) (small^i) 1
  | add {a b m n u v} : Raw p f a m u → Raw p f b n v →
      Raw p f (a+b) (m+n) (u+v)
  | weaken {a m u v} : Raw p f a m u → u ≤ v → Raw p f a m v
namespace Raw
variable {p q s : ℕ → Prop} {f g h : ℕ → ℝ} {a b : ℝ} {m n u v : ℕ}

theorem adapt (l : Raw p f a m u) (sub : ∀ i, p i → q i)
    (eq : ∀ i, p i → f i = g i) : Raw q g a m u := by
  induction l with
  | zero => exact zero
  | atom i hi => rw [eq i hi]; exact atom _ (sub i hi)
  | add _ _ ih jh => exact ih.add jh
  | weaken _ hle ih => exact ih.weaken hle

theorem mul (x : Raw p f a m u) (y : Raw q g b n v)
    (sub : ∀ i j, p i → q j → s (i+j))
    (eq : ∀ i j, p i → q j → f i * g j = h (i+j)) :
    Raw s h (a*b) (m*n) (u*v) := by
  induction x with
  | zero => simp only [zero_mul];exact zero
  | add _ _ ih jh => simp only [add_mul];exact ih.add jh
  | weaken _ hle ih => exact ih.weaken (Nat.mul_le_mul_right _ hle)
  | atom i hi =>
    induction y with
    | zero => simp only [mul_zero];exact zero
    | add _ _ ih jh => simp only [mul_add];exact ih.add jh
    | weaken _ hle ih => exact ih.weaken (Nat.mul_le_mul_left _ hle)
    | atom j hj =>
      rw [eq i j hi hj, ← pow_add,one_mul]
      exact atom _ (sub _ _ hi hj)

theorem vanish (x : Raw p f a m u) (hp : ∀ i, ¬p i) : a = 0 ∧ m = 0 := by
  induction x with
  | zero => exact ⟨rfl,rfl⟩
  | atom i hi => exact (hp i hi).elim
  | add _ _ ih jh => simp [ih.1,ih.2,jh.1,jh.2]
  | weaken _ _ ih => exact ih

theorem split (x : Raw p f a m u) (k : ℕ) :
    ∃ a₀ a₁ : ℝ, ∃ m₀ m₁ : ℕ, a = a₀+a₁ ∧ m = m₀+small^k*m₁ ∧
      Raw (fun i => p i ∧ i < k) f a₀ m₀ u ∧
      Raw (fun i => p (k+i)) (fun i => f (k+i)) a₁ m₁ u := by
  induction x with
  | zero => exact ⟨0,0,0,0,by simp,by simp,zero,zero⟩
  | atom i hi =>
    by_cases e : i < k
    · exact ⟨f i,0,small^i,0,by simp,by simp,atom _ ⟨hi,e⟩,zero.weaken (by decide)⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
      exact ⟨0,f (k+j),0,small^j,by simp,by simp [pow_add],zero.weaken (by decide),atom j hi⟩
  | add _ _ ih jh =>
    obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := ih
    obtain ⟨a',b',c',d',rfl,rfl,l',r'⟩ := jh
    exact ⟨a+a',b+b',c+c',d+d',by ring,by ring,l.add l',r.add r'⟩
  | weaken _ le ih =>
    obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := ih
    exact ⟨a,b,c,d,rfl,rfl,l.weaken le,r.weaken le⟩

theorem lim (x : Raw p f a m u) {k : ℕ} (hp : ∀ i, p i → i ≤ k) :
    m ≤ u * small^k := by
  induction x with
  | zero => simp
  | atom i hi =>
    rw [one_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < small) (hp i hi)
  | add _ _ ih jh => rw [add_mul];exact Nat.add_le_add ih jh
  | weaken _ le ih => exact ih.trans (Nat.mul_le_mul_right _ le)

theorem cut (x : Raw p f a m u) {k : ℕ} (hk : 0 < k) (hu : u < small) :
    ∃ a₀ a₁ : ℝ, a = a₀+a₁ ∧
      Raw (fun i => p i ∧ i < k) f a₀ (m % small^k) u ∧
      Raw (fun i => p (k+i)) (fun i => f (k+i)) a₁ (m / small^k) u := by
  obtain ⟨a,b,c,d,rfl,rfl,l,r⟩ := x.split k
  have hb := l.lim (k:=k-1) (by intro i hi;omega)
  have h : c < small^k := by
    apply lt_of_le_of_lt hb
    have eq : small^k = small * small^(k-1) := by
      conv => lhs; rw [show k = 1+(k-1) by omega,pow_add,pow_one]
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_right hu (pow_pos (by decide) _)
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by unfold small; positivity),
    Nat.div_eq_of_lt h,zero_add]
  exact ⟨a,b,rfl,l,r⟩

theorem transfer (x : Raw p f a m u) {R : ℕ} (r : ℕ → ℕ)
    (sub : ∀ i, p i → q (r i)) (eq : ∀ i, p i → f i = g (r i)) :
    ∃ w : ℕ, Lin R q g a w u ∧ ∀ t : ℕ, (∀ i, p i → (R^r i : ℕ) = small^i * t) → w = m*t := by
  induction x with
  | zero => exact ⟨0,by simpa using (Lin.zero (R:=R) (p:=q) (f:=g)),by simp⟩
  | atom i hi =>
    exact ⟨R^r i, by rw [eq i hi,Nat.cast_pow];exact Lin.atom _ (sub i hi),fun t ht => ht i hi⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨a+b,by rw [Nat.cast_add];exact ha.add hb,by intro t ht;rw [ea t ht,eb t ht,add_mul]⟩
  | weaken _ hle ih =>
    obtain ⟨a,ha,ea⟩ := ih
    exact ⟨a,ha.weaken hle,ea⟩
end Raw
end LY
namespace LY
set_option maxHeartbeats 1400000
namespace Lin
theorem offset {R k n u : ℕ} {p : ℕ → Prop} {f : ℕ → ℝ} {a : ℝ}
    (l : Lin R (fun i => p (k+i)) (fun i => f (k+i)) a n u) :
    Lin R p f a (↑(R^k*n:ℕ)) u := by
  have aux : ∀ {a : ℝ} {n : ℤ} {u : ℕ},
      Lin R (fun i => p (k+i)) (fun i => f (k+i)) a n u →
      Lin R p f a ((R:ℤ)^k*n) u := by
    intro a n u t
    induction t with
    | zero => rw [mul_zero];exact zero
    | atom i hi => rw [← pow_add];exact atom _ hi
    | neg _ ih => rw [mul_neg];exact ih.neg
    | add _ _ ih jh => rw [mul_add];exact ih.add jh
    | weaken _ h ih => exact ih.weaken h
  rw [Nat.cast_mul,Nat.cast_pow]
  exact aux l
end Lin

def Conversion (d : ℕ) (r t : ℕ → ℕ) : Prop :=
  ∀ {p : ℕ → Prop} {f : ℕ → ℝ} {a : ℝ} {n u : ℕ},
    Raw p f a n u → u < small → (∀ i, p i → i < d) →
    ∀ {q : ℕ → Prop} {g : ℕ → ℝ}, (∀ i, p i → q (r i)) →
    (∀ i, p i → f i = g (r i)) → Lin base q g a (↑(t n)) (d*u)

theorem oneConversion : Conversion 1 id id := by
  intro p f a n u l _ hp q g hq eq
  obtain ⟨w,lw,he⟩ := l.transfer (R:=base) id hq eq
  have e : w = n*1 := he 1 (by
    intro i hi
    have : i = 0 := by have := hp i hi;omega
    simp [this])
  rw [mul_one] at e
  rw [one_mul]; exact e ▸ lw

theorem combine {d step : ℕ} {r t s : ℕ → ℕ} (hd : 0 < d) (c : Conversion d r t)
    (e : ∀ i, i < d → s i = r i) (es : ∀ i, s (d+i) = step + s i) (k : ℕ) :
    Conversion (d*k) s (resize (small^d) t (base^step) k) := by
  induction k with
  | zero =>
    intro p f a n u l _ hp q g _ _
    have h := l.vanish (by intro i hi;have := hp i hi;rw [mul_zero] at this;omega)
    rw [h.1,resize,Nat.cast_zero]
    exact Lin.zero.weaken (Nat.zero_le _)
  | succ k ih =>
    intro p f a n u l hu hp q g hq eq
    obtain ⟨x,y,rfl,lx,ly⟩ := l.cut hd hu
    have h1 : Lin base q g x (↑(t (n%small^d))) (d*u) :=
      c lx hu (by exact fun _ h => h.2)
        (by intro i hi;rw [← e i hi.2];exact hq _ hi.1)
        (by intro i hi;rw [← e i hi.2];exact eq _ hi.1)
    have h2 : Lin base (fun i => q (step+i)) (fun i => g (step+i)) y
        (↑(resize (small^d) t (base^step) k (n/small^d))) (d*k*u) :=
      ih ly hu (by intro i hi;have := hp (d+i) hi;rw [Nat.mul_succ] at this;omega)
        (by intro i hi;rw [← es];exact hq _ hi)
        (by intro i hi;rw [← es];exact eq _ hi)
    rw [resize,Nat.cast_add]
    exact (h1.add h2.offset).weaken (by rw [Nat.mul_succ,add_mul,add_comm])
end LY

namespace LY
set_option maxHeartbeats 1000000
noncomputable section
def wt (x y : ℝ) (i : ℕ) := x^(i%13)*y^((i/13)%25)
def rank (i : ℕ) := i/325
def within (a : ℕ) (i : ℕ) := i%13 ≤ a ∧ (i/13)%25 ≤ 2*a
def pw (x y : ℝ) (z : ℕ → ℝ) (i : ℕ) := wt x y i * z (rank i)

def oneArm (x y : ℝ) (u v : ℕ) :=
  (if u = 0 then x+1 else x)*y^v*(1+y)^(2-v)

lemma arm_raw (x y : ℝ) (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 2) :
    Raw (fun i => within 1 i ∧ rank i = 0) (wt x y) (oneArm x y u v) (arm u v) 8 := by
  let p := fun i => within 1 i ∧ rank i = 0
  have at0 : Raw p (wt x y) 1 1 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 0 (by simp [p,within,rank]))
  have at1 : Raw p (wt x y) x small 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 1 (by simp [p,within,rank]))
  have at13 : Raw p (wt x y) y (small^13) 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 13 (by simp [p,within,rank]))
  have at14 : Raw p (wt x y) (x*y) (small^14) 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 14 (by simp [p,within,rank]))
  have at26 : Raw p (wt x y) (y^2) (small^26) 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 26 (by simp [p,within,rank]))
  have at27 : Raw p (wt x y) (x*y^2) (small^27) 1 := by
    simpa [wt] using (Raw.atom (p:=p) (f:=wt x y) 27 (by simp [p,within,rank]))
  have q0 := (at1.add at0).add (((at14.add at13).add (at14.add at13)).add (at27.add at26))
  have q1 := (at14.add at13).add (at27.add at26)
  have q2 := at27.add at26
  have q3 := at1.add ((at14.add at14).add at27)
  have q4 := at14.add at27
  rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl
  · convert q0 using 1; unfold oneArm; norm_num; ring
  · convert q1.weaken (show _ ≤ 8 by decide) using 1; unfold oneArm; norm_num; ring
  · convert q2.weaken (show _ ≤ 8 by decide) using 1; unfold oneArm; norm_num; ring
  · convert q3.weaken (show _ ≤ 8 by decide) using 1; unfold oneArm; norm_num; ring
  · convert q4.weaken (show _ ≤ 8 by decide) using 1; unfold oneArm; norm_num; ring
  · convert at27.weaken (show _ ≤ 8 by decide) using 1; unfold oneArm; norm_num

lemma bump {x y : ℝ} {z : ℕ → ℝ} {k n u : ℕ} {a : ℝ}
    (l : Raw (within k) (pw x y (fun i => z (1+i))) a n u) :
    Raw (within k) (pw x y z) a (slot*n) u := by
  have atom : Raw (fun i => i = 325) (fun _ => (1:ℝ)) 1 slot 1 :=
    Raw.atom 325 rfl
  have r := atom.mul (s:=within k) (h:=pw x y z) l
    (by intro i j hi hj;unfold within at *;omega)
    (by
      intro i j hi hj
      subst i
      have h1 : (325+j)%13 = j%13 := by omega
      have h2 : ((325+j)/13)%25 = (j/13)%25 := by omega
      have h3 : (325+j)/325 = 1+j/325 := by omega
      simp only [pw,rank,wt,h1,h2,h3,one_mul])
  simpa using r

lemma arm_mul {x y : ℝ} {z : ℕ → ℝ} {k n u : ℕ} {a : ℝ}
    (l : Raw (within k) (pw x y z) a n u) (hk : k < 12)
    {s t : ℕ} (hs : s ≤ 1) (ht : t ≤ 2) :
    Raw (within (k+1)) (pw x y z) (oneArm x y s t*a) (arm s t*n) (8*u) := by
  apply (arm_raw x y s t hs ht).mul l
  · intro i j hi hj
    rcases hi with ⟨hi,hr⟩
    unfold within at *
    unfold rank at hr
    omega
  · intro i j hi hj
    rcases hi with ⟨hi,hr⟩
    unfold within at *
    unfold rank at hr
    have h1 : (i+j)%13 = i%13+j%13 := by omega
    have h2 : ((i+j)/13)%25 = (i/13)%25+(j/13)%25 := by omega
    have h3 : (i+j)/325 = j/325 := by omega
    simp only [pw,rank,wt,h1,h2,h3,pow_add]
    ring

def stars (x y : ℝ) (a b c : ℕ) : List (ℕ × ℕ) → (ℕ → ℝ) → ℝ
  | [],z => z 0
  | (t,j)::l,z =>
    let p := pixel a b c t j
    oneArm x y p.1 p.2 * stars x y a b c l z +
      oneArm x y (1-p.1) (2-p.2) * stars x y a b c l (fun i => z (1+i))

lemma stars_raw (x y : ℝ) (a b c : ℕ) (l : List (ℕ × ℕ)) (hl : l.length ≤ 12) (z : ℕ → ℝ) :
    Raw (within l.length) (pw x y z) (stars x y a b c l z) (row a b c l) (16^l.length) := by
  induction l generalizing z with
  | nil =>
    simpa [stars,pw,wt,rank,row] using (Raw.atom (p:=within 0) (f:=pw x y z) 0 (by simp [within]))
  | cons h l ih =>
    obtain ⟨t,j⟩ := h
    rw [List.length_cons] at hl ⊢
    have hp : (pixel a b c t j).1 ≤ 1 ∧ (pixel a b c t j).2 ≤ 2 := by
      simp only [pixel]; split <;> simp only <;> omega
    have hk : l.length < 12 := by omega
    have r0 := arm_mul (ih hk.le z) hk hp.1 hp.2
    have r1 := arm_mul (bump (z:=z) (ih hk.le (fun i => z (1+i)))) hk
      (show 1-(pixel a b c t j).1 ≤ 1 by omega) (show 2-(pixel a b c t j).2 ≤ 2 by omega)
    rw [stars]
    unfold row
    simp only [List.map_cons,List.prod_cons,gate,add_mul,mul_assoc]
    have e : 16^(l.length+1) = 8*16^l.length+8*16^l.length := by ring
    rw [e]
    rw [Nat.mul_left_comm slot];exact r0.add r1
end
end LY

namespace LY
noncomputable section
set_option maxHeartbeats 1600000
variable {p : ℕ → Prop} {f : ℕ → ℝ} {a : ℝ} {n u : ℕ}
theorem Raw.bigsum {α : Type} (l : List α) (A : α → ℝ) (N : α → ℕ)
    (e : ∀ i, Raw p f (A i) (N i) u) :
    Raw p f (l.map A).sum (l.map N).sum (l.length*u) := by
  induction l with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,zero_mul]; exact .zero
  | cons h l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
    rw [Nat.add_comm (l.length*u)]
    exact (e h).add ih

theorem Raw.none (l : Raw p f a n u) (e : ∀ i, p i → f i = 0) : a = 0 := by
  induction l with
  | zero => rfl
  | atom i hi => exact e i hi
  | add _ _ ih jh => rw [ih,jh,add_zero]
  | weaken _ _ ih => exact ih

def oneSpin (x y : ℝ) (z : ℕ → ℝ) (a b c : ℕ) (l : List ℕ) :=
  stars x y a b c (wires l) (fun k => z (bits a+bits b+bits c+k))
def target (k j : ℕ) : ℝ := if j = k then 1 else 0

def mass (x y : ℝ) (l : List ℕ) (k : ℕ) :=
  ((List.range 8).map fun a =>
   ((List.range 8).map fun b =>
   ((List.range 8).map fun c => oneSpin x y (target k) a b c l).sum).sum).sum

lemma mass_raw (x y : ℝ) (l : List ℕ) (hl : l.length = 4) (k : ℕ) :
    Raw (within 12) (pw x y (target k)) (mass x y l k) (gen l) (2^57) := by
  have e : (wires l).length = 3*l.length := by
    clear hl
    induction l with
    | nil => rfl
    | cons h l ih =>
      simp only [wires,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
      omega
  rw [hl] at e
  unfold mass gen
  change Raw _ _ _ _ ((List.range 8).length*((List.range 8).length*((List.range 8).length*(16^12))))
  apply Raw.bigsum
  intro a
  apply Raw.bigsum
  intro b
  apply Raw.bigsum
  intro c
  let j := bits a+bits b+bits c
  have t := stars_raw x y a b c (wires l) (by omega) (fun i => target k (j+i))
  rw [e] at t
  have m : Raw (fun i => i = 325*j) (fun _ => (1:ℝ)) 1 (slot^j) 1 := by
    unfold slot
    rw [← pow_mul]
    exact Raw.atom _ rfl
  rw [Nat.mul_comm _ (slot^_),← one_mul (oneSpin _ _ _ _ _ _ _),← one_mul (16^12:ℕ)]
  apply m.mul t
  · intro i w hi hw;subst i;unfold within at *;omega
  · intro i w hi hw
    subst i
    have h1 : (325*j+w)%13 = w%13 := by omega
    have h2 : ((325*j+w)/13)%25 = (w/13)%25 := by omega
    have h3 : (325*j+w)/325 = j+w/325 := by omega
    simp only [pw,wt,rank,h1,h2,h3,one_mul]

def bval (x y : ℝ) (i : ℕ) := x^(i%width)*y^(i/width)
def box (d e : ℕ) (i : ℕ) := i%width ≤ d ∧ i/width ≤ e
def Fit (x y : ℝ) (d e : ℕ) := Lin base (box d e) (bval x y)

lemma convertXY : Conversion 325 (fun i => i%13+width*(i/13)) resize2 := by
  have r : Conversion 13 id (resize small id base 13) := by
    intro p f a n u
    have h := @combine 1 1 id id id
      (by decide) oneConversion (by intros;rfl) (by intros;rfl) 13 p f a n u
    rw [one_mul,pow_one,pow_one] at h
    exact h
  intro p f a n u
  exact combine (step:=width) (s:=fun i => i%13+width*(i/13)) (by decide) r
    (by intro i hi;dsimp only;rw [Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi];simp)
    (by intro i; dsimp only [width]; omega) 25

theorem mass_fit (x y : ℝ) (l : List ℕ) (hl : l.length = 4) (k : ℕ) :
    Fit x y 12 24 (mass x y l k) (↑(chunk (gen l) k)) (325*2^57) := by
  have hr := mass_raw x y l hl k
  have high : Raw (fun i => True) (pw x y (target 0)) (mass x y l k) (gen l / slot^k) (2^57) := by
    by_cases h : k=0
    · subst k;rw [pow_zero,Nat.div_one];exact hr.adapt (by simp) (by intros;rfl)
    · obtain ⟨v,w,e,a,b⟩ := hr.cut (k:=325*k) (by omega) (by decide)
      have hv := a.none (by
        intro i hi
        have hn : i/325 ≠ k := by omega
        simp [pw,rank,target,hn])
      rw [hv,zero_add] at e
      rw [e,slot,←pow_mul]
      exact b.adapt (by simp) (by
        intro i hi
        have h1 : (325*k+i)%13 = i%13 := by omega
        have h2 : ((325*k+i)/13)%25 = (i/13)%25 := by omega
        have h3 : (325*k+i)/325 = k+i/325 := by omega
        simp [pw,wt,rank,h1,h2,h3,target])
  obtain ⟨v,w,e,a,b⟩ := high.cut (k:=325) (by decide) (by decide)
  have hw := b.none (by
    intro i hi
    have hn : (325+i)/325 ≠ 0 := by omega
    simp [pw,rank,target,hn])
  rw [hw,add_zero] at e
  rw [e]
  apply convertXY a (by decide) (by intro i hi;exact hi.2)
  · intro i hi; dsimp only [box,width];omega
  · intro i hi
    have h1 : (i%13+width*(i/13))%width = i%13 := by unfold width;omega
    have h2 : (i%13+width*(i/13))/width = i/13 := by unfold width;omega
    have h3 : (i/13)%25 = i/13 := by omega
    have h4 : i/325 = 0 := by omega
    simp [pw,wt,rank,bval,h1,h2,h3,h4,target]
end
end LY

/-! ## Certified bivariate arithmetic -/

namespace LY
noncomputable section
set_option maxHeartbeats 1300000
structure Cell where
  val : ℝ → ℝ → ℝ
  num : ℤ
  size : ℕ
  dx : ℕ
  dy : ℕ
  sound : dx < width → ∀ x y, Fit x y dx dy (val x y) num size

namespace Cell
def zero : Cell := ⟨fun _ _ => 0,0,0,0,0,fun _ _ _ => Lin.zero⟩
def one : Cell := ⟨fun _ _ => 1,1,1,0,0,by
  intro h x y
  simpa [bval] using (Lin.atom (R:=base) (p:=box 0 0) (f:=bval x y) 0
    (by unfold box width;decide))⟩
def X : Cell := ⟨fun x _ => x,(base:ℤ),1,1,0,by
  intro h x y
  simpa [bval,width] using (Lin.atom (R:=base) (p:=box 1 0) (f:=bval x y) 1
    (by unfold box width;decide))⟩
def Y : Cell := ⟨fun _ y => y,(base:ℤ)^width,1,0,1,by
  intro h x y
  simpa [bval,width] using (Lin.atom (R:=base) (p:=box 0 1) (f:=bval x y) width
    (by unfold box width;decide))⟩
def coeff (l : List ℕ) (hl : l.length = 4) (k : ℕ) : Cell :=
  ⟨fun x y => mass x y l k,chunk (gen l) k,325*2^57,12,24,fun _ x y => mass_fit x y l hl k⟩

def plus (a b : Cell) : Cell :=
  ⟨fun x y => a.val x y + b.val x y,a.num+b.num,a.size+b.size,max a.dx b.dx,max a.dy b.dy,by
    intro h x y
    apply Lin.add
    · apply (Lin.changeWeights (a.sound (by omega) x y))
      · unfold box;intro i hi;omega
      · intros; rfl
    · apply (Lin.changeWeights (b.sound (by omega) x y))
      · unfold box;intro i hi;omega
      · intros; rfl⟩
def opp (a : Cell) : Cell :=
  ⟨fun x y => -a.val x y,-a.num,a.size,a.dx,a.dy,fun h x y => Lin.neg (a.sound h x y)⟩
def prod (a b : Cell) : Cell :=
  ⟨fun x y => a.val x y * b.val x y,a.num*b.num,a.size*b.size,a.dx+b.dx,a.dy+b.dy,by
    intro h x y
    have e : ∀ i j, box a.dx a.dy i → box b.dx b.dy j →
        (i+j)%width = i%width+j%width ∧ (i+j)/width=i/width+j/width := by
      unfold box width at *
      intro i j hi hj
      constructor <;> omega
    apply Lin.mul (a.sound (by omega) x y) (b.sound (by omega) x y)
    · intro i j hi hj
      unfold box
      rw [(e i j hi hj).1,(e i j hi hj).2]
      exact ⟨Nat.add_le_add hi.1 hj.1,Nat.add_le_add hi.2 hj.2⟩
    · intro i j hi hj
      unfold bval
      rw [(e i j hi hj).1,(e i j hi hj).2,pow_add,pow_add]
      ring⟩

instance : Zero Cell := ⟨zero⟩
instance : One Cell := ⟨one⟩
instance : Add Cell := ⟨plus⟩
instance : Neg Cell := ⟨opp⟩
instance : Sub Cell := ⟨fun a b => plus a (opp b)⟩
instance : Mul Cell := ⟨prod⟩
@[simp] lemma vone (x y : ℝ) : (1:Cell).val x y = 1 := rfl
@[simp] lemma vzero (x y : ℝ) : (0:Cell).val x y = 0 := rfl
@[simp] lemma vx (x y : ℝ) : X.val x y = x := rfl
@[simp] lemma vy (x y : ℝ) : Y.val x y = y := rfl
@[simp] lemma vadd (a b : Cell) (x y : ℝ) : (a+b).val x y = a.val x y + b.val x y := rfl
@[simp] lemma vneg (a : Cell) (x y : ℝ) : (-a).val x y = -a.val x y := rfl
@[simp] lemma vsub (a b : Cell) (x y : ℝ) : (a-b).val x y = a.val x y - b.val x y := sub_eq_add_neg _ _ |>.symm
@[simp] lemma vmul (a b : Cell) (x y : ℝ) : (a*b).val x y = a.val x y * b.val x y := rfl

def fastMask : ℕ := (2^351 * ((2^352)^8514 - 1)) / (2^352 - 1)
theorem fastMask_eq : fastMask = mask 351 8514 := by
  have e : ∀ k : ℕ, mask 351 k * (2^352-1) + 2^351 = 2^351 * (2^352)^k := by
    intro k
    induction k with
    | zero => rw [mask];ring
    | succ k ih =>
      rw [mask,show 351+1=352 by rfl,pow_succ]
      have s : (2^352-1:ℕ)+1=2^352 := by decide
      calc
        _ = 2^351*((2^352-1)+1)+2^352*(mask 351 k*(2^352-1)) := by ring
        _ = 2^352*(mask 351 k*(2^352-1)+2^351) := by rw [s];ring
        _ = _ := by rw [ih];ring
  unfold fastMask
  have d : 2^351*((2^352)^8514-1) = mask 351 8514*(2^352-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one,← e,Nat.add_sub_cancel]
  rw [d,Nat.mul_div_cancel _ (by decide)]

def valid (a : Cell) : Bool := decide (a.dx < width ∧ a.dy < 129 ∧ a.size < 2^351)
def isPos (a : Cell) : Bool :=
  a.valid && decide (a.num > 0) && decide (a.num.toNat &&& fastMask = 0)
def isZero (a : Cell) : Bool := a.valid && decide (a.num = 0)

lemma sign_ok (a : Cell) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : a.valid = true)
    (hn : 0 ≤ a.num) (hm : a.num.toNat &&& fastMask = 0) :
    0 ≤ a.val x y ∧ (a.val x y = 0 ↔ a.num.toNat = 0) := by
  simp only [valid,decide_eq_true_eq] at h
  have hh := a.sound h.1 x y
  rw [← Int.toNat_of_nonneg hn] at hh
  rw [fastMask_eq] at hm
  apply Lin.sign hh h.2.2 _ _ hm
  · intro i hi
    unfold box width at hi
    omega
  · intro i; unfold bval; positivity
lemma pos_ok (a : Cell) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : a.isPos = true) :
    0 < a.val x y := by
  simp only [isPos,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hh,he⟩ := sign_ok a hx hy h.1.1 h.1.2.le h.2
  exact lt_of_le_of_ne hh (by intro e; have := he.mp e.symm;omega)
lemma zero_ok (a : Cell) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : a.isZero = true) :
    a.val x y = 0 := by
  simp only [isZero,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (sign_ok a hx hy h.1 (by omega) (by simp [h.2])).2.mpr (by simp [h.2])
end Cell
end
end LY

/-! ## Cubic reduction and coefficient tests -/

namespace LY
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Cell
def scale (n : ℕ) (a : Cell) : Cell :=
  ⟨fun x y => (n:ℝ)*a.val x y, (n:ℤ)*a.num, n*a.size, a.dx, a.dy, by
    intro h x y
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul]; exact Lin.zero
    | succ n ih =>
      simp only [Nat.cast_succ,Nat.succ_mul,add_mul,one_mul]
      exact Lin.add ih (a.sound h x y)⟩

lemma vscale (n : ℕ) (a : Cell) (x y : ℝ) :
    (scale n a).val x y = (n:ℝ)*a.val x y := rfl
def cp : ℕ → Cell → Cell
  | 0,_ => 1
  | n+1,a => a * cp n a
lemma vcp (n : ℕ) (a : Cell) (x y : ℝ) :
    (cp n a).val x y = (a.val x y)^n := by
  induction n with
  | zero => simp [cp]
  | succ n ih => rw [cp,vmul,ih,pow_succ']

def mon (i j : ℕ) : Cell :=
  cp i X * cp (4-i) (1+X) * cp j Y * cp (8-j) (1+Y)
def D := mon 0 0
def W1 := scale 4 (mon 1 2) + scale 2 (mon 2 2) + mon 0 4
def W2 := scale 8 (mon 1 4) + scale 6 (mon 2 4) + scale 4 (mon 3 2) + mon 4 4 + scale 2 (mon 2 6)
def W3 := scale 2 (mon 4 2) + scale 14 (mon 2 4) + scale 2 (mon 0 6) + scale 8 (mon 3 4) + scale 4 (mon 3 6) + scale 4 (mon 1 6) + mon 4 8
def A := scale 7 D - W1
def E := scale 14 D - scale 5 W1 + W2
def C := scale 7 D - scale 5 W1 + scale 3 W2 - W3

def G (x y b : ℝ) := D.val x y*b^3-A.val x y*b^2+E.val x y*b-C.val x y

def poly (x y t : ℝ) : List Cell → ℝ
  | [] => 0
  | a::l => a.val x y + t*poly x y t l

def derivP : List Cell → List Cell
  | [] => []
  | _::l => deriveAt 1 l
where
  deriveAt (i : ℕ) : List Cell → List Cell
    | [] => []
    | a::l => scale i a :: deriveAt (i+1) l

lemma derivP_aux (x y t : ℝ) (l : List Cell) (i : ℕ) :
    poly x y t (derivP.deriveAt i l) = (i:ℝ)*poly x y t l + t*poly x y t (derivP l) := by
  induction l generalizing i with
  | nil => simp [poly,derivP,derivP.deriveAt]
  | cons a l ih =>
    rw [derivP.deriveAt,poly,vscale,poly,ih,derivP,ih 1];push_cast;ring

lemma poly_deriv (x y t : ℝ) (l : List Cell) :
    HasDerivAt (fun b => poly x y b l) (poly x y t (derivP l)) t := by
  induction l with
  | nil => simpa only [derivP,poly] using hasDerivAt_const t (0:ℝ)
  | cons a l ih =>
    rw [derivP,derivP_aux]
    have e := (hasDerivAt_const t (a.val x y)).add ((hasDerivAt_id' t).mul ih)
    simpa only [poly,zero_add,Nat.cast_one] using e

structure Triple where
  u : Cell
  v : Cell
  w : Cell
  z : Cell

def Triple.ev (r : Triple) (x y t : ℝ) :=
  r.u.val x y + r.v.val x y*t + r.w.val x y*t^2
def step (a : Cell) (r : Triple) : Triple :=
  ⟨D*D*C*r.w+D*r.z*a,r.u-D*E*r.w,r.v+A*r.w,D*r.z⟩

def rem : List Cell → Triple
  | [] => ⟨0,0,0,1⟩
  | [a] => ⟨a,0,0,1⟩
  | [a,b] => ⟨D*a,b,0,D⟩
  | [a,b,c] => ⟨D*D*a,D*b,c,D*D⟩
  | a::b::c::d::l => step a (rem (b::c::d::l))

lemma Dpos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < D.val x y := by
  simp only [D,mon,vmul,vcp,vx,vy,vadd,vone]
  positivity

lemma rem_eq {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hg : G x y t = 0) (l : List Cell) :
    0 < (rem l).z.val x y ∧
    (rem l).ev x y (D.val x y*t) = (rem l).z.val x y * poly x y t l := by
  have hd := Dpos hx hy
  induction l using rem.induct with
  | case1 => simp [rem,Triple.ev,poly]
  | case2 a => simp [rem,Triple.ev,poly]
  | case3 a b =>
    simp only [rem,Triple.ev,vmul,vzero,poly]
    exact ⟨hd,by ring⟩
  | case4 a b c =>
    simp only [rem,Triple.ev,vmul,vzero,poly]
    exact ⟨mul_pos hd hd,by ring⟩
  | case5 a b c d l ih =>
    rw [rem,poly]
    generalize rem (b::c::d::l) = r at *
    simp only [step,Triple.ev,vmul,vadd,vsub] at *
    refine ⟨mul_pos hd ih.1,?_⟩
    unfold G at hg
    linear_combination D.val x y*t*ih.2 - D.val x y^2*r.w.val x y*hg

def Triple.l0 (r : Triple) := scale 4 r.u + scale 2 (r.v*A) + r.w*A*A
def Triple.l1 (r : Triple) := r.v + r.w*A

def Triple.negCheck (r : Triple) :=
  (-r.l0).isPos && (-r.l1).isPos && (-r.w).isPos
def Triple.zeroCheck (r : Triple) := r.u.isZero && r.v.isZero && r.w.isZero

lemma negCheck_ok {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : A.val x y < 2*t) {r : Triple} (h : r.negCheck = true) :
    r.ev x y t < 0 := by
  simp only [Triple.negCheck,Bool.and_eq_true] at h
  have h0 := pos_ok _ hx hy h.1.1
  have h1 := pos_ok _ hx hy h.1.2
  have h2 := pos_ok _ hx hy h.2
  simp only [Triple.l0,Triple.l1,vneg,vscale,vadd,vmul] at h0 h1 h2
  norm_num at h0
  have ha : 0 < 2*t - A.val x y := by linarith
  have hb := mul_pos ha h1
  have hc := mul_pos (sq_pos_of_pos ha) h2
  unfold Triple.ev
  linarith

def checkAt (l : List Cell) : Bool :=
  let r := rem (0::0::0::l)
  r.negCheck || (r.zeroCheck && (rem (0::0::0::derivP l)).negCheck)

lemma checkAt_ok {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hg : G x y t = 0) (ht' : A.val x y < 2*(D.val x y*t))
    {l : List Cell} (h : checkAt l = true) :
    AtRoot (fun b => poly x y b l) t := by
  have hn (p : List Cell) (hp : (rem (0::0::0::p)).negCheck = true) : poly x y t p < 0 := by
    obtain ⟨hs,he⟩ := rem_eq hx hy hg (0::0::0::p)
    have h0 := negCheck_ok hx hy ht' hp
    rw [he] at h0
    simp only [poly,vzero,zero_add] at h0
    by_contra! e
    exact not_lt.mpr (by positivity) h0
  simp only [checkAt,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|⟨hz,h⟩
  · exact Or.inl (hn _ h)
  refine Or.inr ⟨?_,_,poly_deriv x y t l,hn _ h⟩
  simp only [Triple.zeroCheck,Bool.and_eq_true] at hz
  obtain ⟨hs,he⟩ := rem_eq hx hy hg (0::0::0::l)
  unfold Triple.ev at he
  rw [zero_ok _ hx hy hz.1.1,zero_ok _ hx hy hz.1.2,zero_ok _ hx hy hz.2] at he
  simpa [poly,hs.ne',ht.ne'] using he.symm
end
end LY

namespace LY
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Coefficients of the cosine polynomials from k=10 down to k=0. -/
def basis (w : ℕ → Cell) : List Cell :=
  [scale 1 (w 10) - scale 3 (w 9) + scale 5 (w 8) - scale 7 (w 7) + scale 9 (w 6) - scale 11 (w 5) + scale 13 (w 4) - scale 15 (w 3) + scale 17 (w 2) - scale 19 (w 1) + scale 21 (w 0),
   scale 1 (w 9) - scale 5 (w 8) + scale 14 (w 7) - scale 30 (w 6) + scale 55 (w 5) - scale 91 (w 4) + scale 140 (w 3) - scale 204 (w 2) + scale 285 (w 1) - scale 385 (w 0),
   scale 1 (w 8) - scale 7 (w 7) + scale 27 (w 6) - scale 77 (w 5) + scale 182 (w 4) - scale 378 (w 3) + scale 714 (w 2) - scale 1254 (w 1) + scale 2079 (w 0),
   scale 1 (w 7) - scale 9 (w 6) + scale 44 (w 5) - scale 156 (w 4) + scale 450 (w 3) - scale 1122 (w 2) + scale 2508 (w 1) - scale 5148 (w 0),
   scale 1 (w 6) - scale 11 (w 5) + scale 65 (w 4) - scale 275 (w 3) + scale 935 (w 2) - scale 2717 (w 1) + scale 7007 (w 0),
   scale 1 (w 5) - scale 13 (w 4) + scale 90 (w 3) - scale 442 (w 2) + scale 1729 (w 1) - scale 5733 (w 0),
   scale 1 (w 4) - scale 15 (w 3) + scale 119 (w 2) - scale 665 (w 1) + scale 2940 (w 0),
   scale 1 (w 3) - scale 17 (w 2) + scale 152 (w 1) - scale 952 (w 0),
   scale 1 (w 2) - scale 19 (w 1) + scale 189 (w 0),
   scale 1 (w 1) - scale 21 (w 0),
   scale 1 (w 0)]
def liftP (l : List ℕ) (h : l.length = 4) := basis (Cell.coeff l h)
def atFour : List Cell → Cell
  | [] => 0
  | c::l => c + scale 4 (atFour l)
lemma atFour_ok (x y : ℝ) (l : List Cell) : (atFour l).val x y = poly x y 4 l := by
  induction l with
  | nil => simp [atFour,poly]
  | cons c l ih => simp [atFour,poly,vscale,ih]

def baseTest :=
  (D*scale 64 1 - scale 16 A + scale 4 E - C).isPos &&
  A.isPos && (scale 8 D - A).isPos &&
  ((1+Cell.X+Cell.Y)*(A*A*A-scale 4 (D*A*E)+scale 8 (D*D*C))).isPos
def liftTest (l : List ℕ) (h : l.length = 4) :=
  (atFour (liftP l h)).isPos && checkAt (liftP l h)
end
end LY

namespace LY
noncomputable section
set_option maxHeartbeats 2200000
open Cell
lemma baseProperties (ok : baseTest = true) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < G x y 4 ∧ 0 < A.val x y / (2*D.val x y) ∧ A.val x y / (2*D.val x y) < 4 ∧
    G x y (A.val x y / (2*D.val x y)) < 0 := by
  simp only [baseTest,Bool.and_eq_true] at ok
  have p := pos_ok _ hx hy ok.1.1.1
  have q := pos_ok _ hx hy ok.1.1.2
  have r := pos_ok _ hx hy ok.1.2
  have s := pos_ok _ hx hy ok.2
  have hd := Dpos hx hy
  simp only [vmul,vadd,vsub,vscale,vone,vx,vy] at p r s
  norm_num at p r s
  refine ⟨by unfold G;linarith,by positivity,
    (div_lt_iff₀ (by positivity : 0 < 2*D.val x y)).mpr (by linarith),?_⟩
  have hs := pos_of_mul_pos_right s (by positivity : 0 ≤ 1+x+y)
  have hn := div_neg_of_neg_of_pos (neg_neg_of_pos hs) (by positivity : 0 < 8*(D.val x y)^2)
  apply lt_of_eq_of_lt _ hn
  unfold G
  field_simp [hd.ne']
  ring

def BaseZ (x y : ℝ) := Z (G x y)
def LiftZ (x y : ℝ) (l : List ℕ) (h : l.length = 4) := Z (fun t => poly x y t (liftP l h))

theorem compareAt (ok : baseTest = true) {l : List ℕ} {h : l.length = 4}
    (check : liftTest l h = true) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t s, First (BaseZ x y) t ∧ First (LiftZ x y l h) s ∧ s < t := by
  obtain ⟨p,q,r,s⟩ := baseProperties ok hx hy
  simp only [liftTest,Bool.and_eq_true] at check
  have hp := pos_ok _ hx hy check.1
  rw [atFour_ok] at hp
  apply compare (G:=G x y) (H:=fun t => poly x y t (liftP l h)) _ _ p hp q r s
  · intro b hb hz
    have hd := Dpos hx hy
    apply checkAt_ok hx hy (q.trans hb) hz _ check.2
    have := (div_lt_iff₀ (by positivity : 0 < 2*D.val x y)).mp hb
    linarith
  · unfold G;fun_prop
  · exact continuous_iff_continuousAt.mpr (fun t => (poly_deriv x y t _).continuousAt)
end
end LY

open LY
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
theorem baseCertificate : baseTest = true := by decide +kernel
