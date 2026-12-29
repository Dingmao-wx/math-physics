import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

/-! # The Newtonian bisector threshold

The variable t is the inward gap 1 - r. See radial for the equation,
criticalMass for the threshold and main for the two-term bound and double
contact. The companion theorem unique_contact proves uniqueness.
All asymptotic constants are independent of n. -/

/-- Half the angle between the bisector and vertex j. -/
def arg (n j : ℕ) : ℝ := (2*j+1:ℝ)*π/(2*n)
def chord (n j : ℕ) : ℝ := 2*sin (arg n j)
def a (n j : ℕ) : ℝ := 1 / (n * chord n j)
def b (j : ℕ) : ℝ := 1 / ((2*j+1:ℝ)*π)
def S (p n : ℕ) : ℝ := ∑ j ∈ range n, a n j ^ p
/-- Limiting moments for p = 3, 5, including both ends of the angle list. -/
def A (p : ℕ) : ℝ := 2 * ∑' j, b j ^ p

lemma bn (j : ℕ) : 0 < b j := by unfold b; positivity

lemma flip {n j : ℕ} (hj : j < n) : a n (n-1-j) = a n j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : arg n (n-1-j) = π - arg n j := by
    unfold arg
    rw [Nat.cast_sub (by omega : j ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    field_simp
    ring
  simp [a,chord,e,sin_pi_sub]

lemma near {n j : ℕ} (hj : 2*j+1 ≤ n) :
    b j ≤ a n j ∧ a n j ≤ 1 ∧
    (n:ℝ)*(a n j-b j) ≤ π ∧ (n:ℝ)^2*(a n j-b j)*a n j ≤ π^2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hj' : (2*j+1:ℝ) ≤ n := by exact_mod_cast hj
  let x := arg n j
  have hx : 0 < x := by unfold x arg; positivity
  have hu : x ≤ π/2 := by
    unfold x arg
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2*n)]
    nlinarith [mul_le_mul_of_nonneg_right hj' pi_pos.le]
  have hl := mul_le_sin hx.le hu
  have hs : 0 < sin x := lt_of_lt_of_le (by positivity) hl
  have he : b j = 1 / (n*(2*x)) := by
    unfold b x arg
    field_simp
    ring
  have hsin : x - sin x ≤ x^3 := by
    rcases le_total x 1 with h|h
    · nlinarith [sin_gt_sub_cube hx h,show 0 < x^3 by positivity]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ x^2 by nlinarith) hx.le]
  have hxs : 2*x ≤ π*sin x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hl
    linarith
  have hxj : 2*n*x=(2*j+1:ℝ)*π := by unfold x arg; field_simp
  rw [he]
  change 1 / ((n:ℝ)*(2*x)) ≤ 1 / ((n:ℝ)*(2*sin x)) ∧ _
  refine ⟨one_div_le_one_div_of_le (by positivity) (by gcongr; exact sin_le hx.le), ?_⟩
  change 1 / ((n:ℝ)*(2*sin x)) ≤ 1 ∧
    (n:ℝ)*(1 / ((n:ℝ)*(2*sin x))-1 / ((n:ℝ)*(2*x))) ≤ π ∧
    (n:ℝ)^2*(1 / ((n:ℝ)*(2*sin x))-1 / ((n:ℝ)*(2*x)))*(1 / ((n:ℝ)*(2*sin x))) ≤ π^2
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hxs hn.le,show 0 ≤ (j:ℝ)*π by positivity]
  · have h : x - sin x ≤ x^2 := by
      rcases le_total x 1 with h|h
      · nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x)]
      · nlinarith
    rw [show (n:ℝ)*(1 / ((n:ℝ)*(2*sin x))-1 / ((n:ℝ)*(2*x))) = (x-sin x)/(2*sin x*x) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxs hx.le]
  · rw [show (n:ℝ)^2*(1 / ((n:ℝ)*(2*sin x))-1 / ((n:ℝ)*(2*x)))*(1 / ((n:ℝ)*(2*sin x))) =
        (x-sin x)/(4*sin x^2*x) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxs 2) hx.le,
      show 0 < x^3 by positivity]

lemma a_bounds {n j : ℕ} (hj : j < n) : 0 < a n j ∧ a n j ≤ 1 := by
  by_cases h : 2*j+1 ≤ n
  · exact ⟨(bn j).trans_le (near h).1,(near h).2.1⟩
  rw [← flip hj]
  have m := near (show 2*(n-1-j)+1 ≤ n by omega)
  exact ⟨(bn _).trans_le m.1,m.2.1⟩



lemma far {n j : ℕ} (hn : 0 < (n:ℝ)) (hj : n ≤ 2*j+1) :
    b j ≤ 1 / (n:ℝ) := by
  have h : (n:ℝ) ≤ 2*j+1 := by exact_mod_cast hj
  apply one_div_le_one_div_of_le hn
  nlinarith [two_le_pi,show 0 ≤ (j:ℝ) by positivity]

lemma fold {n j : ℕ} (hj : j < n) :
    ∃ k l, 2*k+1 ≤ n ∧ n ≤ 2*l+1 ∧ a n j = a n k ∧
      ∀ p : ℕ, b j^p + b (n-1-j)^p = b k^p + b l^p := by
  by_cases h : 2*j+1 ≤ n
  · exact ⟨j,n-1-j,h,by omega,rfl,fun _ => rfl⟩
  exact ⟨n-1-j,j,by omega,by omega,(flip hj).symm,fun _ => add_comm ..⟩

lemma point {n j p : ℕ} (hj : j < n) (hp : 3 ≤ p) :
    |a n j ^ p - (b j^p + b (n-1-j)^p)| ≤ (p*π^2+1) / (n:ℝ)^2 := by
  obtain ⟨k,l,hk,hl,h,e⟩ := fold hj
  rw [h,e,← sub_sub]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h0 : 0 < (n:ℝ) := by linarith
  obtain ⟨ha,hu,_,hs⟩ := near hk
  have hk0 := (bn k).trans_le ha
  apply (abs_sub _ _).trans
  rw [add_div]
  apply add_le_add
  · have g := abs_pow_sub_pow_le (a n k) (b k) p
    rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_pos hk0, abs_of_pos (bn _),max_eq_left ha] at g
    apply g.trans
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hk0.le hu (show 1 ≤ p-1 by omega))
      (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg p)))
    rw [pow_one,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg p)]
  · rw [abs_of_pos (pow_pos (bn _) _),← one_pow 2 (M := ℝ),← div_pow]
    exact (pow_le_pow_left₀ (bn l).le (far h0 hl) p).trans
      (pow_le_pow_of_le_one (by positivity) (one_div_le_one_div_of_le (by norm_num) hn |>.trans (by norm_num)) (by omega))


lemma point_one {n j : ℕ} (hj : j < n) :
    |a n j - (b j + b (n-1-j))| ≤ (π+1) / (n:ℝ) := by
  obtain ⟨k,l,hk,hl,h,e⟩ := fold hj
  have he := e 1
  simp only [pow_one] at he
  rw [h,he,← sub_sub]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (near hk).1),abs_of_pos (bn l),add_div]
  exact add_le_add ((le_div_iff₀ hn).mpr (by linarith [(near hk).2.2.1])) (far hn hl)
end RingLimit

end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def C := 1 / π
lemma cp : 0 < C := by unfold C; positivity

lemma compare_sum {n : ℕ} {p : ℕ} {c : ℝ}
    (h : ∀ j < n, |a n j ^ p - (b j^p + b (n-1-j)^p)| ≤ c) :
    |S p n - 2 * ∑ j ∈ range n, b j ^ p| ≤ n*c := by
  have e := sum_range_reflect (fun j => b j ^ p) n
  rw [S,two_mul]
  have ee : (∑ j ∈ range n, b j^p) + (∑ j ∈ range n, b j^p) =
      (∑ j ∈ range n, b j^p) + (∑ j ∈ range n, b (n-1-j)^p) := congrArg (_ + ·) e.symm
  rw [ee]
  rw [← sum_add_distrib,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans
    (by simp))

lemma bbound {j n : ℕ} (h : n ≤ j) : b j ≤ 1/((n:ℝ)+1) := by
  have g := far (n := n+1) (j := j) (by positivity) (by omega)
  simpa using g

def W (j : ℕ) := 1 / ((j:ℝ)+1)^2
lemma ws : Summable W := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  unfold W
  simpa using h

lemma major {j n p : ℕ} (hp : 3 ≤ p) (h : n ≤ j) :
    b j^p ≤ 1/((n:ℝ)+1) * W j := by
  have b1 := bbound (le_refl j)
  have b2 := bbound h
  have g : b j ≤ 1 := b1.trans (by rw [div_le_iff₀ (by positivity)]; simp)
  apply (pow_le_pow_of_le_one (bn j).le g hp).trans
  rw [show b j ^ 3 = b j * b j ^ 2 by ring,W,show 1 / ((j:ℝ)+1)^2 = (1 / ((j:ℝ)+1))^2 by rw [div_pow,one_pow]]
  exact mul_le_mul b2 (pow_le_pow_left₀ (bn j).le b1 2) (sq_nonneg _) (by positivity)

lemma bs {p : ℕ} (hp : 3 ≤ p) : Summable (fun j => b j ^ p) := by
  apply Summable.of_nonneg_of_le (fun j => (pow_pos (bn j) p).le) _ ws
  intro j
  simpa using major hp (Nat.zero_le j)

lemma ap {p : ℕ} (hp : 3 ≤ p) : 0 < A p := by
  exact mul_pos (by norm_num) ((bs hp).tsum_pos (fun i => (pow_pos (bn i) _).le) 0 (pow_pos (bn _) _))

def K (p : ℕ) : ℝ := p*π^2+1 + 2 * ∑' j, W j
lemma kp (p : ℕ) : 0 < K p := by
  have hw : 0 ≤ ∑' j, W j := tsum_nonneg (fun j => by unfold W; positivity)
  unfold K
  positivity

lemma moment {p n : ℕ} (hp : 3 ≤ p) (hn : 0 < (n:ℝ)) :
    |S p n - A p| ≤ K p / n := by
  have e := compare_sum (p := p) (n := n) (c := (p*π^2+1)/(n:ℝ)^2) (fun _ hj => point hj hp)
  let T := ∑' j, b (j+n) ^ p
  have hT : 0 ≤ T := tsum_nonneg (fun j => (pow_pos (bn _) _).le)
  have bound : T ≤ 1 / ((n:ℝ)+1) * ∑' j, W j := by
    have h := (summable_nat_add_iff n).mpr (bs hp)
    have h' := (summable_nat_add_iff n).mpr ws
    refine (h.tsum_le_tsum (fun j => major hp (Nat.le_add_left n j)) (h'.mul_left _)).trans ?_
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [ws.sum_add_tsum_nat_add n, show 0 ≤ ∑ j ∈ range n, W j by
      apply sum_nonneg; intros; unfold W; positivity]
  have hw : 0 ≤ ∑' j, W j := tsum_nonneg (fun j => by unfold W; positivity)
  have ht := bound.trans (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le hn (show (n:ℝ) ≤ n+1 by linarith)) hw)
  have ht' : T ≤ (∑' j, W j) / n := by simpa only [one_div,inv_mul_eq_div] using ht
  have eq : A p = 2 * ((∑ j ∈ range n, b j ^ p) + T) := by
    exact congrArg (2 * ·) ((bs hp).sum_add_tsum_nat_add n).symm
  rw [show (n:ℝ)*((p*π^2+1)/(n:ℝ)^2) = (p*π^2+1)/n by field_simp; ring] at e
  rw [eq,K,add_div, mul_div_assoc 2]
  rw [abs_le] at e ⊢
  constructor <;> linarith



lemma odd_harmonic (n : ℕ) :
    C * harmonic n ≤ 2 * ∑ j ∈ range n, b j ∧
    2 * ∑ j ∈ range n, b j ≤ C * harmonic n + 2 * b 0 - 2 * b n := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    have h : 2 * b (n+1) ≤ C * ((n:ℝ)+1)⁻¹ ∧ C * ((n:ℝ)+1)⁻¹ ≤ 2 * b n := by
      unfold b C
      push_cast
      constructor <;> field_simp <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith [pi_pos]
    have he : (harmonic (n+1) : ℝ) = harmonic n + ((n:ℝ)+1)⁻¹ := by
      simp [harmonic,sum_range_succ]
    rw [he,sum_range_succ]
    constructor <;> linarith

def J := π+1+C+2*b 0
lemma jp : 0 < J := by
  have := cp
  have := bn 0
  unfold J
  positivity

lemma first {n : ℕ} (hn : 0 < (n:ℝ)) : |S 1 n - C * log n| ≤ J := by
  have g := compare_sum (n := n) (p := 1) (c := (π+1)/(n:ℝ))
    (fun j hj => by simpa only [pow_one] using point_one hj)
  simp only [pow_one,mul_div_cancel₀ _ hn.ne',abs_le] at g
  have hl := (log_le_log hn (show (n:ℝ) ≤ ↑(n+1) by simp)).trans (log_add_one_le_harmonic n)
  have h := odd_harmonic n
  rw [abs_le,J]
  constructor <;> linarith [bn 0,bn n,cp,mul_le_mul_of_nonneg_left hl cp.le,
    mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) cp.le]
end RingLimit

end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def root (x : ℝ) := x ^ ((↑(3 : ℕ) : ℝ)⁻¹)
lemma cube {x : ℝ} (hx : 0 < x) : root x ^ 3 = x :=
  rpow_inv_natCast_pow hx.le (by decide)
lemma rp {x : ℝ} (hx : 0 < x) : 0 < root x := rpow_pos_of_pos hx _
def U := root (C/(6*A 5))
def D := 9/2*A 5*U^2
lemma a3 : 0 < A 3 := ap (p := 3) (by decide)
lemma a5 : 0 < A 5 := ap (p := 5) (by decide)
lemma up : 0 < U := rp (div_pos cp (mul_pos (by norm_num) a5))
lemma uc : C = 6*A 5*U^3 := by
  have h := mul_pos (by norm_num : (0:ℝ)<6) a5
  rw [U,cube (div_pos cp h),mul_div_cancel₀ _ h.ne']
lemma dp : 0 < D := by
  unfold D
  exact mul_pos (mul_pos (by norm_num) a5) (pow_pos up _)
/-- The scale of n times the gap at first contact. -/
def s (n : ℕ) := root (log n / n)
def δ (n : ℕ) := 1/log n
def err (n : ℕ) := s n ^ 2 * δ n
def M := K 5/A 5 + J/C + 2
lemma mp : 0 < M := by
  have := kp 5
  have := a5
  have := cp
  have := jp
  unfold M
  positivity
def P := A 3 + K 3 + A 5 + K 5 + 1
lemma pp : 0 < P := by
  have := kp 3
  have := kp 5
  have := a3
  have := a5
  unfold P
  positivity

structure Good (n : ℕ) : Prop where
  hn : 1 ≤ (n:ℝ)
  hl : 0 < log n
  hs : 0 < s n
  hd : 0 < δ n
  sd : s n ≤ δ n
  du : δ n ≤ 1
  idn : 1/(n:ℝ) = s n ^ 3 * δ n

lemma small (k : ℝ) : ∀ᶠ n : ℕ in atTop, k * δ n < 1 := by
  have h : Tendsto (fun n : ℕ => k * δ n) atTop (𝓝 0) := by
    simpa [δ,one_div] using ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul k)
  exact h.eventually (gt_mem_nhds zero_lt_one)

lemma good : ∀ᶠ n in atTop, Good n := by
  have h : Tendsto (fun n : ℕ => log n ^ 4 / n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),small 1,eventually_gt_atTop (1:ℕ)] with n h₁ h₂ h₃
  have hn : 1 < (n:ℝ) := by exact_mod_cast h₃
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl := log_pos hn
  have e : s n ^ 3 = log n / n := cube (by positivity)
  have hs : 0 < s n := rp (by positivity)
  have hd : 0 < δ n := by unfold δ; positivity
  refine ⟨hn.le,hl,hs,hd,?_,by linarith,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hd.le
    rw [e,δ,div_pow,one_pow,div_le_div_iff₀ hn0 (by positivity)]
    change log n ^ 4 / n < 1 at h₁
    rw [div_lt_iff₀ hn0] at h₁
    linarith
  · rw [e,δ]
    field_simp

namespace Good
variable {n : ℕ} (g : Good n)
include g
lemma pos : 0 < (n:ℝ) := by linarith [g.hn]
lemma se : s n ^ 2 ≤ δ n := by nlinarith [g.sd,g.du,g.hs]
lemma ie : 1/(n:ℝ) ≤ err n := by
  rw [g.idn,err]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one g.hs.le (g.sd.trans g.du) (by decide)) g.hd.le
lemma ed : err n ≤ δ n := by
  unfold err
  nlinarith [g.se,g.du,g.hd]
lemma three : |S 3 n - A 3| ≤ K 3 * err n := by
  apply (moment (by decide : 3 ≤ 3) g.pos).trans
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left g.ie (kp 3).le
lemma five : |S 5 n - A 5| ≤ K 5 * δ n := by
  apply (moment (by decide : 3 ≤ 5) g.pos).trans
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (g.ie.trans g.ed) (kp 5).le
lemma one : |S 1 n * δ n - C| ≤ J * δ n := by
  have h := mul_le_mul_of_nonneg_right (first g.pos) g.hd.le
  rwa [← abs_of_pos g.hd,← abs_mul,sub_mul,mul_assoc,abs_of_pos g.hd,
       show log n * δ n = 1 by unfold δ; field_simp [g.hl.ne'],mul_one] at h
lemma bound3 : S 3 n ≤ P := by
  have h := mul_le_mul_of_nonneg_left (g.ed.trans g.du) (kp 3).le
  unfold P
  linarith [(abs_le.mp g.three).2,a5,kp 5]
lemma bound5 : S 5 n ≤ P := by
  have h := mul_le_mul_of_nonneg_left g.du (kp 5).le
  unfold P
  linarith [(abs_le.mp g.five).2,a3,kp 3]
end Good
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def q (t : ℝ) := 3*(1-t)^2/(1+(1-t)+(1-t)^2)
def w (t z : ℝ) := (√(1-t+z))^3
/-- Single-vertex loss with arguments z = (t/d)^2 and h = d^2/(2t). -/
def loss (t z h : ℝ) := 1 - q t*(1-h)/w t z

lemma qb {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ q t ∧ 1-2*t ≤ q t ∧ q t ≤ 1-t := by
  have r := sub_nonneg.mpr ht.2
  have d : 0 < 1+(1-t)+(1-t)^2 := by positivity
  unfold q
  refine ⟨by positivity, (le_div_iff₀ d).mpr ?_,(div_le_iff₀ d).mpr ?_⟩
  · nlinarith [ht.1,mul_nonneg ht.1 (sq_nonneg (1-t))]
  · nlinarith [mul_nonneg ht.1 (sq_nonneg (1-t)),mul_nonneg (sq_nonneg t) r]

lemma wb {t z : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) :
    0 < w t z ∧ 1+3/2*(z-t) ≤ w t z ∧ w t z ≤ 1+3/2*z+z^2 := by
  have u : 0 < 1-t+z := by linarith [ht.2]
  let x := √(1-t+z)
  have hx : 0 < x := sqrt_pos.2 u
  have he : x^2 = 1-t+z := sq_sqrt u.le
  change 0 < x^3 ∧ _ ≤ x^3 ∧ x^3 ≤ _
  refine ⟨by positivity,?_,?_⟩
  · nlinarith [mul_nonneg (sq_nonneg (x-1)) hx.le,sq_nonneg (x-1)]
  · have h : x ≤ 1+z/2 := by nlinarith [ht.1,sq_nonneg z]
    nlinarith [mul_le_mul (show x^2 ≤ 1+z by linarith [ht.1]) h hx.le (by positivity)]

lemma global_bound {t z h : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) (hh : 0 ≤ h)
    (he : 2*h*z = t) : z ≤ (2+3*z) * loss t z h := by
  obtain ⟨hw,wl,_⟩ := wb ht hz
  obtain ⟨hq,_,qu⟩ := qb ht
  have hd : 0 < 2+3*z := by positivity
  unfold loss
  rw [mul_sub,mul_one,← mul_div_assoc,le_sub_comm,div_le_iff₀ hw]
  by_cases g : 1 ≤ h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd.le
      (mul_nonpos_of_nonneg_of_nonpos hq (by linarith))) (mul_nonneg (by linarith) hw.le)
  have a : t ≤ 2*z := by nlinarith
  have e : q t*(1-h) ≤ 1-t := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left e hd.le,
    mul_le_mul_of_nonneg_left wl (show 0 ≤ 2+3*z-z by linarith),a,sq_nonneg z]

lemma local_bound {t z h B : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hz : 0 < z) (hh : 0 ≤ h)
    (he : 2*h*z = t) (hb : z ≤ B) (hu : B ≤ 1) :
    3/2*z-2*t+(1-2*t)*h ≤ (1+3*B)*loss t z h ∧
    (1-2*t)*loss t z h ≤ (3/2+B)*z+2*t+h := by
  obtain ⟨hw,wl,wu⟩ := wb ht hz
  obtain ⟨hq,ql,qu⟩ := qb ht
  have hp : 0 ≤ loss t z h := nonneg_of_mul_nonneg_right
    (hz.le.trans (global_bound ht hz hh he)) (by positivity)
  have e : w t z * loss t z h = w t z - q t*(1-h) := by
    unfold loss
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hw.ne']
  constructor
  · have h1 : w t z ≤ 1+3*B := by nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 hp)
    rw [e]
    nlinarith [ht.1]
  · have h1 : 1-2*t ≤ w t z := by linarith [ht.1]
    apply le_trans (mul_le_mul_of_nonneg_right h1 hp)
    rw [e]
    nlinarith [ht.1, mul_le_mul_of_nonneg_right (show q t ≤ 1 by linarith [ht.1]) hh]
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def term (n : ℕ) (t : ℝ) (j : ℕ) :=
  a n j ^ 3 * loss t ((n*t)^2*a n j^2) (1/(2*n*(n*t)*a n j^2))
/-- The loss relative to S 3 n in the scaled inverse mass. -/
def L (n : ℕ) (t : ℝ) := ∑ j ∈ range n, term n t j

variable {n : ℕ} {t : ℝ}
lemma basic (hn : 0 < (n:ℝ)) (ht : t ∈ Ioc (0:ℝ) 1) :
    (n*t)^2*S 5 n ≤ (2+3*(n*t)^2)*L n t := by
  unfold S L
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨ha,hu⟩ := a_bounds (mem_range.mp hj)
  have ht0 := ht.1
  have h := global_bound (t := t) ⟨ht0.le,ht.2⟩
    (show 0 < (n*t)^2*a n j^2 by positivity)
    (show 0 ≤ 1/(2*n*(n*t)*a n j^2) by positivity) (by field_simp; ring)
  have hp := nonneg_of_mul_nonneg_right ((show 0 ≤ (n*t)^2*a n j^2 by positivity).trans h)
    (by positivity)
  have u := h.trans (mul_le_mul_of_nonneg_right (show 2+3*((n*t)^2*a n j^2) ≤ 2+3*(n*t)^2 by
    nlinarith [mul_le_mul_of_nonneg_left (show a n j^2 ≤ 1 by nlinarith) (sq_nonneg (n*t))]) hp)
  unfold term
  linarith only [mul_le_mul_of_nonneg_left u (pow_pos ha 3).le]

lemma local_est (hn : 0 < (n:ℝ)) (ht : t ∈ Ioc (0:ℝ) 1) (hb : (n*t)^2 ≤ 1) :
    (3/2)*(n*t)^2*S 5 n-2*t*S 3 n+((1-2*t)/(2*n*(n*t)))*S 1 n ≤ (1+3*(n*t)^2)*L n t ∧
    (1-2*t)*L n t ≤ (3/2+(n*t)^2)*(n*t)^2*S 5 n+2*t*S 3 n+(1/(2*n*(n*t)))*S 1 n := by
  unfold S L
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  have g (j : ℕ) (hj : j ∈ range n) := by
    obtain ⟨ha,hu⟩ := a_bounds (mem_range.mp hj)
    have ht0 := ht.1
    have h := local_bound (t := t) ⟨ht0.le,ht.2⟩
      (show 0 < (n*t)^2*a n j^2 by positivity)
      (show 0 ≤ 1/(2*n*(n*t)*a n j^2) by positivity) (by field_simp; ring)
      (by nlinarith [mul_le_mul_of_nonneg_left (show a n j^2 ≤ 1 by nlinarith) (sq_nonneg (n*t))]) hb
    have e : a n j^3 * (1/(2*n*(n*t)*a n j^2)) = 1/(2*n*(n*t))*a n j := by field_simp; ring
    exact And.intro (mul_le_mul_of_nonneg_left h.1 (pow_pos ha 3).le)
      (And.intro (mul_le_mul_of_nonneg_left h.2 (pow_pos ha 3).le) e)
  rw [show (1-2*t)/(2*n*(n*t))=(1-2*t)*(1/(2*n*(n*t))) by ring] -- after distribution
  constructor <;> apply sum_le_sum <;> intro j hj <;> unfold term
  · linarith only [(g j hj).1,congrArg ((1-2*t)*·) (g j hj).2.2]
  · linarith only [(g j hj).2.1,(g j hj).2.2]
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def trial (n : ℕ) := s n * U / n
def T := 2*(3/2*U^2*K 5 + U^4*P + 2*P + J/(2*U) + 2*D)
lemma tp : 0 < T := by
  have := up
  have := kp 5
  have := pp
  have := jp
  have := dp
  unfold T
  positivity

variable {n : ℕ} {t : ℝ}
lemma Good.convert_one (g : Good n) (ht : 0 < t) :
    1/(2*n*(n*t))*S 1 n = s n ^ 3/(2*(n*t))*(S 1 n*δ n) := by
  have hn := g.pos
  calc
    _ = (1/(n:ℝ))*S 1 n/(2*(n*t)) := by field_simp;left;ring
    _ = _ := by rw [g.idn]; ring

lemma Good.tiny (g : Good n) (_ht : 0 < t) (hb : (n*t)^2 ≤ 1) : t ≤ err n := by
  have hn := g.pos
  apply le_trans _ g.ie
  rw [le_div_iff₀ hn]
  nlinarith [sq_nonneg (n*t-1)]

lemma test {n : ℕ} (g : Good n) (h : U^2 * δ n < 1) (hd : 4 * δ n < 1) :
    trial n ∈ Ioo (0:ℝ) 1 ∧ L n (trial n) ≤ D * s n ^ 2 + T * err n := by
  let t := trial n
  have hn := g.pos
  have hs := g.hs
  have hu := up
  have ht : 0 < t := by unfold t trial; positivity
  have he : n*t = s n * U := by unfold t trial; field_simp
  have hb : (n*t)^2 ≤ 1 := by
    rw [he,mul_pow]
    linarith [mul_le_mul_of_nonneg_left g.se (sq_nonneg U)]
  have ht' := g.tiny ht hb
  have ht1 : t < 1 := by linarith [g.ed]
  refine ⟨⟨ht,ht1⟩,?_⟩
  have hl := (local_est g.pos ⟨ht,ht1.le⟩ hb).2
  have e : s n ^ 3 / (2*(s n * U)) = s n ^ 2 * (1/(2*U)) := by field_simp; ring
  rw [g.convert_one ht,he,e] at hl
  have f := mul_le_mul_of_nonneg_left (abs_le.mp g.five).2
    (show 0 ≤ (s n)^2 * U^2 by positivity)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp g.one).2 (show 0 ≤ s n ^2 * (1/(2*U)) by positivity)
  have k : 1/(2*U)*C = 3*A 5*U^2 := by rw [uc]; field_simp; ring
  have m := mul_le_mul_of_nonneg_left k.le (sq_nonneg (s n))
  have f' := mul_le_mul_of_nonneg_left g.bound5 (show 0 ≤ (s n*U)^4 by positivity)
  have f'' := mul_le_mul_of_nonneg_left g.se (show 0 ≤ (s n)^2*U^4*P by have := pp; positivity)
  have z := mul_le_mul ht' g.bound3 (show 0 ≤ S 3 n by
    unfold S; exact sum_nonneg fun i hi => (pow_pos (a_bounds (mem_range.mp hi)).1 _).le)
      (show 0 ≤ err n by linarith)
  have ht2 := mul_le_mul_of_nonneg_left (ht'.trans g.ed) (mul_nonneg dp.le (sq_nonneg (s n)))
  have he0 : 0 ≤ err n := by linarith
  have hhalf := mul_le_mul_of_nonneg_left (show 2*t ≤ 1/2 by linarith [g.ed]) (mul_nonneg tp.le he0)
  apply le_of_mul_le_mul_left _ (show 0 < 1-2*t by linarith [g.ed])
  unfold T at hhalf ⊢
  unfold D at ht2 hhalf ⊢
  unfold err at ht' z hhalf ⊢
  simp only [div_eq_mul_one_div J] at hhalf ⊢
  linarith only [hl,f,v,m,f',f'',z,ht2,hhalf]
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def B := 8*D/A 5
def R := 3*B*D+M*D+2*P
lemma bp : 0 < B := div_pos (mul_pos (by norm_num) dp) a5
lemma rpos : 0 < R := by
  have := bp
  have := mp
  have := dp
  have := pp
  unfold R
  positivity

variable {n : ℕ} {t : ℝ}

lemma weights (g : Good n) (ht : t ∈ Ioc (0:ℝ) 1) (h : t ≤ δ n) (hd : 4*δ n < 1) :
    (1-M*δ n)*A 5 ≤ S 5 n ∧ (1-M*δ n)*C ≤ (1-2*t)*(S 1 n*δ n) := by
  have h1 : K 5/A 5 ≤ M := by
    unfold M
    linarith [div_pos jp cp]
  have h2 : J/C + 2 ≤ M := by
    unfold M
    linarith [div_pos (kp 5) a5]
  rw [div_le_iff₀ a5] at h1
  rw [← le_sub_iff_add_le,div_le_iff₀ cp] at h2
  constructor
  · linarith [(abs_le.mp g.five).1,mul_le_mul_of_nonneg_right h1 g.hd.le]
  · linarith only [mul_le_mul_of_nonneg_right h2 g.hd.le,mul_le_mul_of_nonneg_right h cp.le,
      mul_le_mul_of_nonneg_left (abs_le.mp g.one).1 (show 0 ≤ 1-2*t by linarith),
      mul_nonneg (mul_nonneg ht.1.le jp.le) g.hd.le]

lemma close_peak (g : Good n) (ht : t ∈ Ioc (0:ℝ) 1) (h : L n t ≤ D*s n^2)
    (hm : 4*M*δ n < 1) (hd : 12*D/A 5*δ n < 1) : (n*t)^2 ≤ B*s n^2 := by
  have k : K 5/A 5 ≤ M := by unfold M; linarith [div_pos jp cp]
  rw [div_le_iff₀ a5] at k
  have h5 : 3/4*A 5 ≤ S 5 n := by
    linarith only [mul_le_mul_of_nonneg_right k g.hd.le,
      mul_le_mul_of_nonneg_right hm.le a5.le,(abs_le.mp g.five).1]
  rw [div_mul_eq_mul_div,div_lt_iff₀ a5] at hd
  have hu : 3*(D*s n^2) ≤ A 5/4 := by
    linarith [mul_le_mul_of_nonneg_left g.se dp.le]
  rw [B,div_mul_eq_mul_div,le_div_iff₀ a5]
  linarith only [mul_nonneg dp.le (sq_nonneg (s n)),basic g.pos ht,mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2+3*(n*t)^2 by positivity),mul_le_mul_of_nonneg_left h5 (sq_nonneg (n*t)),
    mul_le_mul_of_nonneg_left hu (sq_nonneg (n*t))]

lemma optimum (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    D*y^2 ≤ 3/2*x^2*A 5 + y^3/(2*x)*C := by
  unfold D
  rw [uc,← sub_le_iff_le_add',div_mul_eq_mul_div (y^3),le_div_iff₀ (by positivity)]
  have h := mul_nonneg (mul_nonneg a5.le (sq_nonneg (x-y*U)))
    (show 0 ≤ x+2*y*U by have := up; positivity)
  linarith only [h]

lemma lower (g : Good n) (ht : t ∈ Ioc (0:ℝ) 1) (hm : 4*M*δ n < 1)
    (hd : 12*D/A 5*δ n < 1) (hb : B*δ n < 1) (he : 4*δ n < 1) :
    D*s n^2 - R*err n ≤ L n t := by
  have hs := g.hs
  have hn := g.pos
  have ht0 := ht.1
  have h0 := mul_nonneg rpos.le (show 0 ≤ err n by unfold err; have := g.hd; positivity)
  by_cases h : L n t ≤ D*s n^2
  case neg => linarith
  have k := close_peak g ht h hm hd
  have hu : (n*t)^2 ≤ 1 := by linarith [mul_le_mul_of_nonneg_left g.se bp.le]
  have hti := g.tiny ht0 hu
  obtain ⟨f,v⟩ := weights g ht (hti.trans g.ed) he
  have hl := (local_est g.pos ht hu).1
  rw [show (1-2*t)/(2*n*(n*t))*S 1 n = (1-2*t)*(1/(2*n*(n*t))*S 1 n) by ring,
    g.convert_one ht0] at hl
  have hopt := mul_le_mul_of_nonneg_left (optimum (n*t) (s n) (by positivity) hs)
    (show 0 ≤ 1-M*δ n by linarith)
  have hv := mul_le_mul_of_nonneg_left v (show 0 ≤ s n ^ 3/(2*(n*t)) by positivity)
  have hf := mul_le_mul_of_nonneg_left f (sq_nonneg (n*t))
  have hz := mul_le_mul_of_nonneg_left g.bound3 ht0.le
  have hz' := mul_le_mul_of_nonneg_right hti pp.le
  have hc := mul_le_mul_of_nonneg_left h (sq_nonneg (n*t))
  have hk := mul_le_mul_of_nonneg_right k (mul_nonneg dp.le (sq_nonneg (s n)))
  have hr := mul_le_mul_of_nonneg_right g.se (mul_nonneg (mul_nonneg bp.le dp.le) (sq_nonneg (s n)))
  unfold R err
  unfold err at hz'
  linarith only [hl,hopt,hv,hf,hz,hz',hc,hk,hr]
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def E := T + R + K 3
lemma ep : 0 < E := by unfold E; linarith [tp,rpos,kp 3]
/-- Coefficient of the second term in the scaled mass. -/
def V := 3*D/(A 3)^2
def Z := 2*(3*E+(D+E)*V*A 3)/(A 3)^2
lemma vp : 0 < V := by unfold V; have := dp; have := a3; positivity
lemma zp : 0 < Z := by
  have := vp
  have := dp
  have := ep
  have := a3
  unfold Z
  positivity

lemma invert {n : ℕ} (g : Good n) (hd : (2*(D+E)/A 3)*δ n < 1)
    {x : ℝ} (h : |x-(A 3-D*s n^2)| ≤ E*err n) :
    0 < x ∧ |3/x-(3/A 3+V*s n^2)| ≤ Z*err n := by
  have ha := a3
  have hs := g.hs
  have hδ := g.hd
  have he : 0 ≤ err n := by unfold err; positivity
  have hε : err n ≤ s n ^ 2 := by unfold err; nlinarith [mul_le_mul_of_nonneg_left g.du (sq_nonneg (s n))]
  have e := abs_le.mp h
  rw [div_mul_eq_mul_div,div_lt_iff₀ ha] at hd
  have f : |A 3-x| ≤ (D+E)*s n^2 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left hε ep.le,mul_nonneg dp.le (sq_nonneg (s n))]
  have hx : A 3/2 ≤ x := by
    linarith [(abs_le.mp f).2,mul_le_mul_of_nonneg_left g.se (add_pos dp ep).le]
  have hx0 : 0 < x := by linarith
  refine ⟨hx0,?_⟩
  have eq : (3/x-(3/A 3+V*s n^2))*(x*A 3) =
      -3*(x-(A 3-D*s n^2))+(A 3-x)*(V*A 3*s n^2) := by
    unfold V
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (mul_pos hx0 ha)
  rw [← abs_of_pos (mul_pos hx0 ha),← abs_mul,eq,abs_of_pos (mul_pos hx0 ha)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ V*A 3*s n^2 by have := vp; positivity)]
  norm_num
  have z : Z * (A 3)^2 = 2*(3*E+(D+E)*V*A 3) := by
    unfold Z
    field_simp
  have z' := congrArg (· * err n) z
  dsimp only at z'
  have zx := mul_le_mul_of_nonneg_right hx (mul_nonneg (mul_nonneg zp.le he) ha.le)
  have vf := mul_le_mul_of_nonneg_right f (show 0 ≤ V*A 3*s n^2 by have := vp; positivity)
  have vs := mul_le_mul_of_nonneg_right g.se
    (show 0 ≤ (D+E)*V*A 3*s n^2 by have := vp; have := dp; have := ep; positivity)
  unfold err at *
  linarith only [z',zx,h,vf,vs]

def height (n : ℕ) (t : ℝ) := S 3 n - L n t

lemma squeeze {n : ℕ} (g : Good n) (hu : U^2*δ n < 1) (he : 4*δ n < 1)
    (hm : 4*M*δ n < 1) (hd : 12*D/A 5*δ n < 1) (hb : B*δ n < 1)
    {x : ℝ} (hx : IsLUB (height n '' Ioc (0:ℝ) 1) x) :
    |x-(A 3-D*s n^2)| ≤ E*err n := by
  have h := test g hu he
  have h0 : 0 ≤ err n := by unfold err; have := g.hd; positivity
  have h1 : height n (trial n) ≤ x := hx.1 ⟨_,⟨h.1.1,h.1.2.le⟩,rfl⟩
  have h2 : x ≤ S 3 n - (D*s n^2 - R*err n) := by
    apply hx.2
    rintro _ ⟨t,ht,rfl⟩
    exact sub_le_sub_left (lower g ht hm hd hb he) _
  rw [abs_le,E]
  unfold height at h1
  constructor <;> linarith [(abs_le.mp g.three).1,(abs_le.mp g.three).2,h.2,
    mul_nonneg tp.le h0,mul_nonneg rpos.le h0]
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

variable {n : ℕ} {t : ℝ}

lemma ht_cont (hn : 0 < (n:ℝ)) (ht : t ∈ Ioc (0:ℝ) 1) :
    ContinuousAt (height n) t := by
  have ht0 := ht.1
  unfold height L
  apply continuousAt_const.sub
  refine tendsto_finset_sum _ fun j hj => ?_
  change ContinuousAt (fun y => term n y j) t
  have ha := (a_bounds (mem_range.mp hj)).1
  unfold term loss
  apply continuousAt_const.mul
  apply continuousAt_const.sub
  apply ContinuousAt.div
  · apply ContinuousAt.mul
    · unfold q
      have h := sub_nonneg.mpr ht.2
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · positivity
    · apply continuousAt_const.sub
      exact continuousAt_const.div (by fun_prop) (by positivity)
  · unfold w
    fun_prop
  · exact (wb ⟨ht0.le,ht.2⟩ (show 0 < (n*t)^2*a n j^2 by positivity)).1.ne'

lemma nonpos (hn : 0 < (n:ℝ)) (ht : t ∈ Ioc (0:ℝ) 1)
    (h : 2*n*(n*t) ≤ 1 ∨ t = 1) : height n t ≤ 0 := by
  unfold height S L
  apply sub_nonpos.mpr
  apply sum_le_sum
  intro j hj
  obtain ⟨ha,hu⟩ := a_bounds (mem_range.mp hj)
  have ht0 := ht.1
  unfold term loss
  apply le_mul_of_one_le_right (pow_pos ha _).le
  rw [le_sub_iff_add_le,add_le_iff_nonpos_right]
  apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg (sqrt_nonneg _) _)
  rcases h with h|rfl
  · apply mul_nonpos_of_nonneg_of_nonpos (qb ⟨ht0.le,ht.2⟩).1
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show a n j^2 ≤ 1 by nlinarith)
      (show 0 ≤ 2*n*(n*t) by positivity)]
  · simp [q]

lemma peak (hn : 1 ≤ (n:ℝ)) : ∃ t ∈ Ioc (0:ℝ) 1,
    IsLUB (height n '' Ioc (0:ℝ) 1) (height n t) := by
  have hn0 : 0 < (n:ℝ) := by linarith
  let c := 1/(2*(n:ℝ)^2)
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := by unfold c; rw [div_le_iff₀ (by positivity)]; nlinarith
  have con : ContinuousOn (height n) (Icc c 1) :=
    fun t ht => (ht_cont hn0 ⟨hc.trans_le ht.1,ht.2⟩).continuousWithinAt
  obtain ⟨t,ht,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hc1) con
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨hc.trans_le ht.1,ht.2⟩
  have hz : height n 1 = 0 := by simp [height,L,S,term,loss,q]
  refine ⟨t,ht',?_,fun _ hx => hx ⟨t,ht',rfl⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  by_cases h' : c ≤ x
  · exact h ⟨h',hx.2⟩
  have hl : x < 1/(2*(n:ℝ)^2) := lt_of_not_ge h'
  rw [lt_div_iff₀ (by positivity)] at hl
  exact (nonpos hn0 hx (.inl (by linarith))).trans (hz ▸ (show height n 1 ≤ height n t from h ⟨hc1,le_rfl⟩))
end RingLimit
end

noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def force (d t : ℝ) := (t-d^2/2)/(√(t^2+(1-t)*d^2))^3
/-- Radial derivative of the potential evaluated at r = 1 - t. -/
def radial (n : ℕ) (m t : ℝ) :=
  (1-t) - 1/(1-t)^2 + m * ∑ j ∈ range n, force (chord n j) t
def criticalMass (n : ℕ) := 3 / ((n:ℝ)^3 * sSup (height n '' Ioc (0:ℝ) 1))

lemma normalize {N d t : ℝ} (hn : 0 < N) (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) :
    let x := 1/(N*d)
    x^3 - x^3 * loss t ((N*t)^2*x^2) (1/(2*N*(N*t)*x^2)) =
      q t / (N^3*t) * force d t := by
  intro x
  have ht0 := ht.1
  have hr := sub_pos.mpr ht.2
  have e : (N*t)^2*x^2 = t^2/d^2 := by unfold x; field_simp; ring
  have e' : 1/(2*N*(N*t)*x^2) = d^2/(2*t) := by unfold x; field_simp; ring
  have ew : w t (t^2/d^2) = (√(t^2+(1-t)*d^2)/d)^3 := by
    unfold w
    rw [show 1-t+t^2/d^2 = (t^2+(1-t)*d^2)/d^2 by field_simp;ring,
        sqrt_div (by positivity),sqrt_sq hd.le]
  rw [e,e',loss,ew,force]
  unfold x
  have hz : 0 < √(t^2+(1-t)*d^2) := by positivity
  field_simp
  ring

variable {n : ℕ} {t : ℝ}
lemma chord_pos (hn : 0 < (n:ℝ)) {j : ℕ} (hj : j < n) : 0 < chord n j := by
  have h := (a_bounds hj).1
  unfold a at h
  by_contra! g
  exact (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hn.le g))) h

lemma factor (hn : 0 < (n:ℝ)) (ht : t ∈ Ioo (0:ℝ) 1) (m : ℝ) :
    radial n m t = (1/(1-t)^2-(1-t)) * (m*n^3*height n t/3-1) := by
  have he : height n t = q t/((n:ℝ)^3*t)*(∑ j ∈ range n, force (chord n j) t) := by
    rw [height,S,L,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun j hj => normalize hn (chord_pos hn (mem_range.mp hj)) ht
  have ht0 := ht.1
  have hr := sub_pos.mpr ht.2
  have hd : 0 < 1+(1-t)+(1-t)^2 := by positivity
  have e : (1/(1-t)^2-(1-t))*q t = 3*t := by
    unfold q
    field_simp
    ring
  rw [he,radial]
  generalize (∑ j ∈ range n, force (chord n j) t) = y
  have eq : (1/(1-t)^2-(1-t))*(m*n^3*(q t/((n:ℝ)^3*t)*y)/3) = m*y := by
    calc
      _ = m*y*((1/(1-t)^2-(1-t))*q t)/(3*t) := by field_simp; ring
      _ = _ := by rw [e]; field_simp
  rw [mul_sub _ _ 1,eq]
  ring

lemma radial_pref (ht : t ∈ Ioo (0:ℝ) 1) : 0 < 1/(1-t)^2-(1-t) := by
  have h := ht.1
  have hu := ht.2
  rw [sub_pos,lt_div_iff₀ (by nlinarith [sq_pos_of_pos (sub_pos.mpr hu)])]
  nlinarith [mul_nonneg h.le (sq_nonneg (1-t))]

/-- First mass with an interior root. Below it the radial derivative is negative. -/
def IsThreshold (n : ℕ) (m : ℝ) :=
  0 < m ∧ (∃ t ∈ Ioo (0:ℝ) 1, radial n m t = 0) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, radial n m t ≤ 0) ∧
    ∀ u ∈ Ioo (0:ℝ) m, ∀ t ∈ Ioo (0:ℝ) 1, radial n u t < 0

theorem asymptotic : ∀ᶠ n : ℕ in atTop,
    IsThreshold n (criticalMass n) ∧
    |(n:ℝ)^3*criticalMass n - (3/A 3 + V*s n^2)| ≤ Z * err n := by
  filter_upwards [good,small (U^2),small 4,small (4*M),small (12*D/A 5),
    small B,small (2*(D+E)/A 3)] with n g hu he hm hd hb hδ
  obtain ⟨t,ht,h⟩ := peak g.hn
  obtain ⟨hp,hz⟩ := invert g hδ (squeeze g hu he hm hd hb h)
  have hn := g.pos
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,lt_of_le_of_ne ht.2 fun e =>
    (not_lt.mpr (nonpos hn ht (.inr e))) hp⟩
  have eq : criticalMass n = 3/((n:ℝ)^3*height n t) := by
    rw [criticalMass,h.csSup_eq ⟨_,t,ht,rfl⟩]
  have hm0 : 0 < criticalMass n := by rw [eq]; positivity
  have k : criticalMass n*n^3*height n t = 3 := by rw [eq]; field_simp; ring
  refine ⟨⟨hm0,⟨t,ht',?_⟩,?_,?_⟩,?_⟩
  · rw [factor hn ht',k];norm_num
  · intro x hx
    rw [factor hn hx]
    apply mul_nonpos_of_nonneg_of_nonpos (radial_pref hx).le
    have hl : height n x ≤ height n t := h.1 ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ criticalMass n*n^3 by positivity)]
  · intro u h' x hx
    rw [factor hn hx]
    apply mul_neg_of_pos_of_neg (radial_pref hx)
    have hl : height n x ≤ height n t := h.1 ⟨x,⟨hx.1,hx.2.le⟩,rfl⟩
    have hu0 := h'.1
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ u*n^3 by positivity),
      mul_lt_mul_of_pos_right h'.2 (show 0 < (n:ℝ)^3*height n t by positivity)]
  · rw [eq, show (n:ℝ)^3 * (3/((n:ℝ)^3*height n t)) = 3/height n t by field_simp; ring]
    exact hz
#print axioms asymptotic
end RingLimit

end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def z (d t : ℝ) := t-d^2/2
def dist (d t : ℝ) := √(t^2+(1-t)*d^2)
def df (d t : ℝ) := 1/dist d t^3 - 3*z d t^2/dist d t^5
def ddf (d t : ℝ) := -9*z d t/dist d t^5 + 15*z d t^3/dist d t^7

variable {d t : ℝ} {n : ℕ}
lemma distp (ht : t ∈ Ioo (0:ℝ) 1) (d : ℝ) : 0 < dist d t := by
  have := ht.1
  have := sub_pos.mpr ht.2
  unfold dist
  positivity

lemma dz (d t : ℝ) : HasDerivAt (z d) 1 t := (hasDerivAt_id' t).sub_const _
lemma dd (ht : t ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    HasDerivAt (dist d) (z d t / dist d t) t := by
  have := ht.1
  have := sub_pos.mpr ht.2
  have h := hasDerivAt_id' t
  have g := ((h.pow 2).add ((h.const_sub 1).mul_const (d^2))).sqrt (by dsimp; positivity)
  apply g.congr_deriv
  unfold z dist
  ring

lemma deriv_force (ht : t ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    HasDerivAt (force d) (df d t) t := by
  have hp := distp ht d
  apply ((dz d t).div ((dd ht d).pow 3) (pow_ne_zero _ hp.ne')).congr_deriv
  unfold df
  norm_num
  field_simp
  ring

lemma deriv_df (ht : t ∈ Ioo (0:ℝ) 1) (d : ℝ) :
    HasDerivAt (df d) (ddf d t) t := by
  have hp := distp ht d
  have h := dd ht d
  have u := (hasDerivAt_const t (1:ℝ)).div (h.pow 3) (pow_ne_zero _ hp.ne')
  have v := (((dz d t).pow 2).const_mul 3).div (h.pow 5) (pow_ne_zero _ hp.ne')
  apply (u.sub v).congr_deriv
  unfold ddf
  norm_num
  field_simp
  ring

def dr (n : ℕ) (m t : ℝ) := -1-2/(1-t)^3 +
  m * ∑ j ∈ range n, df (chord n j) t
def ddr (n : ℕ) (m t : ℝ) := -6/(1-t)^4 +
  m * ∑ j ∈ range n, ddf (chord n j) t

lemma deriv_radial (ht : t ∈ Ioo (0:ℝ) 1) (n : ℕ) (m : ℝ) :
    HasDerivAt (radial n m) (dr n m t) t := by
  have hp := sub_pos.mpr ht.2
  have u := (hasDerivAt_id' t).const_sub 1
  have v : HasDerivAt (fun x => (1-x)-1/(1-x)^2) (-1-2/(1-t)^3) t := by
    apply (u.sub ((hasDerivAt_const t (1:ℝ)).div (u.pow 2) (pow_ne_zero _ hp.ne'))).congr_deriv
    norm_num
    field_simp
    ring
  exact v.add ((HasDerivAt.sum (u := range n) (fun j _ => deriv_force ht (chord n j))).const_mul m)

lemma deriv_dr (ht : t ∈ Ioo (0:ℝ) 1) (n : ℕ) (m : ℝ) :
    HasDerivAt (dr n m) (ddr n m t) t := by
  have hp := sub_pos.mpr ht.2
  have u := (hasDerivAt_id' t).const_sub 1
  have v : HasDerivAt (fun x => -1-2/(1-x)^3) (-6/(1-t)^4) t := by
    apply (((hasDerivAt_const t (2:ℝ)).div (u.pow 3) (pow_ne_zero _ hp.ne')).const_sub (-1)).congr_deriv
    norm_num
    field_simp
    ring
  exact v.add ((HasDerivAt.sum (u := range n) (fun j _ => deriv_df ht (chord n j))).const_mul m)
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

variable {n : ℕ} {t d : ℝ}
lemma curve_term (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) (hu : t ≤ 1/4)
    (hc : 100*t^2 ≤ d^2) :
    ddf d t ≤ 160/d^3 - t/8/d^5 := by
  have hp := distp ht d
  have ht0 := ht.1
  have hr := sub_pos.mpr ht.2
  have e : dist d t^2 = t^2 + (1-t)*d^2 := sq_sqrt (by positivity)
  have lo : d/2 ≤ dist d t := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg d)]
  have hi : dist d t ≤ 2*d := by nlinarith [mul_nonneg ht0.le (sq_nonneg d)]
  have eq : ddf d t * dist d t^5 = -9*z d t + 15*z d t^3/dist d t^2 := by
    unfold ddf
    field_simp
    ring
  have h : 15*z d t^3/dist d t^2 ≤ -6*t+5*d^2+9*z d t := by
    by_cases hz : z d t ≤ 0
    · apply le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg (z d t))]))
        (sq_nonneg _))
      unfold z
      nlinarith
    · have h1 : z d t ≤ t := by unfold z; nlinarith
      have h2 : 5*z d t^2 ≤ dist d t^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg d)]
      apply le_trans (b := 3*z d t)
      · rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (lt_of_not_ge hz).le]
      · unfold z
        nlinarith
  have a : 5*d^2 ≤ 160/d^3 * dist d t^5 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) lo 5]
  have c : t/8/d^5 * dist d t^5 ≤ 4*t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hi 5) ht0.le]
  apply le_of_mul_le_mul_right _ (pow_pos hp 5)
  linarith only [eq,h,a,c,ht0]

lemma concave (g : Good n) (ht : t ∈ Ioo (0:ℝ) 1) (hu : t ≤ 1/4)
    (hc : 100*(n*t)^2 ≤ 1) (h : 1280*S 3 n ≤ (n:ℝ)^2*t*S 5 n)
    {m : ℝ} (hm : 0 < m) : ddr n m t < 0 := by
  have hn := g.pos
  have hh : (∑ j ∈ range n, ddf (chord n j) t) ≤
      160*(n:ℝ)^3*S 3 n - (t/8)*(n:ℝ)^5*S 5 n := by
    unfold S
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j hj
    have hd := chord_pos hn (mem_range.mp hj)
    have ha := (a_bounds (mem_range.mp hj)).2
    unfold a at ha
    rw [div_le_iff₀ (by positivity)] at ha
    have h1 : 100*t^2 ≤ chord n j^2 := by
      apply le_of_mul_le_mul_left _ (pow_pos hn 2)
      nlinarith [sq_nonneg (n*chord n j-1)]
    apply (curve_term hd ht hu h1).trans_eq
    unfold a
    field_simp
    ring
  have hl : (∑ j ∈ range n, ddf (chord n j) t) ≤ 0 := by
    linarith only [hh,mul_le_mul_of_nonneg_left h (pow_pos hn 3).le]
  exact add_neg_of_neg_of_nonpos (div_neg_of_neg_of_pos (by norm_num)
    (pow_pos (sub_pos.mpr ht.2) 4)) (mul_nonpos_of_nonneg_of_nonpos hm.le hl)
end RingLimit
end
noncomputable section
open Real Filter Finset Set
open scoped Topology
namespace RingLimit

def G := 2560*P/A 5
def H := 4*(4+2*P)

lemma zone : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (0:ℝ) 1,
    radial n (criticalMass n) t = 0 →
    t ≤ 1/4 ∧ 100*(n*t)^2 ≤ 1 ∧ 1280*S 3 n ≤ (n:ℝ)^2*t*S 5 n := by
  filter_upwards [good,asymptotic,small (U^2),small 4,small (D+T),
      small (500*(D+T)/A 5),small (2*K 5/A 5),small ((G*H+J)/C)]
    with n g ha hu he hd hl hk hj
  have hn := g.pos
  have hδ := g.hd
  have hs := g.hs
  have h1 := ha.1.1
  intro t ht h
  have ht0 := ht.1
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  obtain ⟨hw,hL⟩ := test g hu he
  have hm : L n t ≤ L n (trial n) := by
    have h2 := ha.1.2.2.1 _ hw
    rw [factor hn hw] at h2
    rw [factor hn ht] at h
    have h3 := nonpos_of_mul_nonpos_right h2 (radial_pref hw)
    have h4 := (mul_eq_zero.mp h).resolve_left (radial_pref ht).ne'
    unfold height at h3 h4
    apply le_of_mul_le_mul_left _ (show 0 < criticalMass n*n^3 by positivity)
    linarith
  have hsmall : L n t ≤ (D+T)*δ n := by
    linarith only [hm,hL,mul_le_mul_of_nonneg_left g.se dp.le,mul_le_mul_of_nonneg_left g.ed tp.le]
  rw [div_mul_eq_mul_div,div_lt_iff₀ a5] at hl hk
  have h5 : A 5/2 ≤ S 5 n := by linarith [(abs_le.mp g.five).1]
  have h6 : L n t ≤ A 5/500 := by linarith
  have hc : 100*(n*t)^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ a5
    linarith only [basic hn ht',mul_le_mul_of_nonneg_left h5 (sq_nonneg (n*t)),
      mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2+3*(n*t)^2 by positivity),a5]
  have hb : (n*t)^2 ≤ 1 := by linarith
  have ht1 : t ≤ 1/4 := by linarith [g.tiny ht0 hb,g.ed]
  refine ⟨ht1,hc,?_⟩
  have hS : G*H ≤ S 1 n := by
    rw [δ,← div_eq_mul_one_div] at hj
    have hf := g.hl
    have hJ : (G*H+J)/C < log n := by
      simpa using (div_lt_iff₀ hf).mp hj
    rw [div_lt_iff₀ cp] at hJ
    linarith [(abs_le.mp (first hn)).1]
  have h0 : 0 ≤ S 1 n := by
    unfold S
    exact sum_nonneg fun i hi => (pow_pos (a_bounds (mem_range.mp hi)).1 _).le
  have est := (local_est hn ht' hb).1
  have hP := mul_le_mul_of_nonneg_left g.bound3 ht0.le
  have h2 : (1-2*t)/(2*n*(n*t))*S 1 n ≤ 4+2*P := by
    linarith only [est,mul_le_mul_of_nonneg_left (hsmall.trans hd.le)
      (show 0 ≤ 1+3*(n*t)^2 by positivity),hb,hP,
      mul_le_mul_of_nonneg_right ht.2.le pp.le,
      mul_nonneg (sq_nonneg (n*t)) (show 0 ≤ S 5 n by linarith [a5])]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h2
  have hG : G ≤ (n:ℝ)^2*t := by
    apply le_of_mul_le_mul_right _ (show 0 < H by unfold H;linarith [pp])
    unfold H at hS ⊢
    linarith only [h2,hS,mul_le_mul_of_nonneg_right ht1 h0]
  rw [G,div_le_iff₀ a5] at hG
  linarith only [hG,g.bound3,mul_le_mul_of_nonneg_left h5 (show 0 ≤ (n:ℝ)^2*t by positivity)]

/-- First contact is quadratic and the scaled mass has error at most Z times err n. -/
theorem main : 0 < V ∧ 0 < Z ∧ ∀ᶠ n : ℕ in atTop,
    IsThreshold n (criticalMass n) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, radial n (criticalMass n) t = 0 →
      HasDerivAt (radial n (criticalMass n)) 0 t ∧
      HasDerivAt (deriv (radial n (criticalMass n))) (ddr n (criticalMass n) t) t ∧
      ddr n (criticalMass n) t < 0) ∧
    |(n:ℝ)^3*criticalMass n - (3/A 3 + V*s n^2)| ≤ Z * err n := by
  refine ⟨vp,zp,?_⟩
  filter_upwards [good,asymptotic,zone] with n g ha hz
  refine ⟨ha.1,?_,ha.2⟩
  intro t ht h
  have mx : IsLocalMax (radial n (criticalMass n)) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (ha.1.2.2.1 x hx).trans h.ge
  have hd := deriv_radial ht n (criticalMass n)
  have he := mx.hasDerivAt_eq_zero hd
  obtain ⟨ht1,hc,hl⟩ := hz t ht h
  refine ⟨he ▸ hd,?_,concave g ht ht1 hc hl ha.1.1⟩
  apply (deriv_dr ht n (criticalMass n)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact (deriv_radial hx n _).deriv
#print axioms main

/-- All threshold roots lie in the same interval of strict concavity. -/
theorem unique_contact : ∀ᶠ n : ℕ in atTop,
    ∃! t, t ∈ Ioo (0:ℝ) 1 ∧ radial n (criticalMass n) t = 0 := by
  filter_upwards [good,main.2.2,zone] with n g h hz
  let m := criticalMass n
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (ex : radial n m x = 0) : dr n m x = 0 :=
    (deriv_radial hx n m).unique (h.2.1 x hx ex).1
  have sep (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
      (ex : radial n m x = 0) (ey : radial n m y = 0) (hxy : x < y) : False := by
    have sub (u : ℝ) (hu : u ∈ Icc x y) : u ∈ Ioo (0:ℝ) 1 :=
      ⟨hx.1.trans_le hu.1,hu.2.trans_lt hy.2⟩
    have cont : ContinuousOn (dr n m) (Icc x y) :=
      fun u hu => (deriv_dr (sub u hu) n m).continuousAt.continuousWithinAt
    obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero (f' := ddr n m) hxy cont
      ((hd x hx ex).trans (hd y hy ey).symm)
      (fun u hu => deriv_dr (sub u ⟨hu.1.le,hu.2.le⟩) n m)
    have hi := sub u ⟨hu.1.le,hu.2.le⟩
    obtain ⟨hy1,hy2,_⟩ := hz y hy ey
    have h5 : 0 ≤ S 5 n := sum_nonneg fun i hi => (pow_pos (a_bounds (mem_range.mp hi)).1 _).le
    have hv := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.1.le (sq_nonneg (n:ℝ))) h5
    have hw := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hi.1.le)
      (mul_le_mul_of_nonneg_left hu.2.le (Nat.cast_nonneg n)) 2
    exact (concave g hi (hu.2.le.trans hy1) (by linarith only [hw,hy2])
      ((hz x hx ex).2.2.trans hv) h.1.1).ne he
  obtain ⟨x,hx,ex⟩ := h.1.2.1
  refine ⟨x,⟨hx,ex⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact le_antisymm (le_of_not_gt (sep x y hx hy ex ey)) (le_of_not_gt (sep y x hy hx ey ex))
#print axioms unique_contact
end RingLimit
end
