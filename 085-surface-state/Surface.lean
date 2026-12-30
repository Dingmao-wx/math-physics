import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
namespace Surface

def E (w : ℝ) := w + w⁻¹
def L (w : ℝ) := 1 - (w⁻¹)^2
def Root (u v t w : ℝ) := (E w - u) * (w - v) = t^2
def M (u t w : ℝ) := (E w - u)^2 / t^2

/-- The first component is one. f 0 is the second component. -/
structure Wave (u v t e : ℝ) (f : ℕ → ℝ) : Prop where
  first : u + t * f 0 = e
  second : t + v * f 0 + f 1 = e * f 0
  tail : ∀ n, f n + f (n+2) = e * f (n+1)

def DataAt (u v t e X : ℝ) :=
  ∃ f, Wave u v t e f ∧ HasSum (fun n => f n ^ 2) X

def Bound (u v t e : ℝ) := ∃ X, DataAt u v t e X

variable {u v t w e X : ℝ} {f : ℕ → ℝ}

lemma closed_ne (hw : 1 ≤ w^2) : w ≠ 0 := by
  intro h
  norm_num [h] at hw

lemma Lpos (hw : 1 < w^2) : 0 < L w := by
  unfold L
  rw [inv_pow]
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hw)

lemma slope_ne (ht : 0 < t) (h : Root u v t w) : E w - u ≠ 0 := by
  intro hn
  unfold Root at h
  rw [hn, zero_mul] at h
  exact (ne_of_gt (sq_pos_of_pos ht)) h.symm

lemma Mpos (ht : 0 < t) (h : Root u v t w) : 0 < M u t w :=
  div_pos (sq_pos_of_ne_zero (slope_ne ht h)) (sq_pos_of_pos ht)

lemma decay (hw : 1 ≤ w^2) (hf : Wave u v t (E w) f)
    (hs : HasSum (fun n => f n ^ 2) X) :
    ∀ n, f n = f 0 * w⁻¹ ^ n := by
  have hn := closed_ne hw
  let d := fun n : ℕ => f (n+1) - w⁻¹ * f n
  have recd (n : ℕ) : d (n+1) = w * d n := by
    dsimp [d]
    have hh := hf.tail n
    unfold E at hh
    linear_combination hh + f n * (mul_inv_cancel₀ hn)
  have inc : Monotone (fun n => d n ^ 2) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [recd, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) hw
  have z := hs.summable.tendsto_atTop_zero
  have z' : Tendsto (fun n => f (n+1)^2) atTop (𝓝 0) :=
    z.comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto (fun n => 2 * (f (n+1)^2 + (w⁻¹)^2 * f n^2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (z'.add (z.const_mul ((w⁻¹)^2))).const_mul (2 : ℝ)
  have dz (m : ℕ) : d m = 0 := by
    have hh : d m ^ 2 ≤ 0 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
      filter_upwards [eventually_ge_atTop m] with n hmn
      refine (inc hmn).trans ?_
      dsimp [d]
      nlinarith [sq_nonneg (f (n+1) + w⁻¹ * f n)]
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [sub_eq_zero.mp (dz n), ih, pow_succ]; ring

lemma root_of_wave (hf : Wave u v t (E w) f) (hh : f 1 = f 0 * w⁻¹) :
    Root u v t w := by
  have h1 : t * f 0 = E w - u := by linarith [hf.first]
  have h2 : (w - v) * f 0 = t := by
    have h := hf.second
    unfold E at h
    rw [hh] at h
    linarith
  unfold Root
  rw [← h1]
  linear_combination t * h2

lemma makeWave (ht : 0 < t) (hw : 1 ≤ w^2) (h : Root u v t w) :
    Wave u v t (E w) (fun n => (E w - u) / t * w⁻¹ ^ n) := by
  have hn := closed_ne hw
  constructor
  · simp only [pow_zero, mul_one]
    field_simp
  · simp only [pow_zero, mul_one, pow_one]
    have eq : (w-v) * ((E w-u)/t) = t := by
      rw [← mul_div_assoc, div_eq_iff ht.ne']
      unfold Root at h
      linarith
    unfold E at eq ⊢
    linarith
  · intro n
    rw [pow_succ, pow_succ]
    generalize (E w - u) / t = c
    unfold E
    linear_combination -c * w⁻¹ ^ n * (mul_inv_cancel₀ hn)

lemma geom (hw : 1 < w^2) (c : ℝ) :
    HasSum (fun n : ℕ => (c * w⁻¹ ^ n)^2) (c^2 / L w) := by
  have hh := hasSum_geometric_of_lt_one (sq_nonneg w⁻¹) (sub_pos.mp (Lpos hw))
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm, div_eq_mul_inv, L] using hh.mul_left (c^2)

theorem spectral_data (ht : 0 < t) (hw : 1 < w^2) :
    DataAt u v t (E w) X ↔ Root u v t w ∧ X = M u t w / L w := by
  constructor
  · rintro ⟨f,hf,hs⟩
    have h := decay hw.le hf hs
    refine ⟨root_of_wave hf (by simpa using h 1), ?_⟩
    have he : f 0 = (E w - u) / t := (eq_div_iff ht.ne').mpr (by linarith [hf.first])
    have eqf : f = fun n => (E w - u) / t * w⁻¹ ^ n := funext fun n => by rw [h n, he]
    rw [eqf] at hs
    simpa only [M, div_pow] using hs.unique (geom hw ((E w - u) / t))
  · rintro ⟨h,rfl⟩
    exact ⟨_,makeWave ht hw.le h, by simpa only [M, div_pow] using geom hw ((E w - u)/t)⟩

theorem spectral (ht : 0 < t) (hw : 1 < w^2) :
    Bound u v t (E w) ↔ Root u v t w := by
  simp [Bound, spectral_data ht hw]

end Surface
end

namespace Surface
noncomputable section
open Set

def g (x : ℝ) := x^2 / (1+x)
def F (A B x : ℝ) := (A + g x) * (B + x)
variable {A B x y t s u v : ℝ}

@[simp] lemma g0 : g 0 = 0 := by norm_num [g]

lemma gnon (hx : 0 ≤ x) : 0 ≤ g x := by unfold g; positivity

lemma ginc (hx : 0 ≤ x) (h : x < y) : g x < g y := by
  have hy := hx.trans h.le
  unfold g
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < x+y+x*y by nlinarith)]

lemma glow (hx : 0 ≤ x) : x-1 < g x := by
  unfold g
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

lemma gc {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn g (Icc a b) := by
  apply ContinuousOn.div (continuousOn_id.pow 2) (continuousOn_const.add continuousOn_id)
  intro z hz
  change 1 + z ≠ 0
  linarith [hz.1]

lemma fc {a b : ℝ} (ha : 0 ≤ a) : ContinuousOn (F A B) (Icc a b) :=
  (continuousOn_const.add (gc ha)).mul (continuousOn_const.add continuousOn_id)

lemma gonto (hy : 0 < y) : ∃ x, 0 < x ∧ g x = y := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ y+1 by linarith)
    (gc le_rfl) (show y ∈ Icc (g 0) (g (y+1)) from
      ⟨by simpa using hy.le, by linarith [glow (show 0 ≤ y+1 by linarith)]⟩)
  exact ⟨x,lt_of_le_of_ne hx.1 (by intro eq; rw [← eq, g0] at he; linarith),he⟩

def Up (A B t x : ℝ) := 0 < x ∧ F A B x = t^2 ∧ 0 < B+x
def Down (A B t x : ℝ) := 0 < x ∧ F A B x = t^2 ∧ B+x < 0

lemma upLeft (ht : 0 < t) (h : Up A B t x) : 0 < A+g x := by
  have he := h.2.1
  unfold F at he
  by_contra! hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hn h.2.2.le, sq_pos_of_pos ht]

lemma downLeft (ht : 0 < t) (h : Down A B t x) : A+g x < 0 := by
  have he := h.2.1
  unfold F at he
  by_contra! hn
  linarith [mul_nonpos_of_nonneg_of_nonpos hn h.2.2.le, sq_pos_of_pos ht]

lemma upOrd (ht : 0 < t) (h : Up A B t x) (k : Up A B t y) : y ≤ x := by
  by_contra! hxy
  have hh : F A B x < F A B y := by
    unfold F
    exact lt_trans (mul_lt_mul_of_pos_right (by linarith [ginc h.1.le hxy] : A+g x < A+g y) h.2.2)
      (mul_lt_mul_of_pos_left (by linarith) (upLeft ht k))
  exact (ne_of_lt hh) (h.2.1.trans k.2.1.symm)

lemma downOrd (ht : 0 < t) (h : Down A B t x) (k : Down A B t y) : y ≤ x := by
  by_contra! hxy
  have hh : F A B y < F A B x := by
    unfold F
    exact lt_trans (mul_lt_mul_of_neg_right (by linarith [ginc h.1.le hxy] : A+g x < A+g y) k.2.2)
      (mul_lt_mul_of_neg_left (by linarith) (downLeft ht h))
  exact (ne_of_lt hh) (k.2.1.trans h.2.1.symm)

theorem up_count (ht : 0 < t) :
    (∃ x, Up A B t x) ↔ B < 0 ∨ A*B < t^2 := by
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : B < 0
    · exact Or.inl h
    right
    rw [← hx.2.1]
    unfold F
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (gnon hx.1.le)) (le_of_not_gt h))
      (mul_lt_mul_of_pos_left (by linarith [hx.1]) (upLeft ht hx))
  · intro h
    let a := max 0 (-B)
    have ha : 0 ≤ a := le_max_left _ _
    have hb : -B ≤ a := le_max_right _ _
    have low : F A B a < t^2 := by
      unfold F
      rcases le_total 0 B with k | k
      · rw [show a = 0 from max_eq_left (by linarith), g0, add_zero, add_zero]
        exact h.resolve_left (not_lt.mpr k)
      · rw [show a = -B from max_eq_right (by linarith), add_neg_cancel, mul_zero]
        exact sq_pos_of_pos ht
    let b := max (a+t) (t+1-A)
    have hb1 : a+t ≤ b := le_max_left _ _
    have hb2 : t+1-A ≤ b := le_max_right _ _
    have high : t^2 ≤ F A B b := by
      unfold F
      rw [sq]
      exact mul_le_mul (by linarith [glow (show 0 ≤ b by linarith)]) (by linarith)
        ht.le (by linarith [glow (show 0 ≤ b by linarith)])
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show a ≤ b by linarith)
      (fc (A:=A) (B:=B) ha) (show t^2 ∈ Icc (F A B a) (F A B b) from ⟨low.le,high⟩)
    have k : a < x := lt_of_le_of_ne hx.1 (by intro eq; rw [eq,he] at low; exact lt_irrefl _ low)
    exact ⟨x,by linarith,he,by linarith⟩

theorem down_count (ht : 0 < t) :
    (∃ x, Down A B t x) ↔ B < 0 ∧ t^2 < A*B := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨by linarith [hx.1,hx.2.2],?_⟩
    rw [← hx.2.1]
    unfold F
    exact lt_of_lt_of_le (mul_lt_mul_of_neg_left (show B < B+x by linarith [hx.1])
      (downLeft ht hx)) (mul_le_mul_of_nonpos_right (le_add_of_nonneg_right (gnon hx.1.le))
      (by linarith [hx.1,hx.2.2]))
  · rintro ⟨hb,h⟩
    have hi : t^2 < F A B 0 := by simpa [F] using h
    have lo : F A B (-B) < t^2 := by simpa [F] using sq_pos_of_pos ht
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' (show 0 ≤ -B by linarith)
      (fc (A:=A) (B:=B) le_rfl) (show t^2 ∈ Icc (F A B (-B)) (F A B 0) from ⟨lo.le,hi.le⟩)
    have h1 := lt_of_le_of_ne hx.1 (by intro eq; rw [eq,he] at hi; exact lt_irrefl _ hi)
    have h2 := lt_of_le_of_ne hx.2 (by intro eq; rw [← eq,he] at lo; exact lt_irrefl _ lo)
    exact ⟨x,h1,he,by linarith⟩

lemma signedE (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x) :
    E (s*(1+x)) = s*(2+g x) := by
  have h : 0 < 1+x := by linarith
  have he : 1+x+(1+x)⁻¹ = 2+g x := by unfold g; field_simp; ring
  rcases hs with rfl|rfl
  · simpa [E] using he
  · simp only [E, neg_one_mul, inv_neg]
    linarith

theorem signedRoot (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x) :
    Root u v t (s*(1+x)) ↔ F (2-s*u) (1-s*v) x = t^2 := by
  unfold Root F
  rw [signedE hs hx]
  rcases hs with rfl|rfl <;> ring_nf

theorem phase (hs : s = 1 ∨ s = -1) (ht : 0 < t) (hx : 0 < x) :
    Bound u v t (s*(2+g x)) ↔
      Up (2-s*u) (1-s*v) t x ∨ Down (2-s*u) (1-s*v) t x := by
  have hw : 1 < (s*(1+x))^2 := by rcases hs with rfl|rfl <;> nlinarith
  rw [← signedE hs hx.le, spectral ht hw, signedRoot hs hx.le]
  constructor
  · intro h
    rcases lt_trichotomy 0 (1-s*v+x) with k|k|k
    · exact Or.inl ⟨hx,h,k⟩
    · unfold F at h
      rw [← k, mul_zero] at h
      linarith [sq_pos_of_pos ht]
    · exact Or.inr ⟨hx,h,k⟩
  · rintro (h|h) <;> exact h.2.1

theorem parameter (hs : s = 1 ∨ s = -1) {e : ℝ} (he : 2 < s*e) :
    ∃! x, 0 < x ∧ e = s*(2+g x) := by
  obtain ⟨x,hx,h⟩ := gonto (show 0 < s*e-2 by linarith)
  refine ⟨x,⟨hx,by rcases hs with rfl|rfl <;> linarith⟩,?_⟩
  rintro y ⟨hy,hye⟩
  have eq : g y = g x := by rcases hs with rfl|rfl <;> linarith
  exact le_antisymm (le_of_not_gt fun hh => (ginc hx.le hh).ne eq.symm)
    (le_of_not_gt fun hh => (ginc hy.le hh).ne eq)

end
end Surface

namespace Surface
noncomputable section
variable {A B x t u v : ℝ}

theorem double_edge (ht : 0 < t) :
    Root u v t 1 ∧ Root u v t (-1) ↔
    u = -2*v ∧ t^2 = 2*(1-v^2) ∧ v^2 < 1 := by
  simp only [Root,E,inv_one, inv_neg]
  constructor
  · rintro ⟨ha,hb⟩
    have hu : u = -2*v := by linarith
    subst u
    exact ⟨rfl,by linarith,by linarith [sq_pos_of_pos ht]⟩
  · rintro ⟨rfl,h,_⟩
    constructor <;> nlinarith

def delta (A B t : ℝ) := t^2/A-B

theorem chart {i j : ℝ} (hi : 0 < i) (hj : 0 < j) :
    (u = 2*(i-j)/(i+j) ∧ t^2 = (2-u)*i) ↔
    ((2-u)*i = t^2 ∧ (2+u)*j = t^2) := by
  rw [eq_div_iff (by positivity : i+j ≠ 0)]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem active (ht : 0 < t) (ha : 0 < A) :
    (∃ x, 0 < x ∧ F A B x = t^2) ↔ 0 < delta A B t := by
  unfold delta
  rw [sub_pos,lt_div_iff₀ ha,mul_comm B A]
  constructor
  · rintro ⟨x,hx,he⟩
    have hp : 0 < A+g x := by linarith [gnon hx.le]
    have hb : 0 < B+x := by
      by_contra! h
      unfold F at he
      linarith [mul_nonpos_of_nonneg_of_nonpos hp.le h,sq_pos_of_pos ht]
    rcases (up_count ht).mp ⟨x,hx,he,hb⟩ with h|h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha.le h.le) (sq_pos_of_pos ht)
    · exact h
  · intro h
    obtain ⟨x,hx⟩ := (up_count ht).mpr (Or.inr h)
    exact ⟨x,hx.1,hx.2.1⟩

def c (A t x : ℝ) := t^2/(A*(A+g x))
def q (A t x : ℝ) := c A t x / (1+x)
def p (A t x : ℝ) := 1/(1+q A t x*x)
def U (A t x : ℝ) := (p A t x)^2 / (1+x)
def V (A t x : ℝ) := q A t x*(p A t x)^2*(1+p A t x)+(p A t x)^3/(1+x)
def R (A t x d : ℝ) :=
  V A t x * (1+2*(t^2/A^2)) +
  U A t x * (q A t x * (p A t x)^2 * (1+c A t x) + 2*c A t x/A*U A t x*d)

lemma expansionAux {d P Q C H G Z W : ℝ}
    (h1 : G = Z*d^2) (h2 : d = x+C*G) (h3 : x = P*d)
    (h4 : (1+x)*G = x^2) (h5 : 1-P = Q*P^2*d)
    (h6 : 1-Z = W*d) (h7 : H-C = C/A*G) :
    G = d^2 - (1+2*H)*d^3 +
      (W*(1+2*H)+Z*(Q*P^2*(1+C)+2*C/A*Z*d))*d^4 := by
  have e : d^2 - G = (P+C*(P+1))*G*d := by
    linear_combination (d+x)*h2 - h4 + G*(1+C)*h3
  have f : 1+2*H-Z*(P+C*(P+1)) =
      (W*(1+2*H)+Z*(Q*P^2*(1+C)+2*C/A*Z*d))*d := by
    rw [div_eq_mul_inv] at h7
    rw [div_eq_mul_inv]
    linear_combination (1+2*H)*h6 + Z*(1+C)*h5 + 2*Z*h7 + 2*Z*C*A⁻¹*h1
  linear_combination -e - (P+C*(P+1))*d*h1 + d^3*f

theorem expansion (ha : 0 < A) (hx : 0 ≤ x) (he : F A B x = t^2) :
    let d := delta A B t
    0 ≤ x ∧ x ≤ d ∧
    x = d-q A t x*(p A t x)^2*d^2 ∧
    g x = d^2-(1+2*(t^2/A^2))*d^3+R A t x d*d^4 := by
  let d := delta A B t
  have hg := gnon hx
  have hA : 0 < A+g x := by linarith
  have hx1 : 0 < 1+x := by linarith
  have hc : 0 ≤ c A t x := by unfold c; positivity
  have hq : 0 ≤ q A t x := by unfold q; positivity
  have hh : 0 < 1+q A t x*x := by positivity
  have h2 : d = x + c A t x*g x := by
    unfold d delta c
    unfold F at he
    rw [← he]
    field_simp
    ring
  have h3 : x = p A t x*d := by
    unfold p
    rw [div_mul_eq_mul_div,one_mul,eq_div_iff hh.ne',h2]
    unfold q
    conv => rhs; rhs; rhs; unfold g
    field_simp
    ring
  have h1 : g x = U A t x*d^2 := by
    unfold U
    rw [div_mul_eq_mul_div,← mul_pow,← h3]
    rfl
  have h4 : (1+x)*g x = x^2 := by unfold g; field_simp
  have h5 : 1-p A t x = q A t x*(p A t x)^2*d := by
    rw [sq, mul_assoc, mul_assoc, ← h3]
    unfold p
    field_simp
  have h6 : 1-U A t x = V A t x*d := by
    unfold V U
    rw [add_mul, mul_right_comm _ (1+p A t x), ← h5, div_mul_eq_mul_div,
      pow_succ (p A t x) 2, mul_assoc ((p A t x)^2), ← h3]
    field_simp
    ring
  have h7 : t^2/A^2 - c A t x = c A t x/A*g x := by
    unfold c
    field_simp
    ring
  refine ⟨hx,by change x ≤ d; rw [h2]; exact le_add_of_nonneg_right (mul_nonneg hc hg),
    ?_, expansionAux h1 h2 h3 h4 h5 h6 h7⟩
  change x = d - _ * d^2
  linear_combination h3 - d*h5

end
end Surface

namespace Surface
noncomputable section
def H (a b : ℝ) := 1-a⁻¹*b⁻¹
def K (a b : ℝ) := (H a b)^2 / (L a * L b)
def mix (a b m : ℝ) := (m*a+H a b*b)/(m+H a b)

variable {a b u v t m X Y : ℝ}

lemma Hsym : H a b = H b a := by unfold H; ring

lemma Hpos (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) (hab : b < a) : 0 < H a b := by
  have ia : (a⁻¹)^2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ ha
  have ib : (b⁻¹)^2 ≤ 1 := by rw [inv_pow]; exact inv_le_one_of_one_le₀ hb
  unfold H
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (inv_injective.ne hab.ne))]

lemma Kgt (ha : 1 < a^2) (hb : 1 < b^2) (hab : b < a) : 1 < K a b := by
  unfold K
  rw [lt_div_iff₀ (mul_pos (Lpos ha) (Lpos hb))]
  unfold H L
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (inv_injective.ne hab.ne))]

lemma secant (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) :
    E a - E b = H a b*(a-b) := by
  unfold H E
  field_simp [closed_ne ha,closed_ne hb]
  ring

theorem fiber (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) (hab : b < a) :
    Root u v t a ∧ Root u v t b ↔
    E a - u = H a b*(v-b) ∧ t^2 = H a b*(a-v)*(v-b) := by
  unfold Root
  have hs := secant ha hb
  constructor
  · rintro ⟨h,k⟩
    have hh : E a - u = H a b*(v-b) := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hab.ne')
      linear_combination h - k - (b-v)*hs
    rw [hh] at h
    exact ⟨hh,by linarith⟩
  · rintro ⟨h,k⟩
    constructor
    · rw [h,k]; ring
    · linear_combination (b-v)*h - (b-v)*hs - k

lemma between (ht : 0 < t) (hh : 0 < H a b) (he : t^2 = H a b*(a-v)*(v-b))
    (hab : b < a) : b < v ∧ v < a := by
  constructor
  · by_contra! h
    have hp : 0 < a-v := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hh hp).le (sub_nonpos.mpr h),
      sq_pos_of_pos ht]
  · by_contra! h
    have hp : 0 < v-b := by linarith
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hh.le (sub_nonpos.mpr h)) hp.le,sq_pos_of_pos ht]

lemma Mform (ht : 0 < t) (hv : v ≠ a) (h : Root u v t a) :
    M u t a = (E a-u)/(a-v) := by
  unfold M
  rw [div_eq_div_iff (by positivity) (sub_ne_zero.mpr hv.symm)]
  unfold Root at h
  linear_combination (E a-u)*h

theorem product_M (ht : 0 < t) (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) (hab : b < a)
    (h : Root u v t a) (k : Root u v t b) :
    M u t a * M u t b = (H a b)^2 := by
  obtain ⟨hs,he⟩ := (fiber ha hb hab).mp ⟨h,k⟩
  obtain ⟨hv,hw⟩ := between ht (Hpos ha hb hab) he hab
  have hs' : E b-u = -H a b*(a-v) := by linarith [secant ha hb]
  rw [Mform ht hw.ne h, Mform ht hv.ne' k, hs,hs']
  field_simp [sub_ne_zero.mpr hw.ne',sub_ne_zero.mpr hv.ne]
  ring

theorem inverse_M (ht : 0 < t) (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) (hab : b < a)
    (hm : 0 < m) :
    Root u v t a ∧ Root u v t b ∧ M u t a = m ↔
    v = mix a b m ∧ E a-u = H a b*(v-b) ∧ t^2 = H a b*(a-v)*(v-b) := by
  have hh := Hpos ha hb hab
  rw [← and_assoc, fiber ha hb hab]
  unfold mix
  rw [eq_div_iff (by positivity : m+H a b ≠ 0)]
  constructor
  · rintro ⟨⟨hs,he⟩,h⟩
    have hroot := ((fiber ha hb hab).mpr ⟨hs,he⟩).1
    have hv := (between ht hh he hab).2
    rw [Mform ht hv.ne hroot, div_eq_iff (sub_ne_zero.mpr hv.ne')] at h
    exact ⟨by linarith,hs,he⟩
  · rintro ⟨h,hs,he⟩
    have hroot := ((fiber ha hb hab).mpr ⟨hs,he⟩).1
    have hv := (between ht hh he hab).2
    refine ⟨⟨hs,he⟩,?_⟩
    rw [Mform ht hv.ne hroot, div_eq_iff (sub_ne_zero.mpr hv.ne')]
    linarith

theorem realize_M (ha : 1 ≤ a^2) (hb : 1 ≤ b^2) (hab : b < a) (hm : 0 < m) :
    ∃ u v t, 0 < t ∧ Root u v t a ∧ Root u v t b ∧ M u t a = m := by
  have hh := Hpos ha hb hab
  let w := mix a b m
  have hv : b < w := by
    unfold w mix
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hw : w < a := by
    unfold w mix
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hp : 0 < H a b*(a-w)*(w-b) := mul_pos (mul_pos hh (sub_pos.mpr hw)) (sub_pos.mpr hv)
  refine ⟨E a-H a b*(w-b),w,_,Real.sqrt_pos.2 hp,?_⟩
  exact (inverse_M (Real.sqrt_pos.2 hp) ha hb hab hm).mpr ⟨rfl,by ring,Real.sq_sqrt hp.le⟩

theorem odds (ht : 0 < t) (ha : 1 < a^2) (hb : 1 < b^2) (hab : b < a)
    (h : DataAt u v t (E a) X) (k : DataAt u v t (E b) Y) :
    0 < X ∧ 0 < Y ∧ X*Y = K a b := by
  obtain ⟨r,rfl⟩ := (spectral_data ht ha).mp h
  obtain ⟨s,rfl⟩ := (spectral_data ht hb).mp k
  exact ⟨div_pos (Mpos ht r) (Lpos ha),div_pos (Mpos ht s) (Lpos hb),
    by rw [div_mul_div_comm,product_M ht ha.le hb.le hab r s]; rfl⟩

theorem attainable (ha : 1 < a^2) (hb : 1 < b^2) (hab : b < a) :
    (∃ u v t, 0 < t ∧ DataAt u v t (E a) X ∧ DataAt u v t (E b) Y) ↔
    0 < X ∧ X*Y = K a b := by
  constructor
  · rintro ⟨u,v,t,ht,h,k⟩
    exact ⟨(odds ht ha hb hab h k).1,(odds ht ha hb hab h k).2.2⟩
  · rintro ⟨hx,hxy⟩
    obtain ⟨u,v,t,ht,r,s,he⟩ := realize_M ha.le hb.le hab (mul_pos hx (Lpos ha))
    have h := (spectral_data ht ha).mpr ⟨r,(eq_div_iff (Lpos ha).ne').mpr he.symm⟩
    have k := (spectral_data ht hb).mpr ⟨s,rfl⟩
    have eq := mul_left_cancel₀ hx.ne' (hxy.trans (odds ht ha hb hab h k).2.2.symm)
    exact ⟨u,v,t,ht,h,eq.symm ▸ k⟩

theorem determine (ha : 1 < a^2) (hb : 1 < b^2) (hab : b < a)
    (ht : 0 < t) (h : DataAt u v t (E a) X) (k : Bound u v t (E b)) :
    v = mix a b (X*L a) ∧ u = E a-H a b*(v-b) ∧ t = Real.sqrt (H a b*(a-v)*(v-b)) := by
  obtain ⟨r,he⟩ := (spectral_data ht ha).mp h
  have hm := (eq_div_iff (Lpos ha).ne').mp he
  obtain ⟨hv,hu,hs⟩ := (inverse_M ht ha.le hb.le hab (hm.symm ▸ Mpos ht r : 0 < X*L a)).mp
    ⟨r,(spectral ht hb).mp k,hm.symm⟩
  exact ⟨hv,by linarith,by rw [← hs,Real.sqrt_sq ht.le]⟩

def mass (X : ℝ) := 1/(1+X)

theorem sharp {k : ℝ} (hk : 1 < k) (hx : 0 < X) (hy : 0 < Y) (he : X*Y = k^2) :
    mass X + mass Y - 2/(1+k) =
      (k-1)*(X-k)^2/((1+k)*(1+X)*(X+k^2)) ∧
    mass X + mass Y < 1 ∧
    (2/(1+k) ≤ mass X + mass Y) ∧
    (mass X + mass Y = 2/(1+k) ↔ X = k) ∧
    min (mass X) (mass Y) ≤ mass k := by
  have hk0 : 0 < k := by linarith
  have eq : mass X + mass Y - 2/(1+k) =
      (k-1)*(X-k)^2/((1+k)*(1+X)*(X+k^2)) := by
    have e : mass Y = X/(X+k^2) := by
      unfold mass
      rw [div_eq_div_iff (by positivity) (by positivity)]
      linarith
    rw [e]
    unfold mass
    field_simp
    ring
  refine ⟨eq,?_,?_,?_,?_⟩
  · unfold mass
    field_simp
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [← sub_nonneg,eq]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  · rw [← sub_eq_zero,eq,div_eq_zero_iff]
    have hn : (1+k)*(1+X)*(X+k^2) ≠ 0 := by positivity
    rw [or_iff_left hn,mul_eq_zero,or_iff_right (sub_ne_zero.mpr hk.ne'),sq_eq_zero_iff,sub_eq_zero]
  · unfold mass
    rcases le_total k X with h|h
    · exact min_le_of_left_le (one_div_le_one_div_of_le (by positivity) (by linarith))
    · have hh : k ≤ Y := by nlinarith
      exact min_le_of_right_le (one_div_le_one_div_of_le (by positivity) (by linarith))

end
end Surface

namespace Surface
noncomputable section
open Filter Topology
variable {u v t w e : ℝ} {f : ℕ → ℝ}

/-- Every nonzero solution has a nonzero first coordinate and can be normalized. -/
theorem normalize {z : ℝ} (ht : 0 < t) (h1 : u*z + t*f 0 = e*z)
    (h2 : t*z + v*f 0 + f 1 = e*f 0) (hr : ∀ n, f n + f (n+2) = e*f (n+1))
    (hne : z ≠ 0 ∨ ∃ n, f n ≠ 0) :
    z ≠ 0 ∧ Wave u v t e (fun n => f n / z) := by
  have hz : z ≠ 0 := by
    intro he
    subst z
    obtain ⟨n,hn⟩ := hne.resolve_left (not_not.mpr rfl)
    have h0 : f 0 = 0 := (mul_eq_zero.mp (by linarith : t*f 0 = 0)).resolve_left ht.ne'
    have h : ∀ m, f m = 0 ∧ f (m+1) = 0 := by
      intro m
      induction m with
      | zero => exact ⟨h0,by rw [h0] at h2; norm_num at h2; exact h2⟩
      | succ m ih =>
        have hh := hr m
        rw [ih.1,ih.2] at hh
        exact ⟨ih.2,by linarith⟩
    exact hn (h n).1
  refine ⟨hz,?_⟩
  constructor
  · field_simp; linarith
  · field_simp; linarith
  · intro n
    field_simp
    linarith [hr n]

lemma signPow (hw : w^2 = 1) (n : ℕ) : (w^n)^2 = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,hw,one_pow]

lemma affine (hw : w^2 = 1) (hf : Wave u v t (E w) f) :
    ∀ n : ℕ, w^n * f n = f 0 + n*(w*f 1-f 0) := by
  have hi : w⁻¹ = w := by
    apply inv_eq_of_mul_eq_one_right
    linarith
  have dd (n : ℕ) : w^(n+1)*f (n+1)-w^n*f n = w*f 1-f 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hf.tail n
      rw [E,hi] at h
      rw [pow_succ w (n+1),pow_succ w n]
      rw [pow_succ w n] at ih
      linear_combination ih + w^n*h + w^n*f (n+2)*hw
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [dd n]

def Resonant (u v t w : ℝ) :=
  ∃ f, Wave u v t (E w) f ∧ ∃ C : ℝ, ∀ n, |f n| ≤ C

theorem threshold (ht : 0 < t) (hw : w^2 = 1) :
    Resonant u v t w ↔ Root u v t w := by
  have hi : w⁻¹ = w := by apply inv_eq_of_mul_eq_one_right; linarith
  constructor
  · rintro ⟨f,hf,C,hC⟩
    have b (n : ℕ) : |f 0 + n*(w*f 1-f 0)| ≤ C := by
      rw [← affine hw hf,abs_mul,show |w^n| = 1 from by
        nlinarith [sq_abs (w^n),signPow hw n,abs_nonneg (w^n)],one_mul]
      exact hC n
    have h : w*f 1-f 0 = 0 := by
      by_contra he
      have hp := abs_pos.mpr he
      obtain ⟨n,hn⟩ := exists_nat_gt ((C+|f 0|)/|w*f 1-f 0|)
      rw [div_lt_iff₀ hp] at hn
      have hn' : C+|f 0| < |(n:ℝ)*(w*f 1-f 0)| := by rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n)]; exact hn
      have k := abs_sub (f 0 + (n:ℝ)*(w*f 1-f 0)) (f 0)
      rw [add_sub_cancel_left] at k
      linarith only [hn',k,b n]
    apply root_of_wave hf
    rw [hi]
    linear_combination w*h - f 1*hw
  · intro h
    refine ⟨_,makeWave ht hw.ge h,|(E w-u)/t|,fun n => ?_⟩
    rw [hi,abs_mul,show |w^n| = 1 from by
      nlinarith [sq_abs (w^n),signPow hw n,abs_nonneg (w^n)],mul_one]

theorem no_edge (ht : 0 < t) (hw : w^2 = 1) : ¬ Bound u v t (E w) := by
  rintro ⟨X,f,hf,hs⟩
  have hf' := decay hw.ge hf hs
  have hz : Tendsto (fun _ : ℕ => f 0 ^ 2) atTop (𝓝 0) := by
    have he : (fun n => f n ^ 2) = (fun _ : ℕ => f 0 ^ 2) := by
      funext n
      rw [hf' n,mul_pow,signPow (show (w⁻¹)^2 = 1 by rw [inv_pow,hw,inv_one]),mul_one]
    rw [he] at hs
    exact hs.summable.tendsto_atTop_zero
  have h0 := sq_eq_zero_iff.mp (tendsto_nhds_unique tendsto_const_nhds hz)
  have h1 := hf' 1
  rw [h0,zero_mul] at h1
  have h := hf.second
  rw [h0,h1] at h
  linarith

theorem no_three {a b z : ℝ} (ht : 0 < t) (ha : 1 ≤ a^2) (hb : 1 ≤ b^2)
    (hz : 1 ≤ z^2) (hab : b < a) (hbz : z < b)
    (h : Root u v t a) (k : Root u v t b) (j : Root u v t z) : False := by
  have h1 := between ht (Hpos ha hb hab) ((fiber ha hb hab).mp ⟨h,k⟩).2 hab
  have h2 := between ht (Hpos hb hz hbz) ((fiber hb hz hbz).mp ⟨k,j⟩).2 hbz
  exact (lt_asymm h1.1 h2.2)

theorem optimal {a b : ℝ} (ha : 1 < a^2) (hb : 1 < b^2) (hab : b < a) :
    let k := Real.sqrt (K a b)
    1 < k ∧ ∃ u v t, 0 < t ∧ DataAt u v t (E a) k ∧ DataAt u v t (E b) k := by
  have hk := Kgt ha hb hab
  have he := Real.sq_sqrt (show 0 ≤ K a b by linarith)
  have hl : 1 < Real.sqrt (K a b) := by nlinarith [Real.sqrt_nonneg (K a b)]
  exact ⟨hl,(attainable ha hb hab).mpr ⟨by linarith,by linarith⟩⟩

end
end Surface

namespace Surface
open Filter Topology
/-- Simultaneous variation of both coefficients and the root is allowed. -/
theorem remainder_limit {ι : Type*} {l : Filter ι} {a t x d : ι → ℝ} {A T : ℝ}
    (ha : Tendsto a l (𝓝 A)) (ht : Tendsto t l (𝓝 T))
    (hx : Tendsto x l (𝓝 0)) (hd : Tendsto d l (𝓝 0)) (hp : 0 < A) :
    Tendsto (fun i => R (a i) (t i) (x i) (d i)) l (𝓝 (R A T 0 0)) ∧
    Tendsto (fun i => q (a i) (t i) (x i) * p (a i) (t i) (x i)^2) l
      (𝓝 (T^2/A^2)) := by
  have o : Tendsto (fun _ : ι => (1:ℝ)) l (𝓝 1) := tendsto_const_nhds
  have two : Tendsto (fun _ : ι => (2:ℝ)) l (𝓝 2) := tendsto_const_nhds
  have den := o.add hx
  have nz : (1:ℝ)+0 ≠ 0 := by norm_num
  have hg : Tendsto (fun i => g (x i)) l (𝓝 (g 0)) := (hx.pow 2).div den nz
  have hc : Tendsto (fun i => c (a i) (t i) (x i)) l (𝓝 (c A T 0)) :=
    (ht.pow 2).div (ha.mul (ha.add hg)) (by rw [g0]; positivity)
  have hq : Tendsto (fun i => q (a i) (t i) (x i)) l (𝓝 (q A T 0)) :=
    hc.div den nz
  have hP : Tendsto (fun i => p (a i) (t i) (x i)) l (𝓝 (p A T 0)) :=
    o.div (o.add (hq.mul hx)) (by simp)
  have hU := (hP.pow 2).div den nz
  have hV := ((hq.mul (hP.pow 2)).mul (o.add hP)).add ((hP.pow 3).div den nz)
  constructor
  · exact (hV.mul (o.add (two.mul ((ht.pow 2).div (ha.pow 2) (by positivity))))).add
      (hU.mul (((hq.mul (hP.pow 2)).mul (o.add hc)).add
      ((((two.mul hc).div ha hp.ne').mul hU).mul hd)))
  · have eq : q A T 0 * p A T 0 ^ 2 = T^2/A^2 := by simp [p,q,c,sq]
    rw [← eq]
    exact hq.mul (hP.pow 2)
end Surface

namespace Surface
/-- The open ray splits into two disjoint branches, each empty or a singleton. -/
theorem ray_count {u v t s : ℝ} (ht : 0 < t) (hs : s = 1 ∨ s = -1) :
    let A := 2-s*u
    let B := 1-s*v
    let ray := fun x => 0 < x ∧ Bound u v t (s*(2+g x))
    (∀ x, ray x ↔ Up A B t x ∨ Down A B t x) ∧
    (∀ x, Up A B t x → ¬ Down A B t x) ∧
    (∀ x y, Up A B t x → Up A B t y → x = y) ∧
    (∀ x y, Down A B t x → Down A B t y → x = y) ∧
    ((∃ x, Up A B t x) ↔ B < 0 ∨ A*B < t^2) ∧
    ((∃ x, Down A B t x) ↔ B < 0 ∧ t^2 < A*B) ∧
    (Resonant u v t s ↔ A*B = t^2) ∧ ¬Bound u v t (E s) := by
  have hw : s^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
  refine ⟨?_,fun _ h k => lt_asymm h.2.2 k.2.2,
    fun _ _ h k => le_antisymm (upOrd ht k h) (upOrd ht h k),
    fun _ _ h k => le_antisymm (downOrd ht k h) (downOrd ht h k),
    up_count ht, down_count ht,?_,no_edge ht hw⟩
  · intro x
    constructor
    · rintro ⟨hx,h⟩
      exact (phase hs ht hx).mp h
    · intro h
      have hx : 0 < x := h.elim (fun a => a.1) (fun a => a.1)
      exact ⟨hx,(phase hs ht hx).mpr h⟩
  · rw [threshold ht hw]
    simpa only [F,g0,add_zero,mul_one] using
      (signedRoot (u:=u) (v:=v) (t:=t) hs (show (0:ℝ) ≤ 0 from le_rfl))
end Surface

#print axioms Surface.normalize
#print axioms Surface.spectral_data
#print axioms Surface.spectral
#print axioms Surface.threshold
#print axioms Surface.no_edge
#print axioms Surface.parameter
#print axioms Surface.phase
#print axioms Surface.upOrd
#print axioms Surface.downOrd
#print axioms Surface.up_count
#print axioms Surface.down_count
#print axioms Surface.double_edge
#print axioms Surface.chart
#print axioms Surface.active
#print axioms Surface.expansion
#print axioms Surface.fiber
#print axioms Surface.no_three
#print axioms Surface.inverse_M
#print axioms Surface.product_M
#print axioms Surface.realize_M
#print axioms Surface.odds
#print axioms Surface.attainable
#print axioms Surface.determine
#print axioms Surface.Kgt
#print axioms Surface.sharp
#print axioms Surface.optimal
#print axioms Surface.ray_count
#print axioms Surface.remainder_limit
