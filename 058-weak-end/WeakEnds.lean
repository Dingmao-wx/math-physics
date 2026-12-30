import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
/-!
# Weakly attached endpoints with opposite potentials

The input is the spectral-coordinate definition of the path, with energies
in units of the critical coupling. See EvenPath, OddPath, Result, evenLaw,
oddLaw, finite_window and suppression. The odd index k means 2k+3 sites.
-/
namespace Weak
open Complex
noncomputable section
variable {ι : Type} [Fintype ι]
abbrev V (ι : Type) := ι → ℝ
def dot (x y : V ι) := ∑ i, x i * y i
/-- Time is in scaled units throughout. -/
def ph (a t : ℝ) := Complex.exp (↑(-a*t) * I)
@[simp] lemma ph_norm (a t : ℝ) : ‖ph a t‖ = 1 := norm_exp_ofReal_mul_I _
@[simp] lemma ph_zero (a : ℝ) : ph a 0 = 1 := by simp [ph]
lemma ph_d (a t : ℝ) : HasDerivAt (ph a) (-I * a * ph a t) t := by
  convert ((((hasDerivAt_id' t).const_mul (-a)).ofReal_comp).mul_const I).cexp using 1
  simp [ph]
  ring

def W (w x y : V ι) (t : ℝ) : ℂ := ∑ i, ↑(x i*y i) * ph (w i) t
lemma sym (w x y : V ι) (t : ℝ) : W w x y t = W w y x t := by simp [W, mul_comm]
@[simp] lemma start (w x y : V ι) : W w x y 0 = ↑(dot x y) := by simp [W,dot]
lemma wc (w x y : V ι) : Continuous (W w x y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (ph_d (w i) t).const_mul (↑(x i*y i) : ℂ))).continuousAt

lemma cap {x y : V ι} {X Y : ℝ} (hx : dot x x ≤ X^2) (hy : dot y y ≤ Y^2)
    (px : 0 ≤ X) (py : 0 ≤ Y) (w : V ι) (t : ℝ) : ‖W w x y t‖ ≤ X*Y := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, ph_norm, mul_one, norm_real, Real.norm_eq_abs, abs_mul]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => |x i|) (fun i => |y i|)).trans ?_
  simp only [sq_abs]
  exact mul_le_mul (by simpa [dot,sq] using hx) (by simpa [dot,sq] using hy)
    (by positivity) (by positivity)

lemma test {w p q : V ι} {a : ℝ} (mode : ∀ i, w i * (p i + q i) = a * p i)
    (y : V ι) (s : ℝ) :
    HasDerivAt (fun t => ph (-a) t * W w (p+q) y t)
      (I * a * ph (-a) s * W w q y s) s := by
  have D : HasDerivAt (W w (p+q) y)
      (∑ i, ↑((p i+q i)*y i)*(-I * w i * ph (w i) s)) s :=
    HasDerivAt.sum (fun i _ => (ph_d (w i) s).const_mul _)
  convert (ph_d (-a) s).mul D using 1
  simp only [W, Pi.add_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : (w i : ℂ) * (p i + q i) = a * p i := by exact_mod_cast mode i
  push_cast
  linear_combination I * ph (-a) s * ph (w i) s * (y i : ℂ) * h

lemma plus (w p q y : V ι) (t : ℝ) : W w (p+q) y t = W w p y t + W w q y t := by
  simp [W,add_mul,Finset.sum_add_distrib]

lemma shift {w p q : V ι} {a M t : ℝ} (mode : ∀ i, w i * (p i + q i) = a * p i)
    (y : V ι) (ht : 0 ≤ t) (bound : ∀ s ∈ Set.Icc 0 t, ‖W w q y s‖ ≤ M) :
    ‖W w p y t - ph a t * W w p y 0‖ ≤ (2+|a| *t)*M := by
  have z := Set.left_mem_Icc.mpr ht
  have e := Set.right_mem_Icc.mpr ht
  have B : ∀ s ∈ Set.Icc 0 t, ‖I * a * ph (-a) s * W w q y s‖ ≤ |a| * M := by
    intro s hs
    simpa [norm_mul] using mul_le_mul_of_nonneg_left (bound s hs) (abs_nonneg a)
  have D := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (test mode y s).hasDerivWithinAt) B z e
  have h : ph a t * ph (-a) t = 1 := by rw [ph,ph,← Complex.exp_add]; simp
  have D' :
    ‖ph a t * (ph (-a) t * W w (p+q) y t - ph (-a) 0 * W w (p+q) y 0)‖
      ≤ |a| *M*t := by rw [norm_mul, ph_norm, one_mul]; simpa [abs_of_nonneg ht] using D
  rw [mul_sub, ← mul_assoc, h, one_mul, ph_zero, one_mul, plus, plus] at D'
  set A := W w p y t + W w q y t - ph a t * (W w p y 0 + W w q y 0)
  rw [show W w p y t - ph a t * W w p y 0 =
      A - W w q y t + ph a t * W w q y 0 by dsimp [A]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,ph_norm,one_mul]
  linarith [bound t e, bound 0 z]
end
end Weak


namespace Weak
noncomputable section
variable {ι : Type} [Fintype ι]
def poly (a b d c x : ℝ) := x^3-(a^2+b^2+d^2+c^2)*x+c*(b^2-a^2)
structure Triple (a b d c : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  xy : x < y
  yz : y < z
  px : poly a b d c x = 0
  py : poly a b d c y = 0
  pz : poly a b d c z = 0

structure Block (w L Z R E F : V ι) (a b d c h : ℝ) : Prop where
  ad : a*d = 0
  bd : b*d = 0
  left : ∀ i, w i*(L i+E i) = c*L i+a*Z i+d*R i
  mid : ∀ i, w i*Z i = a*L i+b*R i
  right : ∀ i, w i*(R i+F i) = -c*R i+b*Z i+d*L i
  unit : dot L L = 1
  last : dot R R = 1
  cen : dot Z Z ≤ 1
  lr : dot L R = 0
  zr : dot Z R = 0
  zl : dot Z L = 0
  tails : ∀ q ∈ ({E,F} : Set (V ι)), dot q q ≤ h^2 ∧ dot L q = 0 ∧ dot Z q = 0 ∧ dot R q = 0
  pos : 0 ≤ h

variable {w L Z R E F : V ι} {a b d c h : ℝ}
lemma comm (u v : V ι) : dot u v = dot v u := by simp [dot,mul_comm]
lemma Block.flip (H : Block w L Z R E F a b d c h) : Block w R Z L F E b a d (-c) h := by
  refine ⟨H.bd,H.ad,H.right,?_,by simpa using H.left,H.last,H.unit,H.cen,
    (comm _ _).trans H.lr,H.zl,H.zr,?_,H.pos⟩
  · intro i; rw [H.mid, add_comm]
  · intro q hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := H.tails q (by simpa [Set.mem_insert_iff,or_comm] using hq)
    exact ⟨h₁,h₄,h₃,h₂⟩
def Triple.flip (r : Triple a b d c) : Triple b a d (-c) :=
  ⟨r.x,r.y,r.z,r.xy,r.yz,by have h := r.px; unfold poly at *; linear_combination h,
    by have h := r.py; unfold poly at *; linear_combination h,
    by have h := r.pz; unfold poly at *; linear_combination h⟩

def mix (u v z : V ι) (A B C : ℝ) : V ι := fun i => A*u i+B*v i+C*z i
def cf (b c x : ℝ) := x^2+c*x-b^2
def rf (a b d x : ℝ) := a*b+d*x
def P (L Z R : V ι) (a b d c x : ℝ) := mix L Z R (cf b c x) (a*(x+c)) (rf a b d x)
def Q (E F : V ι) (a b d c x : ℝ) : V ι := fun i => cf b c x*E i+rf a b d x*F i

lemma mode (H : Block w L Z R E F a b d c h) {x : ℝ} (px : poly a b d c x = 0) (i : ι) :
    w i*(P L Z R a b d c x i + Q E F a b d c x i) = x*P L Z R a b d c x i := by
  unfold P Q mix cf rf
  unfold poly at px
  linear_combination (x^2+c*x-b^2)*H.left i + a*(x+c)*H.mid i + (a*b+d*x)*H.right i
    - L i*px + (b*L i)*H.ad + (x*Z i-b*R i)*H.bd

lemma expand (w L Z R Y : V ι) (a b d c x t : ℝ) :
    W w (P L Z R a b d c x) Y t = ↑(cf b c x)*W w L Y t +
      ↑(a*(x+c))*W w Z Y t + ↑(rf a b d x)*W w R Y t := by
  simp only [P,mix,W,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

def den (x y z : ℝ) := (x-y)*(x-z)
lemma recover (r : Triple a b d c) (Y : V ι) (t : ℝ) (w L Z R : V ι) :
    W w L Y t =
      W w (P L Z R a b d c r.x) Y t / ↑(den r.x r.y r.z) +
      W w (P L Z R a b d c r.y) Y t / ↑(den r.y r.x r.z) +
      W w (P L Z R a b d c r.z) Y t / ↑(den r.z r.x r.y) := by
  have h₁ : (r.x : ℂ) ≠ r.y := by exact_mod_cast r.xy.ne
  have h₂ : (r.y : ℂ) ≠ r.z := by exact_mod_cast r.yz.ne
  have h₃ : (r.x : ℂ) ≠ r.z := by exact_mod_cast (r.xy.trans r.yz).ne
  rw [expand,expand,expand]
  unfold cf rf den
  push_cast
  rw [show (r.y:ℂ)-r.x = -(↑r.x-r.y) by ring,
      show (r.z:ℂ)-r.x = -(↑r.x-r.z) by ring,show (r.z:ℂ)-r.y = -(↑r.y-r.z) by ring]
  have e₁ := sub_ne_zero.mpr h₁
  have e₂ := sub_ne_zero.mpr h₂
  have e₃ := sub_ne_zero.mpr h₃
  simp only [neg_mul, mul_neg, div_neg, neg_neg]
  field_simp [e₁,e₂,e₃]
  ring

def expense (a b d c x t : ℝ) := (2+|x| *t)*(|cf b c x|+|rf a b d x|)
def cost (r : Triple a b d c) (t : ℝ) :=
  expense a b d c r.x t / |den r.x r.y r.z| +
  expense a b d c r.y t / |den r.y r.x r.z| +
  expense a b d c r.z t / |den r.z r.x r.y|
lemma cost_pos (r : Triple a b d c) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cost r t := by
  unfold cost expense; positivity

def ideal (r : Triple a b d c) (Y : V ι) (t : ℝ) (w L Z R : V ι) :=
  ph r.x t * W w (P L Z R a b d c r.x) Y 0 / ↑(den r.x r.y r.z) +
  ph r.y t * W w (P L Z R a b d c r.y) Y 0 / ↑(den r.y r.x r.z) +
  ph r.z t * W w (P L Z R a b d c r.z) Y 0 / ↑(den r.z r.x r.y)
lemma approxW (H : Block w L Z R E F a b d c h) (r : Triple a b d c)
    {Y : V ι} {t T M : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (hm : 0 ≤ M)
    (B : ∀ q ∈ ({E,F} : Set (V ι)), ∀ s ∈ Set.Icc 0 t, ‖W w q Y s‖ ≤ M) :
    ‖W w L Y t - ideal r Y t w L Z R‖ ≤ cost r T * M := by
  have one (x y z : ℝ) (px : poly a b d c x = 0) :
      ‖W w (P L Z R a b d c x) Y t / ↑(den x y z) -
        ph x t * W w (P L Z R a b d c x) Y 0 / ↑(den x y z)‖ ≤
      expense a b d c x T / |den x y z| * M := by
    have U : ∀ s ∈ Set.Icc 0 t, ‖W w (Q E F a b d c x) Y s‖ ≤
        (|cf b c x|+|rf a b d x|)*M := by
      intro s hs
      have eq : W w (Q E F a b d c x) Y s =
          ↑(cf b c x)*W w E Y s + ↑(rf a b d x)*W w F Y s := by
        simp only [W,Q,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [eq,add_mul]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_left (B E (by simp) s hs) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (B F (by simp) s hs) (abs_nonneg _))
    rw [← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    refine (shift (mode H px) Y ht U).trans ?_
    unfold expense
    rw [mul_assoc (2+|x| *T)]
    gcongr
  rw [recover r Y t w L Z R]
  unfold ideal cost
  rw [add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (one _ _ _ r.px) (one _ _ _ r.py))) (one _ _ _ r.pz))

lemma leakage (H : Block w L Z R E F a b d c h) (r : Triple a b d c)
    {q : V ι} (hq : q ∈ ({E,F} : Set (V ι))) {s t : ℝ} (hs : s ∈ Set.Icc 0 t) :
    ‖W w q L s‖ ≤ cost r t * (h*h) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := H.tails q hq
  have hI : ideal r q s w L Z R = 0 := by
    unfold ideal; rw [expand,expand,expand]; simp [start,h₁,h₂,h₃]
  rw [sym,← sub_zero (W _ _ _ _),← hI]
  exact approxW H r hs.1 hs.2 (mul_self_nonneg h)
    (fun u hu v _ => cap (H.tails u hu).1 h₀ H.pos H.pos w v)

def model (r : Triple a b d c) (t : ℝ) :=
  ph r.x t * ↑(rf a b d r.x) / ↑(den r.x r.y r.z) +
  ph r.y t * ↑(rf a b d r.y) / ↑(den r.y r.x r.z) +
  ph r.z t * ↑(rf a b d r.z) / ↑(den r.z r.x r.y)
lemma mainAmp (H : Block w L Z R E F a b d c h) (r : Triple a b d c)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖W w L R t - model r t‖ ≤ cost r T * (cost r.flip T * (h*h)) := by
  have iden : ideal r R t w L Z R = model r t := by
    unfold ideal; rw [expand,expand,expand]; simp [model,start,H.lr,H.zr,H.last]
  rw [← iden]
  apply approxW H r ht htT (mul_nonneg (cost_pos _ (ht.trans htT)) (mul_self_nonneg h))
  intro q hq s hs
  exact leakage H.flip r.flip (by simpa [Set.mem_insert_iff,or_comm] using hq)
    ⟨hs.1,hs.2.trans htT⟩
end
end Weak

namespace Weak
noncomputable section
variable {a b c d : ℝ}
def balanced (a b d c : ℝ) (hp : 0 < a^2+b^2+d^2+c^2) (hh : c*(b^2-a^2)=0) :
    Triple a b d c := by
  let w := Real.sqrt (a^2+b^2+d^2+c^2)
  have hw : 0 < w := Real.sqrt_pos.2 hp
  have eq : w^2 = a^2+b^2+d^2+c^2 := Real.sq_sqrt hp.le
  refine ⟨-w,0,w,neg_lt_zero.mpr hw,hw,?_,?_,?_⟩
  · unfold poly; rw [hh, ← eq]; ring
  · simp [poly,hh]
  · unfold poly; rw [hh, ← eq]; ring

def evenRoots (hb : 0 < b) (c : ℝ) := balanced 0 0 b c (by positivity) (by ring)

lemma between {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ} (hxy : x < y)
    (hx : f x < 0) (hy : 0 < f y) : ∃ v, x < v ∧ v < y ∧ f v = 0 := by
  obtain ⟨v,⟨h₁,h₂⟩,e⟩ := intermediate_value_Icc hxy.le hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f x) (f y) from ⟨hx.le,hy.le⟩)
  exact ⟨v,lt_of_le_of_ne h₁ (by rintro rfl; linarith),
    lt_of_le_of_ne h₂ (by rintro rfl; linarith),e⟩

theorem oddRoots (hb : 0 < b) (c : ℝ) : Nonempty (Triple 1 b 0 c) := by
  by_cases hc : c = 0
  · exact ⟨balanced 1 b 0 c (by positivity) (by rw [hc,zero_mul])⟩
  let p := poly 1 b 0 c
  have co : Continuous p := by unfold p poly; fun_prop
  let K := 1+b^2+c^2
  let J := c*(b^2-1)
  let m := 2+K+|c|+|J|
  have mm : |c| < m := by unfold m K; linarith [sq_nonneg b,sq_nonneg c,abs_nonneg J]
  have jm : |J| < m := by unfold m K; linarith [sq_nonneg b,sq_nonneg c,abs_nonneg c]
  have big : K+1 < m := by unfold m; linarith [abs_nonneg c,abs_nonneg J]
  have mp : 1 < m := by unfold K at big; linarith [sq_nonneg b,sq_nonneg c]
  have gt : |J| < m*(m^2-K) := by
    apply jm.trans
    nlinarith [mul_pos (show 0 < m by linarith)
      (show 0 < m^2-K-1 by nlinarith)]
  have left : p (-m) < 0 := by
    have h := (le_abs_self J).trans_lt gt
    unfold K J at h; unfold p poly; linarith
  have right : 0 < p m := by
    have h := (neg_le_abs J).trans_lt gt
    unfold K J at h; unfold p poly; linarith
  have s : 0 < p (-|c|) ∧ p |c| < 0 := by
    unfold p poly
    rcases lt_or_gt_of_ne hc with h|h
    · rw [abs_of_neg h]; constructor <;> nlinarith [mul_neg_of_neg_of_pos h (sq_pos_of_pos hb)]
    · rw [abs_of_pos h]; constructor <;> nlinarith [mul_pos h (sq_pos_of_pos hb)]
  obtain ⟨x,_,x₁,px⟩ := between co (neg_lt_neg mm) left s.1
  obtain ⟨y,y₁,y₂,py⟩ := between co.neg (neg_lt_self (abs_pos.mpr hc))
    (neg_lt_zero.mpr s.1) (neg_pos.mpr s.2)
  obtain ⟨z,z₁,_,pz⟩ := between co mm s.2 right
  exact ⟨⟨x,y,z,x₁.trans y₁,y₂.trans z₁,px,neg_eq_zero.mp py,pz⟩⟩
end
end Weak
namespace Weak
noncomputable section
open Finset
variable {ι : Type} [Fintype ι]
def pack (m : ℕ) (A : ℕ → V ι) (u : ℕ → ℝ) : V ι :=
  fun i => ∑ j ∈ range m, u j * A j i
lemma pack_dot (m : ℕ) (A : ℕ → V ι) (u : ℕ → ℝ) (x : V ι) :
    dot (pack m A u) x = ∑ j ∈ range m, u j * dot (A j) x := by
  simp only [dot,pack,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
lemma pack_zero {m : ℕ} {A : ℕ → V ι} {x : V ι} (u : ℕ → ℝ)
    (h : ∀ j < m, dot (A j) x = 0) : dot (pack m A u) x = 0 := by
  rw [pack_dot]
  exact sum_eq_zero fun j hj => by rw [h j (mem_range.mp hj),mul_zero]
def family (m : ℕ) (A : ℕ → V ι) :=
  ∀ j < m, ∀ k < m, dot (A j) (A k) = if j=k then 1 else 0
lemma pack_sq {m : ℕ} {A : ℕ → V ι} (ha : family m A) (u : ℕ → ℝ) :
    dot (pack m A u) (pack m A u) = ∑ j ∈ range m, (u j)^2 := by
  rw [pack_dot]
  refine sum_congr rfl fun j hj => ?_
  rw [comm,pack_dot]
  have eq : (∑ k ∈ range m, u k * dot (A k) (A j)) =
      ∑ k ∈ range m, u k * (if k=j then (1:ℝ) else 0) :=
    sum_congr rfl fun k hk => by rw [ha k (mem_range.mp hk) j (mem_range.mp hj)]
  rw [eq]; simp [hj,sq]
lemma pack_bound {m : ℕ} {A : ℕ → V ι} (ha : family m A) (u : ℕ → ℝ)
    {M h : ℝ} (hu : ∀ j < m, |u j| ≤ |M|) (hm : (m:ℝ)*M^2 ≤ h^2) :
    dot (pack m A u) (pack m A u) ≤ h^2 := by
  rw [pack_sq ha]
  exact (sum_le_sum (s := range m) (g := fun _ => M^2)
    fun j hj => by simpa using pow_le_pow_left₀ (abs_nonneg _) (hu j (mem_range.mp hj)) 2).trans
    (by simpa using hm)

structure Ends (L R : V ι) (A B : ℕ → V ι) (m k : ℕ) : Prop where
  ll : dot L L = 1
  rr : dot R R = 1
  lr : dot L R = 0
  aa : family m A
  bb : family k B
  al : ∀ j < m, dot (A j) L = 0
  ar : ∀ j < m, dot (A j) R = 0
  bl : ∀ j < k, dot (B j) L = 0
  br : ∀ j < k, dot (B j) R = 0
  ab : ∀ i < m, ∀ j < k, dot (A i) (B j) = 0

/-- Dimensionless energies w = physical energy / g. Endpoint columns L and R
and consecutive pairs A j, B j are coordinates in a real spectral basis.
A m and D 0 implement the two boundary values. -/
structure EvenPath (w L R : V ι) (A B D : ℕ → V ι) (m : ℕ) (e b c : ℝ)
    : Prop extends Ends L R A B m m where
  pos : 0 < m
  left : ∀ i, e^2*w i*L i = c*e^2*L i + e*A 0 i
  right : ∀ i, e^2*w i*R i = -c*e^2*R i + b*e*D m i
  source : ∀ i, D 0 i = e*L i
  sink : ∀ i, A m i = b*e*R i
  link : ∀ j < m, D (j+1) = B j
  oddSite : ∀ j < m, ∀ i, e^2*w i*A j i = D j i-D (j+1) i
  evenSite : ∀ j < m, ∀ i, e^2*w i*B j i = A (j+1) i-A j i

omit [Fintype ι] in
lemma telescope {w : V ι} {m : ℕ} (A D : ℕ → V ι) (g u : ℝ)
    (h : ∀ j < m, ∀ i, g*w i*A j i = D (j+1) i-D j i) (i : ι) :
    g*w i*pack m A (fun _ => u) i = u*(D m i-D 0 i) := by
  unfold pack
  rw [mul_sum,← sum_range_sub (fun j => D j i) m,mul_sum]
  exact sum_congr rfl fun j hj => by rw [mul_left_comm,h j (mem_range.mp hj) i]

variable {w L R : V ι} {A B D : ℕ → V ι} {m : ℕ} {e b c : ℝ}
def size (m : ℕ) (e b : ℝ) := (1+b)*e*Real.sqrt m
lemma small {M : ℝ} (m : ℕ) (hm : |M| ≤ (1+b)*e) :
    (m:ℝ)*M^2 ≤ size m e b ^2 := by
  unfold size
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) hm 2)
    (by positivity)
theorem evenBlock (H : EvenPath w L R A B D m e b c) (he : 0 < e) (hb : 0 < b) :
    Block w L 0 R (pack m B (fun _ => e)) (pack m A (fun _ => b*e)) 0 0 b c (size m e b) := by
  refine ⟨zero_mul _,zero_mul _,?_,by simp,?_,H.ll,H.rr,by simp [dot],H.lr,
    by simp [dot],by simp [dot],?_,by unfold size; positivity⟩
  · intro i
    have q := telescope B A _ e H.evenSite i
    rw [H.sink] at q
    apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
    linear_combination H.left i + q
  · intro i
    have q := telescope (w:=w) (m:=m) A D (-(e^2)) (b*e)
      (fun j hj k => by linear_combination -H.oddSite j hj k) i
    rw [H.source] at q
    apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
    linear_combination H.right i - q
  · intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · exact ⟨pack_bound H.bb _ (fun _ _ => le_rfl) (small (M:=e) m (by rw [abs_of_pos he]; nlinarith)),
        (comm _ _).trans (pack_zero _ H.bl),by simp [dot],(comm _ _).trans (pack_zero _ H.br)⟩
    · exact ⟨pack_bound H.aa _ (fun _ _ => le_rfl)
        (small (M:=b*e) m (by rw [abs_of_pos (mul_pos hb he)]; nlinarith)),
        (comm _ _).trans (pack_zero _ H.al),by simp [dot],(comm _ _).trans (pack_zero _ H.ar)⟩




end
end Weak
namespace Weak
noncomputable section
open Finset
variable {ι : Type} [Fintype ι]
/-- The inner path has k + 1 A sites and k B sites. The signed links
are a diagonal change of basis. D extends B with both endpoint terms. -/
structure OddPath (w L R : V ι) (A B D : ℕ → V ι) (k : ℕ) (e b c : ℝ) :
    Prop extends Ends L R A B (k+1) k where
  left : ∀ i, (e/Real.sqrt (k+1))*w i*L i = c*(e/Real.sqrt (k+1))*L i + e*A 0 i
  right : ∀ i, (e/Real.sqrt (k+1))*w i*R i = -c*(e/Real.sqrt (k+1))*R i + b*e*A k i
  source : ∀ i, D 0 i = e*L i
  sink : ∀ i, D (k+1) i = -b*e*R i
  link : ∀ j < k, D (j+1) = B j
  oddSite : ∀ j < k+1, ∀ i, (e/Real.sqrt (k+1))*w i*A j i = D j i-D (j+1) i
  evenSite : ∀ j < k, ∀ i, (e/Real.sqrt (k+1))*w i*B j i = A (j+1) i-A j i

lemma weighted (A : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ range k, ((j:ℝ)+1)*(A (j+1)-A j) =
      ((k:ℝ)+1)*A k - ∑ j ∈ range (k+1), A j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ _ k,ih,sum_range_succ _ (k+1)]
    push_cast
    ring

def slope (k : ℕ) (j : ℕ) : ℝ := ((j:ℝ)+1)/(k+1)
lemma slope_bounds {k j : ℕ} (hj : j < k) : 0 ≤ slope k j ∧ slope k j ≤ 1 := by
  refine ⟨by unfold slope; positivity, (div_le_one (by positivity : (0:ℝ)<k+1)).mpr ?_⟩
  exact_mod_cast Nat.add_le_add_right hj.le 1
def zeroCol (k : ℕ) (A : ℕ → V ι) := pack (k+1) A (fun _ => (Real.sqrt (k+1))⁻¹)
variable {w L R : V ι} {A B D : ℕ → V ι} {k : ℕ} {e b c : ℝ}

lemma ramp (H : OddPath w L R A B D k e b c) (u : ℝ) (i : ι) :
    e/Real.sqrt (k+1)*w i*pack k B (fun j => u*slope k j) i =
      u*(A k i-(Real.sqrt (k+1))⁻¹*zeroCol k A i) := by
  have hm : 0 < (k:ℝ)+1 := by positivity
  have eq : (Real.sqrt (k+1))⁻¹ * (Real.sqrt (k+1))⁻¹ = ((k:ℝ)+1)⁻¹ := by
    rw [← mul_inv,← sq,Real.sq_sqrt hm.le]
  unfold zeroCol pack
  rw [← mul_sum,← mul_assoc _ _ (∑ j ∈ range (k+1), A j i),eq,mul_sum]
  calc
    _ = u*((k:ℝ)+1)⁻¹ * ∑ j ∈ range k, ((j:ℝ)+1)*(A (j+1) i-A j i) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mul_left_comm,H.evenSite j (mem_range.mp hj) i]
      simp only [slope,div_eq_mul_inv]; ring
    _ = _ := by rw [weighted (fun j => A j i)]; field_simp; ring_nf; simp

lemma oddBlock (H : OddPath w L R A B D k e b c) (he : 0 < e) (hb : 0 < b) :
    Block w L (zeroCol k A) R (pack k B (fun j => e*(1-slope k j)))
      (pack k B (fun j => (-b*e)*slope k j)) 1 b 0 c (size (k+1) e b) := by
  let s := Real.sqrt (k+1)
  have ps : 0 < s := by unfold s; positivity
  have pg : 0 < e/s := div_pos he ps
  have unit : dot (zeroCol k A) (zeroCol k A) = 1 := by
    unfold zeroCol
    rw [pack_sq H.aa,sum_const,card_range,nsmul_eq_mul,inv_pow,Real.sq_sqrt (by positivity)]
    push_cast; exact mul_inv_cancel₀ (by positivity)
  have tail (u : ℕ → ℝ) (hu : ∀ j < k, |u j| ≤ |(1+b)*e|) :
      dot (pack k B u) (pack k B u) ≤ size (k+1) e b ^2 ∧ dot L (pack k B u) = 0 ∧
      dot (zeroCol k A) (pack k B u) = 0 ∧ dot R (pack k B u) = 0 := by
    refine ⟨pack_bound H.bb u hu ?_,(comm _ _).trans (pack_zero _ H.bl),
      pack_zero _ (fun j hj => (comm _ _).trans (pack_zero _
        fun l hl => (comm _ _).trans (H.ab j hj l hl))), (comm _ _).trans (pack_zero _ H.br)⟩
    refine le_trans ?_ (small (M:=(1+b)*e) (k+1) (le_of_eq (abs_of_pos (by positivity))))
    gcongr; omega
  refine ⟨mul_zero _,mul_zero _,?_,?_,?_,H.ll,H.rr,unit.le,H.lr,
    pack_zero _ H.ar,pack_zero _ H.al,?_,by unfold size; positivity⟩
  · intro i
    have eq : pack k B (fun j => e*(1-slope k j)) i =
        pack k B (fun _ => e) i - pack k B (fun j => e*slope k j) i := by
      simp [pack,mul_sub,sub_mul,sum_sub_distrib]
    rw [eq]
    apply mul_left_cancel₀ pg.ne'
    unfold s
    have base := telescope B A _ e H.evenSite i
    have hh := ramp H e i
    have u := H.left i
    simp only [div_eq_mul_inv] at u base hh ⊢
    linear_combination u + base - hh
  · intro i
    have q := telescope (w:=w) (m:=k+1) A D (-(e/s)) s⁻¹
      (fun j hj l => by unfold s; linear_combination -H.oddSite j hj l) i
    rw [H.source,H.sink] at q
    apply mul_left_cancel₀ pg.ne'
    change e/s * (w i*pack (k+1) A (fun _ => s⁻¹) i) = _
    rw [div_eq_mul_inv] at q ⊢
    linear_combination -q
  · intro i
    apply mul_left_cancel₀ pg.ne'
    have q := ramp H (-b*e) i
    have u := H.right i
    unfold s
    simp only [div_eq_mul_inv] at q u ⊢
    linear_combination q + u
  · intro q hq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
    rcases hq with rfl|rfl
    · apply tail
      intro j hj
      obtain ⟨l,r⟩ := slope_bounds hj
      rw [abs_of_nonneg (mul_nonneg he.le (sub_nonneg.mpr r)),abs_of_pos (by positivity)]
      nlinarith
    · apply tail
      intro j hj
      obtain ⟨l,r⟩ := slope_bounds hj
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos hb,abs_of_pos he,abs_of_nonneg l,
        abs_of_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left r (mul_pos hb he).le]
end
end Weak

namespace Weak
noncomputable section
open Complex
lemma dist (u v t : ℝ) :
    ‖ph u t - ph v t‖^2 = 2 - 2*Real.cos ((v-u)*t) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  have h : ph u t * star (ph v t) = Complex.exp (↑((v-u)*t)*I) := by
    simp only [ph,star_def,← Complex.exp_conj,map_mul,conj_ofReal,conj_I,← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [star_def] at h
  rw [h,Complex.exp_ofReal_mul_I_re]
  simp [Complex.normSq_eq_norm_sq]
  ring

lemma variance (a b : ℝ) (ha : a+b=1) (x y z : ℂ) :
    ‖↑b*x+↑a*z-y‖^2 = b*‖x-y‖^2+a*‖z-y‖^2-a*b*‖x-z‖^2 := by
  rw [show b=1-a by linarith]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,
    add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring

def oddCurve (a b C x : ℝ) := C^2 * (b*(2-2*Real.cos (2*(a*x))) +
  a*(2-2*Real.cos (2*(b*x))) - a*b*(2-2*Real.cos (2*x)))
variable {b c : ℝ}
def alpha (r : Triple 1 b 0 c) := (r.y-r.x)/(r.z-r.x)
def beta (r : Triple 1 b 0 c) := (r.z-r.y)/(r.z-r.x)
def scale (r : Triple 1 b 0 c) := b/((r.y-r.x)*(r.z-r.y))
def omega (r : Triple 1 b 0 c) := (r.z-r.x)/2
lemma angles (r : Triple 1 b 0 c) : 0 < alpha r ∧ 0 < beta r ∧ alpha r + beta r = 1 := by
  have h := sub_pos.mpr (r.xy.trans r.yz)
  exact ⟨div_pos (sub_pos.mpr r.xy) h,div_pos (sub_pos.mpr r.yz) h,
    by unfold alpha beta; rw [← add_div,div_eq_iff h.ne'];ring⟩
lemma oddProfile (r : Triple 1 b 0 c) (t : ℝ) :
    ‖model r t‖^2 = oddCurve (alpha r) (beta r) (scale r) (omega r*t) := by
  have xy : (↑r.y:ℂ)-r.x ≠ 0 := by exact_mod_cast (sub_pos.mpr r.xy).ne'
  have yz : (↑r.z:ℂ)-r.y ≠ 0 := by exact_mod_cast (sub_pos.mpr r.yz).ne'
  have xz : (↑r.z:ℂ)-r.x ≠ 0 := by exact_mod_cast (sub_pos.mpr (r.xy.trans r.yz)).ne'
  have e : model r t = ↑(scale r) *
      (↑(beta r)*ph r.x t + ↑(alpha r)*ph r.z t - ph r.y t) := by
    unfold model den rf scale alpha beta
    push_cast
    rw [show (r.x:ℂ)-r.y = -(↑r.y-r.x) by ring,show (r.x:ℂ)-r.z = -(↑r.z-r.x) by ring,
        show (r.y:ℂ)-r.z = -(↑r.z-r.y) by ring]
    simp only [zero_mul,add_zero,one_mul]
    simp only [neg_mul, mul_neg, div_neg, neg_neg]; field_simp
    ring
  have hp := (sub_pos.mpr (r.xy.trans r.yz)).ne'
  rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    variance _ _ (angles r).2.2,dist,dist,dist]
  unfold oddCurve
  rw [show (r.y-r.z)*t = -(2*(beta r*(omega r*t))) by unfold beta omega;field_simp;ring,
    Real.cos_neg,show (r.y-r.x)*t = 2*(alpha r*(omega r*t)) by unfold alpha omega;field_simp;ring,
    show (r.z-r.x)*t = 2*(omega r*t) by unfold omega;ring]

lemma cos2 (x : ℝ) : Real.cos (2*x) = 1-2*Real.sin x^2 := by
  rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq x]
lemma evenProfile (hb : 0 < b) (c t : ℝ) :
    ‖model (evenRoots hb c) t‖^2 =
      (b/Real.sqrt (b^2+c^2))^2 * Real.sin (Real.sqrt (b^2+c^2)*t)^2 := by
  let w := Real.sqrt (b^2+c^2)
  have hw : 0 < w := by unfold w; positivity
  have cw : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : model (evenRoots hb c) t = ↑(b/(2*w)) * (ph w t - ph (-w) t) := by
    simp only [model,evenRoots,balanced,den,rf,zero_pow (by decide : 2 ≠ 0),
      zero_add,zero_mul,mul_zero,add_zero,sub_zero,zero_sub]
    generalize hw₀ : Real.sqrt (b^2+c^2) = W₀
    have hp : (↑W₀:ℂ) ≠ 0 := by rw [← hw₀]; exact cw
    try rw [show w = W₀ from hw₀]
    push_cast
    rw [show (-↑W₀:ℂ)-W₀ = -(2*W₀) by ring,show (↑W₀:ℂ)- -↑W₀ = 2*W₀ by ring]
    simp only [neg_mul, mul_neg, div_neg, neg_neg]; field_simp
    ring
  rw [e,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,dist,
    show (-w-w)*t=-(2*(w*t)) by ring,Real.cos_neg,cos2]
  change _ = (b/w)^2 * Real.sin (w*t)^2
  rw [show b/(2*w)=b/w/2 by simp only [div_eq_mul_inv,mul_inv];ring]
  ring
end
end Weak


namespace Weak
noncomputable section
open Real Set
def Lobe (f : ℝ → ℝ) (X : ℝ) :=
  π < X ∧ StrictMonoOn f (Icc 0 π) ∧ StrictAntiOn f (Icc π X)
lemma lobe {f k : ℝ → ℝ} {X : ℝ} (hx : π < X) (hx' : X ≤ 2*π)
    (df : ∀ x, HasDerivAt f (k x * sin x) x)
    (hk : ∀ x ∈ Ioo 0 X, 0 < k x) : Lobe f X := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  refine ⟨hx,strictMonoOn_of_deriv_pos (convex_Icc _ _) cf.continuousOn ?_,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) cf.continuousOn ?_⟩
  · intro x h
    rw [interior_Icc] at h
    rw [(df x).deriv]
    exact mul_pos (hk x ⟨h.1,h.2.trans hx⟩) (sin_pos_of_pos_of_lt_pi h.1 h.2)
  · intro x h
    rw [interior_Icc] at h
    rw [(df x).deriv]
    apply mul_neg_of_pos_of_neg (hk x ⟨pi_pos.trans h.1,h.2⟩)
    have q := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.1)
      (show x-π < π by linarith [h.2])
    rw [sin_sub_pi] at q; linarith

lemma derivOdd {a b : ℝ} (h : a+b=1) (C x : ℝ) :
    HasDerivAt (oddCurve a b C)
      (16*C^2*a*b*sin (a*x)*sin (b*x)*sin x) x := by
  have d (u : ℝ) := (hasDerivAt_const x (2:ℝ)).sub
    ((((hasDerivAt_id' x).const_mul u).const_mul 2).cos.const_mul 2)
  have S : sin (2*(a*x))+sin (2*(b*x))-sin (2*x) =
      4*sin (a*x)*sin (b*x)*sin x := by
    have e : x=a*x+b*x := by linear_combination -x*h
    rw [sin_two_mul,sin_two_mul,sin_two_mul]
    conv_lhs => rhs; rw [e,sin_add,cos_add]
    conv_rhs => rhs; rw [e,sin_add]
    linear_combination -2*sin (a*x)*cos (a*x)*(sin_sq_add_cos_sq (b*x)) -
      2*sin (b*x)*cos (b*x)*(sin_sq_add_cos_sq (a*x))
  have z := ((((d a).const_mul b).add ((d b).const_mul a)).sub
    ((d 1).const_mul (a*b))).const_mul (C^2)
  simp only [one_mul] at z
  convert z using 1
  linear_combination -4*C^2*a*b*S

def edge (a b : ℝ) := π/max a b
lemma firstOdd {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1) (hc : 0 < C) :
    Lobe (oddCurve a b C) (edge a b) ∧
    oddCurve a b C π = 4*C^2*sin (a*π)^2 := by
  have p : 0 < max a b := lt_max_of_lt_left ha
  have q : max a b < 1 := max_lt (by linarith) (by linarith)
  have r : 1 ≤ 2*max a b := by linarith [le_max_left a b,le_max_right a b]
  constructor
  · refine lobe (k:=fun x => 16*C^2*a*b*sin (a*x)*sin (b*x))
      ((lt_div_iff₀ p).mpr (by nlinarith [pi_pos]))
      ((div_le_iff₀ p).mpr (by nlinarith [mul_le_mul_of_nonneg_left r pi_pos.le]))
      (derivOdd h C) ?_
    intro x hx
    have u := (lt_div_iff₀ p).mp hx.2
    have v := sin_pos_of_pos_of_lt_pi (mul_pos ha hx.1)
      (show a*x < π by nlinarith [mul_le_mul_of_nonneg_right (le_max_left a b) hx.1.le])
    have w := sin_pos_of_pos_of_lt_pi (mul_pos hb hx.1)
      (show b*x < π by nlinarith [mul_le_mul_of_nonneg_right (le_max_right a b) hx.1.le])
    dsimp only; positivity
  · unfold oddCurve
    rw [cos_two_pi,cos2,cos2,show b*π=π-a*π by linear_combination π*h,
      sin_pi_sub]
    linear_combination 4*C^2*sin (a*π)^2*h

def evenCurve (C x : ℝ) := C^2*sin (x/2)^2
lemma firstEven {C : ℝ} (hc : 0 < C) :
    Lobe (evenCurve C) (2*π) ∧ evenCurve C π = C^2 := by
  refine ⟨lobe (k:=fun _ => C^2/2) (by linarith [pi_pos]) le_rfl ?_
    (fun _ _ => by positivity),by simp [evenCurve]⟩
  intro x
  convert (((((hasDerivAt_id' x).div_const 2).sin).pow 2).const_mul (C^2)) using 1
  rw [show sin x=2*sin (x/2)*cos (x/2) by rw [← sin_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  ring

/-- First maximizer on the macroscopic lobe, allowing microscopic ripples. -/
def Earliest (P : ℝ → ℝ) (X t : ℝ) := t ∈ Icc 0 X ∧
  (∀ s ∈ Icc 0 X, P s ≤ P t) ∧ ∀ s ∈ Icc 0 X, P s = P t → t ≤ s

lemma readout {P : ℝ → ℝ} (hp : Continuous P) {X : ℝ} (hx : π < X) :
    ∃ t, Earliest P X t := by
  obtain ⟨s,hs,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (pi_pos.trans hx).le)
    hp.continuousOn
  obtain ⟨t,⟨ht,eq⟩,early⟩ := (isCompact_Icc.inter_right
    (isClosed_eq hp (continuous_const (y:=P s)))).exists_isMinOn
    ⟨s,hs,rfl⟩ (continuous_id.continuousOn)
  change P t = P s at eq
  exact ⟨t,ht,fun u hu => (top hu).trans_eq eq.symm,
    fun u hu h => early (show u ∈ Icc 0 X ∩ {v | P v = P s} from ⟨hu,h.trans eq⟩)⟩

lemma locate {f P : ℝ → ℝ} {X t E : ℝ} (hf : Lobe f X)
    (err : ∀ x ∈ Icc 0 X, |P x-f x| ≤ E) (peak : Earliest P X t) :
    |P t - f π| ≤ E ∧ ∀ r, 0 < r → r ≤ π → π+r ≤ X →
      2*E < f π - f (π-r) → 2*E < f π - f (π+r) → |t-π| < r := by
  have h : π ∈ Icc 0 X := ⟨pi_pos.le,hf.1.le⟩
  have H := peak.2.1 π h
  have a := (abs_le.mp (err t peak.1)).2
  have b := (abs_le.mp (err π h)).1
  obtain ⟨l,u⟩ := peak.1
  constructor
  · have ht : f t ≤ f π := by
      rcases le_total t π with e|e
      · exact hf.2.1.monotoneOn ⟨l,e⟩ ⟨pi_pos.le,le_rfl⟩ e
      · exact hf.2.2.antitoneOn ⟨le_rfl,hf.1.le⟩ ⟨e,u⟩ e
    rw [abs_le]; constructor <;> linarith
  · intro r hr r₁ r₂ u₁ u₂
    rw [abs_lt]
    constructor
    · by_contra! e
      have q : t ≤ π-r := by linarith
      have z := hf.2.1.monotoneOn ⟨l,by linarith⟩ ⟨by linarith,by linarith⟩ q
      linarith
    · by_contra! e
      have q : π+r ≤ t := by linarith
      have z := hf.2.2.antitoneOn ⟨by linarith,r₂⟩ ⟨by linarith,u⟩ q
      linarith
end
end Weak

namespace Weak
noncomputable section
variable {ι : Type} [Fintype ι] {w L Z R E F : V ι} {a b d c h : ℝ}

lemma side (H : Block w L Z R E F a b d c h) (t : ℝ) :
    ‖↑a * (W w Z R t + W w Z F t) + ↑d * (W w R R t + W w R F t) +
      (c:ℂ) * W w L F t‖ ≤ (|a|+|d|)*(1+h)+|c| *h := by
  have r : dot R R ≤ 1^2 := by simp [H.last]
  have l : dot L L ≤ 1^2 := by simp [H.unit]
  have z : dot Z Z ≤ 1^2 := by simpa using H.cen
  have f := (H.tails F (by simp)).1
  have aux (Y : V ι) (hy : dot Y Y ≤ 1^2) :
      ‖W w Y R t + W w Y F t‖ ≤ 1+h := by
    refine (norm_add_le _ _).trans ?_
    simpa using add_le_add (cap hy r zero_le_one zero_le_one w t) (cap hy f zero_le_one H.pos w t)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [add_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (aux Z z) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (aux R r) (abs_nonneg _))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using cap l f zero_le_one H.pos w t) (abs_nonneg _)

theorem allTime (H : Block w L Z R E F a b d c h) (t : ℝ) :
    2*|c| *‖W w L R t‖ ≤ (|a|+|d|)*(1+h)+|c| *h + ((|b|+|d|)*(1+h)+|c| *h) := by
  have iden : (2:ℂ)*↑c * W w L R t =
      (↑b * (W w Z L t + W w Z E t) + ↑d * (W w L L t + W w L E t) +
        (↑(-c):ℂ) * W w R E t) -
      (↑a * (W w Z R t + W w Z F t) + ↑d * (W w R R t + W w R F t) +
        (c:ℂ) * W w L F t) := by
    simp only [W,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have lh := congrArg Complex.ofReal (H.left i)
    have rh := congrArg Complex.ofReal (H.right i)
    push_cast at *
    linear_combination ph (w i) t * ((L i:ℂ)+E i)*rh -
      ph (w i) t * ((R i:ℂ)+F i)*lh
  have s := side H.flip t
  rw [abs_neg] at s
  rw [← show ‖(2:ℂ)*↑c * W w L R t‖ = 2*|c| *‖W w L R t‖ by simp [norm_mul],
      iden, add_comm ((|a|+|d|)*(1+h)+|c| *h)]
  exact (norm_sub_le _ _).trans (add_le_add s (side H t))

def err (r : Triple a b d c) (T h : ℝ) := cost r T * (cost r.flip T * (h*h))
lemma probBound (H : Block w L Z R E F a b d c h) (r : Triple a b d c)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    |‖W w L R t‖^2 - ‖model r t‖^2| ≤ err r T h*(2+err r T h) := by
  have s : |‖W w L R t‖ - ‖model r t‖| ≤ err r T h :=
    (abs_norm_sub_norm_le _ _).trans (mainAmp H r ht htT)
  have n : ‖W w L R t‖ ≤ 1 := by
    simpa using cap (x:=L) (y:=R) (X:=1) (Y:=1) (by simp [H.unit]) (by simp [H.last])
      zero_le_one zero_le_one w t
  rw [sq_sub_sq,abs_mul,mul_comm,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul s (by linarith [(abs_le.mp s).1]) (by positivity) ((abs_nonneg _).trans s)
end
end Weak


namespace Weak
noncomputable section
open Real Set
theorem loss {f k : ℝ → ℝ} {K r : ℝ} (hK : 0 ≤ K)
    (hr : 0 < r) (hu : r ≤ π/2)
    (d : ∀ x, HasDerivAt f (k x * sin x) x)
    (hk : ∀ x ∈ Icc (π-r) (π+r), K ≤ k x) :
    K/π*r^2 ≤ f π-f (π-r) ∧ K/π*r^2 ≤ f π-f (π+r) := by
  let g := fun x => f x+K/π*(x-π)^2
  have dg (x : ℝ) : HasDerivAt g (k x*sin x+2*(K/π)*(x-π)) x := by
    convert (d x).add ((((hasDerivAt_id' x).sub_const π).pow 2).const_mul (K/π)) using 1
    ring
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have step (x : ℝ) (h : x ∈ Icc (π-r) (π+r)) (u : ℝ) (p : 0 ≤ u) (q : u ≤ r) :
      2*(K/π)*u ≤ k x*sin u := by
    rw [show 2*(K/π)*u=K*(2/π*u) by ring]
    exact mul_le_mul (hk x h) (mul_le_sin p (q.trans hu)) (by positivity) (hK.trans (hk x h))
  have m : MonotoneOn g (Icc (π-r) π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cg.continuousOn
      (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
    intro x h
    rw [interior_Icc] at h
    rw [(dg x).deriv]
    have z := step x ⟨h.1.le,by linarith [h.2]⟩ (π-x) (by linarith [h.2]) (by linarith [h.1])
    rw [sin_pi_sub] at z; linarith
  have n : AntitoneOn g (Icc π (π+r)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cg.continuousOn
      (fun x _ => (dg x).differentiableAt.differentiableWithinAt)
    intro x h
    rw [interior_Icc] at h
    rw [(dg x).deriv]
    have z := step x ⟨by linarith [h.1],h.2.le⟩ (x-π) (by linarith [h.1]) (by linarith [h.2])
    rw [sin_sub_pi] at z; linarith
  have l := m (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  have u := n (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  unfold g at l u
  constructor <;> linarith

lemma arc {x ρ : ℝ} (l : π*ρ/2 ≤ x) (r : x ≤ π-π*ρ/2) (p : 0 < ρ) : ρ ≤ sin x := by
  have e : ρ = 2/π*(π*ρ/2) := by field_simp [pi_ne_zero]; ring
  rcases le_total x (π/2) with h|h
  · exact e.le.trans ((mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 2/π)).trans
      (mul_le_sin (by linarith [mul_pos pi_pos p]) h))
  · rw [← sin_pi_sub]
    exact e.le.trans ((mul_le_mul_of_nonneg_left (by linarith : π*ρ/2 ≤ π-x)
      (by positivity : 0 ≤ 2/π)).trans
      (mul_le_sin (by linarith [mul_pos pi_pos p]) (by linarith)))

theorem oddLoss {a b C r : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1)
    (hr : 0 < r) (hu : r ≤ π*min a b/2) :
    let L := 16*C^2*a*b*(min a b)^2/π
    L*r^2 ≤ oddCurve a b C π-oddCurve a b C (π-r) ∧
    L*r^2 ≤ oddCurve a b C π-oddCurve a b C (π+r) := by
  have p := lt_min ha hb
  have q : min a b ≤ 1 := by linarith [min_le_left a b]
  refine loss (k:=fun x => 16*C^2*a*b*sin (a*x)*sin (b*x)) (by positivity)
    hr (by nlinarith [pi_pos]) (derivOdd h C) ?_
  intro x hx
  have u : 0 ≤ x := by nlinarith [hx.1,pi_pos]
  have v : 0 < 1-a := by linarith
  have t : 0 < 1-b := by linarith
  have aux (s : ℝ) (ps : 0 < s) (hs : s ≤ 1) (lo : min a b ≤ s) (hi : min a b ≤ 1-s) :
      min a b ≤ sin (s*x) := by
    apply arc _ _ p
    · nlinarith [mul_le_mul_of_nonneg_right hs hr.le,mul_le_mul_of_nonneg_left hx.1 ps.le,mul_le_mul_of_nonneg_left lo pi_pos.le]
    · nlinarith [mul_le_mul_of_nonneg_right hs hr.le,mul_le_mul_of_nonneg_left hx.2 ps.le,mul_le_mul_of_nonneg_left hi pi_pos.le]
  dsimp only
  rw [mul_assoc (16*C^2*a*b),sq (min a b)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (aux a ha (by linarith) (min_le_left _ _) (by linarith [min_le_right a b]))
    (aux b hb (by linarith) (min_le_right _ _) (by linarith [min_le_left a b]))
    p.le (p.le.trans (aux a ha (by linarith) (min_le_left _ _) (by linarith [min_le_right a b]))))
    (by positivity)
end
end Weak
namespace Weak
noncomputable section
open Set Real
variable {ι : Type} [Fintype ι]
def curve (w L R : V ι) (ν x : ℝ) := ‖W w L R (x/ν)‖^2
def tolerance {a b d c : ℝ} (r : Triple a b d c) (T h : ℝ) :=
  err r T h*(2+err r T h)

structure Result (w L R : V ι) {a b d c : ℝ} (r : Triple a b d c) (h ν X height : ℝ)
    (f : ℝ → ℝ) : Prop where
  freq : 0 < ν
  shape : Lobe f X
  value : f π = height
  window : ∀ t T : ℝ, 0 ≤ t → t ≤ T →
    |‖W w L R t‖^2 - f (ν*t)| ≤ tolerance r T h
  far : ∀ t : ℝ, 2*|c| *‖W w L R t‖ ≤
    (|a|+|d|)*(1+h)+|c| *h + ((|b|+|d|)*(1+h)+|c| *h)
  peak : ∃ x, Earliest (curve w L R ν) X x ∧
    |curve w L R ν x-height| ≤ tolerance r (X/ν) h ∧
    ∀ u, 0 < u → u ≤ π → π+u ≤ X →
      2*tolerance r (X/ν) h < height - f (π-u) →
      2*tolerance r (X/ν) h < height - f (π+u) → |x-π| < u

variable {w L Z R E F : V ι} {a b d c h ν X height : ℝ} {f : ℝ → ℝ}
lemma combine (H : Block w L Z R E F a b d c h) (r : Triple a b d c)
    (hn : 0 < ν) (shape : Lobe f X) (value : f π = height)
    (profile : ∀ t, ‖model r t‖^2 = f (ν*t)) : Result w L R r h ν X height f := by
  have U : ∀ t T : ℝ, 0 ≤ t → t ≤ T →
      |‖W w L R t‖^2 - f (ν*t)| ≤ tolerance r T h := by
    intro t T ht htT
    rw [← profile]
    exact probBound H r ht htT
  refine ⟨hn,shape,value,U,allTime H,?_⟩
  have C : Continuous (curve w L R ν) :=
    ((wc w L R).comp (continuous_id.div_const ν)).norm.pow 2
  obtain ⟨x,hx⟩ := readout C shape.1
  have bound : ∀ y ∈ Icc 0 X, |curve w L R ν y - f y| ≤ tolerance r (X/ν) h := by
    intro y hy
    have e := U (y/ν) (X/ν) (div_nonneg hy.1 hn.le) (div_le_div_of_nonneg_right hy.2 hn.le)
    rwa [mul_div_cancel₀ _ hn.ne'] at e
  refine ⟨x,hx,?_⟩
  rw [← value]
  exact locate shape bound hx

variable {A B D : ℕ → V ι} {m : ℕ} {e : ℝ}
theorem evenLaw (H : EvenPath w L R A B D m e b c) (he : 0 < e) (hb : 0 < b) :
    Result w L R (evenRoots hb c) (size m e b) (2*√(b^2+c^2)) (2*π)
      ((b/√(b^2+c^2))^2) (evenCurve (b/√(b^2+c^2))) := by
  have q := firstEven (show 0 < b/√(b^2+c^2) by positivity)
  apply combine (evenBlock H he hb) _ (by positivity) q.1 q.2
  intro t
  rw [evenProfile,evenCurve,show 2*√(b^2+c^2)*t/2=√(b^2+c^2)*t by ring]

theorem oddLaw (H : OddPath w L R A B D m e b c) (he : 0 < e) (hb : 0 < b) :
    ∃ r : Triple 1 b 0 c, Result w L R r (size (m+1) e b) (omega r)
      (edge (alpha r) (beta r)) (4*scale r^2*sin (alpha r*π)^2)
      (oddCurve (alpha r) (beta r) (scale r)) := by
  obtain ⟨r⟩ := oddRoots hb c
  obtain ⟨ha,hb',eq⟩ := angles r
  have sc : 0 < scale r := div_pos hb (mul_pos (sub_pos.mpr r.xy) (sub_pos.mpr r.yz))
  have q := firstOdd ha hb' eq sc
  exact ⟨r,combine (oddBlock H he hb) r (half_pos (sub_pos.mpr (r.xy.trans r.yz)))
    q.1 q.2 (oddProfile r)⟩
end
end Weak
#print axioms Weak.evenLaw
#print axioms Weak.oddLaw


namespace Weak
noncomputable section
variable {a b d c x y z t : ℝ}
def speed (a b d c : ℝ) := Real.sqrt (2*(a^2+b^2+d^2+c^2))
lemma pair (xy : x ≠ y) (px : poly a b d c x = 0) (py : poly a b d c y = 0) :
    x^2+x*y+y^2 = a^2+b^2+d^2+c^2 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
  unfold poly at *
  linear_combination px - py
lemma fee (ad : a*d=0) (bd : b*d=0) (ht : 0 ≤ t)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (px : poly a b d c x = 0) (py : poly a b d c y = 0) (pz : poly a b d c z = 0) :
    expense a b d c x t / |den x y z| ≤ (2+speed a b d c*t)*2 := by
  have u := pair xy px py
  have v := pair xz px pz
  have tr : x+y+z=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz)
    linear_combination u-v
  have D : den x y z = 3*x^2-(a^2+b^2+d^2+c^2) := by
    unfold den
    linear_combination (y-x)*tr - u
  have N : (cf b c x)^2 + (a*(x+c))^2 + (rf a b d x)^2 = cf b c x*den x y z := by
    rw [D]
    unfold cf rf
    unfold poly at px
    linear_combination (-2*x-c)*px + (2*b*x)*ad - (b*d)*bd
  have sq : cf b c x*den x y z ≤ (den x y z)^2 := by
    nlinarith [sq_nonneg (cf b c x-den x y z),sq_nonneg (a*(x+c)),sq_nonneg (rf a b d x)]
  have l : |cf b c x| ≤ |den x y z| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]; nlinarith [sq_nonneg (a*(x+c)),sq_nonneg (rf a b d x)]
  have r : |rf a b d x| ≤ |den x y z| := by
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs,sq_abs]; nlinarith [sq_nonneg (a*(x+c)),sq_nonneg (cf b c x)]
  have X : |x| ≤ speed a b d c := by
    unfold speed
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    nlinarith [sq_nonneg (x+y),sq_nonneg y]
  have H := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz))
  apply (div_le_iff₀ H).mpr
  unfold expense
  rw [mul_assoc (2+speed a b d c*t)]
  exact mul_le_mul (by gcongr) (by unfold den at *;linarith) (by positivity) (by unfold speed;positivity)

lemma cost_uniform (r : Triple a b d c) (ad : a*d=0) (bd : b*d=0) (ht : 0 ≤ t) :
    cost r t ≤ 6*(2+speed a b d c*t) := by
  have h := (r.xy.trans r.yz).ne
  unfold cost
  linarith [fee ad bd ht r.xy.ne h r.yz.ne r.px r.py r.pz,
    fee ad bd ht r.xy.ne' r.yz.ne h r.py r.px r.pz,
    fee ad bd ht h.symm r.yz.ne' r.xy.ne r.pz r.px r.py]
theorem finite_window {ι : Type} [Fintype ι] {w L R : V ι}
    {h ν X H T : ℝ} {f : ℝ → ℝ} {r : Triple a b d c}
    (law : Result w L R r h ν X H f) (ad : a*d=0) (bd : b*d=0) (ht : 0 ≤ t) (htT : t ≤ T) :
    let U := (6*(2+speed a b d c*T)*h)^2
    |‖W w L R t‖^2 - f (ν*t)| ≤ U*(2+U) := by
  have q := cost_uniform r ad bd (ht.trans htT)
  have p := cost_uniform r.flip bd ad (ht.trans htT)
  rw [show speed b a d (-c) = speed a b d c by unfold speed; rw [neg_sq,add_comm (b^2)]] at p
  have m := cost_pos r (ht.trans htT)
  have n := cost_pos r.flip (ht.trans htT)
  have j := mul_self_nonneg h
  have e : 0 ≤ err r T h := mul_nonneg m (mul_nonneg n j)
  have l : err r T h ≤ (6*(2+speed a b d c*T)*h)^2 := by
    refine (mul_le_mul q (mul_le_mul_of_nonneg_right p j) (mul_nonneg n j) (m.trans q)).trans ?_
    exact le_of_eq (by ring)
  refine (law.window t T ht htT).trans ?_
  unfold tolerance
  exact mul_le_mul l (add_le_add le_rfl l) (by positivity) (sq_nonneg _)
end
end Weak
#print axioms Weak.finite_window

namespace Weak
noncomputable section
open Real
lemma evenLoss {C r : ℝ} (hr : 0 < r) (hu : r ≤ π/2) :
    C^2/2/π*r^2 ≤ evenCurve C π-evenCurve C (π-r) ∧
    C^2/2/π*r^2 ≤ evenCurve C π-evenCurve C (π+r) := by
  apply loss (k:=fun _ => C^2/2) (by positivity) hr hu _ (fun _ _ => le_rfl)
  intro x
  convert (((((hasDerivAt_id' x).div_const 2).sin).pow 2).const_mul (C^2)) using 1
  rw [show sin x=2*sin (x/2)*cos (x/2) by rw [← sin_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
  ring

variable {ι : Type} [Fintype ι] {w L R : V ι} {a b d c h ν X H : ℝ}
    {f : ℝ → ℝ} {r : Triple a b d c}

theorem suppression (law : Result w L R r h ν X H f) (hc : c ≠ 0) (t : ℝ) :
    ‖W w L R t‖ ≤ h + (|a|+|b|+2*|d|)*(1+h)/(2*|c|) := by
  have p := abs_pos.mpr hc
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith [law.far t]
end
end Weak
#print axioms Weak.evenLoss
#print axioms Weak.oddLoss
#print axioms Weak.suppression

