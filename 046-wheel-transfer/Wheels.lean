import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Fin

/-!
# Hub transfer for two cones connected by an edge

Time in the phase lemmas is measured in units of 2π times the product
of the degrees. The graph operator and amplitude use physical time.
The main results are `Wheels.classification` and `Wheels.wheel_transfer`.
-/

noncomputable section

namespace Wheels
open Real
open Complex (I)

def phase (s : ℝ) : ℂ := Complex.exp (-(s : ℂ) * (2 * π * I))

lemma phase_norm (s : ℝ) : ‖phase s‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_int (n : ℤ) : phase n = 1 := by
  simpa [phase] using Complex.exp_int_mul_two_pi_mul_I (-n)

lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]

lemma phase_int_add (n : ℤ) (t : ℝ) : phase (n + t) = phase t := by
  rw [phase_add, phase_int, one_mul]

lemma phase_half : phase (1/2) = -1 ∧ phase (-(1/2)) = -1 := by
  have h : phase (-(1/2)) = -1 := by
    unfold phase
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  exact ⟨by rw [show (1:ℝ)/2 = (1:ℤ) + (-(1/2:ℝ)) by norm_num, phase_int_add, h], h⟩

lemma phase_period {s t : ℝ} (h : phase s = phase t) : ∃ n : ℤ, s - t = n := by
  have e : Complex.exp (((t:ℂ) - s) * (2 * π * I)) = 1 := by
    rw [show ((t:ℂ) - s) * (2 * π * I) =
      - (s:ℂ) * (2 * π * I) - - (t:ℂ) * (2 * π * I) by ring, Complex.exp_sub]
    exact (congrArg (· / phase t) h).trans (div_self (Complex.exp_ne_zero _))
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e
  have hh : t - s = (n:ℝ) := by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hn
  exact ⟨-n, by push_cast; linarith⟩

def mix (w : ℝ) (u v : ℂ) : ℂ := w * u + (1 - (w:ℂ)) * v

@[simp] lemma mix_same (w : ℝ) (z : ℂ) : mix w z z = z := by unfold mix; ring

lemma mix_bound {w : ℝ} (hw : 0 < w) (hw' : w < 1) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖mix w u v‖ ≤ 1 ∧ (‖mix w u v‖ = 1 → u = v) := by
  have e : ‖mix w u v‖ ^ 2 + w * (1 - w) * ‖u - v‖ ^ 2 =
      w * ‖u‖ ^ 2 + (1 - w) * ‖v‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, mix, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hu, hv] at e
  have hw0 : 0 < w * (1 - w) := mul_pos hw (by linarith)
  constructor
  · nlinarith [mul_nonneg hw0.le (sq_nonneg ‖u - v‖)]
  · intro he
    by_contra h
    have hh := mul_pos hw0 (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
    rw [he] at e
    linarith

def response (a x y p w t : ℝ) : ℂ :=
  (mix p 1 (phase (t * a)) - mix w (phase (t * x)) (phase (t * y))) / 2

/-- Equality would force both block gaps times the same time to be integers. -/
lemma strict_bound {a : ℕ} (ha : 0 < a) {x y p w t : ℝ}
    (hgap : Irrational (x - y)) (hp : 0 < p) (hp' : p < 1)
    (hw : 0 < w) (hw' : w < 1) (ht : 0 < t) :
    ‖response a x y p w t‖ < 1 := by
  obtain ⟨h₁, e₁⟩ := mix_bound hp hp' (norm_one (α := ℂ)) (phase_norm (t * a))
  obtain ⟨h₂, e₂⟩ := mix_bound hw hw' (phase_norm (t * x)) (phase_norm (t * y))
  have hn := norm_sub_le (mix p 1 (phase (t * a))) (mix w (phase (t * x)) (phase (t * y)))
  unfold response
  rw [norm_div, Complex.norm_ofNat]
  by_contra! h
  obtain ⟨k, hk⟩ := phase_period ((e₁ (by linarith)).symm.trans phase_zero.symm)
  obtain ⟨l, hl⟩ := phase_period (e₂ (by linarith))
  rw [sub_zero] at hk
  have hk0 : (k : ℝ) ≠ 0 := hk ▸ (by positivity : t * (a:ℝ) ≠ 0)
  apply (irrational_iff_ne_rational _).mp hgap (l * (a:ℤ)) k
  rw [eq_div_iff hk0]
  push_cast
  rw [← hk, ← hl]
  ring

lemma dense_pairs {x : ℝ} (hx : Irrational x) :
    Dense {z : ℝ | ∃ n k : ℤ, z = k + n * x} := by
  let S : AddSubgroup ℝ := {
    carrier := {z : ℝ | ∃ n k : ℤ, z = k + n * x}
    add_mem' := by
      rintro _ _ ⟨n,k,rfl⟩ ⟨m,l,rfl⟩
      exact ⟨n+m,k+l,by push_cast; ring⟩
    zero_mem' := ⟨0,0,by simp⟩
    neg_mem' := by
      rintro _ ⟨n,k,rfl⟩
      exact ⟨-n,-k,by push_cast; ring⟩ }
  have h : Dense (AddSubgroup.closure {x, (1:ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hx)
  apply h.mono
  change AddSubgroup.closure {x, (1:ℝ)} ≤ S
  apply (AddSubgroup.closure_le S).mpr
  exact Set.pair_subset_iff.mpr ⟨⟨1,0,by simp⟩, ⟨0,1,by simp⟩⟩

def sampled (w z : ℝ) : ℝ := ‖(1 - mix w (phase z) (phase (-z))) / 2‖

lemma sampled_int (w z : ℝ) (k : ℤ) : sampled w (k + z) = sampled w z := by
  unfold sampled
  rw [phase_int_add, neg_add, ← Int.cast_neg, phase_int_add]

/-- Approximate a half turn, allowing either sign before choosing a positive index. -/
lemma hit {x : ℝ} (hx : Irrational x) (w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℤ, 0 < n ∧ 1 - ε < sampled w (n * x) := by
  let c := max 0 (1 - ε)
  let S := {z : ℝ | c < sampled w z ∧ c < sampled w (-z)}
  have ho : IsOpen S := by
    change IsOpen ({z | c < sampled w z} ∩ {z | c < sampled w (-z)})
    have hc : Continuous (sampled w) := by unfold sampled mix phase; fun_prop
    exact (isOpen_lt continuous_const hc).inter
      (isOpen_lt continuous_const (hc.comp continuous_neg))
  have hc : c < 1 := max_lt (by norm_num) (by linarith)
  have hn : S.Nonempty := by
    refine ⟨1/2, ?_⟩
    change c < sampled w (1/2) ∧ c < sampled w (-(1/2))
    simp only [sampled, neg_neg, phase_half.1, phase_half.2, mix_same]
    norm_num [show ((1:ℂ) - -1) / 2 = 1 by ring]
    exact hc
  obtain ⟨_, ⟨n,k,rfl⟩, hz, hz'⟩ := (dense_pairs hx).exists_mem_open ho hn
  rw [sampled_int] at hz
  rw [neg_add, ← Int.cast_neg, sampled_int] at hz'
  rcases lt_trichotomy n 0 with h|h|h
  · exact ⟨-n, by omega, by rw [Int.cast_neg, neg_mul]; exact lt_of_le_of_lt (le_max_right _ _) hz'⟩
  · subst n
    simp [sampled] at hz
    exact False.elim ((not_lt_of_ge (le_max_left 0 (1-ε))) hz)
  · exact ⟨n, h, lt_of_le_of_lt (le_max_right _ _) hz⟩

lemma approximate (a b : ℕ) {x : ℝ} (hx : Irrational x) (p w : ℝ) {ε : ℝ}
    (he : 0 < ε) : ∃ n : ℤ, 0 < n ∧ 1 - ε < ‖response a x (b - x) p w n‖ := by
  obtain ⟨n,hn,h⟩ := hit hx w he
  refine ⟨n,hn,?_⟩
  have e (j : ℕ) : phase ((n:ℝ) * j) = 1 := by exact_mod_cast phase_int (n * (j:ℤ))
  unfold response
  rw [e, mix_same, mul_sub, sub_eq_add_neg ((n:ℝ) * b) _, phase_add, e, one_mul]
  exact h

end Wheels

namespace Wheels

/-- Scaled traces for m rim vertices and total rim degree r. -/
def evenTrace (m r : ℕ) := r*m + (m+1)
def oddTrace (m r : ℕ) := r*m + 2*r + (m+1)

/-- A rational gap would be integral, forcing the smaller root to be 3/2. -/
lemma gap_irrational {b c : ℕ} {x : ℝ} (hx : 1 < x) (hx' : x < 2)
    (he : x^2 - b*x + c = 0) : Irrational (x - (b - x)) := by
  apply irrational_nrt_of_notint_nrt 2 ((b:ℤ)^2 - 4*c) _ _ (by decide)
  · push_cast
    linarith
  · rintro ⟨z,hz⟩
    have h₁ : (2:ℤ) < z + b := by
      have : (2:ℝ) < z + (b:ℝ) := by linarith
      exact_mod_cast this
    have h₂ : z + (b:ℤ) < 4 := by
      have : (z:ℝ) + (b:ℝ) < 4 := by linarith
      exact_mod_cast this
    have h₃ : (z:ℝ) + (b:ℝ) = 3 := by
      exact_mod_cast (show z + (b:ℤ) = 3 by omega)
    have hx3 : x = 3/2 := by linarith
    rw [hx3] at he
    have h₄ : (9:ℤ) + 4*c = 6*b := by
      have : (9:ℝ) + 4*c = 6*b := by linarith
      exact_mod_cast this
    omega

lemma roots (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ x < (m:ℝ)+1 ∧ (m:ℝ)+1 < oddTrace m r - x ∧
      x * (oddTrace m r - x) = 2*r*((m:ℝ)+1) ∧
      Irrational x ∧ Irrational (x - (oddTrace m r - x)) := by
  let b := oddTrace m r
  let c := 2*r*(m+1)
  let f : ℝ → ℝ := fun x => x^2 - b*x + c
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : 0 < f 1 := by
    dsimp [f,b,c,oddTrace]
    push_cast
    nlinarith
  have h₂ : f 2 < 0 := by
    dsimp [f,b,c,oddTrace]
    push_cast
    linarith
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := intermediate_value_Ioo' (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 2) (f 1) from ⟨h₂,h₁⟩)
  have hg := gap_irrational (b:=b) (c:=c) hx hx' he
  refine ⟨x,hx,hx',by linarith,?_,?_,?_,hg⟩
  · unfold oddTrace
    push_cast
    nlinarith
  · dsimp [f,c,b] at he
    push_cast at he
    linarith
  · rintro ⟨q,hq⟩
    apply hg
    refine ⟨q - (b - q), ?_⟩
    push_cast
    rw [hq]

end Wheels

namespace Wheels
open Complex (I)
open Real

/-- A side and a local label. The hub is none. -/
abbrev Vertex (m : ℕ) := Bool × Option (Fin m)
/-- The d entries in each row list the internal neighbors of one rim vertex. -/
abbrev Rims (m d : ℕ) := Bool → Fin m → Fin d → Fin m

variable {m d : ℕ}

def scale (m d : ℕ) : ℝ := ((d:ℝ)+1) * (m+1)
def spoke (m d : ℕ) : ℂ := (√(scale m d) : ℝ)

/-- The normalized Laplacian multiplied by the product of the two degrees.
Each row lists its contributions from all neighbors. -/
def scaled (N : Rims m d) (f : Vertex m → ℂ) : Vertex m → ℂ
  | (s, none) => scale m d * f (s,none) - ((d:ℂ)+1) * f (!s,none) -
      spoke m d * ∑ i : Fin m, f (s,some i)
  | (s, some i) => scale m d * f (s,some i) - spoke m d * f (s,none) -
      ((m:ℂ)+1) * ∑ j : Fin d, f (s,some (N s i j))

def initial (m : ℕ) (v : Vertex m) : ℂ := if v = (false,none) then 1 else 0

/-- The (right hub, left hub) entry of exp(-itL), by its power series. -/
def amplitude (N : Rims m d) (t : ℝ) : ℂ :=
  ∑' k : ℕ, ((-I * t / scale m d) ^ k / (k.factorial : ℂ)) *
    ((scaled N)^[k] (initial m)) (true,none)

/-- Reconstruct both sides from the sum and difference of their hub and rim values. -/
def layer (m : ℕ) (a b c e : ℂ) : Vertex m → ℂ
  | (false,none) => (a+c)/2
  | (true,none) => (a-c)/2
  | (false,some _) => (b+e)/2
  | (true,some _) => (b-e)/2

lemma step (N : Rims m d) (a b c e : ℂ) :
    scaled N (layer m a b c e) =
    layer m (((d:ℂ)+1)*m*a - m*spoke m d*b) (((m:ℂ)+1)*b - spoke m d*a)
      ((((d:ℂ)+1)*m+2*((d:ℂ)+1))*c - m*spoke m d*e) (((m:ℂ)+1)*e - spoke m d*c) := by
  funext v
  rcases v with ⟨_|_, _|i⟩ <;>
    simp [scaled, layer, scale, Finset.sum_const, nsmul_eq_mul] <;> ring

def weight (q x y : ℝ) : ℝ := (q-x)/(y-x)
def hub (q x y : ℝ) (k : ℕ) : ℂ :=
  mix (weight q x y) ((x:ℂ)^k) ((y:ℂ)^k)
def rim (c : ℂ) (x y : ℝ) (k : ℕ) : ℂ :=
  c * ((x:ℂ)^k - (y:ℂ)^k) / ((y:ℂ)-x)

lemma weight_bounds {q x y : ℝ} (h : x < q) (h' : q < y) :
    0 < weight q x y ∧ weight q x y < 1 := by
  unfold weight
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- One step of the two-coordinate recurrence for a block with roots x and y. -/
lemma block {h q x y : ℝ} (c M : ℂ) (ht : h + q = x + y)
    (hd : (h:ℂ)*q - M*c^2 = (x:ℂ)*y) (hlt : x < y) (k : ℕ) :
    (h:ℂ) * hub q x y k - M*c*rim c x y k = hub q x y (k+1) ∧
    (q:ℂ) * rim c x y k - c*hub q x y k = rim c x y (k+1) := by
  have ne : (y:ℂ) - x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have tr : (h:ℂ) + q = (x:ℂ) + y := by exact_mod_cast ht
  have e₁ : (h:ℂ)*((q:ℂ)-x) - M*c^2 = x*(q-(x:ℂ)) := by
    linear_combination hd - (x:ℂ)*tr
  have e₂ : (h:ℂ)*((y:ℂ)-q) + M*c^2 = y*((y:ℂ)-q) := by
    linear_combination -hd + (y:ℂ)*tr
  unfold hub rim mix weight
  push_cast
  rw [pow_succ, pow_succ]
  constructor
  · field_simp
    linear_combination (x:ℂ)^k*e₁ + (y:ℂ)^k*e₂
  · field_simp
    ring

lemma spoke_sq (m d : ℕ) : spoke m d ^ 2 = ((d:ℂ)+1)*(m+1) := by
  have h : 0 ≤ scale m d := by unfold scale; positivity
  unfold spoke
  rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  simp [scale]

end Wheels

namespace Wheels
open Complex (I)
open Real
variable {m d : ℕ}

/-- The hub entry of every power follows by induction on the entire vertex function. -/
lemma moments (N : Rims m d) (hm : 1 ≤ m) {x y : ℝ} (hxy : x < y)
    (ht : x+y = oddTrace m (d+1)) (hd : x*y = 2*((d:ℝ)+1)*(m+1)) (k : ℕ) :
    ((scaled N)^[k] (initial m)) (true,none) =
      (hub (m+1) 0 (evenTrace m (d+1)) k - hub (m+1) x y k) / 2 := by
  let a : ℝ := evenTrace m (d+1)
  let q : ℝ := (m:ℝ)+1
  let c := spoke m d
  let h : ℝ := ((d:ℝ)+1)*m
  have he (n : ℕ) := block (h:=h) (q:=q) (x:=0) (y:=a) c (m:ℂ)
    (by simp [a,h,q,evenTrace,add_assoc])
    (by dsimp [h,q,c]; rw [spoke_sq]; push_cast; ring)
    (by unfold a evenTrace; positivity) n
  have ho (n : ℕ) := block (h:=h+2*((d:ℝ)+1)) (q:=q) (x:=x) (y:=y) c (m:ℂ)
    (by rw [ht]; simp [h,q,oddTrace,add_assoc])
    (by
      have H := congrArg Complex.ofReal hd
      dsimp [h,q,c]
      rw [spoke_sq]
      push_cast at H ⊢
      rw [H]
      ring) hxy n
  have hall : (scaled N)^[k] (initial m) =
      layer m (hub q 0 a k) (rim c 0 a k) (hub q x y k) (rim c x y k) := by
    induction k with
    | zero =>
      funext v
      rcases v with ⟨_|_, _|i⟩ <;> norm_num [initial, layer, hub, rim]
      exact fun h => by cases h
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, step]
      obtain ⟨e₁,e₂⟩ := he k
      obtain ⟨o₁,o₂⟩ := ho k
      dsimp only [h,q,c] at e₁ e₂ o₁ o₂ ⊢
      push_cast at e₁ e₂ o₁ o₂
      rw [e₁,e₂,o₁,o₂]
  rw [hall]
  rfl

lemma hub_sum (q x y : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ => (z^k / (k.factorial:ℂ)) * hub q x y k)
      (mix (weight q x y) (Complex.exp (z*x)) (Complex.exp (z*y))) := by
  have hs (v : ℝ) : HasSum (fun k : ℕ => (z*v)^k / (k.factorial:ℂ))
      (Complex.exp (z*v)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ _
  apply HasSum.congr_fun (((hs x).mul_left (weight q x y : ℂ)).add
    ((hs y).mul_left (1-(weight q x y : ℂ))))
  intro k
  dsimp [hub,mix]
  rw [mul_pow,mul_pow]
  ring

def clockTime (m d : ℕ) (t : ℝ) := 2 * π * scale m d * t

lemma clock_pos (m d : ℕ) {t : ℝ} (ht : 0 < t) : 0 < clockTime m d t := by
  unfold clockTime scale
  positivity

/-- Evaluate the defining power series at physical time 2π (d+1) (m+1) t. -/
lemma formula (N : Rims m d) (hm : 1 ≤ m) {x y : ℝ} (hxy : x < y)
    (ht : x+y = oddTrace m (d+1)) (hd : x*y = 2*((d:ℝ)+1)*(m+1)) (t : ℝ) :
    amplitude N (clockTime m d t) =
      response (evenTrace m (d+1)) x y (weight (m+1) 0 (evenTrace m (d+1)))
        (weight (m+1) x y) t := by
  let z : ℂ := -I * clockTime m d t / scale m d
  have hz (v : ℝ) : Complex.exp (z*v) = phase (t*v) := by
    have hn : (scale m d : ℂ) ≠ 0 := by
      exact_mod_cast (show scale m d ≠ 0 by unfold scale; positivity)
    unfold phase
    congr 1
    dsimp [z,clockTime]
    push_cast
    field_simp
    ring
  have H := ((hub_sum (m+1) 0 (evenTrace m (d+1)) z).sub
    (hub_sum (m+1) x y z)).div_const (2:ℂ)
  rw [hz, hz, hz, hz, mul_zero, phase_zero] at H
  unfold amplitude
  apply HasSum.tsum_eq
  apply H.congr_fun
  intro k
  rw [moments N hm hxy ht hd]
  dsimp only [z]
  ring
end Wheels

namespace Wheels

variable {m d : ℕ}

/-- Arbitrarily high transfer amplitude at positive times. -/
def PGST (N : Rims m d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ 1 - ε < ‖amplitude N t‖

def PST (N : Rims m d) : Prop := ∃ t : ℝ, 0 < t ∧ ‖amplitude N t‖ = 1

/-- The row-list result applies, in particular, to any two d-regular simple rims. -/
theorem classification (N : Rims m d) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    PGST N ∧ ¬ PST N := by
  obtain ⟨x,_,_,hx,hy,hprod,hirr,hgap⟩ := roots m (d+1) hm (by omega)
  let a := evenTrace m (d+1)
  let b := oddTrace m (d+1)
  let q : ℝ := m+1
  let y := (b:ℝ)-x
  have ha : 0 < a := by unfold a evenTrace; omega
  have haq : q < a := by
    have h : m+1 < a := by
      unfold a evenTrace
      exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) hm)
    unfold q
    exact_mod_cast h
  have hsum : x+y = b := by unfold y; ring
  push_cast at hprod
  have hf := formula N hm (lt_trans hx hy) hsum hprod
  obtain ⟨hp,hp'⟩ := weight_bounds (show 0 < q by unfold q; positivity) haq
  obtain ⟨hw,hw'⟩ := weight_bounds hx hy
  constructor
  · intro ε he
    obtain ⟨n,hn,hn'⟩ := approximate a b hirr (weight q 0 a) (weight q x y) he
    refine ⟨clockTime m d n, clock_pos m d (by exact_mod_cast hn), ?_⟩
    rw [hf]
    exact hn'
  · rintro ⟨t,ht,he⟩
    let u := t / (2 * Real.pi * scale m d)
    have hu : 0 < u := by unfold u scale; positivity
    have heq : clockTime m d u = t := by
      unfold clockTime u
      exact mul_div_cancel₀ _ (by unfold scale; positivity)
    rw [← heq,hf] at he
    exact (strict_bound ha hgap hp hp' hw hw' hu).ne he

/-- The two neighbors in cyclic order on each side. -/
def cycles (m : ℕ) [NeZero m] : Rims m 2 :=
  fun _ i j => if j.val = 0 then i + 1 else i - 1

theorem wheel_transfer (m : ℕ) (hm : 4 ≤ m) :
    letI : NeZero m := ⟨by omega⟩
    PGST (cycles m) ∧ ¬ PST (cycles m) := by
  letI : NeZero m := ⟨by omega⟩
  exact classification (cycles m) (by omega) (by decide)

#print axioms classification
#print axioms wheel_transfer

end Wheels
