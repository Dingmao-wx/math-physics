import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
noncomputable section
open Matrix Finset
namespace TwoLeaves

-- k = floor(n/2) - 1. The flag o is true exactly for odd cycles.
abbrev Layer (k : ℕ) := Fin (k+3)
variable {k : ℕ}

def c (o : Bool) (i : Layer k) : ℝ :=
  if i.val = 0 ∨ (o = false ∧ i.val = k+2) then Real.sqrt 2 else 1

lemma c_pos (o : Bool) (i : Layer k) : 0 < c o i := by
  unfold c
  split <;> positivity

def link (o : Bool) (i j : Layer k) : ℝ :=
  (if i.val+1 = j.val then 1 else 0) +
  (if j.val+1 = i.val then 1 else 0) +
  (if o = true ∧ i.val = k+2 ∧ i = j then 1 else 0)

def jac (k : ℕ) (o : Bool) : Matrix (Layer k) (Layer k) ℝ :=
  Matrix.of fun i j => c o i * c o j * link o i j

lemma symm_jac (o : Bool) (i j : Layer k) : jac k o i j = jac k o j i := by
  by_cases h : i = j
  · rw [h]
  simp only [jac, of_apply, link, h, Ne.symm h, and_false, if_false]
  ring

theorem herm (k : ℕ) (o : Bool) : (jac k o).IsHermitian := by
  ext i j
  simpa using symm_jac o j i

def ev (k : ℕ) (o : Bool) := (herm k o).eigenvalues

lemma moments {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.IsHermitian) :
    (∑ i, h.eigenvalues i) = trace A ∧
    (∑ i, h.eigenvalues i ^ 2) = trace (A * A) := by
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  have tr (X : Matrix ι ι ℝ) : trace (star U * X * U) = trace X := by
    rw [trace_mul_cycle, show U * star U = 1 from unitary.coe_mul_star_self _, one_mul]
  have hd : star U * A * U = diagonal h.eigenvalues := by
    simpa [U, Function.comp_def] using h.star_mul_self_mul_eq_diagonal
  constructor
  · rw [← tr A, hd, trace_diagonal]
  · have hh : star U * (A * A) * U = (star U * A * U) * (star U * A * U) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U (star U), show U * star U = 1 from unitary.coe_mul_star_self _, one_mul]
    rw [← tr (A * A), hh, hd, diagonal_mul_diagonal, trace_diagonal]
    simp [pow_two]

lemma diag_jac (o : Bool) (i : Layer k) :
    jac k o i i = if i = Fin.last (k+2) then (if o then 1 else 0) else 0 := by
  have g : (i = Fin.last (k+2)) ↔ i.val = k+2 := Fin.ext_iff
  cases o
  · simp [jac, link]
  · by_cases h : i = Fin.last (k+2)
    · subst i
      simp [jac, link, c]
    · simp [jac, link, h, mt g.mpr h]

theorem firstMoment (k : ℕ) (o : Bool) :
    (∑ i, ev k o i) = if o then 1 else 0 := by
  rw [ev, (moments (herm k o)).1]
  simp [trace, diag_jac]

def upper (i j : Layer k) : ℝ :=
  if i.val+1 = j.val then
    1 + (if i = 0 then 1 else 0) + (if j = Fin.last (k+2) then 1 else 0)
  else 0

lemma sq_forward (i j : Layer k) (h : i.val+1 = j.val) :
    jac k false i j ^ 2 = upper i j := by
  have a : j.val+1 ≠ i.val := by omega
  have b : i.val ≠ k+2 := by omega
  have d : j.val ≠ 0 := by omega
  have g : (j = Fin.last (k+2)) ↔ j.val = k+2 := Fin.ext_iff
  have z : (i = 0) ↔ i.val = 0 := Fin.ext_iff
  simp only [jac, of_apply, c, link, h, a, b, d, upper, g, z, mul_pow, if_true, if_false,
    false_and, Bool.false_eq_true, and_false, true_and, or_false, false_or]
  split_ifs <;> first | omega | norm_num

lemma sq_entry (i j : Layer k) : jac k false i j ^ 2 = upper i j + upper j i := by
  by_cases h : i.val+1 = j.val
  · rw [sq_forward _ _ h, show upper j i = 0 by simp [upper, show j.val+1 ≠ i.val by omega], add_zero]
  by_cases g : j.val+1 = i.val
  · rw [symm_jac, sq_forward _ _ g, show upper i j = 0 by simp [upper, h], zero_add]
  simp [jac, link, upper, g, h]

lemma upper_sum (k : ℕ) : (∑ i : Layer k, ∑ j, upper i j) = (k : ℝ) + 4 := by
  rw [Fin.sum_univ_castSucc]
  have a : (∑ j, upper (Fin.last (k+2)) j) = 0 := by
    apply sum_eq_zero
    intro j _
    exact if_neg (by simp; omega)
  rw [a, add_zero]
  have b (i : Fin (k+2)) : (∑ j, upper i.castSucc j) =
      1 + (if i = 0 then 1 else 0) + (if i = Fin.last (k+1) then 1 else 0) := by
    rw [sum_eq_single i.succ]
    · have g : (i.succ = Fin.last (k+2)) ↔ i = Fin.last (k+1) := by
        constructor <;> intro e <;> apply Fin.ext <;> have h := congrArg Fin.val e <;> simp at h ⊢ <;> omega
      have z : (i.castSucc = 0) ↔ i = 0 := by simp
      simp only [upper, Fin.coe_castSucc, Fin.val_succ, g, z, if_true]
    · intro j _ hj
      exact if_neg (show i.castSucc.val + 1 ≠ j.val from fun e => hj (Fin.ext e.symm))
    · simp
  simp_rw [b]
  simp [sum_add_distrib]
  ring

theorem secondMoment (k : ℕ) : (∑ i, ev k false i ^ 2) = 2 * ((k : ℝ) + 4) := by
  rw [ev, (moments (herm k false)).2]
  have a (i j : Layer k) : jac k false i j * jac k false j i = upper i j + upper j i := by
    rw [symm_jac false j, ← pow_two, sq_entry]
  simp only [trace, diag_apply, Matrix.mul_apply, a, sum_add_distrib]
  rw [sum_comm (f := fun i j : Layer k => upper j i), upper_sum, two_mul]

lemma visible (o : Bool) (x : Layer k → ℝ) (u : ℝ) (hx : x ≠ 0)
    (he : jac k o *ᵥ x = u • x) : x 0 ≠ 0 := by
  intro hz
  apply hx
  have all (n : ℕ) (hn : n < k+3) : x ⟨n,hn⟩ = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hz
      | succ n =>
        let i : Layer k := ⟨n, by omega⟩
        let j : Layer k := ⟨n+1,hn⟩
        have e := congrFun he i
        change (∑ l, jac k o i l * x l) = u * x i at e
        have zi : x i = 0 := ih n (by omega) _
        rw [zi, mul_zero, sum_eq_single j] at e
        · have w : jac k o i j = c o i * c o j := by
            simp [jac, link, i, j, show n+1+1 ≠ n by omega]
          rw [w] at e
          exact (mul_eq_zero.mp e).resolve_left (mul_pos (c_pos _ _) (c_pos _ _)).ne'
        · intro l _ hl
          by_cases lt : l.val < n+1
          · rw [show x l = 0 from ih l.val lt l.isLt, mul_zero]
          have ne : n+1 ≠ l.val := fun h => hl (Fin.ext h.symm)
          have ne' : l.val+1 ≠ n := by omega
          have ne'' : i ≠ l := by intro h; have : i.val = l.val := congrArg Fin.val h; unfold i at this; simp at this; omega
          simp [jac, link, ne'', show i.val+1 ≠ l.val from ne, show l.val+1 ≠ i.val from ne']
        · simp
  exact funext fun i => all i.val i.isLt

lemma link_sum (o : Bool) (i : Layer k) :
    (∑ j, link o i j) =
    (if i.val = k+2 then 0 else 1) +
    (if i.val = 0 then 0 else 1) +
    (if o = true ∧ i.val = k+2 then 1 else 0) := by
  have a : (∑ j : Layer k, (if i.val+1 = j.val then (1 : ℝ) else 0)) =
      if i.val = k+2 then 0 else 1 := by
    split
    · rename_i h
      exact sum_eq_zero fun j _ => if_neg (by omega)
    · rename_i h
      let l : Layer k := ⟨i.val+1, by omega⟩
      rw [sum_eq_single l]
      · exact if_pos rfl
      · exact fun j _ hj => if_neg (fun e => hj (Fin.ext e.symm))
      · simp
  have b : (∑ j : Layer k, (if j.val+1 = i.val then (1 : ℝ) else 0)) =
      if i.val = 0 then 0 else 1 := by
    split
    · rename_i h
      exact sum_eq_zero fun j _ => if_neg (by omega)
    · rename_i h
      let l : Layer k := ⟨i.val-1, by omega⟩
      rw [sum_eq_single l]
      · exact if_pos (by simp [l]; omega)
      · intro j _ hj
        exact if_neg (fun e => hj (Fin.ext (by simp [l]; omega)))
      · simp
  simp only [link, sum_add_distrib, a, b]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem ground (k : ℕ) (o : Bool) :
    jac k o *ᵥ (fun i => (c o i)⁻¹) = (2 : ℝ) • (fun i => (c o i)⁻¹) := by
  funext i
  change (∑ j, jac k o i j * (c o j)⁻¹) = 2 * (c o i)⁻¹
  have aux (j : Layer k) : jac k o i j * (c o j)⁻¹ = c o i * link o i j := by
    simp only [jac, of_apply]
    field_simp [(c_pos o j).ne']
    ring
  simp_rw [aux]
  rw [← mul_sum, link_sum, ← div_eq_mul_inv, eq_div_iff (c_pos _ _).ne']
  by_cases hz : i = 0
  · subst i
    cases o <;> norm_num [c]
  cases o <;> simp [c, hz] <;> split_ifs <;>
    first | omega | norm_num

end TwoLeaves
end

noncomputable section
open Filter Topology Finset Complex
namespace TwoLeaves

def phase (t u : ℝ) : ℂ := Complex.exp (((t * u / 2 : ℝ) : ℂ) * I)

lemma phase_sum {ι : Type} [Fintype ι] (e : ι → ℝ) (t : ℝ) :
    (∏ j, phase t (e j)) = phase t (∑ j, e j) := by
  unfold phase
  rw [← Complex.exp_sum, mul_sum, sum_div, Complex.ofReal_sum, sum_mul]

lemma traceLimits {k : ℕ} (e : Fin (k+3) → ℝ) (t : ℕ → ℝ)
    (h : ∀ j, Tendsto (fun r => phase (t r) (e j)) atTop (𝓝 (-1))) :
    Tendsto (fun r => phase (t r) (∑ j, e j)) atTop (𝓝 ((-1 : ℂ) ^ (k+3))) := by
  have p := tendsto_finset_prod (f := fun j r => phase (t r) (e j))
    (a := fun _ => (-1 : ℂ)) univ (fun j _ => h j)
  simpa only [phase_sum, prod_const, card_univ, Fintype.card_fin] using p

lemma odd_obstruction {k : ℕ} (e : Fin (k+3) → ℝ) (t : ℕ → ℝ)
    (tr : ∑ j, e j = 1)
    (h : ∀ j, Tendsto (fun r => phase (t r) (e j)) atTop (𝓝 (-1)))
    (g : Tendsto (fun r => phase (t r) 2) atTop (𝓝 (-1))) : False := by
  have a := traceLimits e t h
  rw [tr] at a
  have b (r : ℕ) : phase (t r) 1 * phase (t r) 1 = phase (t r) 2 := by
    unfold phase
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have p := a.mul a
  simp only [b, ← mul_pow] at p
  have bad := tendsto_nhds_unique p g
  norm_num at bad

lemma even_obstruction {k : ℕ} (e : Fin (k+3) → ℝ) (t : ℕ → ℝ)
    (tr : ∑ j, e j = 0) (hk : k % 2 = 0)
    (h : ∀ j, Tendsto (fun r => phase (t r) (e j)) atTop (𝓝 (-1))) : False := by
  have a := traceLimits e t h
  have p : (-1 : ℂ) ^ (k+3) = -1 := by
    obtain ⟨l,hl⟩ : ∃ l, k = 2*l := ⟨k/2, by omega⟩
    rw [hl, pow_add, pow_mul]
    norm_num
  rw [p, tr] at a
  have b (r : ℕ) : phase (t r) 0 = 1 := by simp [phase]
  simp only [b] at a
  exact (by norm_num : (1 : ℂ) ≠ -1) (tendsto_nhds_unique tendsto_const_nhds a)

lemma odd_multiple (t u : ℝ) (h : phase t u = -1) :
    ∃ a : ℤ, t * u / 2 = (2 * (a : ℝ) + 1) * Real.pi := by
  unfold phase at h
  rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ Complex.I_ne_zero
  rw [ha]
  push_cast
  ring

lemma square_obstruction {k : ℕ} (e : Fin (k+3) → ℝ) (t : ℝ)
    (tr : ∑ j, e j ^ 2 = 2 * ((k : ℝ) + 4)) (hk : k % 2 ≠ 0)
    (h : ∀ j, phase t (e j) = -1) (g : phase t 2 = -1) : False := by
  obtain ⟨a, ha⟩ := odd_multiple t 2 g
  have ht : t = (2 * (a : ℝ) + 1) * Real.pi := by linarith
  choose b hb using fun j => odd_multiple t (e j) (h j)
  have aux (j) : (2 * (a : ℝ) + 1)^2 * e j ^ 2 = 4 * (2 * (b j : ℝ) + 1)^2 := by
    have eq : (2 * (a : ℝ) + 1) * e j = 2 * (2 * (b j : ℝ) + 1) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      have q := hb j
      rw [ht] at q
      linear_combination 2 * q
    rw [← mul_pow, eq]
    ring
  have q := congrArg (fun f : Fin (k+3) → ℝ => ∑ j, f j) (funext aux)
  dsimp at q
  rw [← mul_sum, tr, ← mul_sum] at q
  have r : (2*a+1)^2 * ((k : ℤ)+4) = 2 * ∑ j, (2*b j + 1)^2 := by
    have s : (2 * (a : ℝ)+1)^2 * ((k : ℝ)+4) = 2 * ∑ j, (2 * (b j : ℝ)+1)^2 := by
      linear_combination q / 2
    exact_mod_cast s
  have w : (k : ℤ) + 4 = 2 * ((∑ j, (2*b j + 1)^2) - (2*a^2+2*a)*(k+4 : ℤ)) := by
    linear_combination r
  omega

end TwoLeaves
end

noncomputable section
open Filter Topology Finset Complex Matrix
namespace TwoLeaves

variable {k : ℕ} {o : Bool}

-- Layers 0 and 1 consist of the two leaves and the root respectively.
-- Along the two arms, a Boolean selects the side of the cycle.
def singleLayer (o : Bool) (i : Layer k) : Bool :=
  decide (i.val = 1 ∨ (o = false ∧ i.val = k+2))

abbrev Vertex (k : ℕ) (o : Bool) :=
  {p : Layer k × Bool // singleLayer o p.1 = true → p.2 = false}

def vertex (o : Bool) (i : Layer k) (b : Bool) : Vertex k o :=
  ⟨(i, if singleLayer o i then false else b), fun h => if_pos h⟩

def leaf (k : ℕ) (o b : Bool) : Vertex k o := vertex o 0 b

def sizeRoot (o : Bool) (i : Layer k) : ℝ :=
  if singleLayer o i then 1 else Real.sqrt 2

lemma size_pos (o : Bool) (i : Layer k) : 0 < sizeRoot o i := by
  unfold sizeRoot
  split <;> positivity

-- Block formula for twice the normalized adjacency on the full vertex set.
-- A singleton row sees the average across the next layer, a paired row
-- follows the same side, and the odd terminal edge switches sides.
def sample (x : Vertex k o → ℝ) (p : Vertex k o) (j : Layer k) : ℝ :=
  if j = 0 ∨ singleLayer o p.val.1 then
    (x (vertex o j false) + x (vertex o j true))/2
  else x (vertex o j (if p.val.1 = j then !p.val.2 else p.val.2))

def twiceAdj (x : Vertex k o → ℝ) (p : Vertex k o) : ℝ :=
  (∑ j, jac k o p.val.1 j * (sizeRoot o j * sample x p j)) / sizeRoot o p.val.1

def liftVec (o : Bool) (v : Layer k → ℝ) (p : Vertex k o) : ℝ :=
  v p.val.1 / sizeRoot o p.val.1

def diff (k : ℕ) (o : Bool) (p : Vertex k o) : ℝ :=
  if p.val.1 = 0 then (if p.val.2 then -1 else 1) else 0

def Mode (x : Vertex k o → ℝ) (u : ℝ) : Prop :=
  ∀ r : ℝ, twiceAdj (r • x) = (r * u) • x

lemma liftMode (v : Layer k → ℝ) (u : ℝ) (h : jac k o *ᵥ v = u • v) :
    Mode (liftVec o v) u := by
  intro r
  funext p
  have a (j : Layer k) :
      sizeRoot o j * sample (r • liftVec o v) p j = r * v j := by
    simp only [sample, Pi.smul_apply, smul_eq_mul, liftVec, vertex]
    split <;> field_simp [(size_pos o j).ne']
    ring
  have e := congrFun h p.val.1
  change (∑ j, jac k o p.val.1 j * v j) = u * v p.val.1 at e
  simp only [twiceAdj, a, Pi.smul_apply, smul_eq_mul, liftVec]
  simp_rw [mul_left_comm (jac k o p.val.1 _) r]
  rw [← mul_sum, e]
  ring

lemma singleton_zero (k : ℕ) (o : Bool) : singleLayer o (0 : Layer k) = false := by
  simp [singleLayer]

lemma diff_leaf (k : ℕ) (o b : Bool) :
    diff k o (leaf k o b) = if b then -1 else 1 := by
  simp [diff, leaf, vertex, singleton_zero]

lemma diffMode (k : ℕ) (o : Bool) : Mode (diff k o) 0 := by
  intro r
  funext p
  have a (j : Layer k) : sample (r • diff k o) p j = 0 := by
    by_cases h : j = 0
    · subst j
      simp [sample, diff, vertex, singleton_zero]
    · simp [sample, diff, vertex, h]
  simp [twiceAdj, a]

-- The global factor exp(-it) is absorbed into the freely chosen phase.
-- The exponential is evaluated on arbitrary real test vectors.
def walk (t : ℝ) (x : Vertex k o → ℝ) (p : Vertex k o) : ℂ :=
  ∑' n : ℕ, (((t : ℂ) * I / 2) ^ n / n.factorial) * ((twiceAdj^[n] x p : ℝ) : ℂ)

lemma evalMode {x : Vertex k o → ℝ} {u : ℝ} (h : Mode x u)
    (t : ℝ) (p : Vertex k o) :
    walk t x p = phase t u * (x p : ℂ) := by
  have hp (n : ℕ) : twiceAdj^[n] x = (u ^ n) • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, h, pow_succ]
  rw [walk, phase, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [hp, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [show (t : ℂ) * u / 2 * I = (t : ℂ) * I / 2 * u by ring, mul_pow]
  ring

def PST (k : ℕ) (o : Bool) : Prop :=
  ∃ (t : ℝ) (z : ℂ), ‖z‖ = 1 ∧ ∀ x : Vertex k o → ℝ,
    walk t x (leaf k o false) = z * x (leaf k o true)

def PGST (k : ℕ) (o : Bool) : Prop :=
  ∃ (t : ℕ → ℝ) (z : ℕ → ℂ), (∀ r, ‖z r‖ = 1) ∧ ∀ x : Vertex k o → ℝ,
    Tendsto (fun r => walk (t r) x (leaf k o false) - z r * x (leaf k o true)) atTop (𝓝 0)

theorem weaker (h : PST k o) : PGST k o := by
  obtain ⟨t,z,hz,w⟩ := h
  refine ⟨fun _ => t, fun _ => z, fun _ => hz, fun x => ?_⟩
  simp only [w, sub_self]
  exact tendsto_const_nhds

end TwoLeaves
end

noncomputable section
open Filter Topology Matrix
namespace TwoLeaves
variable {k : ℕ} {o : Bool}

def Supported (k : ℕ) (o : Bool) (u : ℝ) : Prop :=
  ∃ x : Vertex k o → ℝ, Mode x u ∧ x (leaf k o false) = x (leaf k o true) ∧
    x (leaf k o true) ≠ 0

lemma support_of_vec (v : Layer k → ℝ) (u : ℝ) (hv : v ≠ 0)
    (he : jac k o *ᵥ v = u • v) : Supported k o u :=
  ⟨liftVec o v, liftMode v u he, rfl, div_ne_zero (visible o v u hv he) (size_pos o 0).ne'⟩

lemma support_ev (k : ℕ) (o : Bool) (j : Layer k) : Supported k o (ev k o j) := by
  apply support_of_vec ⇑((herm k o).eigenvectorBasis j) _ _ ((herm k o).mulVec_eigenvectorBasis j)
  intro h
  apply (herm k o).eigenvectorBasis.orthonormal.ne_zero j
  exact PiLp.ext (fun i => congrFun h i)

lemma support_two (k : ℕ) (o : Bool) : Supported k o 2 := by
  refine support_of_vec _ _ ?_ (ground k o)
  intro h
  exact inv_ne_zero (c_pos o (0 : Layer k)).ne' (congrFun h 0)

lemma exact_phases (h : PST k o) :
    ∃ t : ℝ, ∀ u : ℝ, Supported k o u → phase t u = -1 := by
  obtain ⟨t,z,_,w⟩ := h
  have f := w (diff k o)
  rw [evalMode (diffMode k o)] at f
  simp [phase, diff_leaf] at f
  have hz : z = -1 := by linear_combination f
  refine ⟨t, fun u hu => ?_⟩
  obtain ⟨x,hx,e,n⟩ := hu
  have a := w x
  rw [evalMode hx, e, hz] at a
  exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr n) a

lemma limit_phases (h : PGST k o) :
    ∃ t : ℕ → ℝ, ∀ u : ℝ, Supported k o u →
      Tendsto (fun r => phase (t r) u) atTop (𝓝 (-1)) := by
  obtain ⟨t,z,_,w⟩ := h
  have f := w (diff k o)
  have g (r : ℕ) :
      walk (t r) (diff k o) (leaf k o false) - z r * diff k o (leaf k o true)
      = 1 + z r := by
    rw [evalMode (diffMode k o)]
    simp [phase, diff_leaf]
  simp only [g] at f
  have hz : Tendsto z atTop (𝓝 (-1)) := by
    simpa using f.sub (tendsto_const_nhds (x := (1 : ℂ)))
  refine ⟨t, fun u hu => ?_⟩
  obtain ⟨x,hx,e,n⟩ := hu
  have a := w x
  simp only [evalMode hx, e, ← sub_mul] at a
  have hn := Complex.ofReal_ne_zero.mpr n
  have b := (a.div_const (x (leaf k o true) : ℂ)).add hz
  simpa [mul_div_cancel_right₀ _ hn] using b

def count (k : ℕ) (o : Bool) : ℕ := 2 * (k+1) + if o then 1 else 0

theorem obstruct (hn : count k o % 4 ≠ 0) : ¬PGST k o := by
  intro h
  obtain ⟨t,ht⟩ := limit_phases h
  have a := fun j => ht _ (support_ev k o j)
  cases o with
  | true =>
    exact odd_obstruction _ t (firstMoment k true) a (ht 2 (support_two _ _))
  | false =>
    simp [count] at hn
    exact even_obstruction _ t (firstMoment k false) (by omega) a

theorem impossible (k : ℕ) (o : Bool) : ¬PST k o := by
  intro h
  by_cases hn : count k o % 4 ≠ 0
  · exact obstruct hn (weaker h)
  obtain ⟨t,ht⟩ := exact_phases h
  cases o with
  | true => simp [count] at hn; omega
  | false =>
    simp [count] at hn
    exact square_obstruction _ t (secondMoment k) (by omega)
      (fun j => ht _ (support_ev _ _ j)) (ht _ (support_two _ _))

def arms (n : ℕ) := n / 2 - 1
def oddCycle (n : ℕ) := decide (n % 2 = 1)

lemma count_eq (n : ℕ) (hn : 3 ≤ n) : count (arms n) (oddCycle n) = n := by
  simp [count, arms, oddCycle]
  split <;> omega

theorem noPST (n : ℕ) (_hn : 3 ≤ n) : ¬PST (arms n) (oddCycle n) :=
  impossible _ _

theorem noPGST (n : ℕ) (hn : 3 ≤ n) (h4 : n % 4 ≠ 0) :
    ¬PGST (arms n) (oddCycle n) := by
  apply obstruct
  rwa [count_eq n hn]

theorem oddPrime (n : ℕ) (hp : Nat.Prime n) (ho : n % 2 = 1) :
    ¬PGST (arms n) (oddCycle n) := by
  have := hp.two_le
  exact noPGST n (by omega) (by omega)

#print axioms noPST
#print axioms noPGST
#print axioms oddPrime
end TwoLeaves
end
