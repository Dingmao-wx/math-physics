import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
 
/-! # Uniform quantum transfer on an odd path with three defects
Here r is the inverse end potential and D is the scaled detuning.
The Hamiltonian in path has the scalar energy r⁻¹ + r subtracted.
-/
noncomputable section

/-! ## Finite real symmetric generators and complex evolution -/
section

open Complex Finset
open scoped ComplexConjugate
namespace Spin
variable {N : ℕ}
abbrev Vec (N : ℕ) := Fin N → ℂ

def gen (h : Fin N → Fin N → ℝ) : Vec N →L[ℝ] Vec N :=
  ContinuousLinearMap.pi fun j =>
    ∑ k : Fin N, (-I * (h j k : ℂ)) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k)

theorem row (h : Fin N → Fin N → ℝ) (v : Vec N) (j : Fin N) :
    gen h v j = ∑ k, -I * (h j k : ℂ) * v k := by
  simp [gen, ContinuousLinearMap.sum_apply]

def walk (h : Fin N → Fin N → ℝ) (v : Vec N) (t : ℝ) : Vec N :=
  NormedSpace.exp ℝ (t • gen h) v

@[simp] theorem walk_zero (h : Fin N → Fin N → ℝ) (v : Vec N) :
    walk h v 0 = v := by
  unfold walk
  have hx : (0 : ℝ) • gen h = 0 := by
    ext j k
    simp
  rw [hx, NormedSpace.exp_zero]
  all_goals rfl

theorem walk_deriv (h : Fin N → Fin N → ℝ) (v : Vec N) (t : ℝ) :
    HasDerivAt (walk h v) (gen h (walk h v t)) t := by
  simpa only [map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' (gen h) t).clm_apply (hasDerivAt_const t v)

theorem walk_gen (h : Fin N → Fin N → ℝ) (v : Vec N) (t : ℝ) :
    gen h (walk h v t) = walk h (gen h v) t := by
  have hd := (hasDerivAt_exp_smul_const (gen h) t).clm_apply (hasDerivAt_const t v)
  simpa only [map_zero, add_zero] using (walk_deriv h v t).unique hd

theorem skew (h : Fin N → Fin N → ℝ) (hs : ∀ j k, h j k = h k j) (v : Vec N) :
    ∑ j, (conj (gen h v j) * v j + conj (v j) * gen h v j) = 0 := by
  simp only [row, map_sum, sum_mul, mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun j k => conj (-I * (h j k : ℂ) * v k) * v j), ← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro k _
  rw [hs k j]
  simp only [map_mul, map_neg, conj_I, conj_ofReal]
  ring

theorem mass (h : Fin N → Fin N → ℝ) (hs : ∀ j k, h j k = h k j)
    (v : Vec N) (t : ℝ) :
    ∑ j, ‖walk h v t j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  let F := fun s => ∑ j, conj (walk h v s j) * walk h v s j
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    rw [← skew h hs (walk h v s)]
    apply HasDerivAt.sum
    intro j _
    have hj := hasDerivAt_pi.mp (walk_deriv h v s) j
    exact ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s hj).mul hj
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  apply Complex.ofReal_injective
  simpa [F, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] using he

theorem coord (h : Fin N → Fin N → ℝ) (hs : ∀ j k, h j k = h k j)
    (v : Vec N) (t : ℝ) (j : Fin N) :
    ‖walk h v t j‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 := by
  rw [← mass h hs v t]
  exact single_le_sum (f := fun k => ‖walk h v t k‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
end Spin



end

/-! ## Shifted adjacency path, initial data and leakage -/
section
open Complex Finset
namespace Spin

abbrev Size (n : ℕ) := 2*n+3
variable {n : ℕ} {r D : ℝ}
def diag (n : ℕ) (r D : ℝ) (i : ℕ) : ℝ :=
  if i = 0 ∨ i = 2*n+2 then -r else
  if i = n+1 then D*r^n - 2*r else -(r⁻¹+r)

def path (n : ℕ) (r D : ℝ) (i j : Fin (Size n)) : ℝ :=
  (if i = j then diag n r D i else 0) +
  (if j.val+1 = i.val then 1 else 0) + (if i.val+1 = j.val then 1 else 0)

theorem symmPath (i j : Fin (Size n)) : path n r D i j = path n r D j i := by
  by_cases e : i = j
  · rw [e]
  simp [path,e,Ne.symm e,add_comm]

def start (n : ℕ) : Vec (Size n) := fun j => if j = 0 then 1 else 0

def getV {N : ℕ} (v : Vec N) (i : ℕ) : ℂ :=
  if hi : i < N then v ⟨i,hi⟩ else 0

def ψ (n : ℕ) (r D : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  getV (walk (path n r D) (start n) t) i

theorem path_row (v : Vec (Size n)) (i : ℕ) (hi : i < Size n) :
    gen (path n r D) v ⟨i,hi⟩ =
    -I * ((diag n r D i : ℂ) * getV v i +
      (if i=0 then 0 else getV v (i-1)) + getV v (i+1)) := by
  have left : (∑ j : Fin (Size n), if j.val+1=i then v j else 0) =
      (if i=0 then 0 else getV v (i-1)) := by
    split
    · next h => simp [h]
    · next h =>
        have h' : i-1 < Size n := by omega
        have he (j : Fin (Size n)) : j.val+1=i ↔ j = ⟨i-1,h'⟩ := by
          rw [Fin.ext_iff]; simp only; omega
        simp [he,getV,h']
  have right : (∑ j : Fin (Size n), if i+1=j.val then v j else 0) = getV v (i+1) := by
    by_cases h : i+1 < Size n
    · have he (j : Fin (Size n)) : i+1=j.val ↔ j = ⟨i+1,h⟩ := by
        rw [Fin.ext_iff]; simp only; omega
      simp [he,getV,h]
    · have he (j : Fin (Size n)) : i+1 ≠ j.val := by omega
      simp [he,getV,h]
  rw [row]
  simp only [mul_assoc, ← mul_sum, path, ofReal_add, apply_ite Complex.ofReal, ofReal_zero, ofReal_one,
    add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib, left, right]
  simp [getV,hi]

theorem init (i : ℕ) (hi : i < Size n) : ψ n r D i 0 = if i=0 then 1 else 0 := by
  simp [ψ,getV,hi,start,Fin.ext_iff]

theorem ode (i : ℕ) (hi : i < Size n) (t : ℝ) :
    HasDerivAt (ψ n r D i) (-I*((diag n r D i : ℂ)*ψ n r D i t +
      (if i=0 then 0 else ψ n r D (i-1) t) + ψ n r D (i+1) t)) t := by
  have h := hasDerivAt_pi.mp (walk_deriv (path n r D) (start n) t) ⟨i,hi⟩
  rw [path_row] at h
  unfold ψ
  simpa only [getV,dif_pos hi] using h

theorem energy (n : ℕ) (r D : ℝ) :
    ∑ j, ‖gen (path n r D) (start n) j‖ ^ 2 = 1+r^2 := by
  let one : Fin (Size n) := ⟨1, by unfold Size; omega⟩
  have key (j : Fin (Size n)) :
      ‖gen (path n r D) (start n) j‖ ^ 2 =
      (if j=0 then r^2 else 0) + (if j=one then (1:ℝ) else 0) := by
    rw [row]
    have h₁ : j.val = 1 ↔ j = one := by simp [one, Fin.ext_iff]
    by_cases hj : j = 0
    · subst j
      have hh : (0 : Fin (Size n)) ≠ one := by simp [one,Fin.ext_iff]
      simp [start,path,diag,hh,norm_mul]
    · simp [start,path,hj, h₁, norm_mul,eq_comm (a:=1) (b:=j.val)]

  simp_rw [key]
  simp [sum_add_distrib,add_comm]

theorem bounded (i : ℕ) (t : ℝ) : ‖ψ n r D i t‖ ≤ 1 := by
  unfold ψ getV
  split
  · next hi =>
      have h := coord (path n r D) symmPath (start n) t ⟨i,hi⟩
      simp [start,apply_ite norm,ite_pow] at h
      nlinarith
  · simp

theorem small (hr : 0 < r) (i : ℕ) (hi : 0 < i) (hi' : i < 2*n+2)
    (hm : i ≠ n+1) (t : ℝ) : ‖ψ n r D i t‖ ≤ 3*r := by
  have hin : i < Size n := by unfold Size; omega
  have h := coord (path n r D) symmPath (gen (path n r D) (start n)) t ⟨i,hin⟩
  rw [← walk_gen, energy, path_row] at h
  simp only [diag,hi.ne',hi'.ne,hm,false_or,if_false,ofReal_neg,neg_mul,
    norm_neg,norm_mul,norm_I,one_mul] at h
  let u := ψ n r D i t
  let v := ψ n r D (i-1) t
  let w := ψ n r D (i+1) t
  let a := r⁻¹+r
  have h₁ : ‖-((a:ℂ)*u)+v+w‖ ≤ 1+r^2 := by
    change ‖-((a:ℂ)*u)+v+w‖^2 ≤ 1+r^2 at h
    nlinarith [sq_nonneg (r^2)]
  have h₂ : ‖(a:ℂ)*u‖ ≤ 3+r^2 := by
    calc
      _ = ‖(v+w) - (-((a:ℂ)*u)+v+w)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith [norm_add_le v w,show ‖v‖ ≤ 1 from bounded _ _,show ‖w‖ ≤ 1 from bounded _ _]
  have ha : 0 < a := by unfold a; positivity
  rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos ha] at h₂
  have he : a*r = 1+r^2 := by unfold a; rw [add_mul,inv_mul_cancel₀ hr.ne']; ring
  apply le_of_mul_le_mul_left _ ha
  change a*‖u‖ ≤ _
  nlinarith [sq_nonneg r]
end Spin
end

/-! ## Geometric tails along each arm -/
section
open Complex
namespace Spin
abbrev Line := ℕ → ℝ → ℂ
variable {n : ℕ} {r D : ℝ} {F : Line}

structure Arm (n : ℕ) (r : ℝ) (F : Line) : Prop where
  zero : ∀ j, j<n → F (j+1) 0 = 0
  tiny : ∀ j, j<n → ∀ t, ‖F (j+1) t‖ ≤ 3*r
  eqn : ∀ j, j<n → ∀ t, HasDerivAt (F (j+1))
    (-I*(F j t + F (j+2) t - ((r:ℂ)⁻¹+r)*F (j+1) t)) t

def rev (n : ℕ) (F : Line) : Line := fun j => F (n+1-j)

theorem Arm.revArm (h : Arm n r F) : Arm n r (rev n F) := by
  constructor
  · intro j hj
    unfold rev
    rw [show n+1-(j+1)=n-1-j+1 by omega]
    exact h.zero _ (by omega)
  · intro j hj
    unfold rev
    rw [show n+1-(j+1)=n-1-j+1 by omega]
    exact h.tiny _ (by omega)
  · intro j hj t
    unfold rev
    rw [show n+1-(j+1)=n-1-j+1 by omega, show n+1-j=n-1-j+2 by omega,
      show n+1-(j+2)=n-1-j by omega, add_comm (F _ t)]
    exact h.eqn _ (by omega) t

def tail (r : ℝ) (F : Line) : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | k+1 => fun t => tail r F k t + (r:ℂ)^(k+1)*F (k+1) t

theorem Arm.prev (h : Arm (n+1) r F) : Arm n r F :=
  ⟨fun j hj => h.zero j (by omega),fun j hj => h.tiny j (by omega),
    fun j hj => h.eqn j (by omega)⟩

theorem Arm.tail0 (h : Arm n r F) : tail r F n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tail,ih h.prev,h.zero n (by omega)]

theorem Arm.bound (h : Arm n r F) (hr : 0<r) (hr' : r≤1/2) (t : ℝ) :
    ‖tail r F n t‖ ≤ 6*r^2 := by
  suffices ‖tail r F n t‖ ≤ 6*r^2*(1-r^n) by
    nlinarith [show 0 ≤ r^2*r^n by positivity]
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have ht := mul_le_mul_of_nonneg_left (h.tiny n (by omega) t) (show 0≤r^(n+1) by positivity)
    rw [pow_succ] at ht ⊢
    nlinarith only [ih h.prev,ht,mul_nonneg (show 0≤r^2*r^n by positivity)
      (show 0≤1-2*r by linarith)]

theorem Arm.dt (h : Arm n r F) (hr : 0<r) (t : ℝ) :
    HasDerivAt (tail r F n) (-I*((r:ℂ)*F 0 t-F 1 t+
      (r:ℂ)^n*(F (n+1) t-r*F n t))) t := by
  induction n with
  | zero =>
    apply (hasDerivAt_const t (0:ℂ)).congr_deriv
    simp
  | succ n ih =>
    apply ((ih h.prev).add ((h.eqn n (by omega) t).const_mul ((r:ℂ)^(n+1)))).congr_deriv
    have hh : (r:ℂ) * (r:ℂ)⁻¹ = 1 := mul_inv_cancel₀ (ofReal_ne_zero.mpr hr.ne')
    rw [pow_succ]
    linear_combination (I*(r:ℂ)^n*F (n+1) t)*hh

def right (n : ℕ) (r D : ℝ) : Line := fun j => ψ n r D (2*n+2-j)

theorem middle (hr : 0 < r) (i : ℕ) (hi : 0 < i) (he : i < 2*n+2)
    (hm : i ≠ n+1) :
    ψ n r D i 0 = 0 ∧ (∀ t, ‖ψ n r D i t‖ ≤ 3*r) ∧
    ∀ t, HasDerivAt (ψ n r D i) (-I*(ψ n r D (i-1) t + ψ n r D (i+1) t -
      ((r:ℂ)⁻¹+r)*ψ n r D i t)) t := by
  have hh : i < Size n := by unfold Size; omega
  refine ⟨by rw [init i hh,if_neg hi.ne'],small hr i hi he hm,?_⟩
  intro t
  apply (ode (n:=n) (r:=r) (D:=D) i hh t).congr_deriv
  simp [diag,hi.ne',he.ne,hm]
  ring

theorem firstArm (hr : 0 < r) : Arm n r (ψ n r D) := by
  have h := fun j (hj : j<n) => middle (D:=D) (n:=n) hr (j+1)
    (by omega) (by omega) (by omega)
  exact ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1,fun j hj => (h j hj).2.2⟩

theorem lastArm (hr : 0 < r) : Arm n r (right n r D) := by
  have h := fun j (hj : j<n) => middle (D:=D) (n:=n) hr (2*n+2-(j+1))
    (by omega) (by omega) (by omega)
  refine ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2.1,?_⟩
  intro j hj t
  unfold right
  rw [add_comm (ψ _ _ _ _ t),← show 2*n+2-(j+1)-1=2*n+2-(j+2) by omega,
    ← show 2*n+2-(j+1)+1=2*n+2-j by omega]
  exact (h j hj).2.2 t
end Spin
end

/-! ## Effective equations, amplitude, probability and readout -/
section
open Complex
namespace Spin
abbrev Signal := ℝ → ℂ

def Near (g E : ℝ) (X Y : Signal) : Prop :=
  ∃ U e : Signal, U 0 = X 0 ∧ (∀ t, ‖U t-X t‖ ≤ E) ∧ (∀ t, ‖e t‖ ≤ E) ∧
    ∀ t, HasDerivAt U (-I*(g:ℂ)*(Y t+e t)) t

variable {g E B : ℝ} {X Y V W : Signal}

theorem Near.add (h : Near g E X Y) (k : Near g B V W) :
    Near g (E+B) (fun t => X t + V t) (fun t => Y t + W t) := by
  obtain ⟨U,e,hi,hu,he,hd⟩ := h
  obtain ⟨T,f,hj,ht,hf,hg⟩ := k
  refine ⟨fun t => U t+T t,fun t => e t+f t, by simp [hi,hj],?_,?_,?_⟩
  · intro t
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hu t) (ht t))
  · intro t
    exact (norm_add_le _ _).trans (add_le_add (he t) (hf t))
  · intro t
    apply ((hd t).add (hg t)).congr_deriv
    ring

theorem Near.scale (h : Near g E X Y) (z : ℝ) :
    Near g (|z| *E) (fun t => (z:ℂ)*X t) (fun t => (z:ℂ)*Y t) := by
  obtain ⟨U,e,hi,hu,he,hd⟩ := h
  refine ⟨fun t => z*U t,fun t => z*e t,by simp [hi],?_,?_,?_⟩
  · intro t
    rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hu t) (abs_nonneg _)
  · intro t
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he t) (abs_nonneg _)
  · intro t
    apply ((hd t).const_mul (z:ℂ)).congr_deriv
    ring

variable {n : ℕ} {r D : ℝ} {F : Line}

theorem armNear (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) (ha : Arm n r F)
    (hd : ∀ t, HasDerivAt (F 0) (-I*(F 1 t-r*F 0 t)) t) :
    Near (r^n) (6*r^2) (F 0) (F (n+1)) := by
  refine ⟨fun t => F 0 t + tail r F n t,fun t => -(r:ℂ)*F n t,
    by simp [ha.tail0],?_,?_,?_⟩
  · intro t
    simpa using ha.bound hr hr' t
  · intro t
    have hh := ha.tiny (n-1) (by omega) t
    rw [Nat.sub_add_cancel hn] at hh
    rw [norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith [mul_le_mul_of_nonneg_left hh hr.le]
  · intro t
    apply ((hd t).add (ha.dt hr t)).congr_deriv
    push_cast
    ring

abbrev L (n : ℕ) (r D : ℝ) := ψ n r D 0
abbrev R (n : ℕ) (r D : ℝ) := ψ n r D (2*n+2)
abbrev C (n : ℕ) (r D : ℝ) := ψ n r D (n+1)

theorem nearL (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) :
    Near (r^n) (6*r^2) (L n r D) (C n r D) := by
  apply armNear hn hr hr' (firstArm hr)
  intro t
  apply (ode (r:=r) (D:=D) 0 (show 0 < Size n by unfold Size; omega) t).congr_deriv
  simp [diag]; ring

theorem nearR (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) :
    Near (r^n) (6*r^2) (R n r D) (C n r D) := by
  have he : C n r D = right n r D (n+1) := by
    unfold C right
    rw [show 2*n+2-(n+1)=n+1 by omega]
  rw [he]
  apply armNear hn hr hr' (lastArm hr)
  intro t
  unfold right
  rw [Nat.sub_zero]
  apply (ode (r:=r) (D:=D) (2*n+2) (show 2*n+2 < Size n by unfold Size; omega) t).congr_deriv
  have hv : ψ n r D (2*n+2+1) t = 0 := by simp [ψ,getV,Size]
  simp [diag,hv]; ring

theorem nearC (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) :
    Near (r^n) (12*r^2) (C n r D)
    (fun t => L n r D t + R n r D t + D*C n r D t) := by
  let F := ψ n r D
  let G := right n r D
  have ha : Arm n r F := firstArm hr
  have hb : Arm n r G := lastArm hr
  have hx := ha.revArm
  have hy := hb.revArm
  refine ⟨fun t => C n r D t + (tail r (rev n F) n t + tail r (rev n G) n t),
    fun t => -(r:ℂ)*(F 1 t + G 1 t), by simp [hx.tail0,hy.tail0],?_,?_,?_⟩
  · intro t
    rw [add_sub_cancel_left]
    apply (norm_add_le _ _).trans
    linarith [hx.bound hr hr' t,hy.bound hr hr' t]
  · intro t
    rw [norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have hv : ‖F 1 t + G 1 t‖ ≤ 3*r+3*r :=
      (norm_add_le _ _).trans (add_le_add (ha.tiny 0 hn t) (hb.tiny 0 hn t))
    nlinarith [mul_le_mul_of_nonneg_left hv hr.le]
  · intro t
    have hd := ode (r:=r) (D:=D) (n+1) (show n+1 < Size n by unfold Size; omega) t
    apply (hd.add ((hx.dt hr t).add (hy.dt hr t))).congr_deriv
    simp only [rev,F,G,right,C,L,R,diag,show n+1 ≠ 0 by omega,
      show n+1 ≠ 2*n+2 by omega,false_or,if_false,if_true,Nat.sub_zero,
      Nat.add_sub_cancel,Nat.sub_self,show n+1-n=1 by omega,
      show 2*n+2-(n+1)=n+1 by omega,show 2*n+2-n=n+1+1 by omega]
    push_cast
    ring
end Spin
open Complex
namespace Spin

def phase (x : ℝ) := Complex.exp ((x:ℂ)*I)
@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase,Complex.norm_exp]
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem dphase (a t : ℝ) :
    HasDerivAt (fun s : ℝ => phase (a*s)) (phase (a*t)*((a:ℂ)*I)) t := by
  simpa [phase] using (((((hasDerivAt_id' t).const_mul a).ofReal_comp).mul_const I).cexp)

theorem cancel_phase (a : ℝ) : phase a * phase (-a) = 1 := by
  simp [phase,← Complex.exp_add]

variable {g E z t : ℝ} {X : Signal}
theorem near_mode (hg : 0 ≤ g) (ht : 0 ≤ t) (hi : X 0 = 1)
    (h : Near g E X (fun s => (z:ℂ) * X s)) :
    ‖X t - phase (-(z*(g*t)))‖ ≤ E+g*(|z| *E+E)*t := by
  obtain ⟨U,e,hu,hx,he,hd⟩ := h
  let f := fun s => phase (z*g*s)*U s
  let df := fun s => phase (z*g*s)*I*g*(z*(U s-X s)-e s)
  have hdf (s : ℝ) : HasDerivAt f (df s) s := by
    apply ((dphase (z*g) s).mul (hd s)).congr_deriv
    unfold df
    push_cast
    ring
  have bd (s : ℝ) : ‖df s‖ ≤ g*(|z| *E+E) := by
    unfold df
    rw [norm_mul,norm_mul,norm_mul,norm_phase,norm_I,one_mul,one_mul,
      norm_real,Real.norm_eq_abs,abs_of_nonneg hg]
    apply mul_le_mul_of_nonneg_left _ hg
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx s) (abs_nonneg _)) (he s)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=t) (fun s _ => (hdf s).hasDerivWithinAt)
    (fun s _ => bd s) t (Set.right_mem_Icc.mpr ht)
  have h0 : f 0 = 1 := by simp [f,hu,hi]
  rw [h0,sub_zero] at hmv
  rw [← mul_assoc z g t]
  apply (norm_sub_le_norm_sub_add_norm_sub (X t) (U t) _).trans
  rw [norm_sub_rev (X t)]
  apply add_le_add (hx t)
  rw [← one_mul ‖U t - _‖,← norm_phase (z*g*t),← norm_mul,mul_sub,cancel_phase]
  exact hmv

variable {n : ℕ} {r D : ℝ}

def mode (n : ℕ) (r D b z : ℝ) (s : ℝ) :=
  L n r D s + (b:ℂ)*R n r D s + (z:ℂ)*C n r D s

theorem mode_bound (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t)
    (b z : ℝ) (hb : |b|=1) (hz : z*b=z) (hq : 1+b+z*D=z^2) :
    ‖mode n r D b z t - phase (-(z*(r^n*t)))‖ ≤
      24*(1+r^n*t)*(1+z^2)*r^2 := by
  have h := ((nearL (D:=D) hn hr hr').add ((nearR (D:=D) hn hr hr').scale b)).add
    ((nearC (D:=D) hn hr hr').scale z)
  have hz' : (z:ℂ)*b=z := by exact_mod_cast hz
  have hq' : 1+(b:ℂ)+(z:ℂ)*D=(z:ℂ)^2 := by exact_mod_cast hq
  have he : (fun s => C n r D s + (b:ℂ)*C n r D s +
      (z:ℂ)*(L n r D s + R n r D s + D*C n r D s)) =
      (fun s => (z:ℂ)*mode n r D b z s) := by
    funext s
    unfold mode
    linear_combination C n r D s * hq' - R n r D s * hz'
  rw [he,hb] at h
  have hi : mode n r D b z 0 = 1 := by
    unfold mode L R C
    rw [init 0 (by unfold Size; omega),init (2*n+2) (by unfold Size; omega),
      init (n+1) (by unfold Size; omega)]
    simp
  apply (near_mode (show 0≤r^n by positivity) ht hi h).trans
  have hh : 0 ≤ 2*(1+z^2)-(1+|z|)^2 := by
    nlinarith [sq_nonneg (1-|z|),sq_abs z]
  have ha := mul_nonneg hh (show 0≤12*(1+r^n*t)*r^2 by positivity)
  have hc := mul_nonneg (show 0≤|z| *(1+|z|) by positivity) (show 0≤12*r^2 by positivity)
  nlinarith only [ha,hc]
end Spin
open Complex
namespace Spin
variable {n : ℕ} {r D a b t : ℝ}

def blend (u v : ℝ) (x y z : ℂ) : ℂ :=
  ((u:ℂ)*x + (v:ℂ)*y-z)/2

theorem blend_norm (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (x y z : ℂ) :
    ‖blend u v x y z‖ ≤ (u*‖x‖+v*‖y‖+‖z‖)/2 := by
  unfold blend
  rw [norm_div,Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ le_rfl
  exact (norm_add_le _ _).trans (by
    rw [norm_mul,norm_mul,norm_real,norm_real, Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hu,abs_of_nonneg hv])

theorem combine (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t)
    (ha : 2+a*D=a^2) (hb : 2+b*D=b^2)
    (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (hs : u+v=1) (hm : u*a+v*b=0) :
    ‖R n r D t - blend u v (phase (-(a*(r^n*t)))) (phase (-(b*(r^n*t)))) 1‖ ≤
      48*(1+r^n*t)*r^2 := by
  have m := mode_bound (D:=D) hn hr hr' ht
  have ma := m 1 a (by simp) (by ring) (by linarith)
  have mb := m 1 b (by simp) (by ring) (by linarith)
  have mc := m (-1) 0 (by simp) (by ring) (by ring)
  rw [zero_mul,neg_zero,phase_zero] at mc
  have hs' : (u:ℂ)+v=1 := by exact_mod_cast hs
  have hm' : (u:ℂ)*a+(v:ℂ)*b=0 := by exact_mod_cast hm
  have ms : u*a^2+v*b^2=2 := by
    rw [← ha,← hb]
    linear_combination 2*hs + D*hm
  have he : blend u v (mode n r D 1 a t) (mode n r D 1 b t) (mode n r D (-1) 0 t) =
      R n r D t := by
    unfold blend mode
    push_cast
    linear_combination (L n r D t + R n r D t)/2 * hs' + C n r D t/2 * hm'
  rw [← he]
  rw [show ∀ x y z i j k : ℂ, blend u v x y z - blend u v i j k =
      blend u v (x-i) (y-j) (z-k) from by intros; unfold blend; ring]
  apply (blend_norm u v hu hv _ _ _).trans
  apply (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ma hu)
      (mul_le_mul_of_nonneg_left mb hv)) mc) (by norm_num : (0:ℝ)≤2)).trans
  apply le_of_eq
  linear_combination 12*(1+r^n*t)*r^2 * hs + 12*(1+r^n*t)*r^2 * ms

def hi (D : ℝ) := (D + Real.sqrt (D^2+8))/2
def lo (D : ℝ) := (D - Real.sqrt (D^2+8))/2
def weight (D : ℝ) := -lo D/(hi D-lo D)

def profile (D s : ℝ) : ℂ :=
  blend (weight D) (1-weight D) (phase (-(hi D*s))) (phase (-(lo D*s))) 1

theorem roots (D : ℝ) :
    2+hi D*D=hi D^2 ∧ 2+lo D*D=lo D^2 ∧
    0 ≤ weight D ∧ 0 ≤ 1-weight D ∧ weight D*hi D+(1-weight D)*lo D=0 := by
  have he := Real.sq_sqrt (show 0 ≤ D^2+8 by positivity)
  have hn := Real.sqrt_nonneg (D^2+8)
  have hh : 0 < hi D := by unfold hi; nlinarith
  have hl : lo D < 0 := by unfold lo; nlinarith
  have hd := sub_pos.mpr (hl.trans hh)
  refine ⟨by unfold hi; nlinarith,by unfold lo; nlinarith,
    div_nonneg (by linarith) hd.le,?_,?_⟩
  · unfold weight
    exact sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))
  · unfold weight
    field_simp
    ring

theorem transfer (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t) (D : ℝ) :
    ‖R n r D t - profile D (r^n*t)‖ ≤ 48*(1+r^n*t)*r^2 := by
  obtain ⟨ha,hb,hu,hv,hm⟩ := roots D
  exact combine hn hr hr' ht ha hb _ _ hu hv (by ring) hm

theorem probability (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) (ht : 0≤t) (D : ℝ) :
    |‖R n r D t‖^2 - ‖profile D (r^n*t)‖^2| ≤ 96*(1+r^n*t)*r^2 := by
  obtain ⟨_,_,hu,hv,_⟩ := roots D
  have hp : ‖profile D (r^n*t)‖ ≤ 1 := by
    apply (blend_norm _ _ hu hv _ _ _).trans
    simp only [norm_phase,norm_one]
    linarith
  rw [sq_sub_sq,abs_mul,mul_comm |‖R n r D t‖ + ‖profile D (r^n*t)‖|,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul ((abs_norm_sub_norm_le _ _).trans (transfer hn hr hr' ht D))
    (show ‖R n r D t‖ + ‖profile D (r^n*t)‖ ≤ 2 by
      linarith [show ‖R n r D t‖ ≤ 1 from bounded _ _])
    (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end Spin
open Filter Topology
open scoped Real
namespace Spin
variable {n : ℕ} {r s : ℝ}

def peak : ℝ := π / Real.sqrt 2

theorem peak_pos : 0 < peak := by unfold peak; positivity

theorem at_peak : profile 0 peak = -1 := by
  have hs : Real.sqrt (0^2+8) = 2*Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (0:ℝ)^2+8 by norm_num),
      Real.sq_sqrt (show (0:ℝ)≤2 by norm_num), Real.sqrt_nonneg ((0:ℝ)^2+8),
      Real.sqrt_nonneg 2]
  have ha : hi 0 * peak = π := by
    unfold hi peak
    rw [hs]
    field_simp

  have hb : lo 0 * peak = -π := by
    unfold lo peak
    rw [hs]
    field_simp
    ring
  have hp : phase π = -1 := Complex.exp_pi_mul_I
  have hm := cancel_phase π
  rw [hp,neg_one_mul,neg_eq_iff_eq_neg] at hm
  unfold profile blend
  rw [ha,hb,neg_neg,hp,hm]
  push_cast
  ring

theorem readout (hn : 0<n) (hr : 0<r) (hr' : r≤1/2) :
    |‖R n r 0 (peak/r^n)‖^2 - 1| ≤ 96*(1+peak)*r^2 := by
  have ht := div_nonneg peak_pos.le (pow_nonneg hr.le n)
  have h := probability hn hr hr' ht 0
  rw [mul_div_cancel₀ _ (pow_ne_zero n hr.ne'),at_peak,norm_neg,norm_one,one_pow] at h
  exact h

theorem limit (hn : 0<n) (hs : 0≤s) (D : ℝ) :
    Tendsto (fun x : ℝ => ‖R n x D (s/x^n)‖^2) (𝓝[>] 0) (𝓝 (‖profile D s‖^2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun x : ℝ => 96*(1+s)*x^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 96*(1+s))).mul
      ((tendsto_nhdsWithin_of_tendsto_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0) tendsto_id).pow 2))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with x hx hx'
  change 0 < x at hx
  change x < 1/2 at hx'
  have p := probability hn hx hx'.le (div_nonneg hs (pow_nonneg hx.le n)) D
  rw [mul_div_cancel₀ _ (pow_ne_zero n hx.ne')] at p
  exact (Real.norm_eq_abs _).le.trans p
end Spin
#print axioms Spin.transfer
#print axioms Spin.probability
#print axioms Spin.readout
#print axioms Spin.limit
end

/-! ## Fastest limiting time and detuning tolerance -/
section
open Complex
open scoped Real
namespace Spin

theorem chord (x : ℝ) : ‖phase x - 1‖ ≤ 2 - (1+Real.cos x)/2 := by
  have h : ‖phase x - 1‖^2 = 2 - 2*Real.cos x := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm_phase,
      Complex.normSq_one,map_one,mul_one,phase,Complex.exp_ofReal_mul_I_re]
    ring
  nlinarith [sq_nonneg (‖phase x - 1‖-2)]

theorem gap (u v x y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1) :
    ‖blend u v (phase x) (phase y) 1‖ ≤
    1 - (u*(1+Real.cos x)+v*(1+Real.cos y))/4 := by
  have hs' : (u:ℂ)+v=1 := by exact_mod_cast hs
  have he : blend u v (phase x) (phase y) 1 =
      ((u:ℂ)*(phase x-1)+(v:ℂ)*(phase y-1))/2 := by
    unfold blend
    linear_combination hs'/2
  rw [he,norm_div,Complex.norm_ofNat]
  apply div_le_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hu,abs_of_nonneg hv]
  linarith [mul_le_mul_of_nonneg_left (chord x) hu,
    mul_le_mul_of_nonneg_left (chord y) hv]

theorem branches (D : ℝ) :
    0 < hi D ∧ lo D < 0 ∧ hi D+lo D = D ∧ hi D*lo D = -2 := by
  have he := Real.sq_sqrt (show 0 ≤ D^2+8 by positivity)
  have hn := Real.sqrt_nonneg (D^2+8)
  unfold hi lo
  refine ⟨by nlinarith,by nlinarith,by ring,by nlinarith⟩

theorem smaller (D s : ℝ) :
    ∃ x : ℝ, 0<x ∧ x^2+|D| * x=2 ∧
      ‖profile D s‖ ≤ 1-(1+Real.cos (x*s))/8 := by
  obtain ⟨ha,hb,hs,_⟩ := branches D
  obtain ⟨h₁,h₂,hu,hv,_⟩ := roots D
  have hd := sub_pos.mpr (hb.trans ha)
  have h := gap _ _ (-(hi D*s)) (-(lo D*s)) hu hv (by ring)
  rw [Real.cos_neg,Real.cos_neg] at h
  rcases le_total D 0 with hl|hr
  · refine ⟨hi D,ha,?_,?_⟩
    · rw [abs_of_nonpos hl]; nlinarith
    · have hhalf : 1/2 ≤ weight D := by
        unfold weight
        apply (le_div_iff₀ hd).mpr
        linarith
      apply h.trans
      linarith [mul_nonneg hv (show 0≤1+Real.cos (lo D*s) by linarith [Real.neg_one_le_cos (lo D*s)]),
        mul_le_mul_of_nonneg_right hhalf (show 0≤1+Real.cos (hi D*s) by linarith [Real.neg_one_le_cos (hi D*s)])]
  · refine ⟨-lo D,by linarith,?_,?_⟩
    · rw [abs_of_nonneg hr]; nlinarith
    · have hhalf : 1/2 ≤ 1-weight D := by
        have : weight D ≤ 1/2 := by
          unfold weight
          apply (div_le_iff₀ hd).mpr
          linarith
        linarith
      rw [neg_mul,Real.cos_neg]
      apply h.trans
      linarith [mul_nonneg hu (show 0≤1+Real.cos (hi D*s) by linarith [Real.neg_one_le_cos (hi D*s)]),
        mul_le_mul_of_nonneg_right hhalf (show 0≤1+Real.cos (lo D*s) by linarith [Real.neg_one_le_cos (lo D*s)])]

theorem detuning (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ (n : ℕ) (r D : ℝ), 0<n → 0<r → r≤1/2 → ε≤|D| →
      ‖R n r D (peak/r^n)‖ ≤ 1-c+48*(1+peak)*r^2 := by
  let y := hi (-ε)
  have hy : 0<y := (branches (-ε)).1
  have he : y^2+ε*y=2 := by
    unfold y
    nlinarith [(roots (-ε)).1]
  have hy' : y < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2,
      mul_pos hε hy]
  have hp : y*peak < π := by
    have hs := mul_lt_mul_of_pos_right hy' peak_pos
    rwa [show Real.sqrt 2*peak=π by unfold peak; field_simp] at hs
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_pos hy peak_pos).le le_rfl hp
  rw [Real.cos_pi] at hc
  refine ⟨(1+Real.cos (y*peak))/8,by linarith,?_⟩
  intro n r D hn hr hr' hd
  obtain ⟨x,hx,eq,hf⟩ := smaller D peak
  have hxy : x≤y := by
    by_contra! hu
    nlinarith [mul_le_mul_of_nonneg_right hd hx.le,mul_pos hε (sub_pos.mpr hu)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_pos hx peak_pos).le hp.le
    (mul_le_mul_of_nonneg_right hxy peak_pos.le)
  have ht := transfer hn hr hr' (div_nonneg peak_pos.le (pow_nonneg hr.le n)) D
  rw [mul_div_cancel₀ _ (pow_ne_zero n hr.ne')] at ht
  linarith [norm_sub_norm_le (R n r D (peak/r^n)) (profile D peak)]

theorem early (s : ℝ) (hs : 0≤s) (hs' : s < peak) :
    ∃ c : ℝ, 0<c ∧ ∀ (D u : ℝ), 0≤u → u≤s → ‖profile D u‖ ≤ 1-c := by
  have hp : Real.sqrt 2 * s < π := by
    have h := mul_lt_mul_of_pos_left hs' (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))
    rwa [show Real.sqrt 2*peak=π by unfold peak; field_simp] at h
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg (Real.sqrt_nonneg _) hs) le_rfl hp
  rw [Real.cos_pi] at hc
  refine ⟨(1+Real.cos (Real.sqrt 2*s))/8,by linarith,?_⟩
  intro D u hu hu'
  obtain ⟨x,hx,he,hf⟩ := smaller D u
  have hxy : x ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2,
      mul_nonneg (abs_nonneg D) hx.le]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hx.le hu) hp.le
    (mul_le_mul hxy hu' hu (Real.sqrt_nonneg _))
  linarith

open Filter Topology
theorem calibration {ι : Type*} {l : Filter ι} (n : ι → ℕ) (r D : ι → ℝ)
    (hn : ∀ i, 0 < n i) (hr : ∀ i, 0 < r i)
    (hr₀ : Tendsto r l (𝓝 0)) (hd : Tendsto D l (𝓝 0)) :
    Tendsto (fun i => ‖R (n i) (r i) (D i) (peak/r i^n i)‖^2) l (𝓝 1) := by
  have a : Continuous hi := by unfold hi; fun_prop
  have b : Continuous lo := by unfold lo; fun_prop
  have w : Continuous weight := by
    apply Continuous.div b.neg (a.sub b)
    intro x
    obtain ⟨hx,hy,_⟩ := branches x
    exact (sub_pos.mpr (hy.trans hx)).ne'
  have hph : Continuous phase := by unfold phase; fun_prop
  have hc : Continuous (fun x => ‖profile x peak‖^2) := by
    unfold profile blend
    fun_prop
  have hp := (hc.tendsto 0).comp hd
  rw [at_peak,norm_neg,norm_one,one_pow] at hp
  have hz : Tendsto (fun i => 96*(1+peak)*r i^2) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=96*(1+peak))).mul (hr₀.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => ‖profile (D i) peak‖^2-96*(1+peak)*r i^2) l (𝓝 1)
      from by simpa using hp.sub hz)
    (show Tendsto (fun i => ‖profile (D i) peak‖^2+96*(1+peak)*r i^2) l (𝓝 1)
      from by simpa using hp.add hz)
  all_goals
    filter_upwards [hr₀.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i hi
    have hm := probability (hn i) (hr i) (le_of_lt hi)
      (div_nonneg peak_pos.le (pow_nonneg (hr i).le (n i))) (D i)
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (hr i).ne'),abs_le] at hm
    linarith
end Spin
#print axioms Spin.detuning
#print axioms Spin.early
#print axioms Spin.calibration
end
end
