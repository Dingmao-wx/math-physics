import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Abel
/- Four-site transfer. All sites are indexed from zero.
   The evolution uses +i. Complex conjugation gives the same probabilities for -i.
   The proof uses a Frechet derivative and a decomposition into a commuting
   term and a commutator. The last section contains the main statements. -/
noncomputable section
open NormedSpace Matrix
namespace Spin
abbrev M := Matrix (Fin 4) (Fin 4) ℂ
scoped instance : NormedRing M := Matrix.linftyOpNormedRing
scoped instance : NormedAlgebra ℝ M := Matrix.linftyOpNormedAlgebra
abbrev U : M → M := exp ℝ
def L (A : M) := fderiv ℝ U A
lemma smooth (A : M) : HasFDerivAt U (L A) A :=
  (exp_analytic (𝕂 := ℝ) A).differentiableAt.hasFDerivAt
lemma central (A C : M) (h : Commute A C) : L A C = U A * C := by
  have g := (hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id' (0 : ℝ)).smul_const C)
  have g' : HasDerivAt (fun t : ℝ => A + t • C) C 0 := by simpa using g
  have k := (smooth A).comp_hasDerivAt_of_eq (0 : ℝ) g' (by simp)
  have j := (hasDerivAt_exp_smul_const C (0 : ℝ)).const_mul (U A)
  simp only [zero_smul, exp_zero, one_mul] at j
  exact k.unique (j.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
    Matrix.exp_add_of_commute ℝ _ _ (h.smul_right t)))

lemma bracket (A X : M) : L A (X*A-A*X) = X*U A-U A*X := by
  let g (B : M) (t : ℝ) := U (t • X) * B * U (t • (-X))
  have dg (B : M) : HasDerivAt (g B) (X*B-B*X) 0 := by
    simpa [g, U, sub_eq_add_neg] using
      (((hasDerivAt_exp_smul_const X (0 : ℝ)).mul_const B).mul
        (hasDerivAt_exp_smul_const (-X) (0 : ℝ)))
  have k := (smooth A).comp_hasDerivAt_of_eq (0 : ℝ) (dg A) (by simp [g,U])
  apply k.unique
  apply (dg (U A)).congr_of_eventuallyEq
  filter_upwards with t
  simp only [Function.comp_apply, g, U, smul_neg, Matrix.exp_neg]
  exact Matrix.exp_conj ℝ _ _ (Matrix.isUnit_exp ℝ _)


open Complex
def H (b : ℝ) : M := !![0,1,0,0;1,0,b,0;0,b,0,1;0,0,1,0]
def J : M := !![0,0,0,1;0,0,1,0;0,1,0,0;1,0,0,0]
def D (x y z w : ℝ) : M :=
  diagonal ![((w-z)/2+x : ℂ), (w+z)/2+y, (w+z)/2-y, (w-z)/2-x]
def gen (t : ℝ) (B : M) : M := ((t:ℂ)*I) • B
def P (b t : ℝ) := U (gen t (H b))
def leak (V : M) := ‖V 0 0‖^2 + ‖V 1 0‖^2 + ‖V 2 0‖^2
lemma conserved (b t x y z w : ℝ) :
    let V := U (gen t (H b + D x y z w))
    leak V = 1 - ‖V 3 0‖^2 := by
  intro V
  have hh : (H b + D x y z w)ᴴ = H b + D x y z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H,D,conjTranspose_apply,diagonal_apply]
  have k : gen t (H b + D x y z w) ∈ skewAdjoint M := by
    change (gen t (H b + D x y z w))ᴴ = -_
    rw [gen,conjTranspose_smul,hh]
    simp [add_comm]
  have p : Vᴴ * V = 1 := (exp_mem_unitary_of_mem_skewAdjoint ℝ k).1
  have q := congrArg (fun B : M => (B 0 0).re) p
  simp only [mul_apply,Fin.sum_univ_four,conjTranspose_apply,star_def,add_re,
    mul_re,conj_re,conj_im,one_apply_eq,one_re] at q
  simp only [leak,Complex.sq_norm,Complex.normSq_apply]
  linarith
lemma entry (A : M) (i j : Fin 4) : ‖A i j‖ ≤ ‖A‖ := by
  change (‖A i j‖₊ : ℝ) ≤ (‖A‖₊ : ℝ)
  rw [Matrix.linfty_opNNNorm_def]
  exact_mod_cast (Finset.single_le_sum (f := fun k => ‖A i k‖₊)
    (fun _ _ => zero_le _) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun r => ∑ k, ‖A r k‖₊) (Finset.mem_univ i))
lemma small (A : M) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : M, ‖B‖ < δ → ‖U (A+B) - U A - L A B‖ ≤ η*‖B‖ := by
  have k := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (smooth A)).bound hη
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp k
  exact ⟨δ,hδ,fun B hb => h (by simpa using hb)⟩
end Spin
noncomputable section
namespace Spin
open Matrix Complex
def C (w a r : ℝ) : M :=
  !![w-a,0,r,0;0,w+a,0,r;r,0,w+a,0;0,r,0,w-a]
def X (x l m s : ℝ) : M :=
  !![0,s+x/2,0,l;-(s+x/2),0,m,0;0,-m,0,-s+x/2;-l,0,-(-s+x/2),0]
lemma comm (b w r : ℝ) : Commute (H b) (C w (b*r/2) r) := by
  change H b * _ = _ * H b
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,C,mul_apply,Fin.sum_univ_four] <;> ring

def r (b z : ℝ) := b*z/(b^2+4)
def a (b x y : ℝ) := (b-1/b)*x-y/b
def K (b x y z : ℝ) := X x (-a b x y/2) ((x+y)/(2*b)) (-z/(b^2+4))
def G (b z w : ℝ) := C (w/2) (b*r b z/2) (r b z)
set_option maxHeartbeats 1500000 in
lemma splitD (b x y z w : ℝ) (hb : b ≠ 0) :
    D x y z w = G b z w + (K b x y z * H b - H b * K b x y z) := by
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb
  have hd : (b:ℂ)^2+4 ≠ 0 := by exact_mod_cast (show b^2+4 ≠ 0 by positivity)
  have hd1 : 4+(b:ℂ)^2 ≠ 0 := by simpa [add_comm] using hd
  have hd2 : 8+(b:ℂ)^2*2 ≠ 0 := by
    exact_mod_cast (show 8+b^2*2 ≠ 0 by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G,K,X,H,C,D,r,a,diagonal_apply,mul_apply,Fin.sum_univ_four] <;>
    ring_nf <;> field_simp <;> ring

def B (b t h x y z w : ℝ) := gen h (H b) + gen t (D x y z w)
lemma changeG (b t h x y z w : ℝ) (hb : b ≠ 0) :
    L (gen t (H b)) (B b t h x y z w) =
    P b t * (gen h (H b) + gen t (G b z w)) +
     (K b x y z * P b t - P b t * K b x y z) := by
  have hh : Commute (gen t (H b)) (gen h (H b) + gen t (G b z w)) := by
    unfold gen G
    exact ((Commute.refl (H b)).smul_left _ |>.smul_right _).add_right
      (((comm b (w/2) (r b z)).smul_left _).smul_right _)
  rw [B,splitD b x y z w hb]
  have ey (Y : M) : gen t (G b z w + (Y * H b - H b * Y)) =
      gen t (G b z w) + (Y * gen t (H b) - gen t (H b) * Y) := by
    simp only [gen,smul_add,smul_sub,mul_smul_comm,smul_mul_assoc]
  rw [ey,← add_assoc,map_add,central _ _ hh, bracket]
  rfl

def size (x y z w : ℝ) := 2*(x^2+y^2)+z^2+w^2
def quad (b t x y z : ℝ) := x^2+(a b x y)^2+(t*r b z)^2
def mirror (b t : ℝ) := ∃ c : ℂ, ‖c‖ = 1 ∧ P b t = c • J
lemma lin (b t h x y z w : ℝ) (hb : b ≠ 0) (hp : mirror b t) :
    leak (P b t + L (gen t (H b)) (B b t h x y z w)) =
    h^2 + quad b t x y z := by
  obtain ⟨c,hc,he⟩ := hp
  rw [changeG _ _ _ _ _ _ _ hb,he]
  let V := c • J + c • J * (gen h (H b) + gen t (G b z w)) +
     (K b x y z * (c • J) - (c • J) * K b x y z)
  rw [← add_assoc]
  have he0 : V 0 0 = c * (-a b x y) := by
    simp [V,G,K,X,C,H,J,gen,mul_apply,Fin.sum_univ_four]
    ring
  have he1 : V 1 0 = c * ((t:ℂ)*r b z*I) := by
    simp [V,G,K,X,C,H,J,gen,mul_apply,Fin.sum_univ_four]
    ring_nf
    simp
  have he2 : V 2 0 = c * (x+(h:ℂ)*I) := by
    simp [V,G,K,X,C,H,J,gen,mul_apply,Fin.sum_univ_four]
    ring
  change leak V = _
  rw [leak,he0,he1,he2,norm_mul c,norm_mul c,norm_mul c,hc]
  simp only [one_mul,quad,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring
end Spin
noncomputable section
namespace Spin
def top (A D c : ℝ) := (A+D+Real.sqrt ((A-D)^2+4*c^2))/2
lemma spectrum (A D c : ℝ) :
    let l := top A D c
    A ≤ l ∧ D ≤ l ∧ (∀ x y : ℝ, A*x^2+2*c*x*y+D*y^2 ≤ l*(x^2+y^2)) ∧
    ∃ x y : ℝ, 2*(x^2+y^2)=1 ∧ A*x^2+2*c*x*y+D*y^2 = l/2 := by
  intro l
  let s := Real.sqrt ((A-D)^2+4*c^2)
  have hs : s^2 = (A-D)^2+4*c^2 := Real.sq_sqrt (by positivity)
  have hm : |A-D| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ha : A ≤ l := by unfold l top; linarith [(abs_le.mp hm).2]
  have hd : D ≤ l := by unfold l top; linarith [(abs_le.mp hm).1]
  have det : (l-A)*(l-D) = c^2 := by
    change ((A+D+s)/2-A)*((A+D+s)/2-D) = _
    linarith
  refine ⟨ha,hd,?_,?_⟩
  · intro x y
    by_cases h : l = A
    · have hc : c = 0 := by rw [h] at det; nlinarith
      rw [hc]
      nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg y)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm h)))
    nlinarith only [sq_nonneg ((l-A)*x-c*y), congrArg (fun u => u*y^2) det]
  · by_cases h : l = A
    · exact ⟨Real.sqrt (1/2),0,by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]; ring,
        by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),h]; ring⟩
    let d := Real.sqrt (2*(c^2+(l-A)^2))
    have hp : 0 < 2*(c^2+(l-A)^2) := by have : 0 < (l-A)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h); positivity
    have hn : d ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have h2 : d^2 = 2*(c^2+(l-A)^2) := Real.sq_sqrt hp.le
    refine ⟨c/d,(l-A)/d,?_,?_⟩
    · field_simp
      linarith
    · rw [show A*(c/d)^2+2*c*(c/d)*((l-A)/d)+D*((l-A)/d)^2 =
          (A*c^2+2*c*c*(l-A)+D*(l-A)^2)/d^2 by ring]
      rw [div_eq_div_iff (pow_ne_zero 2 hn) (by norm_num : (2:ℝ) ≠ 0)]
      rw [h2]
      linear_combination -2*(l-A)*det

def aa (b : ℝ) := 1+(b-1/b)^2
def dd (b : ℝ) := (1/b)^2
def cc (b : ℝ) := -(b-1/b)*(1/b)
def anti (b : ℝ) := top (aa b) (dd b) (cc b)/2
def sym (b t : ℝ) := (t*b/(b^2+4))^2
def coef (b t : ℝ) := max (anti b) (sym b t)

lemma sharp (b t : ℝ) :
    0 ≤ coef b t ∧
    (∀ x y z w, quad b t x y z ≤ coef b t * size x y z w) ∧
    ∃ x y z w, size x y z w = 1 ∧ quad b t x y z = coef b t := by
  obtain ⟨_,_,hu,x,y,h1,h2⟩ := spectrum (aa b) (dd b) (cc b)
  have e (i j k : ℝ) : quad b t i j k =
      aa b*i^2+2*cc b*i*j+dd b*j^2+sym b t*k^2 := by
    unfold quad a aa cc dd r sym
    ring
  have hs : sym b t ≤ coef b t := le_max_right _ _
  have hc : 0 ≤ coef b t := le_trans (sq_nonneg _) hs
  refine ⟨hc,?_,?_⟩
  · intro i j k l
    rw [e,size]
    have ha : anti b ≤ coef b t := le_max_left _ _
    unfold anti at ha
    nlinarith only [hu i j, mul_le_mul_of_nonneg_right ha (show 0 ≤ i^2+j^2 by positivity),
      mul_le_mul_of_nonneg_right hs (sq_nonneg k),mul_nonneg hc (sq_nonneg l)]
  · rcases le_total (anti b) (sym b t) with h|h
    · exact ⟨0,0,1,0,by norm_num [size],by simp [e,coef,max_eq_right h]⟩
    · exact ⟨x,y,0,0,by simpa [size] using h1,by rw [coef,max_eq_left h,e,h2]; simp [anti]⟩
end Spin
noncomputable section
namespace Spin
open Matrix Complex NormedSpace
scoped instance : NormedAlgebra ℂ M := Matrix.linftyOpNormedAlgebra
def ph (t : ℝ) := Complex.exp ((t:ℂ)*I)
def row (s u : ℝ) : M := Matrix.of fun _ _j => ![1,(u:ℂ),s*u,s] _j
lemma eigenExp (A V : M) (z : ℂ) (hv : V*A=z • V) :
    V*U A = Complex.exp z • V := by
  have h (n : ℕ) : V*A^n = (z^n) • V := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,hv,smul_smul,pow_succ]
  rw [U, exp_eq_exp ℝ ℂ M,Complex.exp_eq_exp_ℂ]
  have f := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).mul_left V
  have g := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const V
  simp only [mul_smul_comm,h,smul_smul,smul_eq_mul] at f g
  exact f.unique g
lemma mode (b t s u : ℝ) (hs : s^2=1) (hu : u^2=s*b*u+1) :
    row s u * P b t = ph (t*u) • row s u := by
  have e : row s u * H b = (u:ℂ) • row s u := by
    have e1 : (u:ℂ)^2=s*b*u+1 := by exact_mod_cast hu
    have e2 : (s:ℂ)^2=1 := by exact_mod_cast hs
    ext i j
    fin_cases j <;> simp [row,H,mul_apply,Fin.sum_univ_four]
    · linear_combination -e1
    · linear_combination -(s:ℂ)*e1 - (b:ℂ)*u*e2
    · ring
  apply eigenExp
  rw [gen,mul_smul_comm,e,smul_smul,ofReal_mul]
  congr 1
  ring

def Perfect (b t : ℝ) := ‖P b t 3 0‖^2 = 1
lemma vanish (b t : ℝ) (hp : Perfect b t) :
    P b t 0 0 = 0 ∧ P b t 1 0 = 0 ∧ P b t 2 0 = 0 := by
  have g := conserved b t 0 0 0 0
  have e : D 0 0 0 0 = 0 := by ext i j; fin_cases i <;> simp [D,diagonal_apply]
  change ‖P b t 3 0‖^2 = 1 at hp
  simp only [e,add_zero] at g
  change leak (P b t) = 1 - ‖P b t 3 0‖^2 at g
  rw [hp, sub_self, leak] at g
  exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P b t 1 0‖,sq_nonneg ‖P b t 2 0‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P b t 0 0‖,sq_nonneg ‖P b t 2 0‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P b t 0 0‖,sq_nonneg ‖P b t 1 0‖])⟩

lemma reflected (b t : ℝ) (hb : b ≠ 0) (hp : Perfect b t) : mirror b t := by
  obtain ⟨h0,h1,h2⟩ := vanish b t hp
  let c := P b t 3 0
  refine ⟨c,by unfold Perfect at hp; unfold c; nlinarith [norm_nonneg (P b t 3 0)],?_⟩
  have g : P b t * H b = H b * P b t :=
    ((Commute.refl (H b)).smul_left ((t:ℂ)*I)).exp_left ℝ
  have k (i j : Fin 4) := congrArg (fun Y : M => Y i j) g
  have k0 (i : Fin 4) : P b t i 0 = (c • J) i 0 := by
    fin_cases i <;> simp [J,h0,h1,h2,c]
  have k1 (i : Fin 4) : P b t i 1 = (c • J) i 1 := by
    have u := k i 0
    fin_cases i <;> simp [H,J,mul_apply,Fin.sum_univ_four,h0,h1,h2,c] at u ⊢ <;> exact u
  have k2 (i : Fin 4) : P b t i 2 = (c • J) i 2 := by
    have u := k i 1
    simp only [mul_apply,Fin.sum_univ_four,k0,k1] at u
    fin_cases i <;> simp [H,J,hb] at u ⊢ <;> first | exact u | exact mul_right_cancel₀ (show (b:ℂ) ≠ 0 by exact_mod_cast hb) (u.trans (mul_comm _ _))
  have k3 (i : Fin 4) : P b t i 3 = (c • J) i 3 := by
    have u := k i 2
    simp only [mul_apply,Fin.sum_univ_four,k1,k2] at u
    fin_cases i <;> simp [H,J] at u ⊢ <;> linear_combination u
  ext i j
  fin_cases j
  exact k0 i
  exact k1 i
  exact k2 i
  exact k3 i
end Spin

noncomputable section
namespace Spin
open Matrix Complex
lemma physical (x y z w : ℝ) :
    ((w-z)/2+x)^2 + ((w+z)/2+y)^2 + ((w+z)/2-y)^2 + ((w-z)/2-x)^2 = size x y z w := by
  unfold size; ring
lemma dnorm (x y z w : ℝ) (hs : size x y z w = 1) : ‖D x y z w‖ ≤ 1 := by
  rw [D,Matrix.linfty_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  have h := (physical x y z w).trans hs
  have aux (u : ℝ) (hu : u^2 ≤ 1) : ‖(u:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have h1 := sq_nonneg ((w-z)/2+x)
  have h2 := sq_nonneg ((w+z)/2+y)
  have h3 := sq_nonneg ((w+z)/2-y)
  have h4 := sq_nonneg ((w-z)/2-x)
  fin_cases i
  · simpa using aux ((w-z)/2+x) (by linarith)
  · simpa using aux ((w+z)/2+y) (by linarith)
  · simpa using aux ((w+z)/2-y) (by linarith)
  · simpa using aux ((w-z)/2-x) (by linarith)
def loss (b t h e x y z w : ℝ) :=
  1 - ‖U (gen (t+h) (H b + D (e*x) (e*y) (e*z) (e*w))) 3 0‖^2
lemma dscale (e x y z w : ℝ) :
    D (e*x) (e*y) (e*z) (e*w) = (e:ℂ) • D x y z w := by
  ext i j
  simp [D,diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring
lemma ng (u : ℝ) (Y : M) : ‖gen u Y‖ = |u| * ‖Y‖ := by
  simp [gen,norm_smul]
lemma leak_delta (V W : M) (s d : ℝ) (hs : ‖V-W‖ ≤ d)
    (hw : ∀ i : Fin 4, i ≠ 3 → ‖W i 0‖ ≤ s) :
    |leak V - leak W| ≤ 3*d*(d+2*s) := by
  have aux (i : Fin 4) (hi : i ≠ 3) :
      |‖V i 0‖^2 - ‖W i 0‖^2| ≤ d*(d+2*s) := by
    have q : |‖V i 0‖-‖W i 0‖| ≤ d :=
      (abs_norm_sub_norm_le _ _).trans ((entry (V-W) i 0).trans hs)
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm (‖V i 0‖ + ‖W i 0‖)]
    exact mul_le_mul q (by linarith [(abs_le.mp q).2,hw i hi]) (by positivity) ((abs_nonneg _).trans q)
  have h0 := abs_le.mp (aux 0 (by decide))
  have h1 := abs_le.mp (aux 1 (by decide))
  have h2 := abs_le.mp (aux 2 (by decide))
  unfold leak
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 900000 in
lemma uniform (b t : ℝ) (hb : b ≠ 0) (hp : mirror b t) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e h x y z w : ℝ, size x y z w = 1 → 0 ≤ e → e+|h| < δ →
    |loss b t h e x y z w - (h^2+e^2*quad b t x y z)| ≤ η*(e^2+h^2) := by
  let A := gen t (H b)
  let F := L A
  let K0 := ‖H b‖ + |t| + 1
  have hk : 0 < K0 := by unfold K0; positivity
  let R := ‖F‖ * K0
  have hr : 0 ≤ R := by unfold R; positivity
  let u := min 1 (η/(6*(1+2*R)))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u*(6*(1+2*R)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨d,hd,hsmall⟩ := small A (show 0 < u/(2*K0) by positivity)
  refine ⟨min 1 (min (d/K0) (u/(2*(‖F‖+1)))),by positivity,?_⟩
  intro e h x y z w hs he hh
  obtain ⟨h1,h2,h3⟩ := (show e+|h| < 1 ∧ e+|h| < d/K0 ∧ e+|h| < u/(2*(‖F‖+1)) by
    simpa [lt_min_iff] using hh)
  let v := e+|h|
  have hv : 0 ≤ v := by unfold v; positivity
  let Y := D (e*x) (e*y) (e*z) (e*w)
  let E := gen h Y
  let B0 := B b t h (e*x) (e*y) (e*z) (e*w)
  have hy : ‖Y‖ ≤ e := by
    unfold Y
    rw [dscale e x y z w,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_of_le_one_right he (dnorm _ _ _ _ hs)
  have he' : ‖E‖ ≤ v*e := by
    unfold E
    rw [ng]
    exact mul_le_mul (show |h| ≤ v by unfold v; linarith) hy (norm_nonneg _) hv
  have hb0 : ‖B0‖ ≤ (‖H b‖+|t|)*v := by
    apply (norm_add_le (gen h (H b)) (gen t Y)).trans
    rw [ng,ng]
    unfold v
    nlinarith [mul_nonneg he (norm_nonneg (H b)), mul_nonneg (abs_nonneg t) (abs_nonneg h),
      mul_le_mul_of_nonneg_left hy (abs_nonneg t)]
  have hb1 : ‖B0+E‖ ≤ K0*v := by
    apply (norm_add_le _ _).trans
    unfold K0
    nlinarith [mul_le_of_le_one_right hv (show e ≤ 1 by linarith [abs_nonneg h])]
  have hb2 : ‖B0+E‖ < d := hb1.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hk).mp h2)
  let V := U (A+(B0+E))
  let W := P b t + F B0
  have herr : ‖V-W‖ ≤ u*v := by
    have hq : ‖V - U A - F (B0+E)‖ ≤ u/2*v := by
      apply (hsmall _ hb2).trans
      apply (mul_le_mul_of_nonneg_left hb1 (show 0 ≤ u/(2*K0) by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    have hf : ‖F E‖ ≤ u/2*v := by
      apply (F.le_opNorm E).trans
      apply (mul_le_mul_of_nonneg_left he' (norm_nonneg _)).trans
      have k : ‖F‖*e ≤ u/2 := by
        have hv' := (lt_div_iff₀ (by positivity : 0 < 2*(‖F‖+1))).mp h3
        nlinarith [mul_nonneg (abs_nonneg h) (norm_nonneg F),abs_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_right k hv]
    rw [show V-W = (V-U A-F (B0+E))+F E by unfold W; change V-(U A+_) = _; rw [map_add]; abel]
    exact (norm_add_le _ _).trans ((add_le_add hq hf).trans (le_of_eq (by ring)))

  have hw : ∀ i : Fin 4, i ≠ 3 → ‖W i 0‖ ≤ R*v := by
    intro i hi
    obtain ⟨c,_,hc⟩ := hp
    have hz : P b t i 0 = 0 := by
      rw [hc]; fin_cases i <;> simp [J] at hi ⊢
    rw [show W i 0 = F B0 i 0 by simp [W,hz]]
    apply (entry _ _ _).trans
    apply (F.le_opNorm _).trans
    unfold R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb0.trans (by unfold K0; nlinarith)) (norm_nonneg _)
  have hl : leak W = h^2+e^2*quad b t x y z := by
    unfold W F A B0
    rw [lin _ _ _ _ _ _ _ hb hp]
    unfold quad a r
    ring
  have hV : loss b t h e x y z w = leak V := by
    unfold loss
    have g := conserved b (t+h) (e*x) (e*y) (e*z) (e*w)
    dsimp only at g
    rw [← g]
    have eq : gen (t+h) (H b + Y) = A+(B0+E) := by
      unfold A B0 B E Y gen
      simp only [ofReal_add,add_mul,add_smul,smul_add]
      abel
    exact congrArg (fun Z => leak (U Z)) eq
  rw [hV,← hl]
  apply (leak_delta V W _ _ herr hw).trans
  have hq : v^2 ≤ 2*(e^2+h^2) := by unfold v; nlinarith [sq_nonneg (e-|h|),sq_abs h]
  calc
    _ = 3*u*(u+2*R)*v^2 := by ring
    _ ≤ 3*u*(1+2*R)*(2*(e^2+h^2)) := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hu2 (show 0 ≤ e^2+h^2 by positivity)]
end Spin
noncomputable section
namespace Spin
/-- A single fixed time window. The upper bound uses zero retiming for every
    direction. A single direction witnesses the lower bound at every time
    in the window. This sandwiches both orders of optimization. -/
def LocalCoefficient (b t c : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
    (∀ x y z w : ℝ, size x y z w = 1 → loss b t 0 e x y z w ≤ (c+η)*e^2) ∧
    ∃ x y z w : ℝ, size x y z w = 1 ∧ ∀ h : ℝ, |h| ≤ ρ →
      (c-η)*e^2 ≤ loss b t h e x y z w

theorem optimalTime (b t : ℝ) (hb : b ≠ 0) (hp : Perfect b t) :
    LocalCoefficient b t (coef b t) := by
  have hm := reflected b t hb hp
  obtain ⟨d,hd,hu⟩ := uniform b t hb hm (1/2) (by norm_num)
  refine ⟨d/3,by positivity,?_⟩
  intro η hη
  let a := min η (1/2)
  obtain ⟨r,hr,hv⟩ := uniform b t hb hm a (by unfold a; positivity)
  have ha : a ≤ η := min_le_left _ _
  have ha' : a ≤ 1/2 := min_le_right _ _
  refine ⟨min (d/3) (r/3),by positivity,?_⟩
  intro e he hδ
  obtain ⟨he1,he2⟩ := lt_min_iff.mp hδ
  obtain ⟨_,hq,x,y,z,w,hs,hc⟩ := sharp b t
  constructor
  · intro i j k l h
    have g := (abs_le.mp (hv e 0 i j k l h he.le (by rw [abs_zero]; linarith))).2
    have m := hq i j k l
    rw [h,mul_one] at m
    nlinarith only [g,mul_le_mul_of_nonneg_right m (sq_nonneg e),
      mul_le_mul_of_nonneg_right ha (sq_nonneg e)]
  refine ⟨x,y,z,w,hs,?_⟩
  intro h hh
  by_cases q : e+|h| < r
  · have g := (abs_le.mp (hv e h x y z w hs he.le q)).1
    rw [hc] at g
    nlinarith only [g,mul_le_mul_of_nonneg_right ha (sq_nonneg e),
      mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (sq_nonneg h)]
  · have g := (abs_le.mp (hu e h x y z w hs he.le (by linarith))).1
    rw [hc] at g
    have k : e^2 ≤ |h|^2 := by gcongr; linarith
    rw [sq_abs] at k
    nlinarith [mul_nonneg hη.le (sq_nonneg e)]
end Spin
noncomputable section
namespace Spin
open Complex Matrix Real
def gap (b : ℝ) := Real.sqrt (b^2+4)
lemma gp (b : ℝ) : 0 < gap b := Real.sqrt_pos.2 (by positivity)
lemma gs (b : ℝ) : gap b ^ 2 = b^2+4 := Real.sq_sqrt (by positivity)
lemma realPhase (x : ℝ) : ph x = 1 ↔ ∃ n : ℤ, x = n*(2*π) := by
  rw [ph,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    rw [hn]; ring
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩
lemma deltaPh (x y : ℝ) : ph (x-y) = ph x / ph y := by
  simp [ph,sub_mul,Complex.exp_sub]
lemma readPhase (b t s u : ℝ) (hp : Perfect b t) (hs : s^2=1) (hu : u^2=s*b*u+1) :
    ph (t*u) = s*P b t 3 0 := by
  obtain ⟨h0,h1,h2⟩ := vanish b t hp
  have g := congrArg (fun Y : M => Y 0 0) (mode b t s u hs hu)
  simpa [mul_apply,Fin.sum_univ_four,row,h0,h1,h2] using g.symm
def Pulses (b t : ℝ) := (∃ n : ℤ, t*gap b = n*(2*π)) ∧
    ∃ m : ℤ, t*b = π+m*(2*π)
lemma necessary (b t : ℝ) (hp : Perfect b t) : Pulses b t := by
  let u := (b+gap b)/2
  let v := (b-gap b)/2
  have hu := readPhase b t 1 u hp (by norm_num) (by unfold u; nlinarith [gs b])
  have hv := readPhase b t 1 v hp (by norm_num) (by unfold v; nlinarith [gs b])
  have hw := readPhase b t (-1) (-v) hp (by norm_num) (by unfold v; nlinarith [gs b])
  have h : P b t 3 0 ≠ 0 := by intro e; simp [Perfect,e] at hp
  constructor
  · apply (realPhase _).mp
    rw [show t*gap b = t*u-t*v by unfold u v;ring,deltaPh,hu,hv]
    simp [h]
  · have k : ph (t*b-π) = 1 := by
      rw [deltaPh,show t*b = t*u-t*(-v) by unfold u v; ring,deltaPh,hu,hw]
      simp [ph,Complex.exp_pi_mul_I,h]
    obtain ⟨m,hm⟩ := (realPhase _).mp k
    exact ⟨m,by linarith⟩
lemma recover (V : M) (s u v : ℝ) (hne : u ≠ v)
    (g : row s u * V = 0) (h : row s v * V = 0) (j : Fin 4) :
    V 0 j + s * V 3 j = 0 ∧ V 1 j + s * V 2 j = 0 := by
  have g1 := congrArg (fun Y : M => Y 0 j) g
  have h1 := congrArg (fun Y : M => Y 0 j) h
  simp [mul_apply,Fin.sum_univ_four,row] at g1 h1
  have k : V 1 j + s * V 2 j = 0 := by
    apply mul_left_cancel₀ (show (u:ℂ)-v ≠ 0 by exact_mod_cast sub_ne_zero.mpr hne)
    linear_combination g1-h1
  exact ⟨by linear_combination g1 - (u:ℂ)*k,k⟩

lemma sufficient (b t : ℝ) (hp : Pulses b t) : Perfect b t := by
  let u := (b+gap b)/2
  let v := (b-gap b)/2
  let c := ph (t*u)
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have hv : ph (t*v) = c := by
    have g := (realPhase _).mpr hp.1
    rw [show t*gap b = t*u-t*v by unfold u v;ring,deltaPh,
        div_eq_one_iff_eq (show ph (t*v) ≠ 0 from Complex.exp_ne_zero _)] at g
    exact g.symm
  have hw : ph (t*b) = -1 := by
    obtain ⟨m,hm⟩ := hp.2
    have k : ph (t*b-π) = 1 := (realPhase _).mpr ⟨m,by linarith⟩
    rw [deltaPh,div_eq_one_iff_eq (show ph π ≠ 0 from Complex.exp_ne_zero _)] at k
    rw [k]; exact Complex.exp_pi_mul_I
  have neg (i j : ℝ) (he : b=i+j) (h : ph (t*i)=c) : ph (t*(-j)) = -c := by
    rw [show t*(-j)=t*i-t*b by rw [he]; ring,deltaPh,hw,h]
    ring
  let V := P b t - c • J
  have zero (s l : ℝ) (hs : s^2=1) (hl : l^2=s*b*l+1) (he : ph (t*l)=s*c) :
      row s l * V = 0 := by
    have g : row s l * J = (s:ℂ) • row s l := by
      have k : (s:ℂ)^2=1 := by exact_mod_cast hs
      ext i j
      fin_cases j <;> simp [row,J,mul_apply,Fin.sum_univ_four]
      all_goals first | ring1 | linear_combination -k | linear_combination -(l:ℂ)*k
    rw [show V = P b t - c • J from rfl,mul_sub,mode _ _ _ _ hs hl,he,mul_smul_comm,g,
        smul_smul,mul_comm c,sub_self]
  have huv : u ≠ v := by unfold u v; linarith [gp b]
  have g := recover V 1 u v huv (zero 1 u (by norm_num) (by unfold u; nlinarith [gs b]) (by simp [c]))
    (zero 1 v (by norm_num) (by unfold v; nlinarith [gs b]) (by simp [hv])) 0
  have h := recover V (-1) (-u) (-v) (by intro e;exact huv (neg_injective e))
    (zero (-1) (-u) (by norm_num) (by unfold u; nlinarith [gs b])
      (by rw [neg v u (by unfold u v;ring) hv];simp))
    (zero (-1) (-v) (by norm_num) (by unfold v; nlinarith [gs b])
      (by rw [neg u v (by unfold u v;ring) rfl];simp)) 0
  have hh : V 3 0 = 0 := by
    have k := g.1
    have l := h.1
    push_cast at k l
    linear_combination k/2 - l/2
  simp [V,J,sub_eq_zero] at hh
  rw [Perfect,hh]
  rw [show ‖c‖ = 1 from Complex.norm_exp_ofReal_mul_I (t*u),one_pow]
end Spin
noncomputable section
namespace Spin
open Real
lemma oddBound (b t : ℝ) (hp : Perfect b t) : π ≤ |t*b| := by
  obtain ⟨m,hm⟩ := (necessary b t hp).2
  by_cases h : 0 ≤ m
  · have h' : (0:ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by nlinarith [Real.pi_pos] : π ≤ t*b) (le_abs_self _)
  · have h' : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    exact le_trans (by nlinarith [Real.pi_pos] : π ≤ -(t*b)) (neg_le_abs _)
lemma nonzero (b t : ℝ) (hp : Perfect b t) : b ≠ 0 := by
  intro h
  have k := oddBound b t hp
  rw [h,mul_zero,abs_zero] at k
  exact (not_le.mpr Real.pi_pos) k
set_option maxHeartbeats 800000 in
lemma squeeze (b t : ℝ) (ht : 0 < t) (hp : Perfect b t) (hc : coef b t ≤ 2/3) :
    b^2 = 4/3 ∧ |t*b| = π := by
  have hb := nonzero b t hp
  have bs : 0 < b^2 := sq_pos_of_ne_zero hb
  obtain ⟨ha,hd,_⟩ := spectrum (aa b) (dd b) (cc b)
  have ham : anti b ≤ 2/3 := (le_max_left _ _).trans hc
  have hsy : sym b t ≤ 2/3 := (le_max_right _ _).trans hc
  unfold anti at ham
  have h1 : (1/b)^2 ≤ 4/3 := by change dd b ≤ _; linarith
  have h2 : 1+(b-1/b)^2 ≤ 4/3 := by change aa b ≤ _; linarith
  have he : (1/b)^2*b^2 = 1 := by field_simp
  have h3 : 3/4 ≤ b^2 := by nlinarith [mul_le_mul_of_nonneg_right h1 bs.le]
  have h4 : b^2 < 4 := by
    have h : b*(1/b) = 1 := by field_simp
    nlinarith [sq_nonneg (1/b)]
  unfold sym at hsy
  rw [div_pow,div_le_iff₀ (by positivity : 0 < (b^2+4)^2)] at hsy
  have h5 : (t*b)^2 < (3*π)^2 := by nlinarith [Real.pi_gt_three]
  obtain ⟨⟨n,hn⟩,⟨m,hm⟩⟩ := necessary b t hp
  have ht0 : |t*b| = π := by
    have h6 : -3*π < t*b ∧ t*b < 3*π := by
      constructor <;> nlinarith [Real.pi_pos]
    have hm1 : (-2:ℝ) < m := by
      by_contra! h
      nlinarith [Real.pi_pos]
    have hm2 : (m:ℝ) < 1 := by
      by_contra! h
      nlinarith [Real.pi_pos]
    have m1 : -2 < m := by exact_mod_cast hm1
    have m2 : m < 1 := by exact_mod_cast hm2
    rcases (show m = -1 ∨ m = 0 by omega) with rfl|rfl
    · rw [hm,abs_of_neg] <;> norm_num <;> linarith [Real.pi_pos]
    · rw [hm]; simp [Real.pi_pos.le]
  have hs : t^2*b^2 = π^2 := by rw [← mul_pow,← ht0,sq_abs]
  have ht2 : 3*t^2 ≤ 4*π^2 := by nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg t)]
  have hy : (t*gap b)^2 = π^2+4*t^2 := by rw [mul_pow, gs]; nlinarith
  have hq : t*gap b < 4*π := by nlinarith [Real.pi_pos]
  have hp' : 0 < t*gap b := mul_pos ht (gp b)
  have hn1 : (0:ℝ) < n := by by_contra! h; nlinarith [Real.pi_pos]
  have hn2 : (n:ℝ) < 2 := by by_contra! h; nlinarith [Real.pi_pos]
  have n1 : 0 < n := by exact_mod_cast hn1
  have n2 : n < 2 := by exact_mod_cast hn2
  rw [show n = 1 by omega,Int.cast_one,one_mul] at hn
  rw [hn] at hy
  refine ⟨?_,ht0⟩
  apply mul_left_cancel₀ (show t^2 ≠ 0 by positivity)
  nlinarith
end Spin
noncomputable section
namespace Spin
open Real
def best := (11+Real.sqrt 13)/24
def first (b t : ℝ) := 0 < t ∧ Perfect b t ∧ ∀ s, 0 < s → Perfect b s → t ≤ s
lemma best_lt : best < 2/3 := by
  unfold best
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
lemma value (b t : ℝ) (hb : b^2 = 4/3) (ht : |t*b|=π) : coef b t = best := by
  have bn : b ≠ 0 := by intro e; rw [e] at hb; norm_num at hb
  have h1 : (1/b)^2 = 3/4 := by rw [div_pow,hb]; norm_num
  have h2 : b*(1/b)=1 := by field_simp
  have ha : aa b = 13/12 := by unfold aa; nlinarith
  have hd : dd b = 3/4 := h1
  have hc : cc b = -1/4 := by unfold cc; nlinarith
  have he : anti b = best := by
    rw [anti,top,ha,hd,hc]
    have h : Real.sqrt ((13/12-3/4)^2+4*(-1/4)^2) = Real.sqrt 13/6 := by
      rw [show ((13:ℝ)/12-3/4)^2+4*(-1/4)^2 = 13/6^2 by norm_num,
        Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
    rw [h,best]
    ring
  rw [coef, he,max_eq_left]
  rw [sym,div_pow,hb,← sq_abs (t*b),ht,best]
  have p : π^2 ≤ 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  norm_num
  nlinarith [Real.sqrt_nonneg 13]
lemma smallTime (b t : ℝ) (ht : 0 < t) (hp : Perfect b t) (he : |t*b| = π) : first b t := by
  refine ⟨ht,hp,?_⟩
  intro s hs hps
  have g := oddBound b s hps
  rw [abs_mul,abs_of_pos ht] at he
  rw [abs_mul,abs_of_pos hs,← he] at g
  exact le_of_mul_le_mul_right g (abs_pos.mpr (nonzero b t hp))
lemma minimal (b t : ℝ) (ht : 0 < t) (hb : b^2 = 4/3) (he : |t*b|=π) :
    first b t := by
  apply smallTime _ _ ht _ he
  apply sufficient
  constructor
  · refine ⟨1,?_⟩
    rw [Int.cast_one,one_mul]
    have g : (t*b)^2 = π^2 := by rw [← sq_abs,he]
    have k : (t*gap b)^2 = (2*π)^2 := by
      rw [mul_pow,gs,hb]
      rw [mul_pow,hb] at g
      nlinarith
    nlinarith [Real.pi_pos,mul_pos ht (gp b)]
  · rcases le_total 0 (t*b) with h|h
    · rw [abs_of_nonneg h] at he
      exact ⟨0,by simp [he]⟩
    · rw [abs_of_nonpos h] at he
      exact ⟨-1,by push_cast;linarith⟩

theorem winner (b : ℝ) (hb : b^2 = 4/3) :
    first b (π/|b|) ∧ coef b (π/|b|) = best := by
  have hn : 0 < |b| := abs_pos.mpr (by intro h; rw [h] at hb; norm_num at hb)
  have ht : 0 < π/|b| := div_pos Real.pi_pos hn
  have he : |(π/|b|) * b|=π := by rw [abs_mul,abs_of_pos ht,div_mul_cancel₀ _ hn.ne']
  exact ⟨minimal _ _ ht hb he,value _ _ hb he⟩

theorem chain_theorem (b t : ℝ) (h : first b t) :
    LocalCoefficient b t (coef b t) ∧
    ((b^2 = 4/3 ∧ coef b t = best) ∨ (b^2 ≠ 4/3 ∧ 2/3 < coef b t)) := by
  obtain ⟨ht,hp,hm⟩ := h
  refine ⟨optimalTime _ _ (nonzero _ _ hp) hp,?_⟩
  by_cases hb : b^2 = 4/3
  · obtain ⟨⟨ht',hp',hm'⟩,hc⟩ := winner b hb
    rw [le_antisymm (hm _ ht' hp') (hm' _ ht hp)]
    exact Or.inl ⟨hb,hc⟩
  · exact Or.inr ⟨hb,lt_of_not_ge fun k => hb (squeeze _ _ ht hp k).1⟩
theorem attained : ∃ b t : ℝ, 0 < b ∧ first b t ∧ coef b t = best :=
  ⟨Real.sqrt (4/3),π/|Real.sqrt (4/3)|,Real.sqrt_pos.mpr (by norm_num),winner _ (Real.sq_sqrt (by norm_num))⟩
/-- Every physical unit diagonal has the parametrization used in LocalCoefficient. -/
theorem coordinates (p q r s : ℝ) (h : p^2+q^2+r^2+s^2 = 1) :
    ∃ x y z w : ℝ, size x y z w = 1 ∧
      (w-z)/2+x=p ∧ (w+z)/2+y=q ∧ (w+z)/2-y=r ∧ (w-z)/2-x=s := by
  refine ⟨(p-s)/2,(q-r)/2,(q+r-p-s)/2,(p+s+q+r)/2,?_,?_,?_,?_,?_⟩
  · unfold size
    linarith
  all_goals ring

theorem phase_test (b t : ℝ) : Perfect b t ↔ Pulses b t :=
  ⟨necessary b t,sufficient b t⟩

#print axioms coordinates
#print axioms uniform
#print axioms sharp
#print axioms optimalTime
#print axioms phase_test
#print axioms chain_theorem
#print axioms winner
#print axioms attained
#print axioms necessary
#print axioms sufficient
#print axioms physical
end Spin
