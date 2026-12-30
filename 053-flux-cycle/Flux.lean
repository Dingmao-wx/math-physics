import FluxCore

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

variable {Q : ℝ} {w : ℂ}

def ret (m : ℕ) (Q : ℝ) (w : ℂ) (t : ℝ) := flow (A m Q w) t 0 0
def amplitude (m : ℕ) (Q : ℝ) (w : ℂ) (t : ℝ) := (ret m Q w t - ret m Q (-w) t)/2
def prob (m : ℕ) (Q : ℝ) (w : ℂ) (t : ℝ) := ‖amplitude m Q w t‖^2

def col (m : ℕ) (Q : ℝ) (w : ℂ) (j : ℕ) (t : ℝ) :=
  if h : j < m+2 then flow (A m Q w) t ⟨j,h⟩ 0 else w * ret m Q w t

def comb (m : ℕ) (Q : ℝ) (w : ℂ) (j : ℕ) (t : ℝ) :=
  col m Q w j t + conj w * col m Q w (m+2-j) t

theorem col_deriv (Q : ℝ) (w : ℂ) (j : ℕ) (hj : j < m+1) (t : ℝ) :
    HasDerivAt (col m Q w (j+1))
      (-I * (col m Q w (j+2) t + col m Q w j t)) t := by
  let i : Site m := ⟨j+1,by omega⟩
  let v := fun k => flow (A m Q w) t k 0
  have hi : i ≠ 0 := by simp [i]
  have e : (A m Q w * flow (A m Q w) t) i 0 =
      col m Q w (j+2) t + col m Q w j t := by
    change (A m Q w *ᵥ v) i = _
    rw [act,if_neg hi,add_zero]
    by_cases h : j = m
    · subst j
      have ei : i = R m := rfl
      rw [ei,rowR,if_pos rfl]
      simp [v,col,ret,nearR]; ring
    have he : i ≠ R m := fun e => h (Nat.succ.inj (congrArg Fin.val e))
    rw [rowM _ _ _ _ hi he,if_neg he,add_zero]
    simp [col,show j+2 < m+2 by omega,show j < m+2 by omega, v,nextS,prev,i]
  have hd := flow_deriv (A m Q w) t i 0
  rw [e] at hd
  rw [show col m Q w (j+1) = fun s => flow (A m Q w) s i 0 by
    funext s; rw [col,dif_pos (by omega : j+1 < m+2)]]
  exact hd

theorem comb_deriv (Q : ℝ) (w : ℂ) (j : ℕ) (hj : j < m+1) (t : ℝ) :
    HasDerivAt (comb m Q w (j+1))
      (-I * (comb m Q w (j+2) t + comb m Q w j t)) t := by
  have he := (col_deriv Q w j hj t).add
    ((col_deriv (m:=m) Q w (m-j) (by omega) t).const_mul (conj w))
  rw [show m-j+1 = m+2-(j+1) by omega, show m-j+2 = m+2-j by omega,
    show m-j = m+2-(j+2) by omega] at he
  convert he using 1
  unfold comb
  ring

theorem ret_deriv (m : ℕ) (Q : ℝ) (w : ℂ) (t : ℝ) :
    HasDerivAt (ret m Q w) (-I * (Q * ret m Q w t + comb m Q w 1 t)) t := by
  have h := flow_deriv (A m Q w) t 0 0
  have e : (A m Q w * flow (A m Q w) t) 0 0 =
      Q * ret m Q w t + comb m Q w 1 t := by
    change (A m Q w *ᵥ fun i => flow (A m Q w) t i 0) 0 = _
    rw [at0]; simp [comb,col,ret,nearL,R,Fin.last]
  rw [e] at h
  exact h

theorem agreeD {f g : ℝ → ℂ} {t : ℝ} {a b : ℂ}
    (h : ∀ s, 0 ≤ s → f s = g s) (ht : 0 ≤ t)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) : a = b := by
  have he : HasDerivWithinAt f b (Set.Ici t) t :=
    hg.hasDerivWithinAt.congr (fun s hs => h s (ht.trans hs)) (h t ht)
  exact (uniqueDiffOn_Ici t t Set.left_mem_Ici).eq_deriv _ hf.hasDerivWithinAt he


theorem all_comb (hw : ‖w‖ = 1)
    (h : ∀ t, 0 ≤ t → ret m Q w t = ret m Q (-w) t)
    (j : ℕ) (hj : j ≤ m+2) (t : ℝ) (ht : 0 ≤ t) :
    comb m Q w j t = comb m Q (-w) j t := by
  induction j using Nat.strong_induction_on generalizing t with
  | h j ih =>
    match j with
    | 0 =>
      have e : conj w * w = 1 := by
        rw [mul_comm,Complex.mul_conj,normSq_eq_norm_sq,hw]; norm_num
      simp [comb,col,← show ret m Q w t = flow (A m Q w) t 0 0 from rfl,
        ← show ret m Q (-w) t = flow (A m Q (-w)) t 0 0 from rfl,
        ← mul_assoc,e,h t ht]
    | 1 =>
      have e := agreeD h ht (ret_deriv _ _ _ _) (ret_deriv _ _ _ _)
      rw [h t ht] at e
      exact add_left_cancel (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) e)
    | k+2 =>
      have e := agreeD (ih (k+1) (by omega) (by omega)) ht
        (comb_deriv Q w k (by omega) t) (comb_deriv Q (-w) k (by omega) t)
      rw [ih k (by omega) (by omega) t ht] at e
      exact add_right_cancel (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) e)

theorem blockage (m : ℕ) (Q : ℝ) (hw : ‖w‖ = 1) :
    (∀ t, 0 ≤ t → prob m Q w t = 0) ↔ w.re = 0 := by
  constructor
  · intro h
    have hr : ∀ t, 0 ≤ t → ret m Q w t = ret m Q (-w) t := by
      intro t ht
      simpa [prob,amplitude,sub_eq_zero] using h t ht
    have e := all_comb hw hr (m+2) le_rfl 0 le_rfl
    simp [comb,col,ret] at e
    have r := congrArg Complex.re e
    simp at r
    linarith
  intro h t _
  have he : conj w = -w := by apply Complex.ext <;> simp [h]
  have ha : A m Q (-w) = (A m Q w)ᵀ := by rw [trA,he]
  have hf : flow (A m Q (-w)) t = (flow (A m Q w) t)ᵀ := by
    rw [ha,flow,flow,← Matrix.exp_transpose,transpose_smul,transpose_smul]
  simp [prob,amplitude,ret,hf]

end Flux
end


open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

open Sum

abbrev RingSite (m : ℕ) := Site m ⊕ Site m

/-- Two consecutive paths. B joins each last vertex to the next first vertex. -/
def bridge (m : ℕ) (w : ℂ) : Matrix (Site m) (Site m) ℂ :=
  Matrix.of fun i j => (if i = 0 ∧ j = R m then conj w else 0) +
    (if i = R m ∧ j = 0 then w else 0)

def ringH (m : ℕ) (Q : ℝ) (w : ℂ) : Matrix (RingSite m) (RingSite m) ℂ :=
  fromBlocks (A m Q 0) (bridge m w) (bridge m w) (A m Q 0)

theorem combine (Q : ℝ) (w s : ℂ) (hs : s = 1 ∨ s = -1) (i j : Site m) :
    A m Q 0 i j + s*bridge m w i j = A m Q (s*w) i j := by
  rcases hs with rfl|rfl <;> simp [A,bridge] <;> split_ifs <;> ring

def foldV (s : ℂ) (v : RingSite m → ℂ) (i : Site m) := v (inl i) + s * v (inr i)

theorem fold_act (Q : ℝ) (w s : ℂ) (hs : s = 1 ∨ s = -1)
    (v : RingSite m → ℂ) (i : Site m) :
    foldV s (ringH m Q w *ᵥ v) i = (A m Q (s*w) *ᵥ foldV s v) i := by
  simp only [foldV,mulVec,dotProduct,ringH,Fintype.sum_sum_type,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,mul_add,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← combine Q w s hs]
  rcases hs with rfl|rfl <;> ring

theorem fold_pow (m : ℕ) (Q : ℝ) (w s : ℂ) (hs : s = 1 ∨ s = -1)
    (n : ℕ) (i : Site m) :
    (ringH m Q w ^ n) (inl i) (inl 0) + s*(ringH m Q w ^ n) (inr i) (inl 0) =
      (A m Q (s*w) ^ n) i 0 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ',pow_succ' (A _ _ _)]
    have e := fold_act Q w s hs (fun j => (ringH m Q w ^ n) j (inl 0)) i
    have ee : foldV s (fun j => (ringH m Q w ^ n) j (inl 0)) =
        fun j => (A m Q (s*w)^n) j 0 := funext ih
    rw [ee] at e
    exact e

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem entry_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (t : ℝ) (i j : ι) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • (t^n • ((-I)^n * (B^n) i j)))
      (flow B t i j) := by
  let C := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (t • ((-I) • B))).mapL C
  simp only [smul_pow,map_smul] at h
  exact h

theorem fold_flow (m : ℕ) (Q : ℝ) (w s : ℂ) (hs : s = 1 ∨ s = -1) (t : ℝ) :
    flow (ringH m Q w) t (inl 0) (inl 0) + s * flow (ringH m Q w) t (inr 0) (inl 0) =
      ret m Q (s*w) t := by
  have h := (entry_sum (ringH m Q w) t (inl 0) (inl 0)).add
    ((entry_sum (ringH m Q w) t (inr 0) (inl 0)).mul_left s)
  apply h.unique
  apply (entry_sum (A m Q (s*w)) t 0 0).congr_fun
  intro n
  rw [← fold_pow _ _ _ _ hs]
  simp only [Complex.real_smul]
  ring

theorem physical (m : ℕ) (Q : ℝ) (w : ℂ) (t : ℝ) :
    flow (ringH m Q w) t (inr 0) (inl 0) = amplitude m Q w t := by
  have h := fold_flow m Q w 1 (Or.inl rfl) t
  have g := fold_flow m Q w (-1) (Or.inr rfl) t
  simp only [one_mul,neg_mul] at h g
  rw [amplitude,← h,← g]; ring

end Flux
end


open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

variable {Q u L M : ℝ} {w : ℂ}

theorem phase_identity (L M t : ℝ) :
    ‖(phase L t - phase M t)/2‖^2 = Real.sin (|L-M| *t/2)^2 := by
  let y := (L-M)*t/2
  let b := -((L+M)*t/2)
  have e : (phase L t - phase M t)/2 =
      Complex.exp (↑b*I) * (-I * (Real.sin y : ℂ)) := by
    have h1 : -(↑(L*t)*I) = ↑b*I + -↑y*I := by simp [b,y]; ring
    have h2 : -(↑(M*t)*I) = ↑b*I + ↑y*I := by simp [b,y]; ring
    rw [phase,phase,h1,h2,Complex.exp_add,Complex.exp_add,Complex.exp_mul_I (↑y),
      Complex.exp_mul_I (-↑y),Complex.cos_neg,Complex.sin_neg,ofReal_sin]
    ring
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_neg,norm_I,
    one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rcases le_total 0 (L-M) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_mul,neg_div,Real.sin_neg,neg_sq]

theorem profile (hQ : Q*u = 2) (hu : 0 < u) (hw : ‖w‖ = 1)
    (hl : Mode m Q w u L) (hm : Mode m Q (-w) u M) (t : ℝ) :
    |prob m Q w t - Real.sin (|L-M| *t/2)^2| ≤ 32*u^2 := by
  let v := (phase L t-phase M t)/2
  have h1 := approx hQ hu hw hl t
  have hn : ‖-w‖ = 1 := by simpa using hw
  have h2 := approx hQ hu hn hm t
  have err : ‖amplitude m Q w t-v‖ ≤ 16*u^2 := by
    rw [show amplitude m Q w t-v = ((flow (A m Q w) t 0 0 - phase L t) -
        (flow (A m Q (-w)) t 0 0 - phase M t))/2 by unfold amplitude ret v; ring,
      norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact (norm_sub_le _ _).trans (by linarith)
  have hv : ‖v‖ ≤ 1 := by
    unfold v phase
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_sub_le _ _).trans
    simp [Complex.norm_exp]
    norm_num
  have ha : ‖amplitude m Q w t‖ ≤ 1 := by
    unfold amplitude ret
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_sub_le _ _).trans
    linarith [flow_bound _ (adjA m Q w) t 0 0,flow_bound _ (adjA m Q (-w)) t 0 0]
  rw [prob,← phase_identity, sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hh := (abs_norm_sub_norm_le (amplitude m Q w t) v).trans err
  change (‖amplitude m Q w t‖ + ‖v‖)*|‖amplitude m Q w t‖ - ‖v‖| ≤ _
  nlinarith [abs_nonneg (‖amplitude m Q w t‖ - ‖v‖)]

end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

open Sum
variable {Q u L M : ℝ} {w : ℂ}

def FullEigen (m : ℕ) (Q : ℝ) (w : ℂ) (L : ℝ) (v : RingSite m → ℂ) :=
  ∀ i, (ringH m Q w *ᵥ v) i = L * v i

theorem fold_eigen (s : ℂ) (hs : s = 1 ∨ s = -1)
    {v : RingSite m → ℂ} (he : FullEigen m Q w L v) :
    Eigen m Q (s*w) L (foldV s v) := by
  intro i
  rw [← fold_act Q w s hs]
  unfold foldV
  rw [he,he]
  ring

def liftV (s : ℂ) (v : Site m → ℂ) : RingSite m → ℂ := Sum.elim v (fun i => s*v i)

theorem lift_eigen (s : ℂ) (hs : s = 1 ∨ s = -1)
    {v : Site m → ℂ} (he : Eigen m Q (s*w) L v) :
    FullEigen m Q w L (liftV s v) := by
  have e (i : Site m) : (A m Q 0 *ᵥ v) i + s*(bridge m w *ᵥ v) i = L * v i := by
    rw [← he i]
    simp only [mulVec,dotProduct,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [← combine Q w s hs]; ring)
  intro i
  cases i with
  | inl i =>
    simpa [mulVec,dotProduct,ringH,Fintype.sum_sum_type,liftV,Finset.mul_sum,
      mul_left_comm s] using e i
  | inr i =>
    have e' := congrArg (fun z => s*z) (e i)
    change s*(_+s*_) = s*(L*v i) at e'
    rw [mul_add, ← mul_assoc s s, show s*s=1 by rcases hs with rfl|rfl <;> simp,
      one_mul,add_comm,mul_left_comm s (L:ℂ)] at e'
    simpa [mulVec,dotProduct,ringH,Fintype.sum_sum_type,liftV,Finset.mul_sum,
      mul_left_comm s] using e'

theorem eigen_line (hw : ‖w‖ = 1) {v y : Site m → ℂ}
    (hl : 2 < L) (hv : Eigen m Q w L v) (hy : Eigen m Q w L y) (h0 : v 0 = 1) :
    y = y 0 • v := by
  have he : Eigen m Q w L (y - y 0 • v) := by
    intro i
    rw [mulVec_sub,mulVec_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hy i,hv i]
    ring
  apply sub_eq_zero.mp
  funext i
  apply norm_le_zero_iff.mp
  simpa [h0] using max0 hw hl he i

def TopPair (m : ℕ) (Q : ℝ) (w : ℂ) (L M : ℝ) : Prop :=
  2 < L ∧ 2 < M ∧ ∃ v y : Site m → ℂ, v 0 = 1 ∧ y 0 = 1 ∧
  FullEigen m Q w L (liftV 1 v) ∧ FullEigen m Q w M (liftV (-1) y) ∧
  ∀ N : ℝ, 2 < N → ∀ b : RingSite m → ℂ, FullEigen m Q w N b →
    (foldV 1 b = 0 ∨ N = L ∧ foldV 1 b = foldV 1 b 0 • v) ∧
    (foldV (-1) b = 0 ∨ N = M ∧ foldV (-1) b = foldV (-1) b 0 • y)

theorem top_pair (hw : ‖w‖ = 1) (hl : Mode m Q w u L) (hm : Mode m Q (-w) u M) :
    TopPair m Q w L M := by
  obtain ⟨x,hx,he⟩ := hl.vec
  obtain ⟨z,hz,hy⟩ := hm.vec
  refine ⟨hl.high,hm.high,test w x,test (-w) z,t0 (hx.den m) _,t0 (hz.den m) _,
    lift_eigen 1 (.inl rfl) (by simpa using he),
    lift_eigen (-1) (.inr rfl) (by simpa using hy),?_⟩
  intro N hn b hb
  have ep := fold_eigen 1 (.inl rfl) hb
  have em := fold_eigen (-1) (.inr rfl) hb
  rw [one_mul] at ep
  rw [neg_one_mul] at em
  have hw' : ‖-w‖ = 1 := by simpa using hw
  constructor
  · by_cases h : foldV 1 b = 0
    · exact .inl h
    have e := hl.only hw hn ep h
    subst N
    exact .inr ⟨rfl,eigen_line hw hn he ep (t0 (hx.den m) _)⟩
  by_cases h : foldV (-1) b = 0
  · exact .inl h
  have e := hm.only hw' hn em h
  subst N
  exact .inr ⟨rfl,eigen_line hw' hn hy em (t0 (hz.den m) _)⟩
end Flux
end

open Matrix Complex
open scoped ComplexConjugate
noncomputable section
namespace Flux
variable {m : ℕ}

def twist (φ : ℝ) := Complex.exp (↑(φ/2)*I)
theorem unit (φ : ℝ) : ‖twist φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem real_twist (φ : ℝ) : (twist φ).re = Real.cos (φ/2) := by
  rw [twist, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

def P (m : ℕ) (Q φ t : ℝ) :=
  ‖flow (ringH m Q (twist φ)) t (Sum.inr 0) (Sum.inl 0)‖^2

def G (m : ℕ) (Q φ : ℝ) := 4*Q*decay Q^(m+2)*|Real.cos (φ/2)|

theorem exact_zero (m : ℕ) (Q φ : ℝ) :
    (∀ t, 0 ≤ t → P m Q φ t = 0) ↔ Real.cos (φ/2) = 0 := by
  simp only [P,physical,← real_twist φ]
  exact blockage m Q (unit φ)

theorem clock_bound {D B u : ℝ} (hu : 0 < u) (ht : u ≤ 1/32) (hb : 0 < B)
    (hd : |D-B| ≤ 75*u^2*B) :
    0 < D ∧ |B*(Real.pi/D)-Real.pi| ≤ 150*u^2*Real.pi := by
  have h1 : 75*u^2 ≤ 1/2 := by nlinarith
  have h2 := (abs_le.mp hd).1
  have h3 : B ≤ 2*D := by linarith [mul_le_mul_of_nonneg_right h1 hb.le]
  have hp : 0 < D := by linarith
  refine ⟨hp,?_⟩
  rw [show B*(Real.pi/D)-Real.pi = (B-D)*Real.pi/D by field_simp; ring,
    abs_div,abs_mul,abs_sub_comm,abs_of_pos Real.pi_pos,abs_of_pos hp,div_le_iff₀ hp]
  calc
    _ ≤ (75*u^2*B)*Real.pi := mul_le_mul_of_nonneg_right hd Real.pi_pos.le
    _ ≤ (75*u^2*(2*D))*Real.pi := by gcongr
    _ = _ := by ring

theorem uniform (m : ℕ) (Q φ : ℝ) (hq : 64 ≤ Q) :
    ∃ L M, TopPair m Q (twist φ) L M ∧
    |(|L-M| - G m Q φ)| ≤ (300/Q^2)*G m Q φ ∧
    (∀ t, |P m Q φ t - Real.sin (|L-M| * t/2)^2| ≤ 128/Q^2) ∧
    (Real.cos (φ/2) ≠ 0 →
      0 < |L-M| ∧ |G m Q φ*(Real.pi/|L-M|)-Real.pi| ≤ (600/Q^2)*Real.pi ∧
      1-128/Q^2 ≤ P m Q φ (Real.pi/|L-M|)) := by
  have hp : 0 < Q := by linarith
  let u := 2/Q
  have hu : 0 < u := by unfold u; positivity
  have ht : u ≤ 1/32 := (div_le_iff₀ hp).mpr (by linarith)
  have he : Q*u = 2 := by unfold u; field_simp
  have hw := unit φ
  have hn : ‖-twist φ‖ = 1 := by simpa using hw
  obtain ⟨L,hl⟩ := makeMode m hu ht he hw
  obtain ⟨M,hm⟩ := makeMode m hu ht he hn
  have h1 := gap_bound hp hu ht he hw hl hm
  rw [show scale m Q (twist φ) = G m Q φ by
        unfold scale g a G; rw [real_twist]; ring] at h1
  have h2 : ∀ t, |P m Q φ t - Real.sin (|L-M| * t/2)^2| ≤ 128/Q^2 := by
    intro t
    rw [P,physical,show 128/Q^2 = 32*u^2 by unfold u; ring]
    exact profile he hu hw hl hm t
  refine ⟨L,M,top_pair hw hl hm,?_,h2,?_⟩
  · rw [show 300/Q^2 = 75*u^2 by unfold u; ring]
    exact h1
  intro hc
  have hb : 0 < G m Q φ := by
    have := (decay_spec hp).1
    unfold G
    positivity
  obtain ⟨hd,hd'⟩ := clock_bound hu ht hb h1
  rw [show 600/Q^2 = 150*u^2 by unfold u; ring]
  refine ⟨hd,hd',?_⟩
  have h := h2 (Real.pi/|L-M|)
  rw [mul_div_cancel₀ _ hd.ne',Real.sin_pi_div_two,one_pow] at h
  linarith [(abs_le.mp h).1]
end Flux
end



