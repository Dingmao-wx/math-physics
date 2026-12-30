import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace SSH
set_option maxHeartbeats 600000

-- Input pair at cell j is (v_{2j+1}, v_{2j}). The left ghost enforces gain.
def step (t E : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  let w := (E*v.1-v.2)/t
  (E*w-t*v.1,w)

def wave (t g E : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1,Complex.I*g)
  | j+1 => step t E (wave t g E j)

def residual (t g E : ℂ) (j : ℕ) :=
  (wave t g E j).1 + Complex.I*g*(wave t g E j).2

def Mode (m : ℕ) (t g : ℝ) (E : ℂ) := residual t g E m = 0

def Broken (m : ℕ) (t g : ℝ) := ∃ E : ℂ, Mode m t g E ∧ E.im ≠ 0
def threshold (m : ℕ) (t : ℝ) := sInf {g : ℝ | 0 ≤ g ∧ Broken m t g}

variable {R : Type*} [CommRing R]
def ab (x : R) : ℕ → R × R
  | 0 => (1,0)
  | j+1 => (x*(ab x j).1+(x^2-1)*(ab x j).2,(ab x j).1+x*(ab x j).2)
def A (m : ℕ) (x : R) := (ab x m).1
def B (m : ℕ) (x : R) := (ab x m).2
@[simp] lemma A0 (x : R) : A 0 x = 1 := rfl
@[simp] lemma B0 (x : R) : B 0 x = 0 := rfl
lemma As (m : ℕ) (x : R) : A (m+1) x = x*A m x+(x^2-1)*B m x := rfl
lemma Bs (m : ℕ) (x : R) : B (m+1) x = A m x+x*B m x := rfl
lemma At (m : ℕ) (x : R) : A (m+1) x = x*B (m+1) x-B m x := by
  rw [As,Bs]; ring

def D (m : ℕ) (b h x : R) := (1+h)*(x-b)*B m x+(1-h)*A m x
lemma recD (m : ℕ) (b h x : R) :
    D (m+2) b h x = 2*x*D (m+1) b h x - D m b h x := by
  simp only [D,As,Bs]; ring

def arg (t E : ℂ) := (1+t^2-E^2)/(2*t)
lemma resRec {t : ℂ} (ht : t ≠ 0) (g E : ℂ) (m : ℕ) :
    residual t g E (m+2) = -(2*arg t E)*residual t g E (m+1) - residual t g E m := by
  simp only [residual,wave,step,arg]
  field_simp
  ring

lemma reduce {t : ℂ} (ht : t ≠ 0) (g E : ℂ) (m : ℕ) :
    residual t g E m = (-1)^m * D m t⁻¹ (g^2) (arg t E) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [residual,wave,D,A0,B0]
    linear_combination g^2 * Complex.I_sq
  | one =>
    simp only [residual,wave,step,D,As,Bs,A0,B0,arg]
    field_simp
    ring_nf
    simp [Complex.I_sq]
  | more m ih ih' =>
    rw [resRec ht,ih,ih',recD,pow_succ,pow_succ]
    ring

lemma mode_iff {t : ℝ} (ht : 0 < t) (m : ℕ) (g : ℝ) (E : ℂ) :
    Mode m t g E ↔ D m (↑t)⁻¹ ((g:ℂ)^2) (arg t E) = 0 := by
  unfold Mode
  rw [reduce (by exact_mod_cast ht.ne')]
  simp

lemma liftD (m : ℕ) (b h x : ℝ) :
    D m (b:ℂ) h x = ↑(D m b h x) := by
  have aux : A m (x:ℂ) = ↑(A m x) ∧ B m (x:ℂ) = ↑(B m x) := by
    induction m with
    | zero => simp
    | succ n ih => simp [As,Bs,ih.1,ih.2]
  simp [D,aux.1,aux.2]

def edge (t : ℝ) := (1+t^2)/(2*t)

lemma arg_eq {t : ℝ} (ht : 0 < t) (E x : ℂ) :
    arg t E = x ↔ E^2 = 1+(t:ℂ)^2-2*t*x := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold arg
  rw [div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hn)]
  constructor <;> intro h <;> linear_combination -h

lemma rootBreak {m : ℕ} {t g : ℝ} (ht : 0 < t) {x : ℂ}
    (hx : D m (↑t)⁻¹ ((g:ℂ)^2) x = 0)
    (bad : x.im ≠ 0 ∨ edge t < x.re) : Broken m t g := by
  obtain ⟨E,hE⟩ := IsAlgClosed.exists_pow_nat_eq (1+(t:ℂ)^2-2*t*x) (by decide : 0 < 2)
  refine ⟨E,(mode_iff ht m g E).mpr ?_,?_⟩
  · rwa [(arg_eq ht E x).mpr hE]
  intro hi
  have h1 := congrArg Complex.im hE
  have h2 := congrArg Complex.re hE
  simp [pow_two,hi] at h1 h2
  rcases bad with h|h
  · apply h
    exact h1.resolve_left ht.ne'
  · rw [edge,div_lt_iff₀ (by positivity)] at h
    nlinarith [sq_nonneg E.re]

end SSH
end

noncomputable section
namespace SSH

-- The subcritical region and the first zero mode.
lemma realRoot {m : ℕ} (hm : 0 < m) {h b : ℝ} (hh : 0 ≤ h) (hl : h < 1)
    {x : ℂ} (hx : D m (b:ℂ) h x = 0) : x.im = 0 := by
  let W (k : ℕ) := (A k x).im*(B k x).re - (A k x).re*(B k x).im
  let N (k : ℕ) := (B k x).re^2 + (B k x).im^2
  have hn (k : ℕ) : 0 ≤ N k := by unfold N; positivity
  have recW (k : ℕ) : W (k+1) = x.im * (N (k+1) + N k) + W k := by
    unfold W N
    rw [At]
    simp only [Complex.sub_im,Complex.sub_re,Complex.mul_im,Complex.mul_re]
    rw [Bs]
    simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re]
    ring
  have pos : x.im^2 ≤ x.im * W m := by
    clear hx
    induction m, hm using Nat.le_induction with
    | base => simp [W,As,Bs,pow_two]
    | succ k hk ih =>
      rw [recW]
      nlinarith only [ih,mul_nonneg (sq_nonneg x.im) (add_nonneg (hn (k+1)) (hn k))]
  have hw : (1+h)*x.im*N m + (1-h)*W m = 0 := by
    have hi := congrArg Complex.im hx
    have hr := congrArg Complex.re hx
    simp [D] at hi hr
    unfold W N
    linear_combination (B m x).re*hi - (B m x).im*hr
  by_contra hc
  have hp := mul_pos (sub_pos.mpr hl) (lt_of_lt_of_le (sq_pos_of_ne_zero hc) pos)
  nlinarith only [hp,mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1+h) (sq_nonneg x.im)) (hn m),
    congrArg (fun y : ℝ => x.im*y) hw]

lemma edge_ge {t : ℝ} (ht : 0 < t) : 1 ≤ edge t := by
  rw [edge,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (t-1)]

lemma edgeD {t : ℝ} (ht : 0 < t) (h : ℝ) (m : ℕ) :
    t^m * D m t⁻¹ h (edge t) = (t^m)^2 - h := by
  induction m using Nat.twoStepInduction with
  | zero => simp [D]
  | one =>
    simp only [D,As,Bs,A0,B0,edge]
    field_simp
    ring
  | more m ih ih' =>
    rw [recD]
    have he : 2*t*edge t = 1+t^2 := by unfold edge; field_simp
    calc
      _ = (2*t*edge t)*(t^(m+1)*D (m+1) t⁻¹ h (edge t)) -
          t^2*(t^m*D m t⁻¹ h (edge t)) := by ring
      _ = _ := by rw [he,ih,ih']; ring

lemma abPos {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    0 < A k x ∧ 0 ≤ B k x := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [As,Bs]
    have ha := ih.1
    have hb := ih.2
    have hc : 0 ≤ x^2-1 := by nlinarith
    have hd : 0 < x := by linarith
    constructor <;> positivity

lemma bPos {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 0 < m) : 0 < B m x := by
  cases m with
  | zero => contradiction
  | succ n =>
    rw [Bs]
    exact add_pos_of_pos_of_nonneg (abPos hx n).1
      (mul_nonneg (by linarith) (abPos hx n).2)

lemma cross {x y : ℝ} (hx : 1 ≤ x) (hy : x < y) (m : ℕ) :
    0 ≤ A m y * B m x - A m x * B m y := by
  induction m with
  | zero => simp
  | succ n ih =>
    have h := mul_nonneg (sub_nonneg.mpr hy.le) (mul_nonneg
      (abPos (hx.trans hy.le) (n+1)).2 (abPos hx (n+1)).2)
    rw [At,At n x]
    simp only [Bs] at h ⊢
    linarith only [h,ih, mul_nonneg (sub_nonneg.mpr hy.le) (mul_nonneg
      (abPos (hx.trans hy.le) n).2 (abPos hx n).2)]

lemma noHigh {t h x : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hh : 0 ≤ h) (hl : h < 1) (hc : h ≤ (t^m)^2)
    (hx : edge t < x) : 0 < D m t⁻¹ h x := by
  have he := edge_ge ht
  have hb := bPos he hm
  have ha := bPos (he.trans hx.le) hm
  have hd : 0 ≤ D m t⁻¹ h (edge t) := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos ht m)
    rw [edgeD ht]; exact sub_nonneg.mpr hc
  apply pos_of_mul_pos_left _ hb.le
  unfold D at hd ⊢
  linarith only [mul_nonneg hd ha.le, mul_nonneg (sub_nonneg.mpr hl.le) (cross he hx m),
    mul_pos (mul_pos (by linarith : 0 < 1+h) (sub_pos.mpr hx)) (mul_pos ha hb)]

lemma safe {m : ℕ} {t g : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hg : 0 ≤ g) (hg1 : g < 1) (hgt : g < t^m) : ¬ Broken m t g := by
  rintro ⟨E,hE,hi⟩
  rw [mode_iff ht] at hE
  let x := arg t E
  have hd : D m (↑(t⁻¹) : ℂ) ↑(g^2) x = 0 := by simpa [x] using hE
  have hl : g^2 < 1 := by nlinarith
  have hr := realRoot hm (sq_nonneg g) hl hd
  have hxr : (x.re : ℂ) = x := by apply Complex.ext <;> simp [hr]
  have he := (arg_eq ht E x).mp rfl
  have he1 := congrArg Complex.im he
  have he2 := congrArg Complex.re he
  simp [pow_two,hr] at he1 he2
  have hz := (mul_eq_zero.mp (show E.re * E.im = 0 by linarith)).resolve_right hi
  have hx : edge t < x.re := by
    rw [edge,div_lt_iff₀ (by positivity)]
    rw [hz] at he2
    nlinarith [sq_pos_of_ne_zero hi]
  have hp := noHigh ht hm (sq_nonneg g) hl (by nlinarith) hx
  rw [← hxr,liftD] at hd
  exact hp.ne (Complex.ofReal_eq_zero.mp hd).symm

lemma contD (b h : ℝ) (m : ℕ) : Continuous (D m b h) := by
  have aux : Continuous (A m : ℝ → ℝ) ∧ Continuous (B m : ℝ → ℝ) := by
    induction m with
    | zero => simp only [show (A 0 : ℝ → ℝ) = fun _ => 1 from rfl,
        show (B 0 : ℝ → ℝ) = fun _ => 0 from rfl]; exact ⟨continuous_const, continuous_const⟩
    | succ n ih =>
      exact ⟨(continuous_id.mul ih.1).add (((continuous_id.pow 2).sub continuous_const).mul ih.2),
        ih.1.add (continuous_id.mul ih.2)⟩
  exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul aux.2).add
    (continuous_const.mul aux.1)

set_option maxHeartbeats 800000 in
lemma beyond {m : ℕ} {t g : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hg : t^m < g) : Broken m t g := by
  let y := edge t + (1+g^2)*t⁻¹ + 1
  have he := edge_ge ht
  have hy : edge t < y := by unfold y; linarith [show 0 < (1+g^2)*t⁻¹ by positivity]
  have hy1 := he.trans hy.le
  have lo : D m t⁻¹ (g^2) (edge t) < 0 := by
    apply neg_of_mul_neg_right _ (pow_pos ht m).le
    rw [edgeD ht]; nlinarith [pow_pos ht m]
  have up : 0 < D m t⁻¹ (g^2) y := by
    have h1 : 0 < y-(1+g^2)*t⁻¹ := by unfold y; linarith
    have h2 : 0 ≤ y*B m y - A m y := by
      cases m with
      | zero => contradiction
      | succ k => rw [At]; linarith [(abPos hy1 k).2]
    unfold D
    have eq : (1+g^2)*(y-t⁻¹)*B m y+(1-g^2)*A m y =
        (y-(1+g^2)*t⁻¹)*B m y+A m y+g^2*(y*B m y-A m y) := by ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos (mul_pos h1 (bPos hy1 hm)) (abPos hy1 m).1)
      (mul_nonneg (sq_nonneg g) h2)
  obtain ⟨x,hx,hr⟩ := intermediate_value_Ioo hy.le (contD t⁻¹ (g^2) m).continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨lo,up⟩)
  apply rootBreak ht (x := (x:ℂ)) _ (Or.inr hx.1)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, liftD, hr, Complex.ofReal_zero]

lemma bounds {m : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < m) :
    min 1 (t^m) ≤ threshold m t ∧ threshold m t ≤ t^m := by
  have pos := pow_pos ht m
  constructor
  · apply le_csInf
    · exact ⟨t^m+1,by positivity,beyond ht hm (by linarith)⟩
    rintro g ⟨hg,h⟩
    by_contra! hu
    exact safe ht hm hg (lt_min_iff.mp hu).1 (lt_min_iff.mp hu).2 h
  · apply le_of_forall_gt_imp_ge_of_dense
    intro g hg
    exact csInf_le (show BddBelow {u : ℝ | 0 ≤ u ∧ Broken m t u} from
      ⟨0,fun _ h => h.1⟩) ⟨pos.le.trans hg.le,beyond ht hm hg⟩

lemma exactWeak {m : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < m) (hw : t ≤ 1) :
    threshold m t = t^m := by
  have h := bounds ht hm
  rw [min_eq_right (pow_le_one₀ ht.le hw)] at h
  exact le_antisymm h.2 h.1

end SSH
end

noncomputable section
namespace SSH
open Polynomial

-- A nonreal root certificate from the logarithmic derivative.
lemma logSign (P : ℂ[X]) (z : ℂ) (hz : 0 < z.im)
    (h : ∀ r : ℂ, P.eval r = 0 → r.im = 0) :
    ((derivative P).eval z / P.eval z).im ≤ 0 := by
  have aux (s : Multiset ℂ) (a : ℂ)
      (hs : ∀ r ∈ s, r.im = 0) :
      let U : ℂ[X] := C a * (s.map fun r => X - C r).prod
      U.eval z ≠ 0 → ((derivative U).eval z / U.eval z).im ≤ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons r s ih =>
      let V : ℂ[X] := C a * (s.map fun r => X - C r).prod
      have hr := hs r (Multiset.mem_cons_self _ _)
      have hn : z-r ≠ 0 := sub_ne_zero.mpr (by intro e; rw [e,hr] at hz; exact lt_irrefl _ hz)
      have hi : (1/(z-r)).im ≤ 0 := by
        rw [Complex.div_im]
        simp only [Complex.one_im,Complex.one_re,Complex.sub_im,hr,zero_mul,one_mul,
          zero_div,sub_zero,zero_sub,neg_nonpos]
        exact div_nonneg hz.le (Complex.normSq_nonneg _)
      dsimp only
      rw [Multiset.map_cons,Multiset.prod_cons,mul_left_comm]
      change eval z ((X-C r)*V) ≠ 0 → _
      rw [eval_mul,eval_sub,eval_X,eval_C]
      intro he
      have hv : V.eval z ≠ 0 := (mul_ne_zero_iff.mp he).2
      have hj := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) hv
      change ((derivative ((X-C r)*V)).eval z / _).im ≤ 0
      rw [derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
        eval_add,eval_mul (p := X-C r),eval_sub,eval_X,eval_C]
      rw [show (V.eval z+(z-r)*(derivative V).eval z)/((z-r)*V.eval z) =
        1/(z-r)+(derivative V).eval z/V.eval z by field_simp; ring, Complex.add_im]
      exact add_nonpos hi hj
  have hn : P.eval z ≠ 0 := fun he => hz.ne' (h z he)
  have hs : ∀ r ∈ P.roots, r.im = 0 := by
    intro r hr
    exact h r (isRoot_of_mem_roots hr)
  have e := eq_prod_roots_of_splits_id (IsAlgClosed.splits_codomain P)
  exact (by rw [e] at hn ⊢; exact aux P.roots P.leadingCoeff hs hn)

lemma evalAB (m : ℕ) (z : ℂ) :
    eval z (A m (X : ℂ[X])) = A m z ∧ eval z (B m (X : ℂ[X])) = B m z := by
  induction m with
  | zero => simp
  | succ n ih => simp [As,Bs,ih.1,ih.2]

lemma derivAB (m : ℕ) :
    derivative (A m (X : ℂ[X])) = (m : ℂ[X]) * B m X ∧
    (1-X^2)*derivative (B m (X : ℂ[X])) = X*B m X-(m : ℂ[X])*A m X := by
  induction m with
  | zero => simp
  | succ n ih =>
    simp only [As,Bs,map_add,map_sub,derivative_mul,derivative_X,derivative_one,
      derivative_pow,Nat.cast_add,Nat.cast_one,map_natCast,ih.1]
    constructor
    · linear_combination -ih.2
    · linear_combination X * ih.2

def P (m : ℕ) (p b : ℂ) : ℂ[X] :=
  C p*(X-C b)*B m X - A m X
def Q (n p b z : ℂ) :=
  (n-p)*(1-z^2)-p*z*(z-b)+n*p^2*(z-b)^2

lemma evalP (m : ℕ) (p b z : ℂ) :
    eval z (P m p b) = p*(z-b)*B m z-A m z := by
  simp [P,(evalAB m z).1,(evalAB m z).2]

lemma elim (m : ℕ) (p b z : ℂ) :
    (1-z^2)*eval z (derivative (P m p b)) =
    m*p*(z-b)*eval z (P m p b)-Q m p b z*B m z := by
  have h := congrArg (eval z) (derivAB m).2
  simp only [eval_sub,eval_mul,eval_one,eval_pow,eval_X,eval_natCast,
    (evalAB m z).1,(evalAB m z).2] at h
  simp only [P,Q,map_sub,derivative_mul,derivative_C,derivative_X,(derivAB m).1,
    eval_mul,eval_add,eval_sub,eval_C,eval_one,eval_zero,eval_X,eval_natCast,
    (evalAB m z).1,(evalAB m z).2]
  linear_combination p*(z-b)*h

lemma upperZero {n p b : ℝ} (hn : 0 < n) (hp : 1 < p) (hb : b^2 < 1)
    (hc : (2*n-p)^2 < 4*n*(n-p)*p^2*(1-b^2)) :
    ∃ z : ℂ, 0 < z.im ∧ Q n p b z = 0 := by
  let u := n*(p^2-1)
  let v := (2*n-p)*b
  let w := (n-p)*(1-b^2)
  have hu : 0 < u := mul_pos hn (by nlinarith)
  have hd : 0 < 4*u*w-v^2 := by
    unfold u w v
    linarith only [hc, mul_pos (sq_pos_of_ne_zero (show p ≠ 0 by linarith)) (sub_pos.mpr hb)]
  let s := Real.sqrt (4*u*w-v^2)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have he : (s:ℂ)^2 = 4*(u:ℂ)*w-(v:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hd.le
  let y : ℂ := ((v:ℂ)+Complex.I*s)/(2*u)
  have hnz : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy : (u:ℂ)*y^2-v*y+w = 0 := by
    have ha : 2*(u:ℂ)*y-v = Complex.I*s := by unfold y; field_simp
    have ha2 := congrArg (fun a : ℂ => a^2) ha
    dsimp only at ha2
    rw [mul_pow,Complex.I_sq,he] at ha2
    apply (mul_eq_zero.mp (show (4*(u:ℂ))*((u:ℂ)*y^2-v*y+w) = 0 by
      linear_combination ha2)).resolve_left (mul_ne_zero (by norm_num) hnz)
  refine ⟨(b:ℂ)+y,?_,?_⟩
  · have hy' : y = (↑(v/(2*u)) : ℂ)+Complex.I*↑(s/(2*u)) := by
      unfold y
      push_cast
      ring
    rw [hy']
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
      Complex.I_re,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero]
    exact div_pos hs (mul_pos (by norm_num) hu)
  · unfold u v w at hy
    push_cast at hy
    unfold Q
    linear_combination hy

lemma fracPos {z : ℂ} (hz : 0 < z.im) {b k : ℝ} (hb : b^2 < 1) (hk : 0 < k) :
    0 < ((k:ℂ)*(z-b)/(1-z^2)).im := by
  have ha : 1-z^2 ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp [pow_two] at hi hr
    have h0 := (mul_eq_zero.mp (show z.re*z.im = 0 by linarith)).resolve_right hz.ne'
    nlinarith
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr ha)
  simp [pow_two]
  linarith only [mul_pos (mul_pos hk hz)
    (show 0 < (z.re-b)^2+z.im^2+(1-b^2) by nlinarith [sq_nonneg (z.re-b),sq_nonneg z.im])]

lemma complexRoot {m : ℕ} {b p : ℝ} (hm : 0 < m) (hp : 1 < p) (hb : b^2 < 1)
    (hc : (2*(m:ℝ)-p)^2 < 4*m*(m-p)*p^2*(1-b^2)) :
    ∃ r : ℂ, (P m p b).eval r = 0 ∧ r.im ≠ 0 := by
  by_contra! h
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨z,hz,hq⟩ := upperZero hn hp hb hc
  push_cast at hq
  have he := elim m p b z
  rw [hq,zero_mul,sub_zero] at he
  have hne : eval z (P m p b) ≠ 0 := fun e => hz.ne' (h _ e)
  have hk : 0 < (m:ℝ)*p := mul_pos hn (by linarith)
  have hpos := fracPos hz hb hk
  push_cast at hpos
  have hden : 1-z^2 ≠ 0 := by intro e; simp [e] at hpos
  have hsign := logSign (P m p b) z hz h
  rw [show eval z (derivative (P m p b)) / eval z (P m p b) =
    (m:ℂ)*p*(z-b)/(1-z^2) from
    (div_eq_div_iff hne hden).mpr (by rw [mul_comm]; exact he)] at hsign
  exact not_lt_of_ge hsign hpos

theorem strong {m : ℕ} {t p : ℝ} (hm : 0 < m) (ht : 1 < t) (hp : 1 < p)
    (hc : (2*(m:ℝ)-p)^2 < 4*m*(m-p)*p^2*(1-(t⁻¹)^2)) :
    threshold m t ≤ Real.sqrt ((p+1)/(p-1)) := by
  have ht0 : 0 < t := by linarith
  have hb : (t⁻¹)^2 < 1 := by
    rw [inv_pow,inv_lt_one₀ (by positivity)]
    nlinarith
  obtain ⟨r,hr,hi⟩ := complexRoot hm hp hb hc
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 ≤ (p+1)/(p-1) := div_nonneg (by linarith) h1.le
  apply csInf_le (show BddBelow {u : ℝ | 0 ≤ u ∧ Broken m t u} from ⟨0,fun _ h => h.1⟩)
  refine ⟨Real.sqrt_nonneg _,rootBreak ht0 (x := r) ?_ (Or.inl hi)⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt h2]
  rw [evalP] at hr
  push_cast at hr ⊢
  have hn : (p:ℂ)-1 ≠ 0 := by exact_mod_cast h1.ne'
  unfold D
  apply (mul_right_injective₀ hn)
  dsimp only
  rw [mul_zero,mul_add,← mul_assoc,← mul_assoc,← mul_assoc ((p:ℂ)-1) (1-_) _,
    show ((p:ℂ)-1)*(1+(p+1)/(p-1)) = 2*p by field_simp; ring,
    show ((p:ℂ)-1)*(1-(p+1)/(p-1)) = -2 by field_simp; ring]
  linear_combination 2*hr

end SSH
end

noncomputable section
namespace SSH
open Real Filter Topology

-- Quantitative scaling limits.
theorem weakWindow {m : ℕ} {a : ℝ} (hm : 0 < m) (ha : a ≤ 0)
    (ht : 0 < (m:ℝ)+a) :
    0 ≤ exp a - threshold m (1+a/m) ∧
    exp a - threshold m (1+a/m) ≤ exp a * a^2/(m+a) := by
  have hn : 0 < (m:ℝ) := by exact_mod_cast hm
  let t := 1+a/(m:ℝ)
  have he : t = (m+a)/m := by unfold t; field_simp
  have hp : 0 < t := he.symm ▸ div_pos ht hn
  have hw : t ≤ 1 := by unfold t; linarith [div_nonpos_of_nonpos_of_nonneg ha hn.le]
  rw [exactWeak hp hm hw]
  have hu : (m:ℝ)*log t ≤ a := by
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hn.le).trans
    unfold t; rw [add_sub_cancel_left,mul_div_cancel₀ _ hn.ne']
  have hl : a-a^2/(m+a) ≤ (m:ℝ)*log t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hn.le)
    rw [he,inv_div]
    apply le_of_eq
    field_simp
    ring
  have ht' : t^m = exp ((m:ℝ)*log t) := by rw [← log_pow,exp_log (pow_pos hp m)]
  rw [ht']
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr hu),?_⟩
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((m:ℝ)*log t-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at h
  rw [mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left hl (exp_pos a).le]

lemma windowDisc {n a : ℝ} (ha : 0 < a) (hn : 4 ≤ n)
    (h1 : a ≤ n) (h2 : 8/a ≤ n) :
    let p := n-2/a
    1 < p ∧ (2*n-p)^2 < 4*n*(n-p)*p^2*(1-((1+a/n)⁻¹)^2) := by
  intro p
  have hn0 : 0 < n := by linarith
  have h3 : 3*n ≤ 4*p := by unfold p; linarith [show 8/a = 4*(2/a) by ring]
  have hp : 1 < p := by linarith
  have hnp : p < n := by unfold p; linarith [show 0 < 2/a by positivity]
  have h4 : a/(2*n) ≤ 1-((1+a/n)⁻¹)^2 := by
    have hh : (1+a/n)⁻¹ = n/(n+a) := by rw [show 1+a/n = (n+a)/n by field_simp,inv_div]
    rw [hh,div_pow]
    rw [one_sub_div (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg ha.le (show 0 ≤ n^2-a^2 by nlinarith),
      mul_pos ha (sq_pos_of_pos hn0)]
  have h5 : (2*n-p)^2 < 4*p^2 := by
    nlinarith [mul_pos (show 0 < 3*p-2*n by linarith) (show 0 < p+2*n by linarith)]
  refine ⟨hp,h5.trans_le ?_⟩
  have h6 : 4*p^2 = 4*n*(n-p)*p^2*(a/(2*n)) := by
    unfold p
    field_simp
    ring
  rw [h6]
  exact mul_le_mul_of_nonneg_left h4 (by have := sub_pos.mpr hnp; positivity)

theorem strongWindow {m : ℕ} {a : ℝ} (ha : 0 < a) (hn : 4 ≤ (m:ℝ))
    (h1 : a ≤ (m:ℝ)) (h2 : 8/a ≤ (m:ℝ)) :
    0 ≤ threshold m (1+a/m) - 1 ∧
    threshold m (1+a/m) - 1 ≤ 1/((m:ℝ)-1-2/a) := by
  have hn0 : 0 < (m:ℝ) := by linarith
  have hm : 0 < m := by exact_mod_cast hn0
  have ht : 1 < 1+a/(m:ℝ) := by linarith [div_pos ha hn0]
  obtain ⟨hp,hc⟩ := windowDisc ha hn h1 h2
  let p := (m:ℝ)-2/a
  have hpos : 0 < p-1 := sub_pos.mpr hp
  have hsq : sqrt ((p+1)/(p-1)) ≤ 1+1/(p-1) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [show (p+1)/(p-1) = 1+2/(p-1) by field_simp; ring]
    linarith only [sq_nonneg (1/(p-1)),show 2/(p-1) = 2*(1/(p-1)) by ring]
  have hb := (bounds (zero_lt_one.trans ht) hm).1
  rw [min_eq_left (one_le_pow₀ ht.le)] at hb
  have hu := (strong hm ht hp hc).trans hsq
  rw [show (m:ℝ)-1-2/a = p-1 by unfold p; ring]
  exact ⟨sub_nonneg.mpr hb,by linarith⟩

theorem windowLimit (a : ℝ) :
    Tendsto (fun m : ℕ => threshold m (1+a/m)) atTop (𝓝 (exp (min a 0))) := by
  have h (b c : ℝ) : Tendsto (fun m : ℕ => b/((m:ℝ)+c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases le_or_gt a 0 with ha | ha
  · rw [min_eq_left ha]
    have hl := (tendsto_const_nhds (x := exp a)).sub (h (exp a*a^2) a)
    rw [sub_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [hn.eventually (eventually_gt_atTop (-a)),eventually_gt_atTop 0] with m h1 h2
      change exp a - exp a*a^2/(m+a) ≤ threshold m (1+a/m)
      linarith only [(weakWindow h2 ha (by linarith)).2]
    · filter_upwards [hn.eventually (eventually_gt_atTop (-a)),eventually_gt_atTop 0] with m h1 h2
      exact sub_nonneg.mp (weakWindow h2 ha (by linarith)).1
  · rw [min_eq_right ha.le,exp_zero]
    have hu := (tendsto_const_nhds (x := (1:ℝ))).add (h 1 (-1-2/a))
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hn.eventually (eventually_ge_atTop 4),hn.eventually (eventually_ge_atTop a),
        hn.eventually (eventually_ge_atTop (8/a))] with m h1 h2 h3
      exact sub_nonneg.mp (strongWindow ha h1 h2 h3).1
    · filter_upwards [hn.eventually (eventually_ge_atTop 4),hn.eventually (eventually_ge_atTop a),
        hn.eventually (eventually_ge_atTop (8/a))] with m h1 h2 h3
      change threshold m (1+a/m) ≤ 1+1/((m:ℝ)+(-1-2/a))
      rw [show (m:ℝ)+(-1-2/a) = m-1-2/a by ring]
      linarith only [(strongWindow ha h1 h2 h3).2]

theorem zeroMode {t : ℝ} (ht : 0 < t) (m : ℕ) (g : ℝ) :
    Mode m t g 0 ↔ (t^m)^2 = g^2 := by
  rw [mode_iff ht,show arg t 0 = (edge t : ℂ) by simp [arg,edge],
    ← Complex.ofReal_inv, ← Complex.ofReal_pow,liftD,Complex.ofReal_eq_zero,
    ← sub_eq_zero (a := (t^m)^2) (b := g^2),← edgeD ht,mul_eq_zero]
  simp [ht.ne']

end SSH
end
#print axioms SSH.zeroMode
#print axioms SSH.bounds
#print axioms SSH.exactWeak
#print axioms SSH.strong
#print axioms SSH.weakWindow
#print axioms SSH.strongWindow
#print axioms SSH.windowLimit

noncomputable section
namespace SSH

/-- The two site equations at each cell, including both boundary conditions.
The first amplitude is normalized to one. -/
def SiteMode (m : ℕ) (t g : ℝ) (E : ℂ) :=
  ∃ u v : ℕ → ℂ, u 0 = 1 ∧ v 0 = Complex.I*g ∧ u m + Complex.I*g*v m = 0 ∧
    ∀ j < m, E*u j = v j + t*v (j+1) ∧ E*v (j+1) = t*u j + u (j+1)

theorem siteMode_iff {t : ℝ} (ht : 0 < t) (m : ℕ) (g : ℝ) (E : ℂ) :
    SiteMode m t g E ↔ Mode m t g E := by
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  constructor
  · rintro ⟨u,v,h1,h2,h3,h4⟩
    have aux : ∀ j ≤ m, wave t g E j = (u j,v j) := by
      intro j hj
      induction j with
      | zero => rw [wave,h1,h2]
      | succ j ih =>
        obtain ⟨a,b⟩ := h4 j hj
        have eq : (E*u j-v j)/t = v (j+1) := by
          rw [div_eq_iff hn]; linear_combination a
        rw [wave,ih (Nat.le_of_succ_le hj)]
        simp only [step,eq]
        exact Prod.ext (by dsimp; linear_combination b) rfl
    simpa only [Mode,residual,aux m le_rfl] using h3
  · intro h
    refine ⟨fun j => (wave t g E j).1,fun j => (wave t g E j).2,rfl,rfl,h,?_⟩
    intro j _
    simp only [wave,step]
    constructor
    · field_simp
    · ring

end SSH
end
#print axioms SSH.siteMode_iff

noncomputable section
namespace SSH
open Real Filter Topology

theorem siteWindow (c : ℝ) :
    Tendsto (fun m : ℕ => threshold m (1+c/(2*m))) atTop (𝓝 (exp (min (c/2) 0))) := by
  simpa only [div_mul_eq_div_div] using windowLimit (c/2)

theorem early : threshold 4 2 < (2:ℝ)^4 := by
  have h := strong (m := 4) (t := 2) (p := 3) (by decide) (by norm_num) (by norm_num)
    (by norm_num)
  apply lt_of_le_of_lt h
  rw [Real.sqrt_lt (by norm_num) (by norm_num)]
  norm_num

end SSH
end
#print axioms SSH.siteWindow
#print axioms SSH.early

