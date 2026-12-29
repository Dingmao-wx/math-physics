import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Fourier.AddCircle

namespace Broom
open scoped NumberTheorySymbols
open ZMod

private lemma oddSq {n : ℕ} (hn : Odd n) : n^2 % 8 = 1 := by
  rw [Nat.odd_iff] at hn
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [pow_two, Nat.mul_mod]
  rcases h with h|h|h|h <;> rw [h]

private lemma negativeSquare {x a n : ℕ} (hc : x.Coprime n)
    (hd : n ∣ x^2 + a) : J(-(a : ℤ) | n) = 1 := by
  have he : (-(a : ℤ)) % n = (x : ℤ)^2 % n := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have ht : (n : ℤ) ∣ (x : ℤ)^2 + a := by exact_mod_cast hd
    convert ht.neg_right using 1
    ring
  rw [jacobiSym.mod_left' he]
  apply jacobiSym.sq_one'
  simpa [Int.gcd, Nat.Coprime] using hc

private lemma reciprocity {s p L : ℕ} (hs : s % 8 = 7) (hl : 0 < L)
    (hp : p.Coprime L) (hd : L ∣ p^2 + s) : J(L | s) = 1 := by
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases ho : L % 2 = 1
    · have he : J(L | s) = J(-(s : ℤ) | L) := by
        rw [jacobiSym.neg _ (Nat.odd_iff.mpr ho)]
        rcases Nat.odd_mod_four_iff.mp ho with h|h
        · rw [χ₄_nat_one_mod_four h, one_mul,
              jacobiSym.quadratic_reciprocity_one_mod_four h os]
        · rw [χ₄_nat_three_mod_four h, neg_one_mul,
              jacobiSym.quadratic_reciprocity_three_mod_four h (show s % 4 = 3 by omega)]
      exact he.trans (negativeSquare hp hd)
    · have h2 : 2 ∣ L := by omega
      obtain ⟨l,rfl⟩ := h2
      have hd' : l ∣ 2*l := dvd_mul_left _ _
      have htwo : J(2 | s) = 1 := by
        rw [jacobiSym.at_two os, χ₈_nat_mod_eight, hs]
        decide
      rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, htwo, one_mul]
      exact ih l (by omega) (by omega) (hp.of_dvd_right hd') (hd'.trans hd)

private lemma contradictionQR {h s L p q : ℕ}
    (hh : h % 8 = 7) (oq : Odd q) (hl : 0 < L)
    (hp : p.Coprime L) (hq : L.Coprime q)
    (he : p^2 + L = q^2) (hs : q^2 = h*s) (hd : L ∣ h+1) : False := by
  have hs7 : s % 8 = 7 := by
    have H := oddSq oq
    rw [hs, Nat.mul_mod, hh] at H
    omega
  have hd' : L ∣ p^2 + s := by
    have H := dvd_mul_of_dvd_left hd s
    rw [add_mul, one_mul, ← hs, ← he] at H
    rw [show p^2 + L + s = p^2 + s + L by ring] at H
    exact (Nat.dvd_add_iff_left (dvd_refl L)).mpr H
  have js := reciprocity hs7 hl hp hd'
  have jh : J(L | h) * J(L | s) = 1 := by
    rw [← jacobiSym.mul_right' _ (by omega : h ≠ 0) (by omega : s ≠ 0), ← hs,
        jacobiSym.pow_right]
    apply jacobiSym.sq_one
    simpa [Int.gcd, Nat.Coprime] using hq
  rw [js, mul_one] at jh
  have hp' : p.Coprime h := by
    have H : h.Coprime L := (show h.Coprime (h+1) by simp).of_dvd_right hd
    have H' : h ∣ p^2 + L := by rw [he, hs]; exact dvd_mul_right _ _
    apply Nat.coprime_iff_gcd_eq_one.mpr
    have hg := Nat.gcd_dvd_right p h
    have h1 := hg.trans H'
    have h2 := (Nat.gcd_dvd_left p h).trans (dvd_pow_self p (by decide : 2 ≠ 0))
    have h3 := (Nat.dvd_add_iff_right h2).mpr h1
    exact Nat.eq_one_of_dvd_one (H.gcd_eq_one ▸ Nat.dvd_gcd hg h3 : p.gcd h ∣ 1)
  have jn := negativeSquare hp' (a := L) (by rw [he, hs]; exact dvd_mul_right _ _)
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), χ₄_nat_three_mod_four (by omega), jh] at jn
  norm_num at jn


private lemma reduced {h e p q : ℕ} (op : Odd p) (oq : Odd q) (cop : p.Coprime q)
    (he : p^2 * (e*h) + (h+1)*q^2 = q^2 * (e*h)) : False := by
  have hqpos : 0 < q := oq.pos
  have hlt : p^2 < q^2 := by
    by_contra! hn
    have H := Nat.mul_le_mul_right (e*h) hn
    have H' : 0 < (h+1)*q^2 := by positivity
    omega
  let L := q^2 - p^2
  have hl : 0 < L := Nat.sub_pos_of_lt hlt
  have hL : p^2 + L = q^2 := Nat.add_sub_of_le hlt.le
  have he' : L * (e*h) = (h+1)*q^2 := by
    rw [← hL, add_mul (p^2) L] at he
    rw [← hL]
    exact (Nat.add_left_cancel he).symm
  have hp : p.Coprime L := by
    have H : (p^2).Coprime L :=
      (Nat.coprime_sub_self_right hlt.le).mpr ((cop.pow_left 2).pow_right 2)
    exact H.of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hq : L.Coprime q := by
    have H : L.Coprime (q^2) := by
      rw [← hL, Nat.coprime_add_self_right]
      exact (hp.pow_left 2).symm
    exact H.of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hd : L ∣ h+1 := (hq.pow_right 2).dvd_mul_right.mp
    (by rw [← he']; exact dvd_mul_right _ _)
  have hs : h ∣ q^2 := (show h.Coprime (h+1) by simp).dvd_mul_left.mp
    (by rw [← he']; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have h8 : h % 8 = 7 := by
    have h1 := oddSq op
    have h2 := oddSq oq
    have h3 : 8 ∣ L := by omega
    have h4 := h3.trans hd
    omega
  obtain ⟨s,hs⟩ := hs
  exact contradictionQR h8 oq hl hp hq hL hs hd

theorem noOddRatio {h e p q : ℕ} (op : Odd p) (oq : Odd q)
    (he : p^2 * (e*h) + (h+1)*q^2 = q^2 * (e*h)) : False := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q op.pos
  have hp : g * (p/g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hq : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have op' : Odd (p/g) := (Nat.odd_mul.mp (show Odd (g * (p/g)) by rw [hp]; exact op)).2
  have oq' : Odd (q/g) := (Nat.odd_mul.mp (show Odd (g * (q/g)) by rw [hq]; exact oq)).2
  apply reduced (h := h) (e := e) op' oq' (Nat.coprime_div_gcd_div_gcd hg)
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
  rw [mul_add, ← mul_assoc, ← mul_pow, hp, mul_left_comm (g^2) (h+1),
      ← mul_pow, hq, ← mul_assoc (g^2), ← mul_pow, hq]
  exact he

end Broom

noncomputable section
namespace Broom
open Set Filter Topology UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type} [Fintype d]

private lemma translate (n : d → ℤ) (z x : UnitAddTorus d) :
    mFourier n (z+x) = mFourier n z * mFourier n x := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma difference (x y : UnitAddTorus d)
    (h : ∀ n, mFourier n x = 1 → mFourier n y = 1)
    (P : C(UnitAddTorus d, ℂ))
    (hP : P ∈ Submodule.span ℂ (range (mFourier (d := d)))) :
    ∃ g : C(UnitAddTorus d, ℂ), ∀ z, P (z+y) - P z = g (z+x) - g z := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n,rfl⟩ := hf
    by_cases hx : mFourier n x = 1
    · exact ⟨0, fun z => by simp only [translate, h n hx, mul_one, sub_self,
                                       ContinuousMap.zero_apply]⟩
    · refine ⟨((mFourier n y - 1)/(mFourier n x - 1)) • mFourier n, fun z => ?_⟩
      simp only [ContinuousMap.smul_apply, smul_eq_mul, translate]
      have hn := sub_ne_zero.mpr hx
      field_simp
      ring
  | zero => exact ⟨0, fun _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b, fun z => ?_⟩
    simp only [ContinuousMap.add_apply]
    linear_combination ha z + hb z
  | smul c f _ hf =>
    obtain ⟨a,ha⟩ := hf
    refine ⟨c • a, fun z => ?_⟩
    simp only [ContinuousMap.smul_apply, ← smul_sub, ha]

/-- Torus approximation via uniform approximation and a maximum. -/
theorem orbit (x y : UnitAddTorus d)
    (h : ∀ n, mFourier n x = 1 → mFourier n y = 1) :
    MapClusterPt y atTop (fun n : ℕ => n • x) := by
  rw [mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples]
  let H := (AddSubgroup.zmultiples x).topologicalClosure
  change y ∈ H
  by_contra hy
  have hc : IsClosed (H : Set (UnitAddTorus d)) := isClosed_closure
  have hk := hc.isCompact
  have hd : Disjoint (H : Set (UnitAddTorus d)) ((fun z => z+y) '' (H : Set _)) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨z,hz',rfl⟩
    exact hy (by simpa using H.sub_mem hz hz')
  obtain ⟨f,hf0,hf1,_⟩ := exists_continuous_zero_one_of_isClosed hc
    (hk.image (continuous_id.add continuous_const)).isClosed hd
  let F : C(UnitAddTorus d, ℂ) := ⟨fun z => f z, Complex.continuous_ofReal.comp f.continuous⟩
  have hF : F ∈ closure (↑(Submodule.span ℂ (range (mFourier (d := d)))) :
      Set C(UnitAddTorus d, ℂ)) := by
    change F ∈ (Submodule.span ℂ (range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    trivial
  obtain ⟨P,hP,hFP⟩ := Metric.mem_closure_iff.mp hF (1/3) (by norm_num)
  obtain ⟨g,hg⟩ := difference x y h P hP
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn ⟨0,H.zero_mem⟩
    (Complex.continuous_re.comp g.continuous).continuousOn
  have hx : x ∈ H := subset_closure (AddSubgroup.mem_zmultiples x)
  have hmax : (g (z+x)).re ≤ (g z).re := hm (H.add_mem hz hx)
  have bound (w : UnitAddTorus d) : |f w - (P w).re| < 1/3 := by
    rw [dist_eq_norm] at hFP
    exact (Complex.abs_re_le_norm ((F-P) w)).trans_lt
      (((F-P).norm_coe_le_norm w).trans_lt hFP)
  have h0 : f z = 0 := hf0 hz
  have h1 : f (z+y) = 1 := hf1 ⟨z,hz,rfl⟩
  have hh := congrArg Complex.re (hg z)
  simp only [Complex.sub_re] at hh
  linarith [(abs_lt.mp (bound z)).1, (abs_lt.mp (bound (z+y))).2]

end Broom
end

noncomputable section
namespace Broom
open Filter Topology UnitAddTorus
open scoped Real
attribute [local instance] Real.fact_zero_lt_one

private theorem irr {h : ℕ} (hh : 0 < h) {u : ℝ} (hu : 0 < u)
    (hu' : u^2*(h+1) = h) : Irrational u := by
  have hn : ¬ IsSquare (h*(h+1)) := by
    rintro ⟨n, hn⟩
    rcases le_or_gt n h with hl|hl
    · nlinarith [Nat.mul_le_mul hl hl]
    · nlinarith [Nat.mul_le_mul (show h+1 ≤ n by omega) (show h+1 ≤ n by omega)]
  have ht := irrational_sqrt_natCast_iff.mpr hn
  have he : Real.sqrt (↑(h*(h+1) : ℕ)) = u * ↑(h+1 : ℕ) := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    push_cast
    linear_combination (↑h + 1) * hu'
  rw [he] at ht
  exact Irrational.of_mul_natCast _ ht

private theorem parity {h e : ℕ} (hh : 0 < h) (he : 0 < e)
    {u v : ℝ} (hu : 0 < u) (hu' : u^2*(h+1) = h)
    (hv' : v^2*e*(h+1) = h*(e:ℝ)-(h+1))
    (i j n : ℤ) (hr : (i:ℝ)*(1-v)/2 + j*(1-u)/2 = n) : Even j := by
  by_contra hj
  have oj := Int.not_even_iff_odd.mp hj
  let r := i+j-2*n
  have hr' : (i:ℝ)*v = (r:ℝ)-j*u := by
    dsimp [r]
    push_cast
    linear_combination -2 * hr
  have sq := congrArg (fun a : ℝ => a^2) hr'
  dsimp only at sq
  have hz : r = 0 := by
    by_contra hn
    have hj' : j ≠ 0 := by rintro rfl; simp at oj
    have hn' : 2*r*j*((h:ℤ)+1)*e ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn) hj')
        (by positivity)) (by positivity)
    apply ((irr hh hu hu').mul_intCast hn').ne_int
      (r^2*((h:ℤ)+1)*e+j^2*h*e-i^2*(h*e-((h:ℤ)+1)))
    push_cast
    linear_combination (↑h+1)*(e:ℝ)*sq - (i:ℝ)^2*hv' + (j:ℝ)^2*e*hu'
  have oi : Odd i := by
    rw [Int.odd_iff] at oj ⊢
    unfold r at hz
    omega
  rw [hz, Int.cast_zero] at sq
  have hbad : (j:ℝ)^2 * (e*(h:ℝ)) + (h+1)*(i:ℝ)^2 = (i:ℝ)^2 * (e*(h:ℝ)) := by
    linear_combination -(↑h+1)*(e:ℝ)*sq + (i:ℝ)^2*hv' - (j:ℝ)^2*e*hu'
  apply noOddRatio (h := h) (e := e) (Int.natAbs_odd.mpr oj) (Int.natAbs_odd.mpr oi)
  have Z : (j:ℤ)^2 * ((e:ℤ)*h) + (h+1)*i^2 = i^2 * ((e:ℤ)*h) := by exact_mod_cast hbad
  rw [← Int.natAbs_sq j, ← Int.natAbs_sq i] at Z
  exact_mod_cast Z

def point (v u : ℝ) : UnitAddTorus Bool :=
  fun b => if b then ↑((1-v)/2) else ↑((1-u)/2)

private lemma monomial (n : Bool → ℤ) (v u : ℝ) :
    mFourier n (point v u) =
      Complex.exp (((n true:ℂ)*(1-v)/2 + n false*(1-u)/2) * (2*π*Complex.I)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_bool, point, if_true,
    Bool.false_eq_true, if_false, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phases {h e : ℕ} (hh : 0 < h) (he : 0 < e)
    {u v : ℝ} (hu : 0 < u) (hu' : u^2*(h+1) = h)
    (hv' : v^2*e*(h+1) = h*(e:ℝ)-(h+1)) :
    MapClusterPt (point 1 0) atTop (fun n : ℕ => n • point v u) := by
  apply orbit
  intro n hn
  rw [monomial, Complex.exp_eq_one_iff] at hn ⊢
  obtain ⟨t,ht⟩ := hn
  have hpi : (2*π*Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have eq := mul_right_cancel₀ hpi ht
  obtain ⟨w,hw⟩ := parity hh he hu hu' hv' (n true) (n false) t (by exact_mod_cast eq)
  refine ⟨w, ?_⟩
  rw [hw]
  push_cast
  ring

end Broom
end

noncomputable section
namespace Broom
open scoped Real
open Complex (I)
variable {m k : ℕ}

abbrev Vertex (m k : ℕ) := Fin 5 ⊕ Fin m ⊕ Fin k ⊕ Fin m
abbrev State (m k : ℕ) := Vertex m k → ℂ
abbrev Op (m k : ℕ) := State m k →L[ℂ] State m k

def deg (m k : ℕ) : Vertex m k → ℝ :=
  Sum.elim ![(m:ℝ)+1,2,(k:ℝ)+2,2,(m:ℝ)+1] (fun _ => 1)

/-- The neighbor average on the five spine vertices followed by the three leaf sets. -/
def avg (f : State m k) : State m k :=
  Sum.elim ![(f (.inl 1) + ∑ i : Fin m, f (.inr (.inl i))) / (m+1:ℂ),
    (f (.inl 0) + f (.inl 2))/2,
    (f (.inl 1) + f (.inl 3) + ∑ i : Fin k, f (.inr (.inr (.inl i)))) / (k+2:ℂ),
    (f (.inl 2) + f (.inl 4))/2,
    (f (.inl 3) + ∑ i : Fin m, f (.inr (.inr (.inr i)))) / (m+1:ℂ)]
    (Sum.elim (fun _ => f (.inl 0))
      (Sum.elim (fun _ => f (.inl 2)) (fun _ => f (.inl 4))))

def avgL (m k : ℕ) : State m k →ₗ[ℂ] State m k where
  toFun := avg
  map_add' f g := by
    funext i
    rcases i with i|i|i|i
    · fin_cases i <;> simp [avg, Finset.sum_add_distrib] <;> ring
    all_goals rfl
  map_smul' c f := by
    funext i
    rcases i with i|i|i|i
    · fin_cases i <;> simp [avg, ← Finset.mul_sum] <;> ring
    all_goals rfl

def diagL (w : Vertex m k → ℂ) : State m k →ₗ[ℂ] State m k where
  toFun f i := w i * f i
  map_add' f g := by ext1 i; exact mul_add _ _ _
  map_smul' c f := by ext1 i; exact mul_left_comm _ _ _

def wt (m k : ℕ) (i : Vertex m k) : ℂ := Real.sqrt (deg m k i)
def liftV (f : State m k) : State m k := diagL (wt m k) f

/-- D^(1/2) (D^(-1) A) D^(-1/2). -/
def N (m k : ℕ) : Op m k :=
  ((diagL (wt m k)).comp ((avgL m k).comp (diagL (fun i => (wt m k i)⁻¹)))).toContinuousLinearMap

def lap (m k : ℕ) : Op m k := 1 - N m k

lemma wt_ne (i : Vertex m k) : wt m k i ≠ 0 := by
  have h : 0 < deg m k i := by
    rcases i with i|i
    · fin_cases i <;> simp [deg] <;> positivity
    · exact one_pos
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne'

lemma action (f : State m k) : N m k (liftV f) = liftV (avg f) := by
  have hf : diagL (fun i => (wt m k i)⁻¹) (liftV f) = f := by
    funext i
    exact inv_mul_cancel_left₀ (wt_ne i) _
  change liftV (avg (diagL (fun i => (wt m k i)⁻¹) (liftV f))) = _
  rw [hf]

def hub (a b c : ℂ) : State m k := Sum.elim ![a,0,b,0,c] (fun _ => 0)

lemma twice (a b c : ℂ) :
    avg (avg (hub (m:=m) (k:=k) a b c)) =
      hub (((a+b)/2 + m*a)/(m+1:ℂ)) (((a+b)/2 + (b+c)/2 + k*b)/(k+2:ℂ))
        (((b+c)/2 + m*c)/(m+1:ℂ)) := by
  funext i
  rcases i with i|i|i|i
  · fin_cases i <;> simp [avg, hub]
  all_goals simp [avg, hub]

end Broom
end

noncomputable section
namespace Broom
open scoped Real
open Complex (I)
attribute [local instance] Real.fact_zero_lt_one
variable {m k : ℕ}

def flow (m k : ℕ) (t : ℝ) : Op m k :=
  NormedSpace.exp ℂ ((t * I : ℂ) • lap m k)

private lemma exp_on (T : Op m k) (f : State m k) (z : ℂ) (hf : T f = z • f) :
    NormedSpace.exp ℂ T f = Complex.exp z • f := by
  have hp (n : ℕ) : (T^n) f = z^n • f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hf, map_smul, ih, smul_smul, pow_succ']
  rw [Complex.exp_eq_exp_ℂ]
  have hs := (ContinuousLinearMap.apply ℂ (State m k) f).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) T)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) z).smul_const f
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.smul_apply, hp, smul_smul] at hs
  simp only [smul_eq_mul] at ht
  exact hs.unique ht

private lemma pair (f : State m k) (r : ℂ) (t : ℝ)
    (hf : N m k (N m k f) = r^2 • f) :
    flow m k t (r • f + N m k f) =
      Complex.exp (t * I * (1-r)) • (r • f + N m k f) := by
  apply exp_on
  have h : lap m k (r • f + N m k f) = (1-r) • (r • f + N m k f) := by
    rw [lap, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_add,
      map_smul, hf]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [ContinuousLinearMap.smul_apply, h, smul_smul]

def symPhase (x : UnitAddCircle) : ℂ := (fourier 1 x + fourier (-1) x)/2

private lemma sample (f : State m k) (r : ℝ) (n : ℕ) (hr : 0 < r)
    (hf : N m k (N m k f) = (r:ℂ)^2 • f)
    (hz : N m k f (.inl 4) = 0) :
    flow m k (n*π) f (.inl 4) =
      symPhase (n • (↑((1-r)/2) : UnitAddCircle)) * f (.inl 4) := by
  have hp := congrFun (pair f (r:ℂ) (n*π) hf) (.inl 4)
  have hm := congrFun (pair f (-(r:ℂ)) (n*π) (by rw [neg_sq]; exact hf)) (.inl 4)
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz,
    mul_zero, add_zero, sub_neg_eq_add] at hp hm
  have hs : symPhase (n • (↑((1-r)/2) : UnitAddCircle)) =
      (Complex.exp (↑((n:ℝ)*π)*I*(1-r)) + Complex.exp (↑((n:ℝ)*π)*I*(1+r)))/2 := by
    rw [symPhase, ← AddCircle.coe_nsmul, nsmul_eq_mul, fourier_coe_apply, fourier_coe_apply]
    push_cast
    congr 2
    · congr 1
      ring
    · conv_rhs =>
        arg 1
        rw [show (n:ℂ)*π*I*(1+r) = (n:ℂ)*π*I*(r-1) + (n:ℂ)*(2*π*I) by ring]
      rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
      congr 1
      ring
  rw [hs]
  apply mul_left_cancel₀ (show (2:ℂ)*r ≠ 0 from
    mul_ne_zero (by norm_num) (by exact_mod_cast hr.ne'))
  linear_combination hp - hm

lemma hubTransfer (a b c : ℂ) (r : ℝ) (n : ℕ) (hr : 0 < r)
    (h : avg (avg (hub (m:=m) (k:=k) a b c)) = (r:ℂ)^2 • hub a b c) :
    flow m k (n*π) (liftV (hub a b c)) (.inl 4) =
      symPhase (n • (↑((1-r)/2) : UnitAddCircle)) * (wt m k (.inl 4) * c) := by
  apply sample _ _ _ hr
  · rw [action, action, h]
    exact map_smul (diagL (wt m k)) _ _
  · rw [action]
    change wt m k (.inl 4) * avg (hub a b c) (.inl 4) = 0
    simp [avg,hub]

end Broom
end

noncomputable section
namespace Broom
open scoped Real
open Set Filter Topology
attribute [local instance] Real.fact_zero_lt_one
variable {m k : ℕ}

def pulse (m k : ℕ) : State m k := Pi.single (.inl 0) 1

def amplitude (m k : ℕ) (t : ℝ) : ℂ := flow m k t (pulse m k) (.inl 4)

private lemma eigen (a b c z : ℂ)
    (ha : (a+b)/2 + m*a = (m+1:ℂ)*(z*a))
    (hb : (a+b)/2 + (b+c)/2 + k*b = (k+2:ℂ)*(z*b))
    (hc : (b+c)/2 + m*c = (m+1:ℂ)*(z*c)) :
    avg (avg (hub (m:=m) (k:=k) a b c)) = z • hub a b c := by
  have hd : (m+1:ℂ) ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  have he : (k+2:ℂ) ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
  rw [twice, ha, hb, hc, mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ he,
    mul_div_cancel_left₀ _ hd]
  funext i
  rcases i with i | i
  · fin_cases i <;> simp [hub]
  · simp [hub]

def model (D E : ℂ) (z : UnitAddTorus Bool) : ℂ :=
  (2*D + E * symPhase (z true) - (2*D+E) * symPhase (z false)) / (2*(2*D+E))

lemma formula (m k : ℕ) (n : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu' : u^2 = 1-1/(2*(m+1:ℝ))) (hv' : v^2 = 1-1/(2*(m+1:ℝ))-1/(k+2:ℝ)) :
    amplitude m k (n*π) = model (m+1) (k+2) (n • point v u) := by
  let D := (m+1:ℂ)
  let E := (k+2:ℂ)
  let S := 2*D+E
  have hd : D ≠ 0 := by unfold D; exact_mod_cast (show m+1 ≠ 0 by omega)
  have he : E ≠ 0 := by unfold E; exact_mod_cast (show k+2 ≠ 0 by omega)
  have hs : S ≠ 0 := by
    unfold S D E
    exact_mod_cast (show 2*(m+1)+(k+2) ≠ 0 by omega)
  have huC : (u:ℂ)^2 = 1-1/(2*D) := by unfold D; simpa using congrArg Complex.ofReal hu'
  have hvC : (v:ℂ)^2 = 1-1/(2*D)-1/E := by unfold D E; simpa using congrArg Complex.ofReal hv'
  have h1 := hubTransfer (m:=m) (k:=k) (2*D) (2*D) (2*D) 1 n one_pos (by
    apply eigen <;> push_cast <;> ring)
  have h2 := hubTransfer (m:=m) (k:=k) E (-(2*D)) E v n hv (by
    rw [hvC]
    apply eigen <;> field_simp <;> unfold D E <;> ring)
  have h3 := hubTransfer (m:=m) (k:=k) S 0 (-S) u n hu (by
    rw [huC]
    apply eigen <;> field_simp <;> unfold S D E <;> ring)
  have hsum : liftV (hub (2*D) (2*D) (2*D)) + liftV (hub E (-(2*D)) E) +
      liftV (hub S 0 (-S)) = (2*S*wt m k (.inl 0)) • pulse m k := by
    funext i
    rcases i with i|i
    · fin_cases i <;> simp [liftV, diagL, hub, pulse, Pi.single_apply, S] <;> ring
    · simp [liftV, diagL, hub, pulse, Pi.single_apply]
  have h := congrArg (fun f => flow m k (n*π) f (.inl 4)) hsum
  dsimp only at h
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, h1, h2, h3, map_smul,
    Pi.smul_apply, smul_eq_mul] at h
  have hw : wt m k (.inl 4) = wt m k (.inl 0) := rfl
  have h0 : symPhase (0 : UnitAddCircle) = 1 := by
    rw [symPhase, fourier_eval_zero, fourier_eval_zero]; norm_num
  rw [hw, sub_self, zero_div, AddCircle.coe_zero, smul_zero, h0] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hs)
    (wt_ne (m:=m) (k:=k) (.inl 0)))
  unfold amplitude
  rw [← h]
  change _ = 2*S*wt m k (.inl 0)*((2*D + E*symPhase (n • (↑((1-v)/2) : UnitAddCircle))
    - S*symPhase (n • (↑((1-u)/2) : UnitAddCircle))) / (2*S))
  field_simp
  unfold S
  ring

end Broom
end

noncomputable section
namespace Broom
open Filter Topology
open scoped Real
attribute [local instance] Real.fact_zero_lt_one

lemma atTarget (D E : ℂ) (hs : 2*D+E ≠ 0) : model D E (point 1 0) = 1 := by
  have h : fourier 1 (↑((1:ℝ)/2) : UnitAddCircle) = -1 := by
    rw [fourier_coe_apply, ← Complex.exp_pi_mul_I]
    push_cast
    congr 1
    ring
  have h0 : symPhase (0 : UnitAddCircle) = 1 := by
    rw [symPhase, fourier_eval_zero, fourier_eval_zero]; norm_num
  have h1 : symPhase (↑((1:ℝ)/2) : UnitAddCircle) = -1 := by
    rw [symPhase, fourier_neg, h]
    norm_num
  simp only [model, point, if_true, Bool.false_eq_true, if_false, sub_zero, sub_self,
    zero_div, AddCircle.coe_zero, h0, h1]
  field_simp
  ring

/-- A stronger conclusion than modulus convergence, with times in πℕ. -/
theorem transfer (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    MapClusterPt (1:ℂ) atTop (fun n : ℕ => amplitude m k (n*π)) := by
  let h := 2*m+1
  let e := k+2
  let a := 1-1/(2*(m+1:ℝ))
  let b := a-1/(k+2:ℝ)
  have hD : 0 < 2*(m+1:ℝ) := by positivity
  have hE : 0 < (k+2:ℝ) := by positivity
  have hA : 1/(2*(m+1:ℝ)) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  have hB : 1/(k+2:ℝ) ≤ 1/3 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [show (1:ℝ) ≤ k by exact_mod_cast hk])
  have ha : 0 < a := by unfold a; linarith
  have hb : 0 < b := by unfold b a; linarith
  have hu := Real.sqrt_pos.mpr ha
  have hv := Real.sqrt_pos.mpr hb
  have h1 := Real.sq_sqrt ha.le
  have h2 := Real.sq_sqrt hb.le
  have hu' : (Real.sqrt a)^2*((h:ℝ)+1) = h := by
    rw [h1]
    unfold h a
    push_cast
    field_simp
    ring
  have hv' : (Real.sqrt b)^2*e*((h:ℝ)+1) = h*(e:ℝ)-(h+1) := by
    rw [h2]
    unfold h e b a
    push_cast
    field_simp
    ring
  have hp := phases (show 0 < h by unfold h; omega) (show 0 < e by unfold e; omega)
    hu hu' hv'
  have hcont : Continuous (model (m+1) (k+2)) := by
    unfold model symPhase
    fun_prop
  have hs : 2*(m+1:ℂ)+(k+2) ≠ 0 := by
    exact_mod_cast (show 2*(m+1)+(k+2) ≠ 0 by omega)
  rw [mapClusterPt_iff_frequently]
  intro s hs'
  have hx : ∀ᶠ z in 𝓝 (point 1 0), model (m+1) (k+2) z ∈ s :=
    hcont.continuousAt.preimage_mem_nhds (by rwa [atTarget _ _ hs])
  exact (hp.frequently hx).mono fun n hn => by
    rw [formula m k n hu hv h1 h2]
    exact hn

def PGST (m k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T < t ∧ 1 - ε < ‖amplitude m k t‖

theorem all_pairs (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) : PGST m k := by
  intro ε hε T
  obtain ⟨N,hN⟩ := exists_nat_gt (T / π)
  have hp := transfer m k hm hk
  have h : ∀ᶠ z : ℂ in 𝓝 1, 1 - ε < ‖z‖ :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds (by simpa using hε)))
  obtain ⟨n,hn,ht⟩ := frequently_atTop.mp (hp.frequently h) N
  exact ⟨n*π, (div_lt_iff₀ Real.pi_pos).mp (hN.trans_le (by exact_mod_cast hn)), ht⟩

theorem unbounded (B : ℕ) : ∃ m k, B < m ∧ B < k ∧ PGST m k :=
  ⟨B+1,B+1,by omega,by omega,all_pairs _ _ (by omega) (by omega)⟩

#print axioms Broom.transfer
#print axioms Broom.all_pairs
#print axioms Broom.unbounded
end Broom
end
