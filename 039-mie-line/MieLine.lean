import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Mie
open Real

def H (k r : ℝ) := 1 - r ^ (-k)
def F (q k r : ℝ) := H k r / r ^ (q+1)
def Cut (f : ℝ → ℝ) (x y t : ℝ) : Prop :=
  f x + f (x+y) + f (x+y+t) = 0 ∧
  f y + f (x+y) + f (y+t) + f (x+y+t) = 0 ∧
  f t + f (y+t) + f (x+y+t) = 0

structure Bal (q k x y t : ℝ) : Prop where
  left : 0 < x
  mid : 0 < y
  right : 0 < t
  cuts : Cut (F q k) x y t

variable {q k x y t : ℝ}

lemma down (hk : 0 < k) (hx : 0 < x) (hxy : x < y) : y ^ (-k) < x ^ (-k) := by
  rw [rpow_neg hx.le, rpow_neg (hx.trans hxy).le]
  exact (inv_lt_inv₀ (rpow_pos_of_pos (hx.trans hxy) k) (rpow_pos_of_pos hx k)).2 (rpow_lt_rpow hx.le hxy hk)

lemma up (hk : 0 < k) (hx : 0 < x) (hxy : x < y) : H k x < H k y :=
  sub_lt_sub_left (down hk hx hxy) _

@[simp] lemma H_one (k : ℝ) : H k 1 = 0 := by simp [H]
lemma nonpos (hk : 0 < k) (hx : 0 < x) (h : x ≤ 1) : F q k x ≤ 0 := by
  have h' : H k x ≤ 0 := by
    rcases h.eq_or_lt with rfl|hl
    · simp
    · simpa using (up hk hx hl).le
  exact div_nonpos_of_nonpos_of_nonneg h' (by positivity)

lemma pos (hk : 0 < k) (h : 1 < x) : 0 < F q k x := by
  have hx : 0 < x := by linarith
  exact div_pos (by simpa using up hk zero_lt_one h) (by positivity)

lemma increasing (hq : 0 < q) (hk : 0 < k) (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ 1) : F q k x < F q k y := by
  have hy' := hx.trans hxy
  have he := nonpos (q := q) hk hy' hy
  have hd := Real.rpow_lt_rpow hx.le hxy (show 0 < q+1 by linarith)
  apply (div_lt_iff₀ (by positivity : 0 < x^(q+1))).2
  calc
    H k x < H k y := up hk hx hxy
    _ = F q k y * y^(q+1) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonpos_left hd.le he

lemma tangent (hk : 0 < k) (hx : 0 < x) : H k x ≤ k*(x-1) := by
  unfold H
  rw [rpow_def_of_pos hx]
  nlinarith [Real.add_one_le_exp (log x * -k),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hk.le]

lemma upper (hq : 0 < q) (hk : 0 < k) (hx : 0 < x) : F q k x < k := by
  rcases le_or_gt x 1 with h|h
  · exact (nonpos hk hx h).trans_lt hk
  apply (div_lt_iff₀ (by positivity : 0 < x^(q+1))).2
  rw [rpow_add_one hx.ne']
  exact (tangent hk hx).trans_lt (mul_lt_mul_of_pos_left
    (by nlinarith [one_lt_rpow h hq]) hk)

lemma small (hq : 0 < q) (hk : 0 < k) (hx : 0 < x)
    {c : ℝ} (hc : 0 ≤ c) (h : (1+c)*x ≤ 1) : F q k x ≤ -(c*k) := by
  have hx1 : x ≤ 1 := by nlinarith
  apply (div_le_iff₀ (by positivity : 0 < x^(q+1))).2
  rw [rpow_add_one hx.ne']
  have hh : x^q*x ≤ x := by nlinarith [rpow_le_one hx.le hx1 hq.le]
  apply (tangent hk hx).trans
  nlinarith [mul_le_mul_of_nonneg_left h hk.le, mul_le_mul_of_nonneg_left hh (mul_nonneg hc hk.le)]

lemma cross (hq : 0 < q) (hk : 0 < k) (e : Bal q k x y t) : 1 < x+y := by
  have hx := e.left
  have hy := e.mid
  have ht := e.right
  obtain ⟨a,b,c⟩ := e.cuts
  by_contra! hz
  have hz' := nonpos (q:=q) hk (add_pos hx hy) hz
  have h2 : 1 < (1+1)*x := by
    by_contra! hh
    linarith [small hq hk hx zero_le_one hh, upper hq hk (add_pos (add_pos hx hy) ht)]
  have hxy := increasing hq hk hy (show y < x by linarith) (by linarith)
  have hv : 1 < y+t := by
    by_contra! hh
    linarith [nonpos (q:=q) hk (add_pos hy ht) hh]
  have ht1 : t ≤ 1 := by
    by_contra! hh
    linarith [pos (q:=q) hk hh, pos (q:=q) hk hv, pos (q:=q) hk (show 1 < x+y+t by linarith)]
  linarith [increasing hq hk hx (show x < t by linarith) ht1, pos (q:=q) hk hv]

lemma flipBal (e : Bal q k x y t) : Bal q k t y x := by
  refine ⟨e.right,e.mid,e.left,?_⟩
  obtain ⟨a,b,c⟩ := e.cuts
  unfold Cut
  rw [show t+y+x=x+y+t by ring, add_comm t y, add_comm y x]
  exact ⟨c, by linarith, a⟩

lemma longs (hq : 0 < q) (hk : 0 < k) (e : Bal q k x y t) :
    0 < F q k (x+y) ∧ 0 < F q k (y+t) ∧ 0 < F q k (x+y+t) := by
  have hz := cross hq hk e
  have hv := cross hq hk (flipBal e)
  exact ⟨pos hk hz, pos hk (by linarith), pos hk (by linarith [e.right])⟩

lemma orderGap (hq : 0 < q) (hk : 0 < k) (e : Bal q k x y x) : y < x ∧ x < 1 := by
  obtain ⟨hz,hv,hw⟩ := longs hq hk e
  obtain ⟨a,b,_⟩ := e.cuts
  have aux : ∀ r : ℝ, F q k r < 0 → r < 1 := by
    intro r hr
    by_contra! hh
    rcases hh.eq_or_lt with h|h
    · subst r; simp [F] at hr
    · linarith [pos (q:=q) hk h]
  refine ⟨?_,aux x (by linarith)⟩
  by_contra! h
  rcases h.eq_or_lt with h|h
  · subst y; linarith
  · linarith [increasing hq hk e.left h (aux y (by linarith)).le]

end Mie
end
noncomputable section
namespace Mie
open Real
variable {q k x y t X Y T : ℝ}

/-- Perspective of the power q+1, minus its linear part. -/
def D (q x X : ℝ) := X * (x/X)^(q+1) - x

lemma subadd (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hY : 0 < Y) :
    D q (x+y) (X+Y) ≤ D q x X + D q y Y := by
  have h := (convexOn_rpow (show 1 ≤ q+1 by linarith)).2
    (show x/X ∈ Set.Ici (0:ℝ) from (div_pos hx hX).le)
    (show y/Y ∈ Set.Ici (0:ℝ) from (div_pos hy hY).le)
    (show 0 ≤ X/(X+Y) by positivity) (show 0 ≤ Y/(X+Y) by positivity)
    (by rw [← add_div, div_self (by positivity)])
  simp only [smul_eq_mul] at h
  rw [show X/(X+Y)*(x/X) + Y/(X+Y)*(y/Y) = (x+y)/(X+Y) by field_simp; ring] at h
  have g := mul_le_mul_of_nonneg_left h (add_pos hX hY).le
  rw [mul_add, ← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (add_pos hX hY).ne',
      ← mul_assoc (X+Y), ← mul_div_assoc, mul_div_cancel_left₀ _ (add_pos hX hY).ne'] at g
  unfold D
  linarith only [g]

def cost (q k x X : ℝ) := F q k x * D q x X

lemma cost_eq (q k : ℝ) (hx : 0 < x) (hX : 0 < X) :
    cost q k x X = H k x * (X^(-q) - x^(-q)) := by
  unfold cost F D
  rw [div_rpow hx.le hX.le, rpow_add_one hx.ne', rpow_add_one hX.ne',
    rpow_neg hx.le, rpow_neg hX.le]
  have h1 := Real.rpow_pos_of_pos hx q
  have h2 := Real.rpow_pos_of_pos hX q
  field_simp
  ring

lemma compareCost (hq : 0 < q) (hk : 0 < k) (e : Bal q k x y t)
    (hX : 0 < X) (hY : 0 < Y) (hT : 0 < T) :
    cost q k x X + cost q k y Y + cost q k t T + cost q k (x+y) (X+Y) +
      cost q k (y+t) (Y+T) + cost q k (x+y+t) (X+Y+T) ≤ 0 := by
  obtain ⟨a,b,c⟩ := e.cuts
  obtain ⟨hz,hv,hw⟩ := longs hq hk e
  have gz := subadd hq e.left e.mid hX hY
  have gv := subadd hq e.mid e.right hY hT
  have gw := (subadd hq (add_pos e.left e.mid) e.right (add_pos hX hY) hT).trans
    (add_le_add gz le_rfl)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left gz hz.le, mul_le_mul_of_nonneg_left gv hv.le,
    mul_le_mul_of_nonneg_left gw hw.le, congrArg (· * D q x X) a,
    congrArg (· * D q y Y) b, congrArg (· * D q t T) c]

lemma pairStrict (hq : 0 < q) (hk : 0 < k) (hx : 0 < x) (hX : 0 < X) (h : x < X) :
    0 < cost q k x X + cost q k X x := by
  rw [cost_eq q k hx hX, cost_eq q k hX hx]
  nlinarith only [mul_pos (sub_pos.mpr (up hk hx h)) (sub_pos.mpr (down hq hx h))]

lemma pairSign (hq : 0 < q) (hk : 0 < k) (hx : 0 < x) (hX : 0 < X) :
    0 ≤ cost q k x X + cost q k X x ∧ (cost q k x X + cost q k X x ≤ 0 → x = X) := by
  rcases lt_trichotomy x X with h|h|h
  · have g := pairStrict hq hk hx hX h
    exact ⟨g.le, fun he => (not_le_of_gt g he).elim⟩
  · subst X; simp [cost_eq q k hx hx]
  · have g := pairStrict hq hk hX hx h
    rw [add_comm] at g
    exact ⟨g.le, fun he => (not_le_of_gt g he).elim⟩

theorem unique (hq : 0 < q) (hk : 0 < k) (e : Bal q k x y t) (e' : Bal q k X Y T) :
    x = X ∧ y = Y ∧ t = T := by
  have a := compareCost hq hk e e'.left e'.mid e'.right
  have b := compareCost hq hk e' e.left e.mid e.right
  have cx := pairSign hq hk e.left e'.left
  have cy := pairSign hq hk e.mid e'.mid
  have ct := pairSign hq hk e.right e'.right
  have hz := add_pos e.left e.mid
  have hZ := add_pos e'.left e'.mid
  have cz := (pairSign hq hk hz hZ).1
  have cv := (pairSign hq hk (add_pos e.mid e.right) (add_pos e'.mid e'.right)).1
  have cw := (pairSign hq hk (add_pos hz e.right) (add_pos hZ e'.right)).1
  refine ⟨cx.2 ?_, cy.2 ?_, ct.2 ?_⟩ <;> linarith only [a,b,cx.1,cy.1,ct.1,cz,cv,cw]

end Mie
end
noncomputable section
namespace Mie
open Real Set
variable {q k x y s : ℝ}

def weight (q k s : ℝ) :=
  1 + (1+s)^(-k)/(1+s)^(q+1) + (2+s)^(-k)/(2+s)^(q+1)
def scale (q k s : ℝ) := (weight q 0 s / weight q k s)^((-k)⁻¹)
def middle (q k s : ℝ) :=
  let r := scale q k s
  F q k (s*r) + F q k (r+s*r) + F q k (s*r+r) + F q k (r+s*r+r)

lemma wp (q k : ℝ) (hs : 0 < s) : 0 < weight q k s := by
  unfold weight
  positivity

lemma sp (q k : ℝ) (hs : 0 < s) : 0 < scale q k s :=
  Real.rpow_pos_of_pos (div_pos (wp q 0 hs) (wp q k hs)) _

lemma scaled (q k : ℝ) (hx : 0 < x) (hy : 0 < y) :
    F q k (y*x) * x^(q+1) = (1-y^(-k)*x^(-k))/y^(q+1) := by
  unfold F H
  rw [mul_rpow hy.le hx.le, mul_rpow hy.le hx.le]
  have hp := rpow_pos_of_pos hx (q+1)
  have hp' := rpow_pos_of_pos hy (q+1)
  field_simp
  ring

lemma outer (q : ℝ) (hk : 0 < k) (hs : 0 < s) :
    let r := scale q k s
    F q k r + F q k (r+s*r) + F q k (r+s*r+r) = 0 := by
  let r := scale q k s
  have hr := sp q k hs
  have a : r^(-k)*weight q k s = weight q 0 s := by
    unfold r scale
    rw [rpow_inv_rpow (div_pos (wp q 0 hs) (wp q k hs)).le (neg_ne_zero.mpr hk.ne'),
      div_mul_cancel₀ _ (wp q k hs).ne']
  change F q k r + F q k (r+s*r) + F q k (r+s*r+r) = 0
  apply mul_right_cancel₀ (rpow_pos_of_pos hr (q+1)).ne'
  rw [add_mul, add_mul, zero_mul, show r+s*r+r = (2+s)*r by ring,
      show r+s*r = (1+s)*r by ring, scaled q k hr (by positivity),
      scaled q k hr (by positivity), show F q k r * r^(q+1) = H k r from
        div_mul_cancel₀ _ (rpow_pos_of_pos hr _).ne']
  simp only [weight, neg_zero, Real.rpow_zero] at a
  unfold H
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a]

lemma outer_lt (_hq : 0 < q) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (a : F q k x + F q k (x+y) + F q k (x+y+x) = 0) : x < 1 := by
  by_contra! h
  have h0 : 0 ≤ F q k x := by
    rcases h.eq_or_lt with h|h
    · subst x; simp [F]
    · exact (pos hk h).le
  linarith [pos (q:=q) hk (show 1 < x+y by linarith),
    pos (q:=q) hk (show 1 < x+y+x by linarith)]

lemma startNeg (hq : 0 < q) (hk : 0 < k) : middle q k (1/4) < 0 := by
  have hs : (0:ℝ) < 1/4 := by norm_num
  have hx := sp q k hs
  have hy := mul_pos hs hx
  have hu := outer_lt hq hk hx hy (outer q hk hs)
  have h := small hq hk hy (show (0:ℝ) ≤ 3 by norm_num) (by linarith)
  dsimp only [middle]
  linarith only [h, upper hq hk (add_pos hx hy), upper hq hk (add_pos hy hx),
    upper hq hk (add_pos (add_pos hx hy) hx)]

lemma endPos (hq : 0 < q) (hk : 0 < k) : 0 < middle q k 1 := by
  have hx := sp q k zero_lt_one
  have a := outer q hk zero_lt_one
  simp only [one_mul] at a
  have hg : 1 < scale q k 1 + scale q k 1 := by
    by_contra! h
    linarith [small hq hk hx zero_le_one (by linarith), nonpos (q:=q) hk (add_pos hx hx) h,
      upper hq hk (add_pos (add_pos hx hx) hx)]
  simp only [middle, one_mul]
  linarith [pos (q:=q) hk hg]

lemma contMid (q k : ℝ) : ContinuousOn (middle q k) (Icc (1/4) 1) := by
  intro s hs
  have hp : 0 < s := by linarith [hs.1]
  have hw : ∀ l : ℝ, ContinuousAt (weight q l) s := by
    intro l
    unfold weight
    fun_prop (disch := first | positivity | left; positivity)
  have hr : ContinuousAt (scale q k) s :=
    ((hw 0).div (hw k) (wp q k hp).ne').rpow_const
      (.inl (div_pos (wp q 0 hp) (wp q k hp)).ne')
  have h := sp q k hp
  apply ContinuousAt.continuousWithinAt
  unfold middle F H
  fun_prop (disch := first | positivity | left; positivity)

theorem existsBal (hq : 0 < q) (hk : 0 < k) : ∃ x y : ℝ, Bal q k x y x := by
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc (show (1:ℝ)/4 ≤ 1 by norm_num)
    (contMid q k) (show 0 ∈ Icc (middle q k (1/4)) (middle q k 1) from
      ⟨(startNeg hq hk).le, (endPos hq hk).le⟩)
  have hp : 0 < s := by linarith [hs.1]
  have hx := sp q k hp
  have a := outer q hk hp
  refine ⟨scale q k s,s*scale q k s,hx,mul_pos hp hx,hx,a,h,?_⟩
  rw [add_comm (s*scale q k s) (scale q k s)]
  exact a

end Mie
end
noncomputable section
namespace Mie
open Real
variable {q k c p r x y t : ℝ} {V : ℝ → ℝ}

def potential (p r : ℝ) := r ^ (-(2*p)) - 2*r^(-p)
def normalized (q k r : ℝ) := r^(-(q+k))/(q+k) - r^(-q)/q

structure Law (V : ℝ → ℝ) (q k c : ℝ) : Prop where
  hq : 0 < q
  hk : 0 < k
  hc : 0 < c
  diff : ∀ r : ℝ, 0 < r → HasDerivAt V (c * F q k r) r

lemma normLaw (hq : 0 < q) (hk : 0 < k) : Law (normalized q k) q k 1 := by
  refine ⟨hq,hk,zero_lt_one,?_⟩
  intro r hr
  have a := (Real.hasDerivAt_rpow_const (p:=-(q+k)) (Or.inl hr.ne')).div_const (q+k)
  have b := (Real.hasDerivAt_rpow_const (p:=-q) (Or.inl hr.ne')).div_const q
  unfold normalized
  convert a.sub b using 1
  unfold F H
  rw [rpow_sub_one hr.ne', rpow_sub_one hr.ne', show -(q+k) = -q + -k by ring, rpow_add hr (-q) (-k),
    rpow_neg hr.le q, rpow_add_one hr.ne']
  have hp := rpow_pos_of_pos hr q
  have hs := add_pos hq hk
  field_simp
  ring

lemma mieLaw (hp : 0 < p) : Law (potential p) p p (2*p) := by
  refine ⟨hp,hp,by positivity,?_⟩
  intro r hr
  have h := ((normLaw hp hp).diff r hr).const_mul (2*p)
  rw [one_mul] at h
  have e : potential p = fun z => (2*p) * normalized p p z := by
    funext z
    unfold potential normalized
    rw [← two_mul p]
    field_simp
    ring
  rw [e]
  exact h

def radius (r a b s : ℝ) := √((r+s*a)^2+(s*b)^2)

lemma radDiff (r a b s : ℝ) (h : 0 < radius r a b s) :
    HasDerivAt (radius r a b) (((r+s*a)*a+s*b*b)/radius r a b s) s := by
  have hn : (r+s*a)^2+(s*b)^2 ≠ 0 := (Real.sqrt_pos.1 h).ne'
  have d := ((((hasDerivAt_id' s).mul_const a).const_add r).pow 2).add
    (((hasDerivAt_id' s).mul_const b).pow 2)
  unfold radius
  convert d.sqrt hn using 1
  ring

@[simp] lemma radZero (hr : 0 < r) (a b : ℝ) : radius r a b 0 = r := by
  simp [radius, Real.sqrt_sq hr.le]

def edge (V : ℝ → ℝ) (r a b s : ℝ) := V (radius r a b s)

lemma first (L : Law V q k c) (hr : 0 < r) (a b : ℝ) :
    HasDerivAt (edge V r a b) (c*F q k r*a) 0 := by
  have h : 0 < radius r a b 0 := by rwa [radZero hr]
  have d := (L.diff _ h).comp 0 (radDiff r a b 0 h)
  simpa [Function.comp_def, edge, radZero hr, mul_div_cancel_left₀ _ hr.ne'] using d

lemma second (L : Law V q k c) (hr : 0 < r) (b : ℝ) :
    HasDerivAt (deriv (edge V r 0 b)) (c * (F q k r / r * b^2)) 0 := by
  have hp : ∀ s : ℝ, 0 < radius r 0 b s := by
    intro s
    simp only [radius,mul_zero,add_zero]
    positivity
  have eq : deriv (edge V r 0 b) = fun s =>
      (c * F q k (radius r 0 b s) / radius r 0 b s * b^2) * s := by
    funext s
    have h := ((L.diff _ (hp s)).comp s (radDiff r 0 b s (hp s))).deriv
    change deriv (V ∘ radius r 0 b) s = _
    rw [h]
    ring
  rw [eq]
  have hd := (radDiff r 0 b 0 (hp 0)).differentiableAt
  have hn := (hp 0).ne'
  have hd' : DifferentiableAt ℝ (fun s => c * F q k (radius r 0 b s) /
      radius r 0 b s * b^2) 0 := by
    have hd1 := hd.rpow_const (p:=-k) (.inl hn)
    have hd2 := hd.rpow_const (p:=q+1) (.inl hn)
    have hF := ((differentiableAt_const (1:ℝ)).sub hd1).div hd2
      (rpow_pos_of_pos (hp 0) _).ne'
    exact (((hF.const_mul c).div hd hn).mul_const _)
  convert hd'.hasDerivAt.mul (hasDerivAt_id' (0:ℝ)) using 1
  simp only [radZero hr, mul_zero, zero_add, mul_one]
  ring

end Mie
end
noncomputable section
namespace Mie
variable {q k c p r x y t : ℝ} {V : ℝ → ℝ}

/-- The six-pair energy along a straight variation. The last six
arguments before s are successive axial and transverse differences. -/
def energy (V : ℝ → ℝ) (x y t u v w U W Z s : ℝ) :=
  edge V x u U s + edge V y v W s + edge V t w Z s +
  edge V (x+y) (u+v) (U+W) s + edge V (y+t) (v+w) (W+Z) s +
  edge V (x+y+t) (u+v+w) (U+W+Z) s

def Stat (V : ℝ → ℝ) (x y t : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < t ∧ ∀ u v w U W Z : ℝ,
    HasDerivAt (energy V x y t u v w U W Z) 0 0

theorem stat_iff (L : Law V q k c) : Stat V x y t ↔ Bal q k x y t := by
  have diff (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (u v w U W Z : ℝ) :
      HasDerivAt (energy V x y t u v w U W Z)
        (c * ((F q k x + F q k (x+y) + F q k (x+y+t))*u +
          (F q k y + F q k (x+y) + F q k (y+t) + F q k (x+y+t))*v +
          (F q k t + F q k (y+t) + F q k (x+y+t))*w)) 0 := by
    unfold energy
    convert (((((first L hx u U).add (first L hy v W)).add (first L ht w Z)).add
      (first L (add_pos hx hy) (u+v) (U+W))).add (first L (add_pos hy ht) (v+w) (W+Z))).add
      (first L (add_pos (add_pos hx hy) ht) (u+v+w) (U+W+Z)) using 1
    ring
  constructor
  · rintro ⟨hx,hy,ht,h⟩
    have g (u v w : ℝ) := (mul_eq_zero.mp
      ((diff hx hy ht u v w 0 0 0).unique (h u v w 0 0 0))).resolve_left L.hc.ne'
    refine ⟨hx,hy,ht,?_,?_,?_⟩
    · simpa using g 1 0 0
    · simpa using g 0 1 0
    · simpa using g 0 0 1
  · intro e
    obtain ⟨a,b,d⟩ := e.cuts
    refine ⟨e.left,e.mid,e.right,?_⟩
    intro u v w U W Z
    simpa only [a,b,d,zero_mul,add_zero,mul_zero] using diff e.left e.mid e.right u v w U W Z

structure Twice (f : ℝ → ℝ) (b : ℝ) : Prop where
  smooth : Differentiable ℝ f
  atZero : HasDerivAt (deriv f) b 0

lemma Twice.add {f g : ℝ → ℝ} {a b : ℝ} (h : Twice f a) (j : Twice g b) :
    Twice (fun s => f s + g s) (a+b) := by
  refine ⟨h.smooth.add j.smooth,?_⟩
  have e : deriv (fun s => f s + g s) = fun s => deriv f s + deriv g s := by
    funext s
    exact ((h.smooth s).hasDerivAt.add (j.smooth s).hasDerivAt).deriv
  rw [e]
  exact h.atZero.add j.atZero

lemma edgeTwice (L : Law V q k c) (hr : 0 < r) (b : ℝ) :
    Twice (edge V r 0 b) (c * (F q k r / r * b^2)) := by
  refine ⟨?_, second L hr b⟩
  intro s
  have h : 0 < radius r 0 b s := by
    simp only [radius,mul_zero,add_zero]
    positivity
  exact ((L.diff _ h).comp s (radDiff r 0 b s h)).differentiableAt

def Q (f : ℝ → ℝ) (x y t U W Z : ℝ) :=
  f x / x * U^2 + f y / y * W^2 + f t / t * Z^2 +
  f (x+y)/(x+y)*(U+W)^2 + f (y+t)/(y+t)*(W+Z)^2 +
  f (x+y+t)/(x+y+t)*(U+W+Z)^2

lemma hessian (L : Law V q k c) (e : Bal q k x y t) (U W Z : ℝ) :
    HasDerivAt (deriv (energy V x y t 0 0 0 U W Z)) (c * Q (F q k) x y t U W Z) 0 := by
  have hx := e.left
  have hy := e.mid
  have ht := e.right
  have d := (((((edgeTwice L hx U).add (edgeTwice L hy W)).add (edgeTwice L ht Z)).add
    (edgeTwice L (add_pos hx hy) (U+W))).add (edgeTwice L (add_pos hy ht) (W+Z))).add
    (edgeTwice L (add_pos (add_pos hx hy) ht) (U+W+Z))
  change HasDerivAt (deriv (fun s => energy V x y t 0 0 0 U W Z s)) _ 0
  simpa only [energy,zero_add,Q,mul_add] using d.atZero

end Mie
end
noncomputable section
namespace Mie
variable {q k c x y t : ℝ} {V : ℝ → ℝ}

lemma two (f u v : ℝ) (hx : 0 < x) (hy : 0 < y) :
    f/(x+y)*(x*u+y*v)^2 = f*(x*u^2+y*v^2) - f/(x+y)*x*y*(u-v)^2 := by
  have h := add_pos hx hy
  field_simp
  ring

lemma three (f u v w : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    f/(x+y+t)*(x*u+y*v+t*w)^2 = f*(x*u^2+y*v^2+t*w^2) -
    f/(x+y+t)*(x*y*(u-v)^2+y*t*(v-w)^2+x*t*(u-w)^2) := by
  have h := add_pos (add_pos hx hy) ht
  field_simp
  ring

lemma oneEdge (f u : ℝ) (hx : 0 < x) : f/x*(x*u)^2 = f*x*u^2 := by
  field_simp
  ring

lemma reduceQ (e : Bal q k x y t) (u v w : ℝ) :
    let f := F q k
    Q f x y t (x*u) (y*v) (t*w) =
      -((f (x+y)/(x+y)+f (x+y+t)/(x+y+t))*x*y*(u-v)^2 +
        (f (y+t)/(y+t)+f (x+y+t)/(x+y+t))*y*t*(v-w)^2 +
        f (x+y+t)/(x+y+t)*x*t*(u-w)^2) := by
  have hx := e.left
  have hy := e.mid
  have ht := e.right
  obtain ⟨a,b,d⟩ := e.cuts
  dsimp only [Q]
  rw [oneEdge _ u hx,oneEdge _ v hy,oneEdge _ w ht,two _ u v hx hy,
    two _ v w hy ht,three _ u v w hx hy ht]
  linear_combination x*u^2*a + y*v^2*b + t*w^2*d

abbrev Four := ℝ × ℝ × ℝ × ℝ

/-- First height, central slope and two successive slope drops. -/
def liftY (x y t : ℝ) (m : Four) : Four :=
  let a := m.1
  let b := a+x*(m.2.1+m.2.2.1)
  let d := b+y*m.2.1
  (a,b,d,d+t*(m.2.1-m.2.2.2))

def readY (x y t : ℝ) (z : Four) : Four :=
  let v := (z.2.2.1-z.2.1)/y
  (z.1,v,(z.2.1-z.1)/x-v,v-(z.2.2.2-z.2.2.1)/t)

lemma coords (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    Function.LeftInverse (readY x y t) (liftY x y t) ∧
    Function.RightInverse (readY x y t) (liftY x y t) := by
  constructor <;> rintro ⟨a,b,d,g⟩ <;>
    simp only [readY,liftY,add_sub_cancel_left,mul_div_cancel_left₀ _ hx.ne',
      mul_div_cancel_left₀ _ hy.ne',mul_div_cancel_left₀ _ ht.ne',Prod.mk.injEq] <;>
    (repeat' constructor) <;> field_simp <;> ring

/-- Actual energy along the vertical displacement z. -/
def vertical (V : ℝ → ℝ) (x y t : ℝ) (z : Four) :=
  energy V x y t 0 0 0 (z.2.1-z.1) (z.2.2.1-z.2.1) (z.2.2.2-z.2.2.1)

def IndexTwo (V : ℝ → ℝ) (x y t : ℝ) : Prop :=
  (Function.LeftInverse (readY x y t) (liftY x y t) ∧
   Function.RightInverse (readY x y t) (liftY x y t)) ∧
  ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ ∀ a b d g : ℝ,
    HasDerivAt (deriv (vertical V x y t (liftY x y t (a,b,d,g))))
      (-(A*d^2+B*g^2+C*(d+g)^2)) 0

theorem transverse (L : Law V q k c) (e : Bal q k x y t) : IndexTwo V x y t := by
  have hx := e.left
  have hy := e.mid
  have ht := e.right
  obtain ⟨hz,hv,hw⟩ := longs L.hq L.hk e
  have hc := L.hc
  refine ⟨coords hx hy ht,
    c*((F q k (x+y)/(x+y)+F q k (x+y+t)/(x+y+t))*x*y),
    c*((F q k (y+t)/(y+t)+F q k (x+y+t)/(x+y+t))*y*t),
    c*(F q k (x+y+t)/(x+y+t)*x*t), by positivity, by positivity, by positivity, ?_⟩
  intro a b d g
  simp only [vertical,liftY,add_sub_cancel_left]
  have h := hessian L e (x*(b+d)) (y*b) (t*(b-g))
  rw [reduceQ e] at h
  convert h using 1
  ring

lemma signForm {A B C : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (d g : ℝ) :
    (d = 0 ∧ g = 0 ∧ -(A*d^2+B*g^2+C*(d+g)^2) = 0) ∨
      -(A*d^2+B*g^2+C*(d+g)^2) < 0 := by
  by_cases hd : d = 0
  · by_cases hg : g = 0
    · simp [hd,hg]
    · right; exact neg_neg_of_pos (by positivity)
  · right; exact neg_neg_of_pos (by positivity)

end Mie
end
noncomputable section
namespace Mie
variable {q k c p : ℝ} {V : ℝ → ℝ}

/-- An invertible shear followed by the height reconstruction. -/
def basisY (x y t l : ℝ)
    (hi : Function.LeftInverse (readY x y t) (liftY x y t) ∧
      Function.RightInverse (readY x y t) (liftY x y t)) : Four ≃ₗ[ℝ] Four where
  toFun m := liftY x y t (m.1,m.2.1,m.2.2.1-l*m.2.2.2,m.2.2.2)
  invFun z :=
    let m := readY x y t z
    (m.1,m.2.1,m.2.2.1+l*m.2.2.2,m.2.2.2)
  left_inv := by
    rintro ⟨a,b,u,v⟩
    dsimp only
    rw [hi.1]
    simp
  right_inv := by
    intro z
    dsimp only
    simp only [add_sub_cancel_right]
    exact hi.2 z
  map_add' := by
    intro m n
    ext <;> simp [liftY] <;> ring
  map_smul' := by
    intro a m
    ext <;> simp [liftY] <;> ring

/-- Two zero coordinates and two strictly negative diagonal entries. -/
theorem inertia {x y t : ℝ} (h : IndexTwo V x y t) :
    ∃ (E : Four ≃ₗ[ℝ] Four) (P R : ℝ), 0 < P ∧ 0 < R ∧ ∀ a b u v : ℝ,
      HasDerivAt (deriv (vertical V x y t (E (a,b,u,v)))) (-(P*u^2+R*v^2)) 0 := by
  obtain ⟨hi,A,B,C,ha,hb,hc,hq⟩ := h
  have hp := add_pos ha hc
  refine ⟨basisY x y t (C/(A+C)) hi, A+C, B+A*C/(A+C), hp, by positivity, ?_⟩
  intro a b u v
  have eq : (A+C)*u^2+(B+A*C/(A+C))*v^2 =
      A*(u-C/(A+C)*v)^2+B*v^2+C*(u-C/(A+C)*v+v)^2 := by
    field_simp
    ring
  rw [eq]
  exact hq a b (u-C/(A+C)*v) v

/-- Classification without a symmetry hypothesis, in ordered gaps. -/
def Classification (V : ℝ → ℝ) : Prop :=
  ∃ x y : ℝ, 0 < y ∧ y < x ∧ x < 1 ∧
    (∀ X Y T : ℝ, Stat V X Y T ↔ X = x ∧ Y = y ∧ T = x) ∧
    IndexTwo V x y x

theorem classify (L : Law V q k c) : Classification V := by
  obtain ⟨x,y,e⟩ := existsBal L.hq L.hk
  obtain ⟨a,b⟩ := orderGap L.hq L.hk e
  refine ⟨x,y,e.mid,a,b,?_,transverse L e⟩
  intro X Y T
  rw [stat_iff L]
  constructor
  · exact fun h => unique L.hq L.hk h e
  · rintro ⟨rfl,rfl,rfl⟩
    exact e

theorem generalMie (hq : 0 < q) (hk : 0 < k) : Classification (normalized q k) :=
  classify (normLaw hq hk)

def symmetric (p a b : ℝ) : Prop :=
  0 < a ∧ a < b ∧ Stat (potential p) (b-a) (2*a) (b-a)

theorem mieFour (hp : 0 < p) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 3 < b/a ∧
      (∀ A B : ℝ, symmetric p A B ↔ A = a ∧ B = b) ∧
      IndexTwo (potential p) (b-a) (2*a) (b-a) := by
  obtain ⟨x,y,hy,hyx,_,h,j⟩ := classify (mieLaw hp)
  have ha : 0 < y/2 := by linarith
  have hb : y/2 < x+y/2 := by linarith
  refine ⟨y/2,x+y/2,ha,hb,(lt_div_iff₀ ha).2 (by linarith),?_,?_⟩
  · intro A B
    unfold symmetric
    rw [h]
    constructor
    · rintro ⟨_,_,hx,he,_⟩
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      exact ⟨ha,hb,by ring,by ring,by ring⟩
  · rw [add_sub_cancel_right, show 2*(y/2)=y by ring]; exact j

theorem uniqueRatio (hp : 0 < p) :
    ∃! r : ℝ, ∃ a b : ℝ, symmetric p a b ∧ b/a = r := by
  obtain ⟨a,b,_,_,_,h,_⟩ := mieFour hp
  refine ⟨b/a, ⟨a,b,(h a b).2 ⟨rfl,rfl⟩,rfl⟩,?_⟩
  rintro r ⟨A,B,e,rfl⟩
  obtain ⟨rfl,rfl⟩ := (h A B).1 e
  rfl

theorem mieInertia (hp : 0 < p) {a b : ℝ} (e : symmetric p a b) :
    ∃ (E : Four ≃ₗ[ℝ] Four) (P R : ℝ), 0 < P ∧ 0 < R ∧ ∀ i j u v : ℝ,
      HasDerivAt (deriv (vertical (potential p) (b-a) (2*a) (b-a) (E (i,j,u,v))))
        (-(P*u^2+R*v^2)) 0 :=
  inertia (transverse (mieLaw hp) ((stat_iff (mieLaw hp)).mp e.2.2))

#print axioms mieInertia
#print axioms generalMie
#print axioms mieFour
#print axioms uniqueRatio
#print axioms signForm

end Mie
end
