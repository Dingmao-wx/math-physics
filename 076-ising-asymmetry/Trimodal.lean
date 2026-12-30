import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Set
namespace Trimodal

def Seven (P : ℝ → Prop) : Prop :=
  ∃ a b c d e f g : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧
    P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g

def Eight (P : ℝ → Prop) : Prop :=
  ∃ a b c d e f g h : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ g < h ∧
    P a ∧ P b ∧ P c ∧ P d ∧ P e ∧ P f ∧ P g ∧ P h

def Step (F H : ℝ → ℝ) : Prop :=
  ∀ {x y : ℝ}, x < y → F x = F y → ∃ z ∈ Ioo x y, H z = 0

theorem step_of_deriv {F H G : ℝ → ℝ} (df : ∀ x, HasDerivAt F (G x) x)
    (hz : ∀ x, G x = 0 → H x = 0) : Step F H := by
  intro x y h e
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  obtain ⟨z, m, h0⟩ := exists_hasDerivAt_eq_zero (f' := G) h hc.continuousOn e
    (fun t _ => df t)
  exact ⟨z, m, hz _ h0⟩

variable {F H : ℝ → ℝ} {v : ℝ}

theorem ceiling (s : Step F H) (bound : ¬ Seven (fun m => H m = 0)) :
    ¬ Eight (fun m => F m = v) := by
  rintro ⟨a,b,c,d,e,f,g,h,ab,bc,cd,de,ef,fg,gh,A,B,C,D,E,L,G,T⟩
  obtain ⟨p,⟨_,p2⟩,P⟩ := s ab (A.trans B.symm)
  obtain ⟨q,⟨q1,q2⟩,Q⟩ := s bc (B.trans C.symm)
  obtain ⟨r,⟨r1,r2⟩,R⟩ := s cd (C.trans D.symm)
  obtain ⟨t,⟨t1,t2⟩,T'⟩ := s de (D.trans E.symm)
  obtain ⟨u,⟨u1,u2⟩,U⟩ := s ef (E.trans L.symm)
  obtain ⟨w,⟨w1,w2⟩,W⟩ := s fg (L.trans G.symm)
  obtain ⟨z,⟨z1,_⟩,Z⟩ := s gh (G.trans T.symm)
  exact bound ⟨p,q,r,t,u,w,z,p2.trans q1,q2.trans r1,r2.trans t1,t2.trans u1,
    u2.trans w1,w2.trans z1,P,Q,R,T',U,W,Z⟩

private theorem up (hc : Continuous F) (s : Step F H) {a b x : ℝ}
    (hn : ∀ y ∈ Ioo a b, H y ≠ 0) (l : a < x) (r : x < b)
    (lo : F a < v) (hx : F x = v) : v < F b := by
  by_contra! bad
  have no : ∀ u w, a ≤ u → w ≤ b → u < w → F u = F w → False := by
    intro u w hu hw huw he
    obtain ⟨z,⟨zl,zr⟩,hz⟩ := s huw he
    exact hn z ⟨hu.trans_lt zl,zr.trans_le hw⟩ hz
  rcases lt_trichotomy (F a) (F b) with t|t|t
  · rcases bad.eq_or_lt with e|e
    · exact no x b l.le le_rfl r (hx.trans e.symm)
    obtain ⟨y,⟨yl,yr⟩,hy⟩ := intermediate_value_Ioo l.le hc.continuousOn
      (show F b ∈ Ioo (F a) (F x) from ⟨t,by rwa [hx]⟩)
    exact no y b yl.le le_rfl (yr.trans r) hy
  · exact no a b le_rfl le_rfl (l.trans r) t
  · obtain ⟨y,⟨yl,yr⟩,hy⟩ := intermediate_value_Ioo' r.le hc.continuousOn
      (show F a ∈ Ioo (F b) (F x) from ⟨t,by rwa [hx]⟩)
    exact no a y le_rfl yr.le (l.trans yl) hy.symm

private theorem down (hc : Continuous F) (s : Step F H) {a b x : ℝ}
    (hn : ∀ y ∈ Ioo a b, H y ≠ 0) (l : a < x) (r : x < b)
    (hi : v < F a) (hx : F x = v) : F b < v := by
  have sn : Step (fun t => -F t) H := by
    intro u w h e
    exact s h (neg_injective e)
  exact neg_lt_neg_iff.mp (up hc.neg sn hn l r (neg_lt_neg hi) (congrArg Neg.neg hx))

def Window (F H : ℝ → ℝ) (v : ℝ) : Prop :=
  ∃ p q r : ℝ, 0 < p ∧ p < q ∧ q < r ∧ H p = 0 ∧ H q = 0 ∧ H r = 0 ∧
    |v| < min (-F p) (min (F q) (-F r))

theorem window_iff (hc : Continuous F) (s : Step F H)
    (bound : ¬ Seven (fun m => H m = 0))
    (oddF : ∀ x, F (-x) = -F x) (evenH : ∀ x, H (-x) = H x)
    (left : ∀ t, ∃ u, u < t ∧ F u < v)
    (right : ∀ t, ∃ u, t < u ∧ v < F u) :
    Seven (fun m => F m = v) ↔ Window F H v := by
  constructor
  · rintro ⟨i,j,k,l,m,n,o,ij,jk,kl,lm,mn,no,I,J,K,L,M,N,O⟩
    obtain ⟨a,⟨a1,a2⟩,A⟩ := s ij (I.trans J.symm)
    obtain ⟨b,⟨b1,b2⟩,B⟩ := s jk (J.trans K.symm)
    obtain ⟨c,⟨c1,c2⟩,C⟩ := s kl (K.trans L.symm)
    obtain ⟨d,⟨d1,d2⟩,D⟩ := s lm (L.trans M.symm)
    obtain ⟨e,⟨e1,e2⟩,E⟩ := s mn (M.trans N.symm)
    obtain ⟨f,⟨f1,f2⟩,Zf⟩ := s no (N.trans O.symm)
    have ab := a2.trans b1
    have bc := b2.trans c1
    have cd := c2.trans d1
    have de := d2.trans e1
    have ef := e2.trans f1
    obtain ⟨t,t1,t2⟩ := left i
    have S0 := up hc s (a := t) (b := a)
      (fun z hz hz0 => bound ⟨z,a,b,c,d,e,f,hz.2,ab,bc,cd,de,ef,
        hz0,A,B,C,D,E,Zf⟩) t1 a1 t2 I
    have S1 := down hc s (a := a) (b := b)
      (fun z hz hz0 => bound ⟨a,z,b,c,d,e,f,hz.1,hz.2,bc,cd,de,ef,
        A,hz0,B,C,D,E,Zf⟩) a2 b1 S0 J
    have S2 := up hc s (a := b) (b := c)
      (fun z hz hz0 => bound ⟨a,b,z,c,d,e,f,ab,hz.1,hz.2,cd,de,ef,
        A,B,hz0,C,D,E,Zf⟩) b2 c1 S1 K
    have S3 := down hc s (a := c) (b := d)
      (fun z hz hz0 => bound ⟨a,b,c,z,d,e,f,ab,bc,hz.1,hz.2,de,ef,
        A,B,C,hz0,D,E,Zf⟩) c2 d1 S2 L
    have S4 := up hc s (a := d) (b := e)
      (fun z hz hz0 => bound ⟨a,b,c,d,z,e,f,ab,bc,cd,hz.1,hz.2,ef,
        A,B,C,D,hz0,E,Zf⟩) d2 e1 S3 M
    have S5 := down hc s (a := e) (b := f)
      (fun z hz hz0 => bound ⟨a,b,c,d,e,z,f,ab,bc,cd,de,hz.1,hz.2,
        A,B,C,D,E,hz0,Zf⟩) e2 f1 S4 N
    have eq0 : a = -f := by
      rcases lt_trichotomy a (-f) with h|h|h
      · exact (bound ⟨a,-f,-e,-d,-c,-b,-a,
          h,neg_lt_neg ef,neg_lt_neg de,neg_lt_neg cd,neg_lt_neg bc,neg_lt_neg ab,
          A,(evenH f).trans Zf,(evenH e).trans E,(evenH d).trans D,(evenH c).trans C,(evenH b).trans B,(evenH a).trans A⟩).elim
      · exact h
      · exact (bound ⟨-f,a,b,c,d,e,f,
          h,ab,bc,cd,de,ef,
          (evenH f).trans Zf,A,B,C,D,E,Zf⟩).elim
    have eq1 : b = -e := by
      rcases lt_trichotomy b (-e) with h|h|h
      · exact (bound ⟨a,b,-e,-d,-c,-b,-a,
          ab,h,neg_lt_neg de,neg_lt_neg cd,neg_lt_neg bc,neg_lt_neg ab,
          A,B,(evenH e).trans E,(evenH d).trans D,(evenH c).trans C,(evenH b).trans B,(evenH a).trans A⟩).elim
      · exact h
      · exact (bound ⟨-f,-e,b,c,d,e,f,
          neg_lt_neg ef,h,bc,cd,de,ef,
          (evenH f).trans Zf,(evenH e).trans E,B,C,D,E,Zf⟩).elim
    have eq2 : c = -d := by
      rcases lt_trichotomy c (-d) with h|h|h
      · exact (bound ⟨a,b,c,-d,-c,-b,-a,
          ab,bc,h,neg_lt_neg cd,neg_lt_neg bc,neg_lt_neg ab,
          A,B,C,(evenH d).trans D,(evenH c).trans C,(evenH b).trans B,(evenH a).trans A⟩).elim
      · exact h
      · exact (bound ⟨-f,-e,-d,c,d,e,f,
          neg_lt_neg ef,neg_lt_neg de,h,cd,de,ef,
          (evenH f).trans Zf,(evenH e).trans E,(evenH d).trans D,C,D,E,Zf⟩).elim
    rw [eq0, oddF] at S0
    rw [eq1, oddF] at S1
    rw [eq2, oddF] at S2
    refine ⟨d,e,f,by linarith only [eq2,cd],de,ef,D,E,Zf,?_⟩
    simp only [lt_min_iff, abs_lt]
    exact ⟨⟨by linarith only [S3],S2⟩,⟨S1,S4⟩,⟨by linarith only [S5],S0⟩⟩
  · rintro ⟨p,q,r,hp,pq,qr,_,_,_,hv⟩
    simp only [lt_min_iff, abs_lt] at hv
    obtain ⟨⟨pa,pb⟩,⟨qa,qb⟩,⟨ra,rb⟩⟩ := hv
    obtain ⟨t,ht,htv⟩ := left (-r)
    obtain ⟨w,hw,hwv⟩ := right r
    have s1 : v < F (-r) := by rwa [oddF]
    have s2 : F (-q) < v := by rwa [oddF]
    have s3 : v < F (-p) := by rwa [oddF]
    have s4 : F p < v := by linarith only [pa]
    have s6 : F r < v := by linarith only [ra]
    have pp : -p < p := by linarith only [hp]
    obtain ⟨i,⟨l0,r0⟩,z0⟩ := intermediate_value_Ioo ht.le hc.continuousOn
      (show v ∈ Ioo (F t) (F (-r)) from ⟨htv,s1⟩)
    obtain ⟨j,⟨l1,r1⟩,z1⟩ := intermediate_value_Ioo' (neg_lt_neg qr).le hc.continuousOn
      (show v ∈ Ioo (F (-q)) (F (-r)) from ⟨s2,s1⟩)
    obtain ⟨k,⟨l2,r2⟩,z2⟩ := intermediate_value_Ioo (neg_lt_neg pq).le hc.continuousOn
      (show v ∈ Ioo (F (-q)) (F (-p)) from ⟨s2,s3⟩)
    obtain ⟨l,⟨l3,r3⟩,z3⟩ := intermediate_value_Ioo' pp.le hc.continuousOn
      (show v ∈ Ioo (F p) (F (-p)) from ⟨s4,s3⟩)
    obtain ⟨m,⟨l4,r4⟩,z4⟩ := intermediate_value_Ioo pq.le hc.continuousOn
      (show v ∈ Ioo (F p) (F q) from ⟨s4,qb⟩)
    obtain ⟨n,⟨l5,r5⟩,z5⟩ := intermediate_value_Ioo' qr.le hc.continuousOn
      (show v ∈ Ioo (F r) (F q) from ⟨s6,qb⟩)
    obtain ⟨o,⟨l6,r6⟩,z6⟩ := intermediate_value_Ioo hw.le hc.continuousOn
      (show v ∈ Ioo (F r) (F w) from ⟨s6,hwv⟩)
    exact ⟨i,j,k,l,m,n,o,r0.trans l1,r1.trans l2,r2.trans l3,r3.trans l4,r4.trans l5,
      r5.trans l6,z0,z1,z2,z3,z4,z5,z6⟩

end Trimodal
end

noncomputable section
open Real Set
namespace Trimodal

def X (β m : ℝ) := tanh (β*m)
def D (β m : ℝ) := 1 - (X β m)^2

theorem tanh_sq_lt (x : ℝ) : tanh x ^ 2 < 1 := by
  rw [tanh_eq_sinh_div_cosh,div_pow,div_lt_iff₀ (pow_pos (cosh_pos x) 2)]
  linarith only [cosh_sq_sub_sinh_sq x]

theorem Dpos (β m : ℝ) : 0 < D β m := sub_pos.mpr (tanh_sq_lt _)

theorem tanh_inj : Function.Injective tanh := by
  intro a b h
  rw [tanh_eq_sinh_div_cosh,tanh_eq_sinh_div_cosh,
    div_eq_div_iff (cosh_pos _).ne' (cosh_pos _).ne'] at h
  apply sub_eq_zero.mp
  rw [← sinh_eq_zero,sinh_sub,mul_comm (cosh a),h,sub_self]

theorem dX (β m : ℝ) : HasDerivAt (X β) (β * D β m) m := by
  have h : HasDerivAt tanh (1 - tanh (β*m)^2) (β*m) := by
    convert (hasDerivAt_sinh (β*m)).div (hasDerivAt_cosh (β*m)) (cosh_pos _).ne' using 1
    · funext t
      exact tanh_eq_sinh_div_cosh t
    · rw [tanh_eq_sinh_div_cosh]
      field_simp [(cosh_pos (β*m)).ne']
      ring_nf
      exact (cosh_sq_sub_sinh_sq (β*m)).symm
  convert h.comp m ((hasDerivAt_id' m).const_mul β) using 1
  change β * (1 - tanh (β*m)^2) = _
  ring

theorem dD (β m : ℝ) : HasDerivAt (D β) (-(2 * X β m * (β*D β m))) m := by
  convert ((dX β m).pow 2).const_sub 1 using 1
  norm_num

def F (β b c m : ℝ) := b * (m - c * X β m) + (1-b) * ((m - X β m) / D β m)
def H (β b c m : ℝ) := 1 - b * X β m ^ 2 + 2*(1-b)*β*m*X β m -
    β*c*b*D β m ^ 2 - β*(1-b)*(1+X β m ^ 2)
def J (β b c m : ℝ) := -2*b*X β m + 2*(1-b)*(β*m + X β m / D β m) +
    4*β*c*b*(X β m * D β m) - 2*β*(1-b)*X β m
def K (β b c m : ℝ) := -2*b + 4*(1-b)/D β m ^ 2 +
    4*β*c*b*(1-3*X β m ^ 2) - 2*β*(1-b)
def N (β b c m : ℝ) := X β m * (16*(1-b)/D β m ^ 3 - 24*β*c*b)

variable (β b c m : ℝ)

theorem dF : HasDerivAt (F β b c) (H β b c m / D β m) m := by
  have u := hasDerivAt_id' m
  have x := dX β m
  convert ((u.sub (x.const_mul c)).const_mul b).add
    (((u.sub x).div (dD β m) (Dpos β m).ne').const_mul (1-b)) using 1
  unfold H
  field_simp [(Dpos β m).ne']
  unfold D
  ring

theorem dH : HasDerivAt (H β b c) (J β b c m * (β * D β m)) m := by
  have x := dX β m
  have y := x.pow 2
  have u := hasDerivAt_id' m
  convert ((((y.const_mul b).const_sub 1).add
    ((u.const_mul (2*(1-b)*β)).mul x)).sub
    (((dD β m).pow 2).const_mul (β*c*b))).sub
    ((y.const_add 1).const_mul (β*(1-b))) using 1
  unfold J
  field_simp [(Dpos β m).ne']
  unfold D
  ring

theorem dJ : HasDerivAt (J β b c) (K β b c m * (β * D β m)) m := by
  have x := dX β m
  have d := dD β m
  have u := hasDerivAt_id' m
  convert (((x.const_mul (-2*b)).add
    (((u.const_mul β).add (x.div d (Dpos β m).ne')).const_mul (2*(1-b)))).add
    ((x.mul d).const_mul (4*β*c*b))).sub (x.const_mul (2*β*(1-b))) using 1
  unfold K
  field_simp [(Dpos β m).ne']
  unfold D
  ring

theorem dK : HasDerivAt (K β b c) (N β b c m * (β * D β m)) m := by
  have h := (hasDerivAt_const m (4*(1-b))).div ((dD β m).pow 2)
    (pow_ne_zero 2 (Dpos β m).ne')
  convert (((h.const_add (-2*b)).add
    (((((dX β m).pow 2).const_mul 3).const_sub 1).const_mul (4*β*c*b)))).sub_const
    (2*β*(1-b)) using 1
  unfold N
  field_simp [(Dpos β m).ne']
  ring

theorem oddF : F β b c (-m) = -F β b c m := by
  simp only [F,D,X,mul_neg,tanh_neg,neg_sq]
  ring

theorem evenH : H β b c (-m) = H β b c m := by
  simp only [H,D,X,mul_neg,tanh_neg,neg_sq]
  ring

theorem first_step : Step (F β b c) (H β b c) := by
  apply step_of_deriv (dF β b c)
  intro t h
  exact (div_eq_zero_iff.mp h).resolve_right (Dpos β t).ne'

private theorem next_step {f g : ℝ → ℝ} (hβ : β ≠ 0)
    (df : ∀ t, HasDerivAt f (g t * (β * D β t)) t) : Step f g :=
  step_of_deriv df fun t h =>
    (mul_eq_zero.mp h).resolve_right (mul_ne_zero hβ (Dpos β t).ne')

private theorem opposite (hβ : β ≠ 0) (hb : b < 1) {u v : ℝ} (hu : u ≠ 0)
    (hv : v ≠ 0) (lt : u < v) (zu : N β b c u = 0) (zv : N β b c v = 0) :
    u = -v := by
  have nz : ∀ t : ℝ, t ≠ 0 → X β t ≠ 0 := by
    intro t ht h
    exact mul_ne_zero hβ ht (tanh_inj (h.trans tanh_zero.symm))
  have eu := sub_eq_zero.mp ((mul_eq_zero.mp zu).resolve_left (nz u hu))
  have ev := sub_eq_zero.mp ((mul_eq_zero.mp zv).resolve_left (nz v hv))
  have e := (div_eq_div_iff (pow_ne_zero 3 (Dpos β u).ne')
    (pow_ne_zero 3 (Dpos β v).ne')).mp (eu.trans ev.symm)
  have es := mul_left_cancel₀ (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0)
    (sub_pos.mpr hb).ne') e
  have ed : D β v = D β u :=
    (pow_left_inj₀ (Dpos β v).le (Dpos β u).le (by decide : 3 ≠ 0)).mp es
  have ex : X β u ^ 2 = X β v ^ 2 := by unfold D at ed; linarith only [ed]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ex with t|t
  · exact (lt.ne (mul_left_cancel₀ hβ (tanh_inj t))).elim
  · apply mul_left_cancel₀ hβ
    rw [mul_neg]
    exact tanh_inj (t.trans (tanh_neg _).symm)

theorem six_limit (hb : b < 1) : ¬ Seven (fun m => H β b c m = 0) := by
  rintro ⟨u,v,w,x,y,z,t,uv,vw,wx,xy,yz,zt,U,V,W,Q,Y,Z,T⟩
  by_cases hβ : β = 0
  · simp [H,X,hβ] at U
  have s : Step (H β b c) (J β b c) := by
    intro a d had he
    exact next_step β hβ (dH β b c) had he
  have j : Step (J β b c) (K β b c) := by
    intro a d had he
    exact next_step β hβ (dJ β b c) had he
  have k : Step (K β b c) (N β b c) := by
    intro a d had he
    exact next_step β hβ (dK β b c) had he
  obtain ⟨a0,⟨a0l,a0r⟩,a0z⟩ := s uv
    (U.trans V.symm)
  obtain ⟨a1,⟨a1l,a1r⟩,a1z⟩ := s vw
    (V.trans W.symm)
  obtain ⟨a2,⟨a2l,a2r⟩,a2z⟩ := s wx
    (W.trans Q.symm)
  obtain ⟨a3,⟨a3l,a3r⟩,a3z⟩ := s xy
    (Q.trans Y.symm)
  obtain ⟨a4,⟨a4l,a4r⟩,a4z⟩ := s yz
    (Y.trans Z.symm)
  obtain ⟨a5,⟨a5l,a5r⟩,a5z⟩ := s zt
    (Z.trans T.symm)
  obtain ⟨b0,⟨b0l,b0r⟩,b0z⟩ := j (a0r.trans a1l)
    (a0z.trans a1z.symm)
  obtain ⟨b1,⟨b1l,b1r⟩,b1z⟩ := j (a1r.trans a2l)
    (a1z.trans a2z.symm)
  obtain ⟨b2,⟨b2l,b2r⟩,b2z⟩ := j (a2r.trans a3l)
    (a2z.trans a3z.symm)
  obtain ⟨b3,⟨b3l,b3r⟩,b3z⟩ := j (a3r.trans a4l)
    (a3z.trans a4z.symm)
  obtain ⟨b4,⟨b4l,b4r⟩,b4z⟩ := j (a4r.trans a5l)
    (a4z.trans a5z.symm)
  obtain ⟨c0,⟨c0l,c0r⟩,c0z⟩ := k (b0r.trans b1l)
    (b0z.trans b1z.symm)
  obtain ⟨c1,⟨c1l,c1r⟩,c1z⟩ := k (b1r.trans b2l)
    (b1z.trans b2z.symm)
  obtain ⟨c2,⟨c2l,c2r⟩,c2z⟩ := k (b2r.trans b3l)
    (b2z.trans b3z.symm)
  obtain ⟨c3,⟨c3l,c3r⟩,c3z⟩ := k (b3r.trans b4l)
    (b3z.trans b4z.symm)
  have l := c0r.trans c1l
  have t' := c1r.trans c2l
  have r := c2r.trans c3l
  rcases lt_or_ge c1 0 with h|h
  · have e := opposite β b c hβ hb (l.trans h).ne h.ne l c0z c1z
    linarith only [l,h,e]
  · have h' := h.trans_lt t'
    have e := opposite β b c hβ hb h'.ne' (h'.trans r).ne' r c2z c3z
    linarith only [r,h',e]

end Trimodal
end

noncomputable section
open Real Set
namespace Trimodal

def Mean (β h l c r m : ℝ) :=
  l * tanh (β*(m-h)) + c * tanh (β*m) + r * tanh (β*(m+h))

private theorem plus_pos (x y : ℝ) : 0 < 1 + tanh x * tanh y := by
  nlinarith only [tanh_sq_lt x,tanh_sq_lt y,sq_nonneg (tanh x + tanh y)]

private theorem shift (x y : ℝ) :
    tanh (x+y) = (tanh x + tanh y)/(1 + tanh x * tanh y) := by
  apply (eq_div_iff (plus_pos x y).ne').mpr
  simp only [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos (x+y)).ne',(cosh_pos x).ne',(cosh_pos y).ne']
  rw [sinh_add,cosh_add]
  ring

private theorem algebra (x a l c r m : ℝ) (hs : l+c+r = 1)
    (hn : 1 - x^2 ≠ 0) (hm : 1 - x*a ≠ 0) (hp : 1 + x*a ≠ 0) :
    (1 - x*a)*(1 + x*a) *
      (m - (l*((x-a)/(1-x*a)) + c*x + r*((x+a)/(1+x*a)))) =
    (1-x^2) * (a^2 * (m-c*x) + (1-a^2)*((m-x)/(1-x^2)) - a*(r-l)) := by
  have el : l = 1-c-r := by linarith only [hs]
  rw [el]
  field_simp [hn,hm,hp]
  ring

theorem residual (β h l c r m : ℝ) (hs : l+c+r = 1) :
    ∃ k : ℝ, 0 < k ∧
      k * (m - Mean β h l c r m) =
        D β m * (F β (tanh (β*h)^2) c m - tanh (β*h)*(r-l)) := by
  have hm : 0 < 1 - tanh (β*m) * tanh (β*h) := by
    simpa only [tanh_neg,mul_neg,sub_eq_add_neg] using plus_pos (β*m) (-(β*h))
  have hp := plus_pos (β*m) (β*h)
  refine ⟨_,mul_pos hm hp,?_⟩
  unfold Mean
  rw [mul_sub β m h,mul_add β m h,sub_eq_add_neg (β*m),shift,shift,
    tanh_neg,mul_neg,← sub_eq_add_neg,← sub_eq_add_neg]
  exact algebra _ _ _ _ _ _ hs (Dpos β m).ne' hm.ne' hp.ne'

private theorem unit (x : ℝ) : -1 < tanh x ∧ tanh x < 1 := by
  constructor <;> nlinarith only [tanh_sq_lt x,sq_nonneg (tanh x + 1),sq_nonneg (tanh x - 1)]

theorem mean_bounds (β h l c r m : ℝ) (hl : 0 < l) (hc : 0 < c) (hr : 0 < r)
    (hs : l+c+r = 1) : -1 < Mean β h l c r m ∧ Mean β h l c r m < 1 := by
  have u := unit (β*(m-h))
  have v := unit (β*m)
  have w := unit (β*(m+h))
  unfold Mean
  constructor
  · linarith only [hs,mul_lt_mul_of_pos_left u.1 hl,mul_lt_mul_of_pos_left v.1 hc,
      mul_lt_mul_of_pos_left w.1 hr]
  · linarith only [hs,mul_lt_mul_of_pos_left u.2 hl,mul_lt_mul_of_pos_left v.2 hc,
      mul_lt_mul_of_pos_left w.2 hr]

/-- The exact seven-root criterion. The outer weights are l and r. -/
theorem seven_iff (β h l c r : ℝ) (hl : 0 < l) (hc : 0 < c) (hr : 0 < r)
    (hs : l+c+r = 1) :
    (Seven (fun m => m = Mean β h l c r m) ∧ ¬ Eight (fun m => m = Mean β h l c r m)) ↔
    Window (F β (tanh (β*h)^2) c) (H β (tanh (β*h)^2) c) (tanh (β*h)*(r-l)) := by
  let b := tanh (β*h)^2
  let v := tanh (β*h)*(r-l)
  have e : (fun m => m = Mean β h l c r m) = (fun m => F β b c m = v) := by
    funext m
    obtain ⟨k,hk,he⟩ := residual β h l c r m hs
    apply propext
    change m = Mean β h l c r m ↔ F β b c m = v
    refine sub_eq_zero.symm.trans (Iff.trans ?_ sub_eq_zero)
    exact (mul_eq_zero_iff_left hk.ne').symm.trans
      ((congrArg (fun x : ℝ => x = 0) he).to_iff.trans (mul_eq_zero_iff_left (Dpos β m).ne'))
  have bound := six_limit β b c (tanh_sq_lt _)
  have s : Step (F β b c) (H β b c) := by
    intro x y hxy heq
    exact first_step β b c hxy heq
  rw [e,and_iff_left (ceiling (v := v) s bound)]
  apply window_iff (continuous_iff_continuousAt.mpr fun m => (dF β b c m).continuousAt)
    s bound (oddF β b c) (evenH β b c)
  · intro t
    let m := min t (-1) - 1
    have mt : m < t := (sub_lt_self _ one_pos).trans_le (min_le_left _ _)
    have mm : m < -1 := (sub_lt_self _ one_pos).trans_le (min_le_right _ _)
    obtain ⟨k,hk,he⟩ := residual β h l c r m hs
    have hm := mm.trans (mean_bounds β h l c r m hl hc hr hs).1
    have hn := mul_neg_of_pos_of_neg hk (sub_neg.mpr hm)
    rw [he] at hn
    exact ⟨m,mt,sub_neg.mp (lt_of_not_ge fun h => (not_le_of_gt hn) (mul_nonneg (Dpos β m).le h))⟩
  · intro t
    let m := max t 1 + 1
    have mt : t < m := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)
    have mm : 1 < m := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)
    obtain ⟨k,hk,he⟩ := residual β h l c r m hs
    have hm := (mean_bounds β h l c r m hl hc hr hs).2.trans mm
    have hn := mul_pos hk (sub_pos.mpr hm)
    rw [he] at hn
    exact ⟨m,mt,sub_pos.mp (pos_of_mul_pos_right hn (Dpos β m).le)⟩

#print axioms seven_iff
#print axioms six_limit
end Trimodal
end
