import Damping.Base

noncomputable section
namespace Damping
open Complex

def R (t : ℝ) := t - Real.sqrt (t^2-H)
def C (m n : ℝ) (z : ℂ) := z^3 + m*z^2 + n*z + m
def C' (m n : ℝ) (z : ℂ) := 3*z^2 + 2*m*z + n
def D (v : ℝ) := 5*v^4-60*v^3+64*v^2-36*v+4

lemma r_bounds {t : ℝ} (ht : 0 ≤ t) (hu : H < t^2) :
    0 < R t ∧ R t < t ∧ 2*t*R t = (R t)^2+H ∧ (R t)^2 < H := by
  have he := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have hr : 0 < R t := by unfold R; unfold H at *; nlinarith
  have hl : R t < t := by unfold R; linarith
  have hq : 2*t*R t = (R t)^2+H := by unfold R; linarith
  exact ⟨hr,hl,hq,by nlinarith [mul_pos (sub_pos.mpr hl) hr]⟩

lemma real_right {t d r : ℝ} (hr : 0 < r) (he : 2*t*r = r^2+H) (hd : d*r ≠ 1/2) :
    Right (fun z => P t d (z-r)) := by
  let f (x : ℝ) := (x^2+(2*t-d)*x+2)*(x^2+(2*t+d)*x+3)-1
  have h : f (-r) = -(1/2-d*r)^2 := by
    unfold f
    unfold H at he
    linear_combination (2*t*r-r^2-7/2)*he
  have hneg : f (-r) < 0 := by rw [h]; exact neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd.symm))
  have hp : 0 < f 0 := by norm_num [f]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo (neg_nonpos.mpr hr.le) hc.continuousOn ⟨hneg,hp⟩
  refine ⟨↑x+r, ?_, by rw [add_re,ofReal_re,ofReal_re]; linarith [hx.1]⟩
  change P t d ((↑x : ℂ)+r-r) = 0
  rw [add_sub_cancel_right]
  simpa [P,f] using congrArg (fun v : ℝ => (v : ℂ)) hz

lemma cubic_left {m n : ℝ} (hm : 0 < m) (hn : 1 < n) {z : ℂ} (h : C m n z = 0) :
    z.re < 0 := by
  by_contra! hx
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [C,pow_succ] at hr hi
  have hn' : 0 < n := by linarith
  by_cases hy : z.im = 0
  · rw [hy] at hr
    have hp : 0 < z.re^3 + m*z.re^2+n*z.re+m := by positivity
    linarith
  have he : z.im^2 = 3*z.re^2+2*m*z.re+n := by
    apply mul_left_cancel₀ hy
    linarith only [hi]
  have hp : 0 < 8*z.re^3+8*m*z.re^2+2*(n+m^2)*z.re+m*(n-1) := by
    have : 0 < n-1 := by linarith
    positivity
  have he' : 8*z.re^3+8*m*z.re^2+2*(n+m^2)*z.re+m*(n-1) = 0 := by
    linear_combination -hr - (3*z.re+m)*he
  exact hp.ne' he'

def disc (m n : ℝ) := 4*(3*n-m^2)^3+(2*m^3-9*m*n+27*m)^2

lemma cubic_twin (m n : ℝ) : Twin (C m n) (C' m n) ↔ disc m n = 0 := by
  let p : ℂ := 3*n-(m:ℂ)^2
  let q : ℂ := 2*(m:ℂ)^3-9*m*n+27*m
  have hd : disc m n = 0 ↔ 4*p^3+q^2 = 0 := by
    rw [← Complex.ofReal_eq_zero]
    unfold disc p q
    push_cast
    rfl
  have aux (z : ℂ) : C m n z = 0 ∧ C' m n z = 0 ↔
      (3*z+m)^2+p = 0 ∧ 2*p*(3*z+m)+q = 0 := by
    unfold C C' p q
    constructor
    · rintro ⟨h,g⟩
      constructor
      · linear_combination 3*g
      · linear_combination 27*h-3*(3*z+m)*g
    · rintro ⟨h,g⟩
      constructor
      · linear_combination ((3*z+m)*h+g)/27
      · linear_combination h/3
  rw [hd]
  constructor
  · rintro ⟨z,h,g⟩
    obtain ⟨ha,hb⟩ := (aux z).mp ⟨h,g⟩
    linear_combination 4*p^2*ha+(q-2*p*(3*z+m))*hb
  intro h
  suffices ∃ w : ℂ, w^2+p = 0 ∧ 2*p*w+q = 0 by
    obtain ⟨w,hw⟩ := this
    refine ⟨(w-m)/3,(aux _).mpr ?_⟩
    rwa [show 3*((w-m)/3)+m = w by ring]
  by_cases hp : p = 0
  · have hq : q = 0 := by simpa [hp] using h
    exact ⟨0,by simp [hp],by simp [hq]⟩
  refine ⟨-q/(2*p),?_,?_⟩
  · field_simp
    linear_combination h
  · field_simp
    ring

lemma scale_disc {r q d : ℝ} (hr : 0 < r) (he : q*r = H-r^2) (hd : d*r = 1/2) :
    disc (2*q) (q^2+2-d^2) = 0 ↔ D (r^2) = 0 := by
  let v := r^2
  let k := H-v
  let m := 2*q
  let n := q^2+2-d^2
  have hm : m*r = 2*k := by unfold m k v; linarith
  have hn : n*r^2 = k^2+2*v-1/4 := by
    unfold n
    rw [show k = q*r from he.symm]
    unfold v
    linear_combination -(d*r+1/2)*hd
  have h : r^6*disc m n = -27*D v := by
    calc
      _ = 4*(3*(n*r^2)-(m*r)^2)^3+
          (2*(m*r)^3-9*(m*r)*(n*r^2)+27*(m*r)*v)^2 := by unfold disc v; ring
      _ = _ := by rw [hm,hn]; unfold D k H; ring
  change disc m n = 0 ↔ D v = 0
  rw [← mul_eq_zero_iff_left (pow_ne_zero 6 hr.ne'),h,mul_eq_zero_iff_left (by norm_num : (-27:ℝ) ≠ 0)]

lemma high_case {t d r : ℝ} (hr : 0 < r) (hl : r < t) (he : 2*t*r = r^2+H)
    (hd : d*r = 1/2) :
    P t d (0-r) = 0 ∧ slope t d (0-r) ≠ 0 ∧
    (∀ z : ℂ, P t d (z-r) = 0 → z = 0 ∨ z.re < 0) ∧
    (Twin (fun z => P t d (z-r)) (fun z => slope t d (z-r)) ↔ D (r^2) = 0) := by
  let q := 2*(t-r)
  let m := 2*q
  let n := q^2+2-d^2
  have hq : q*r = H-r^2 := by unfold q; linarith
  have hm : 0 < m := by unfold m q; linarith
  have hn : 1 < n := by
    have id : (n-1)*r^2 = (r^2-1)^2+1 := by
      calc
        _ = (q*r)^2 + r^2 - (d*r)^2 := by unfold n; ring
        _ = _ := by rw [hq,hd]; unfold H; ring
    apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
    linarith [sq_nonneg (r^2-1)]
  have he' := congrArg (fun x : ℝ => (x : ℂ)) he
  have hd' := congrArg (fun x : ℝ => (x : ℂ)) hd
  unfold H at he'
  push_cast at he' hd'
  have fac (z : ℂ) : P t d (z-r) = z*C m n z := by
    unfold P C m n q
    push_cast
    linear_combination (2*(t:ℂ)*r-(r:ℂ)^2-7/2-2*(z^2+2*((t:ℂ)-r)*z))*he' +
      (2*d*z-(d:ℂ)*r+1/2)*hd'
  have der (z : ℂ) : slope t d (z-r) = C m n z + z*C' m n z := by
    unfold slope C C' m n q
    push_cast
    linear_combination (-4*z-4*((t:ℂ)-r))*he' + 2*(d:ℂ)*hd'
  have hc : C m n 0 ≠ 0 := by simpa [C] using hm.ne'
  refine ⟨by rw [fac,zero_mul],by rw [der,zero_mul,add_zero]; exact hc,?_,?_⟩
  · intro z hz
    rw [fac,mul_eq_zero] at hz
    exact hz.imp_right (cubic_left hm hn)
  rw [← scale_disc hr hq hd, ← cubic_twin]
  change Twin _ _ ↔ Twin (C m n) (C' m n)
  constructor
  · rintro ⟨z,h,g⟩
    change P t d (z-r) = 0 at h
    change slope t d (z-r) = 0 at g
    rw [fac,mul_eq_zero] at h
    rw [der] at g
    have hz : z ≠ 0 := by intro e; subst z; simp [hc] at g
    have hz' := h.resolve_left hz
    rw [hz',zero_add,mul_eq_zero_iff_left hz] at g
    exact ⟨z,hz',g⟩
  · rintro ⟨z,h,g⟩
    exact ⟨z,(fac z).trans (by rw [h,mul_zero]),(der z).trans (by rw [h,g,mul_zero,add_zero])⟩



def rate (t : ℝ) := if t^2 ≤ H then t else R t
def Chosen (t d : ℝ) := if t^2 ≤ H then Low t d else d*R t = 1/2
def AtRate (t d : ℝ) :=
  (∀ x, P t d x = 0 → x.re ≤ -rate t) ∧ ∃ x, P t d x = 0 ∧ x.re = -rate t
def Optimal (t d : ℝ) :=
  Feas t d ∧ ∀ e, Feas t e → ∀ x, P t d x = 0 → ∃ y, P t e y = 0 ∧ x.re ≤ y.re
def LeadingTwin (t d : ℝ) :=
  ∃ x, P t d x = 0 ∧ slope t d x = 0 ∧ ∀ y, P t d y = 0 → y.re ≤ x.re

lemma balanced {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (h : 1/2 ≤ 2*t*r) :
    ∃ d, Feas t d ∧ d*r = 1/2 := by
  refine ⟨1/2/r,⟨sub_nonneg.mpr ((div_le_iff₀ hr).mpr h),by positivity⟩,div_mul_cancel₀ _ hr.ne'⟩

lemma selection {t : ℝ} (ht : 0 ≤ t) : ∃ d, Feas t d ∧ Chosen t d := by
  unfold Chosen
  split
  · by_cases hu : t^2 ≤ B
    · exact ⟨0,by unfold Feas; constructor <;> linarith,Or.inl ⟨rfl,hu⟩⟩
    have hb := bounds
    have hx : 1 < t^2 := hb.2.2.1.trans (lt_of_not_ge hu)
    obtain ⟨d,hf,he⟩ := balanced ht (show 0 < t by nlinarith) (by nlinarith)
    exact ⟨d,hf,Or.inr ⟨he,hb.2.1.le.trans hx.le⟩⟩
  next hu =>
    obtain ⟨hr,_,he,_⟩ := r_bounds ht (lt_of_not_ge hu)
    exact balanced ht hr (by unfold H at he; nlinarith)

lemma shift_twin (t d r : ℝ) :
    Twin (P t d) (slope t d) ↔ Twin (fun z => P t d (z-r)) (fun z => slope t d (z-r)) := by
  constructor
  · rintro ⟨z,h,g⟩
    exact ⟨z+r,by simpa using h,by simpa using g⟩
  · rintro ⟨z,h,g⟩
    exact ⟨z-r,h,g⟩

theorem split_spectrum {t d : ℝ} (ht : 0 ≤ t) (hf : Feas t d) :
    (Chosen t d ∧ AtRate t d ∧
      (LeadingTwin t d ↔ t^2 ≤ H ∧ Hit t d) ∧
      (Twin (P t d) (slope t d) ↔ (t^2 ≤ H ∧ Hit t d) ∨ (H < t^2 ∧ D (R t ^ 2) = 0))) ∨
    (¬ Chosen t d ∧ ∃ x, P t d x = 0 ∧ -rate t < x.re) := by
  unfold Chosen AtRate rate
  by_cases hu : t^2 ≤ H
  · simp only [if_true,if_pos hu,hu,true_and,not_lt.mpr hu,false_and,or_false]
    rcases low_case ht hf hu with ⟨ho,⟨⟨z,hz⟩,ha⟩,hb⟩|⟨ho,z,hz,hp⟩
    · have hall (x : ℂ) (h : P t d x = 0) : x.re = -t := by
        have hh := ha (x+t) (by simpa using h)
        rw [add_re,ofReal_re] at hh
        linarith
      have he := (shift_twin t d t).trans hb
      refine Or.inl ⟨ho,⟨fun x h => (hall x h).le,z-t,hz,hall _ hz⟩,?_,he⟩
      constructor
      · rintro ⟨x,h,g,_⟩
        exact he.mp ⟨x,h,g⟩
      intro h
      obtain ⟨x,hx,g⟩ := he.mpr h
      exact ⟨x,hx,g,fun y hy => le_of_eq ((hall y hy).trans (hall x hx).symm)⟩
    exact Or.inr ⟨ho,z-t,hz,by rw [sub_re,ofReal_re]; linarith⟩
  have hu' := lt_of_not_ge hu
  simp only [if_false,if_neg hu,hu,false_and,hu',true_and,false_or,iff_false]
  obtain ⟨hr,hl,he,_⟩ := r_bounds ht hu'
  by_cases hd : d * R t = 1/2
  · obtain ⟨h0,g0,ha,hb⟩ := high_case hr hl he hd
    have ha' (x : ℂ) (h : P t d x = 0) : x+(R t:ℂ) = 0 ∨ x.re < -R t := by
      apply (ha (x+R t) (by simpa using h)).imp_right
      rw [add_re,ofReal_re]
      intro hh; linarith
    have e0 : ((0:ℂ)-R t).re = -R t := by simp
    refine Or.inl ⟨hd,⟨?_,0-R t,h0,e0⟩,?_,(shift_twin t d (R t)).trans hb⟩
    · intro x hx
      rcases ha' x hx with h|h
      · have hh := congrArg Complex.re h
        simp at hh
        linarith
      exact h.le
    · rintro ⟨x,hx,g,h⟩
      have eq := (ha' x hx).resolve_right (not_lt.mpr (e0 ▸ h _ h0))
      apply g0
      rwa [show (0:ℂ)-R t = x by rw [← eq,add_sub_cancel_right]]
  obtain ⟨z,hz,hp⟩ := real_right hr he hd
  exact Or.inr ⟨hd,z-R t,hz,by rw [sub_re,ofReal_re]; linarith⟩

theorem best {t : ℝ} (ht : 0 ≤ t) :
    (∃ d, Optimal t d ∧ AtRate t d) ∧
    ∀ d, Feas t d → (Optimal t d ↔ Chosen t d) ∧ (AtRate t d ↔ Chosen t d) := by
  have forward (d : ℝ) (hf : Feas t d) (ho : Chosen t d) : Optimal t d ∧ AtRate t d := by
    have ha := ((split_spectrum ht hf).resolve_right (fun h => h.1 ho)).2.1
    refine ⟨⟨hf,?_⟩,ha⟩
    intro e he x hx
    rcases split_spectrum ht he with ⟨_,⟨_,y,hy,eq⟩,_⟩|⟨_,y,hy,h⟩
    · exact ⟨y,hy,(ha.1 x hx).trans eq.ge⟩
    exact ⟨y,hy,(ha.1 x hx).trans h.le⟩
  obtain ⟨e,he,ho⟩ := selection ht
  have hh := forward e he ho
  refine ⟨⟨e,hh⟩,?_⟩
  intro d hf
  refine ⟨⟨?_,fun h => (forward d hf h).1⟩,⟨?_,fun h => (forward d hf h).2⟩⟩
  · intro h
    rcases split_spectrum ht hf with h'|⟨_,x,hx,hp⟩
    · exact h'.1
    obtain ⟨y,hy,hle⟩ := h.2 e he x hx
    exact False.elim (not_le.mpr hp (hle.trans (hh.2.1 y hy)))
  intro h
  rcases split_spectrum ht hf with h'|⟨_,x,hx,hp⟩
  · exact h'.1
  exact False.elim (not_le.mpr hp (h.1 x hx))

theorem failure {t : ℝ} (ht : 0 ≤ t) :
    ((∃ d, Optimal t d ∧ LeadingTwin t d) ↔ t^2 = A ∨ t^2 = B ∨ t^2 = H) ∧
    ((∃ d, Optimal t d ∧ Twin (P t d) (slope t d)) ↔
      (t^2 = A ∨ t^2 = B ∨ t^2 = H) ∨ (H < t^2 ∧ D (R t ^ 2) = 0)) := by
  have aux (d : ℝ) (ho : Optimal t d) :=
    ((split_spectrum ht ho.1).resolve_right
      (fun h => h.1 (((best ht).2 d ho.1).1.mp ho))).2.2
  have hit (d : ℝ) (h : Hit t d) : t^2 = A ∨ t^2 = B ∨ t^2 = H := by
    rcases h with ⟨_,e⟩|⟨_,e|e⟩
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
  have lead : (∃ d, Optimal t d ∧ LeadingTwin t d) ↔ t^2 = A ∨ t^2 = B ∨ t^2 = H := by
    constructor
    · rintro ⟨d,ho,h⟩
      exact hit d (((aux d ho).1.mp h).2)
    intro h
    obtain ⟨h1,h2,h3,h4⟩ := bounds
    have hu : t^2 ≤ H := by rcases h with h|h|h <;> linarith
    suffices ∃ d, Feas t d ∧ Low t d ∧ Hit t d by
      obtain ⟨d,hf,hl,hh⟩ := this
      have ho := ((best ht).2 d hf).1.mpr (by simpa [Chosen,hu] using hl)
      exact ⟨d,ho,(aux d ho).1.mpr ⟨hu,hh⟩⟩
    by_cases hb : t^2 = B
    · exact ⟨0,by unfold Feas; constructor <;> linarith,Or.inl ⟨rfl,hb.le⟩,Or.inl ⟨rfl,hb⟩⟩
    have hh : t^2 = A ∨ t^2 = H := h.imp_right (fun hh => hh.resolve_left hb)
    have hq : A ≤ t^2 := by rcases hh with hh|hh <;> linarith
    obtain ⟨d,hf,hd⟩ := balanced ht (show 0 < t by nlinarith) (by nlinarith)
    exact ⟨d,hf,Or.inr ⟨hd,hq⟩,Or.inr ⟨hd,hh⟩⟩
  refine ⟨lead,?_⟩
  constructor
  · rintro ⟨d,ho,h⟩
    exact ((aux d ho).2.mp h).imp_left (fun h' => hit d h'.2)
  rintro (h|h)
  · obtain ⟨d,ho,x,hx,g,_⟩ := lead.mpr h
    exact ⟨d,ho,x,hx,g⟩
  obtain ⟨d,ho,_⟩ := (best ht).1
  exact ⟨d,ho,(aux d ho).2.mpr (Or.inr h)⟩
lemma d_decreasing {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ H) (h : x < y) : D y < D x := by
  unfold H at hy
  let s := 5*(x^3+x^2*y+x*y^2+y^3)-60*(x^2+x*y+y^2)+64*(x+y)-36
  have hn : 0 ≤ y := hx.trans h.le
  have hs : s < 0 := by
    have e1 := mul_nonneg (show 0 ≤ 3/2-x by linarith) (sq_nonneg x)
    have e2 := mul_nonneg (show 0 ≤ 3/2-y by linarith) (sq_nonneg y)
    have e3 := mul_nonneg (show 0 ≤ 3-x-y by linarith) (mul_nonneg hx hn)
    unfold s
    linarith only [e1,e2,e3,sq_nonneg x,sq_nonneg y,sq_nonneg (x-y),sq_nonneg (135*(x+y)-128)]
  have he : D y - D x = (y-x)*s := by unfold D s; ring
  exact sub_neg.mp (he.symm ▸ mul_neg_of_pos_of_neg (sub_pos.mpr h) hs : D y - D x < 0)

theorem exceptional : ∃! t : ℝ, 0 ≤ t ∧ H < t^2 ∧ D (R t ^ 2) = 0 := by
  have hc : Continuous D := by unfold D; fun_prop
  have hlo : D 1 < 0 := by norm_num [D]
  have hhi : 0 < D 0 := by norm_num [D]
  obtain ⟨v,⟨hv,hv'⟩,he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨hlo,hhi⟩
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hr2 : r^2 = v := Real.sq_sqrt hv.le
  let t := (v+H)/(2*r)
  have ht : 0 < t := by unfold t H; positivity
  have ht' : 2*t*r = v+H := by unfold t; field_simp; ring
  have hlt : r < t := by unfold H at ht'; nlinarith
  have hu : H < t^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne')]
  have aux (s : ℝ) (hs : 0 ≤ s) (hs' : H < s^2) (hh : R s ^ 2 = v) : s = t := by
    obtain ⟨hpos,_,heq,_⟩ := r_bounds hs hs'
    have hsr : R s = r := by nlinarith
    rw [hsr] at heq
    apply mul_right_cancel₀ hr.ne'
    linarith
  refine ⟨t,⟨ht.le,hu,?_⟩,?_⟩
  · have hh : Real.sqrt (t^2-H) = t-r := by
      have hs := Real.sq_sqrt (sub_nonneg.mpr hu.le)
      nlinarith [Real.sqrt_nonneg (t^2-H)]
    rwa [R,hh,sub_sub_cancel,hr2]
  rintro s ⟨hs,hs',hd⟩
  apply aux s hs hs'
  rcases lt_trichotomy (R s ^ 2) v with h|h|h
  · have hh := d_decreasing (sq_nonneg _) (show v ≤ H by unfold H; linarith) h
    linarith
  · exact h
  have hh := d_decreasing hv.le (r_bounds hs hs').2.2.2.le h
  linarith



def DoubleRoot (t d : ℝ) (x : ℂ) :=
  ∃ a b : ℂ, ∀ z : ℂ, P t d (x+z) = z^2*(z^2+a*z+b)

lemma double_iff (t d : ℝ) (x : ℂ) :
    DoubleRoot t d x ↔ P t d x = 0 ∧ slope t d x = 0 := by
  let u := 4*(x+t)
  let v := 6*(x+t)^2+M t d
  have exp (z : ℂ) : P t d (x+z) =
      P t d x+slope t d x*z+z^2*(z^2+u*z+v) := by
    unfold P slope u v M
    push_cast
    ring
  constructor
  · rintro ⟨a,b,h⟩
    have hx : P t d x = 0 := by simpa using h 0
    have eq (z : ℂ) := (exp z).symm.trans (h z)
    refine ⟨hx,?_⟩
    linear_combination (8*eq 1-8*eq (-1)-eq 2+eq (-2))/12
  · rintro ⟨hx,hs⟩
    exact ⟨u,v,fun z => by rw [exp,hx,hs]; ring⟩

theorem no_four (t d : ℝ) : ¬ ∃ x : ℂ, ∀ z : ℂ, P t d (x+z) = z^4 := by
  rintro ⟨x,h⟩
  have hxt : x + t = 0 := by
    have e (z : ℂ) := h z
    unfold P at e
    push_cast at e
    linear_combination (e 2-e (-2)-2*e 1+2*e (-1))/48
  have hx : x = -(t : ℂ) := eq_neg_of_add_eq_zero_left hxt
  have eq (z : ℂ) : Q (M t d) (L t d) (N t d) z = z^4 := by
    rw [← (centered t d).1]
    simpa [hx,sub_eq_add_neg,add_comm] using h z
  have e0 := eq 0
  have ep := eq 1
  have em := eq (-1)
  unfold Q at e0 ep em
  have hn : N t d = 0 := by simpa using e0
  have hm : M t d = 0 := by
    apply ofReal_eq_zero.mp
    linear_combination (ep+em)/2-e0
  have hl : L t d = 0 := by
    apply ofReal_eq_zero.mp
    linear_combination (ep-em)/2
  unfold M at hm
  unfold N at hn
  unfold L at hl
  rcases mul_eq_zero.mp hl with hd|hd
  · subst d
    have h0 : 5/2-t^2 = 0 := by linarith
    rw [h0] at hn
    norm_num at hn
  have he : d*t = 1/2 := by linarith
  rw [he] at hn
  have he' : d^2*t^2 = 1/4 := by linear_combination (d*t+1/2)*he
  have hb : 0 ≤ 5/2-t^2 := by nlinarith
  have hc : 5/2-t^2 = 1 := by nlinarith
  have ht : t^2 = 3/2 := by linarith
  rw [ht] at hm he'
  linarith

/-- The change from the physical budget to the two real parameters is bijective. -/
theorem coordinates (c a b : ℝ) (hc : a+b=c) :
    2*(c/4)-(b-a)/2 = a ∧ 2*(c/4)+(b-a)/2 = b ∧
    (Feas (c/4) ((b-a)/2) ↔ 0 ≤ a ∧ 0 ≤ b) ∧
    ∀ x : ℂ, P (c/4) ((b-a)/2) x = (x^2+a*x+2)*(x^2+b*x+3)-1 := by
  have h1 : 2*(c/4)-(b-a)/2 = a := by linarith
  have h2 : 2*(c/4)+(b-a)/2 = b := by linarith
  exact ⟨h1,h2,by rw [Feas,h1,h2],fun x => by rw [P,h1,h2]⟩

lemma feasible_chosen {t d : ℝ} (ht : 0 ≤ t) (h : Chosen t d) : Feas t d := by
  have aux (r : ℝ) (hr : 0 < r) (hr' : 1/2 ≤ 2*t*r) (hd : d*r = 1/2) : Feas t d := by
    obtain ⟨e,hf,he⟩ := balanced ht hr hr'
    rwa [mul_right_cancel₀ hr.ne' (hd.trans he.symm)]
  unfold Chosen at h
  split at h
  · rcases h with ⟨h,_⟩|⟨h,hu⟩
    · subst d; unfold Feas; constructor <;> linarith
    have h1 := bounds.1
    exact aux t (by nlinarith) (by nlinarith) h
  next hu =>
    obtain ⟨hr,_,he,_⟩ := r_bounds ht (lt_of_not_ge hu)
    exact aux (R t) hr (by unfold H at he; nlinarith) h

theorem allocation {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    (Optimal (c/4) d ↔ Chosen (c/4) d) ∧
    (Chosen (c/4) d → AtRate (c/4) d) ∧
    (Feas (c/4) d → ¬Chosen (c/4) d →
      ∃ x, P (c/4) d x = 0 ∧ -rate (c/4) < x.re) := by
  have ht : 0 ≤ c/4 := by positivity
  refine ⟨⟨fun ho => ((best ht).2 d ho.1).1.mp ho,fun h =>
    ((best ht).2 d (feasible_chosen ht h)).1.mpr h⟩,
    fun h => ((best ht).2 d (feasible_chosen ht h)).2.mpr h,?_⟩
  intro hf hh
  exact ((split_spectrum ht hf).resolve_left (fun h => hh h.1)).2

end Damping

#print axioms Damping.allocation
#print axioms Damping.coordinates
#print axioms Damping.double_iff
#print axioms Damping.no_four
#print axioms Damping.split_spectrum
#print axioms Damping.best
#print axioms Damping.failure
#print axioms Damping.exceptional
