import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Real Set Filter Topology
namespace Loop
attribute [-simp] Complex.ofReal_sin Complex.ofReal_cos

-- u = 2(1 + cos φ).  Wave numbers, not squared energies.
def F (L u k : ℝ) := (2 * (1 + cos k) - u) * sin (L*k) + sin k * cos (L*k)
def K (L k : ℝ) := 2*cos (k/2)*sin (L*k) + sin (k/2)*cos (L*k)
def Flux (φ : ℝ) := 2 * (1 + cos φ)
def Z (φ : ℝ) : ℂ := (cos φ : ℂ) + (sin φ : ℂ)*Complex.I

-- The free edge waves have coefficients b,d, with common value d sin(Lk).
def Wave (L φ k : ℝ) (b d : ℂ) : Prop :=
  (sin k : ℂ)*b + (cos k - Z φ)*sin (L*k)*d = 0 ∧
  (Z φ - cos k)*b + ((sin k : ℂ)*sin (L*k) - Z φ*cos (L*k))*d = 0

def Mode (L φ k : ℝ) := 0 < k ∧ ∃ b d, (b ≠ 0 ∨ d ≠ 0) ∧ Wave L φ k b d
def Twice (L u k : ℝ) := sin k = 0 ∧ u = 2*(1+cos k) ∧ cos (L*k) = 0
def Root (L u k : ℝ) := 0 < k ∧ F L u k = 0

def Pair (L u a b : ℝ) :=
  Root L u a ∧ Root L u b ∧ a ≤ b ∧
  (a = b ↔ Twice L u a) ∧ ∀ x, Root L u x → x < b → x = a

variable {L φ u x y k : ℝ}
theorem det_iff (A B C D : ℂ) :
    (∃ b d : ℂ, (b ≠ 0 ∨ d ≠ 0) ∧ A*b+B*d=0 ∧ C*b+D*d=0) ↔ A*D-B*C=0 := by
  constructor
  · rintro ⟨b,d,h,h₁,h₂⟩
    rcases h with h|h
    · apply (mul_eq_zero.mp (show (A*D-B*C)*b=0 by linear_combination D*h₁ - B*h₂)).resolve_right h
    · apply (mul_eq_zero.mp (show (A*D-B*C)*d=0 by linear_combination A*h₂ - C*h₁)).resolve_right h
  · intro h
    by_cases hB : B = 0
    · by_cases hD : D = 0
      · exact ⟨0,1,Or.inr one_ne_zero,by simp [hB],by simp [hD]⟩
      exact ⟨D,-C,Or.inl hD,by linear_combination h, by ring⟩
    exact ⟨B,-A,Or.inl hB,by ring,by linear_combination -h⟩

theorem circle (x : ℝ) : (sin x : ℂ)^2 + (cos x : ℂ)^2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq x

theorem z_ne (φ : ℝ) : Z φ ≠ 0 := by
  intro h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp [Z] at h₁ h₂
  have he := sin_sq_add_cos_sq φ
  rw [h₁,h₂] at he
  norm_num at he

theorem mode_iff : Mode L φ k ↔ Root L (Flux φ) k := by
  unfold Mode Wave Root
  rw [det_iff]
  have e : (sin k : ℂ) * ((sin k : ℂ) * sin (L*k) - Z φ * cos (L*k)) -
      (cos k - Z φ)*sin (L*k)*(Z φ - cos k) = -Z φ * (F L (Flux φ) k : ℂ) := by
    unfold F Flux Z
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub, Complex.ofReal_one,Complex.ofReal_ofNat]
    linear_combination (sin (L*k) : ℂ) * (circle k - circle φ) +
      (sin (L*k) : ℂ) * (sin φ : ℂ)^2 * Complex.I_sq
  rw [e,mul_eq_zero,or_iff_right (neg_ne_zero.mpr (z_ne φ)),Complex.ofReal_eq_zero]

theorem twice_iff : (∀ b d, Wave L φ k b d) ↔ Twice L (Flux φ) k := by
  have hz : Z φ = (cos k : ℂ) ↔ sin k = 0 ∧ Flux φ = 2*(1+cos k) := by
    constructor
    · intro h
      have h₁ := congrArg Complex.re h
      have h₂ := congrArg Complex.im h
      simp [Z] at h₁ h₂
      exact ⟨by
        apply sq_eq_zero_iff.mp
        have t := sin_sq_add_cos_sq φ
        rw [h₁,h₂] at t
        nlinarith [sin_sq_add_cos_sq φ,sin_sq_add_cos_sq k], by simp [Flux,h₁]⟩
    · rintro ⟨h,h'⟩
      unfold Flux at h'
      have e : cos φ = cos k := by linarith
      have f : sin φ = 0 := by
        apply sq_eq_zero_iff.mp
        have t := sin_sq_add_cos_sq k
        rw [h,← e] at t
        nlinarith [sin_sq_add_cos_sq φ]
      simp [Z,e,f]
  constructor
  · intro h
    have h₁ := h 1 0
    simp [Wave,sub_eq_zero] at h₁
    have h₂ := (h 0 1).2
    simp [h₁.1,z_ne] at h₂
    exact ⟨h₁.1,(hz.mp h₁.2).2,h₂⟩
  · rintro ⟨e,f,g⟩ b d
    simp [Wave,hz.mpr ⟨e,f⟩,e,g]

theorem factor (L k : ℝ) : F L 0 k = 2*cos (k/2)*K L k := by
  have ec : cos k = 2*cos (k/2)^2 - 1 := by simpa [mul_div_cancel₀] using cos_two_mul (k/2)
  have es : sin k = 2*sin (k/2)*cos (k/2) := by simpa [mul_div_cancel₀] using sin_two_mul (k/2)
  unfold F K
  rw [ec,es]
  ring

theorem contF (L u : ℝ) : Continuous (F L u) := by unfold F; fun_prop
theorem contK (L : ℝ) : Continuous (K L) := by unfold K; fun_prop
@[simp] theorem Fpi (L u : ℝ) : F L u π = -u * sin (L*π) := by simp [F]
@[simp] theorem Kpi (L : ℝ) : K L π = cos (L*π) := by simp [K]
theorem rpi (L : ℝ) : Root L 0 π := ⟨pi_pos,by simp⟩
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

def H (L u k : ℝ) :=
  (2-u/2)*(cos (k/2)/sin (k/2)) - u/2*(sin (k/2)/cos (k/2)) +
  cos (L*k)/sin (L*k)

structure Cell (L a b : ℝ) : Prop where
  pos : 0 < L
  lt : a < b
  left : 0 ≤ a
  right : b ≤ 2*π
  width : L*b ≤ L*a + π
  loop : (b ≤ π ∨ π ≤ a)
  tail : (L*b ≤ π ∨ (π ≤ L*a ∧ L*b ≤ 2*π))

theorem negsin {t : ℝ} (h : π < t) (h' : t < 2*π) : sin t < 0 := by
  have := sin_pos_of_pos_of_lt_pi (show 0 < t-π by linarith) (by linarith)
  rwa [sin_sub_pi,neg_pos] at this

namespace Cell
variable (C : Cell L a b)
include C
theorem sp (h : x ∈ Ioo a b) : 0 < sin (x/2) :=
  sin_pos_of_pos_of_lt_pi (by linarith [C.left,h.1]) (by linarith [h.2,C.right])
theorem cp (h : x ∈ Ioo a b) (g : y ∈ Ioo a b) :
    0 < cos (x/2)*cos (y/2) := by
  rcases C.loop with d|d
  · exact mul_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,C.left,h.1],by linarith [h.2]⟩)
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,C.left,g.1],by linarith [g.2]⟩)
  · exact mul_pos_of_neg_of_neg
      (cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [C.right,h.2,pi_pos]))
      (cos_neg_of_pi_div_two_lt_of_lt (by linarith [g.1]) (by linarith [C.right,g.2,pi_pos]))
theorem tp (h : x ∈ Ioo a b) (g : y ∈ Ioo a b) :
    0 < sin (L*x)*sin (L*y) := by
  have f := mul_lt_mul_of_pos_left h.1 C.pos
  have e := mul_lt_mul_of_pos_left g.1 C.pos
  have i := mul_lt_mul_of_pos_left h.2 C.pos
  have j := mul_lt_mul_of_pos_left g.2 C.pos
  rcases C.tail with d|d
  · have := mul_nonneg C.pos.le C.left
    exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · exact mul_pos_of_neg_of_neg (negsin (by linarith [d.1]) (by linarith [d.2]))
      (negsin (by linarith [d.1]) (by linarith [d.2]))

theorem cn (h : x ∈ Ioo a b) : cos (x/2) ≠ 0 :=
  left_ne_zero_of_mul (C.cp h h).ne'
theorem tn (h : x ∈ Ioo a b) : sin (L*x) ≠ 0 :=
  left_ne_zero_of_mul (C.tp h h).ne'
theorem sn (h : x ∈ Ioo a b) : sin x ≠ 0 := by
  have e : sin x = 2*sin (x/2)*cos (x/2) := by simpa [mul_div_cancel₀] using sin_two_mul (x/2)
  rw [e]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (C.sp h).ne') (C.cn h)
theorem eqn (h : x ∈ Ioo a b) : F L u x = sin x * sin (L*x) * H L u x := by
  have ec : cos x = 2*cos (x/2)^2 - 1 := by simpa [mul_div_cancel₀] using cos_two_mul (x/2)
  have es : sin x = 2*sin (x/2)*cos (x/2) := by simpa [mul_div_cancel₀] using sin_two_mul (x/2)
  unfold F H
  rw [ec,es]
  have z := (C.sp h).ne'
  have w := C.cn h
  have v := C.tn h
  field_simp
  linear_combination 4*cos (x/2)*sin (x/2)*u * sin (L*x)^2 * (sin_sq_add_cos_sq (x/2))
theorem iff (h : x ∈ Ioo a b) : F L u x = 0 ↔ H L u x = 0 := by
  rw [C.eqn h,mul_eq_zero,or_iff_right (mul_ne_zero (C.sn h) (C.tn h))]
theorem anti (hu : 0 ≤ u) (hv : u ≤ 4) : StrictAntiOn (H L u) (Ioo a b) := by
  intro p hp q hq h
  have e := sin_pos_of_pos_of_lt_pi (show 0 < q/2-p/2 by linarith)
    (by linarith [C.left,C.right,hp.1,hq.2])
  have f := sin_pos_of_pos_of_lt_pi (show 0 < L*q-L*p from sub_pos.mpr (mul_lt_mul_of_pos_left h C.pos))
    (by linarith [C.width,mul_lt_mul_of_pos_left hp.1 C.pos,mul_lt_mul_of_pos_left hq.2 C.pos])
  rw [sin_sub] at e f
  have p₁ : cos (q/2)/sin (q/2) < cos (p/2)/sin (p/2) := by
    rw [div_lt_div_iff₀ (C.sp hq) (C.sp hp)]
    linarith
  have p₂ : sin (p/2)/cos (p/2) < sin (q/2)/cos (q/2) := by
    rw [← sub_pos,div_sub_div _ _ (C.cn hq) (C.cn hp)]
    exact div_pos (by linarith) (C.cp hq hp)
  have p₃ : cos (L*q)/sin (L*q) < cos (L*p)/sin (L*p) := by
    rw [← sub_pos,div_sub_div _ _ (C.tn hp) (C.tn hq)]
    exact div_pos (by linarith) (C.tp hp hq)
  exact add_lt_add_of_le_of_lt (sub_le_sub (mul_le_mul_of_nonneg_left p₁.le (by linarith))
    (mul_le_mul_of_nonneg_left p₂.le (by linarith))) p₃
end Cell
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

structure Cut (L a b x : ℝ) : Prop where
  mem : x ∈ Icc a b
  pre : ∀ {y}, y ∈ Ioo a b → y < x → 0 < H L 0 y
  post : ∀ {y}, y ∈ Ioo a b → x < y → H L 0 y < 0

theorem Cell.hasCut (C : Cell L a b) : ∃ x, Cut L a b x := by
  let S := insert a {y | y ∈ Ioo a b ∧ 0 < H L 0 y}
  have e : a ∈ S := mem_insert _ _
  have ub : b ∈ upperBounds S := by
    rintro y (rfl | h)
    · exact C.lt.le
    exact h.1.2.le
  have B : BddAbove S := ⟨b,ub⟩
  refine ⟨sSup S, ⟨le_csSup B e,csSup_le ⟨a,e⟩ ub⟩,?_,?_⟩
  · intro y hy h
    obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨a,e⟩) h
    rcases hz with rfl|hz
    · exact (not_lt_of_ge hy.1.le hz').elim
    exact hz.2.trans (C.anti le_rfl (by norm_num) hy hz.1 hz')
  · intro y hy h
    obtain ⟨z,hz,hz'⟩ := exists_between h
    have zm : z ∈ Ioo a b := ⟨(le_csSup B e).trans_lt hz,hz'.trans hy.2⟩
    by_contra! hn
    have hp := hn.trans_lt (C.anti le_rfl (by norm_num) zm hy hz')
    exact (not_le.mpr hz) (le_csSup B (show z ∈ S from Or.inr ⟨zm,hp⟩))

def Inside (L a b u : ℝ) := ∃ x ∈ Ioo a b, F L u x = 0
structure Track (L a b x : ℝ) (f : ℝ → ℝ) : Prop extends Cut L a b x where
  root : F L 0 x = 0
  sol : ∀ u, 0 < u → u < 4 → f u ∈ Ioo a b ∧ F L u (f u) = 0
  lim : Tendsto f (𝓝[>] 0) (𝓝 x)

theorem moving {f : ℝ → ℝ} (t : Tendsto f (𝓝[>] 0) (𝓝 x)) (L : ℝ) :
    Tendsto (fun u => F L u (f u)) (𝓝[>] 0) (𝓝 (F L 0 x)) := by
  have i : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have s : Tendsto (fun u => sin (L*f u)) (𝓝[>] 0) (𝓝 (sin (L*x))) :=
    (continuous_sin.tendsto (L*x)).comp (t.const_mul L)
  have z : Tendsto (fun u => F L 0 (f u)) (𝓝[>] 0) (𝓝 (F L 0 x)) :=
    ((contF L 0).tendsto x).comp t
  have r := z.sub (i.mul s)
  rw [zero_mul,sub_zero] at r
  apply r.congr'
  exact Eventually.of_forall fun y => by unfold F; ring

theorem Cell.track (C : Cell L a b) (E : ∀ u, 0 < u → u < 4 → Inside L a b u) :
    ∃ x f, Track L a b x f := by
  obtain ⟨x,c⟩ := C.hasCut
  unfold Inside at E
  choose! f hf using E
  have band : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u < 4 :=
    by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 4 by norm_num))] with u hu hv using ⟨hu,hv⟩
  have ht : ∀ y, Tendsto (fun u => H L u y) (𝓝[>] 0) (𝓝 (H L 0 y)) := by
    intro y
    apply ContinuousWithinAt.tendsto
    exact (show Continuous (fun u => H L u y) by unfold H; fun_prop).continuousWithinAt
  have lim : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro y hy
      by_cases h : y < a
      · filter_upwards [band] with u hu using h.trans (hf u hu.1 hu.2).1.1
      obtain ⟨z,yz,zx⟩ := exists_between hy
      have zm : z ∈ Ioo a b := ⟨(le_of_not_gt h).trans_lt yz,zx.trans_le c.mem.2⟩
      filter_upwards [band,(ht z).eventually (Ioi_mem_nhds (c.pre zm zx))] with u hu hz
      obtain ⟨hm,he⟩ := hf u hu.1 hu.2
      exact yz.trans ((C.anti hu.1.le hu.2.le).lt_iff_lt hm zm |>.mp (by
        rw [(C.iff hm).mp he]; exact hz))
    · intro y hy
      by_cases h : b < y
      · filter_upwards [band] with u hu using (hf u hu.1 hu.2).1.2.trans h
      obtain ⟨z,xz,zy⟩ := exists_between hy
      have zm : z ∈ Ioo a b := ⟨c.mem.1.trans_lt xz,zy.trans_le (le_of_not_gt h)⟩
      filter_upwards [band,(ht z).eventually (Iio_mem_nhds (c.post zm xz))] with u hu hz
      obtain ⟨hm,he⟩ := hf u hu.1 hu.2
      exact lt_trans ((C.anti hu.1.le hu.2.le).lt_iff_lt zm hm |>.mp (by
        rw [(C.iff hm).mp he]; exact hz)) zy
  have eq := moving lim L
  refine ⟨x,f,c,?_,hf,lim⟩
  apply tendsto_nhds_unique eq
  apply tendsto_const_nhds.congr'
  filter_upwards [band] with u hu using (hf u hu.1 hu.2).2.symm
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}
theorem early (hL : 0 < L) (hb : 0 < b) (hu : u ≤ 4) :
    ∃ t ∈ Ioo 0 b, 0 < F L u t := by
  have hd : HasDerivAt (F L u) 1 0 ∨ ∃ d, 0 < d ∧ HasDerivAt (F L u) d 0 := by
    right
    refine ⟨(4-u)*L+1,by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hL.le],?_⟩
    have h := (hasDerivAt_id' (0:ℝ)).const_mul L
    have e := (((((Real.hasDerivAt_cos 0).const_add 1).const_mul 2).sub_const u).mul h.sin).add
      ((Real.hasDerivAt_sin 0).mul h.cos)
    unfold F
    convert e using 1
    norm_num
  have aux : ∃ d, 0 < d ∧ HasDerivAt (F L u) d 0 :=
    hd.elim (fun h => ⟨1,one_pos,h⟩) id
  obtain ⟨d,hp,hd⟩ := aux
  have t := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
  obtain ⟨x,hx,hy,hz⟩ := ((t.eventually (Ioi_mem_nhds hp)).and
    ((eventually_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds hb)))).exists
  have hy' : 0 < x := hy
  refine ⟨x,⟨hy',hz⟩,?_⟩
  have h0 : F L u 0 = 0 := by simp [F]
  simp only [mem_Ioi,zero_add,h0,sub_zero,smul_eq_mul] at hx
  exact pos_of_mul_pos_right hx (inv_nonneg.mpr hy'.le)

theorem first_in (C : Cell L 0 b) (hu : u ≤ 4) (hb : F L u b < 0) : Inside L 0 b u := by
  obtain ⟨t,ht,hp⟩ := early C.pos C.lt hu
  obtain ⟨z,hz,e⟩ := intermediate_value_Ioo' ht.2.le (contF L u).continuousOn
    (show (0:ℝ) ∈ Ioo (F L u b) (F L u t) from ⟨hb,hp⟩)
  exact ⟨z,⟨ht.1.trans hz.1,hz.2⟩,e⟩

theorem Cut.unique (c : Cut L a b x) (hy : y ∈ Ioo a b) (he : H L 0 y = 0) : y = x := by
  rcases lt_trichotomy y x with h|h|h
  · exact ((c.pre hy h).ne' he).elim
  · exact h
  exact ((c.post hy h).ne he).elim

theorem first_pos (C : Cell L 0 b) (c : Cut L 0 b x) : 0 < x := by
  obtain ⟨t,ht,hp⟩ := early C.pos C.lt (show (0:ℝ) ≤ 4 by norm_num)
  have hs := sin_pos_of_pos_of_lt_pi ht.1
    (ht.2.trans_le (C.loop.resolve_right (not_le.mpr pi_pos)))
  have hq := sin_pos_of_pos_of_lt_pi (mul_pos C.pos ht.1)
    ((mul_lt_mul_of_pos_left ht.2 C.pos).trans_le (by simpa using C.width))
  rw [C.eqn ht] at hp
  have hh := pos_of_mul_pos_right hp (mul_pos hs hq).le
  by_contra! h
  exact (not_le.mpr (c.post ht (h.trans_lt ht.1))) hh.le

theorem crossing (hL : 0 < L) (hu : 0 ≤ u) (hv : u ≤ 4) :
    (∃ k, Pair L u k k) ↔ L = 1/2 ∧ u = 0 := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨hs,he,hc⟩ := h.2.2.2.1.mp rfl
    have hk := h.1.1
    have kp : π ≤ k := le_of_not_gt fun g => (sin_pos_of_pos_of_lt_pi hk g).ne' hs
    have low : ∀ b, 0 < b → b < k → 0 < F L u b := by
      intro b hb hbk
      have no : ∀ z, 0 < z → z < k → F L u z ≠ 0 :=
        fun z hz hz' e => hz'.ne (h.2.2.2.2 z ⟨hz,e⟩ hz')
      apply lt_of_le_of_ne _ (no b hb hbk).symm
      by_contra! hb'
      obtain ⟨t,ht,hp⟩ := early hL hb hv
      obtain ⟨z,hz,e⟩ := intermediate_value_Ioo' ht.2.le (contF L u).continuousOn
        (show (0:ℝ) ∈ Ioo (F L u b) (F L u t) from ⟨hb',hp⟩)
      exact no z (ht.1.trans hz.1) (hz.2.trans hbk) e
    have l : L*π < π := by
      by_contra! hl
      have b := div_pos pi_pos hL
      have bp : π/L ≤ π := (div_le_iff₀ hL).mpr (by rwa [mul_comm])
      have bk : π/L < k := by
        apply lt_of_le_of_ne (bp.trans kp)
        intro e
        rw [← e,mul_div_cancel₀ _ hL.ne',cos_pi] at hc
        norm_num at hc
      have t := low _ b bk
      simp [F,mul_div_cancel₀ _ hL.ne'] at t
      linarith [sin_nonneg_of_nonneg_of_le_pi b.le bp]
    have e : k = π := by
      apply le_antisymm _ kp
      by_contra! hn
      have t := low π pi_pos hn
      rw [Fpi] at t
      exact (not_le.mpr t) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu)
        (sin_pos_of_pos_of_lt_pi (mul_pos hL pi_pos) l).le)
    subst k
    rw [cos_pi] at he
    refine ⟨?_,by linarith⟩
    rcases lt_trichotomy (L*π) (π/2) with h'|h'|h'
    · exact ((cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hL pi_pos,pi_pos],h'⟩).ne' hc).elim
    · apply mul_right_cancel₀ pi_pos.ne'
      linarith
    exact ((cos_neg_of_pi_div_two_lt_of_lt h' (by linarith [pi_pos])).ne hc).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨π,rpi _,rpi _,le_rfl,iff_of_true rfl ?_,?_⟩
    · unfold Twice
      rw [show (1:ℝ)/2*π=π/2 by ring]; simp
    intro x hx hx'
    have h := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith [hx.1]) (by linarith [pi_pos])
    have hc := cos_pos_of_mem_Ioo (show x/2 ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hx.1,pi_pos],by linarith⟩)
    have hf := hx.2
    rw [factor,K,show (1:ℝ)/2*x=x/2 by ring] at hf
    exact (ne_of_gt (by positivity : 0 < 2*cos (x/2)*(2*cos (x/2)*sin (x/2)+sin (x/2)*cos (x/2))) hf).elim
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}
theorem contH (h : sin (L*π) ≠ 0) : ContinuousAt (H L 0) π := by
  unfold H
  simp only [zero_div,zero_mul,sub_zero]
  have a : ContinuousAt (fun k : ℝ => cos (k/2)/sin (k/2)) π :=
    (show ContinuousAt (fun k : ℝ => cos (k/2)) π by fun_prop).div
      (show ContinuousAt (fun k : ℝ => sin (k/2)) π by fun_prop) (by simp)
  have b : ContinuousAt (fun k : ℝ => cos (L*k)/sin (L*k)) π :=
    (show ContinuousAt (fun k : ℝ => cos (L*k)) π by fun_prop).div
      (show ContinuousAt (fun k : ℝ => sin (L*k)) π by fun_prop) h
  exact (continuousAt_const.mul a).add b

theorem rightEdge (C : Cell L a π) (c : Cut L a π x) (h : sin (L*π) ≠ 0) :
    x = π ↔ 0 ≤ cos (L*π)/sin (L*π) := by
  have t : Tendsto (H L 0) (𝓝[<] π) (𝓝 (cos (L*π)/sin (L*π))) := by
    simpa [H] using (contH h).continuousWithinAt (s := Iio π) |>.tendsto
  constructor
  · rintro rfl
    apply ge_of_tendsto t
    filter_upwards [Ioo_mem_nhdsLT C.lt] with z hz using (c.pre hz hz.2).le
  · intro e
    by_contra g
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_of_le_of_ne c.mem.2 g)
    have zm : z ∈ Ioo a π := ⟨c.mem.1.trans_lt hz,hz'⟩
    apply not_le.mpr (c.post zm hz)
    refine e.trans (le_of_tendsto t ?_)
    filter_upwards [Ioo_mem_nhdsLT hz'] with y hy using
      (C.anti le_rfl (by norm_num) zm ⟨zm.1.trans hy.1,hy.2⟩ hy.1).le

theorem leftEdge (C : Cell L π b) (c : Cut L π b x) (h : sin (L*π) ≠ 0) :
    x = π ↔ cos (L*π)/sin (L*π) ≤ 0 := by
  have t : Tendsto (H L 0) (𝓝[>] π) (𝓝 (cos (L*π)/sin (L*π))) := by
    simpa [H] using (contH h).continuousWithinAt (s := Ioi π) |>.tendsto
  constructor
  · rintro rfl
    apply le_of_tendsto t
    filter_upwards [Ioo_mem_nhdsGT C.lt] with z hz using (c.post hz hz.1).le
  · intro e
    by_contra g
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_of_le_of_ne c.mem.1 (Ne.symm g))
    have zm : z ∈ Ioo π b := ⟨hz,hz'.trans_le c.mem.2⟩
    apply not_le.mpr (c.pre zm hz')
    refine le_trans (ge_of_tendsto t ?_) e
    filter_upwards [Ioo_mem_nhdsGT hz] with y hy using
      (C.anti le_rfl (by norm_num) ⟨hy.1,hy.2.trans zm.2⟩ zm hy.2).le

theorem Cell.one (C : Cell L a b) (hu : 0 ≤ u) (hv : u ≤ 4)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ex : F L u x = 0) (ey : F L u y = 0) : x=y :=
  (C.anti hu hv).injOn hx hy (((C.iff hx).mp ex).trans ((C.iff hy).mp ey).symm)

theorem ordered (C : Cell L 0 a) (D : Cell L a b)
    (t : Track L 0 a x f) (w : Track L a b y g) (ha : F L u a < 0)
    (hu : 0 < u) (hv : u < 4) : Pair L u (f u) (g u) := by
  obtain ⟨m,e⟩ := t.sol u hu hv
  obtain ⟨n,d⟩ := w.sol u hu hv
  have l := m.2.trans n.1
  refine ⟨⟨m.1,e⟩,⟨m.1.trans l,d⟩,l.le,iff_of_false l.ne (fun h => C.sn m h.1),?_⟩
  intro z hz hy
  rcases lt_trichotomy z a with h|h|h
  · exact C.one hu.le hv.le ⟨hz.1,h⟩ m hz.2 e
  · exact (ha.ne (h ▸ hz.2 : F L u a = 0)).elim
  exact (hy.ne (D.one hu.le hv.le ⟨h,hy.trans n.2⟩ n hz.2 d)).elim

theorem atHalf (C : Cell L 0 a) (D : Cell L a b)
    (t : Track L 0 a x f) (w : Track L a b y g)
    (joint : F L 0 a = 0 → x = a ∨ y = a)
    (both : x = y ↔ Twice L 0 x) : Pair L 0 x y := by
  have hp := first_pos C t.toCut
  have h := t.mem.2.trans w.mem.1
  refine ⟨⟨hp,t.root⟩,⟨hp.trans_le h,w.root⟩,h,both,?_⟩
  intro z hz hy
  rcases lt_trichotomy z a with e|e|e
  · exact t.unique ⟨hz.1,e⟩ ((C.iff ⟨hz.1,e⟩).mp hz.2)
  · subst z
    exact (joint hz.2).elim Eq.symm (fun h' => (hy.ne h'.symm).elim)
  have m : z ∈ Ioo a b := ⟨e,hy.trans_le w.mem.2⟩
  exact (hy.ne (w.unique m ((D.iff m).mp hz.2))).elim

end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}
structure Paths (L x y : ℝ) (f g : ℝ → ℝ) : Prop where
  half : Pair L 0 x y
  near : ∀ u, 0 < u → u < 4 → Pair L u (f u) (g u)
  fst : Tendsto f (𝓝[>] 0) (𝓝 x)
  snd : Tendsto g (𝓝[>] 0) (𝓝 y)
  low : ∀ u, 0 < u → u < 4 → f u < π
  side : ∀ u, 0 < u → u < 4 → (L < 1 → π < g u) ∧ (1 < L → g u < π)
  back : 1 < L → π ≤ L*y
  range : y < 2*π ∧ L*y ≤ 2*π

theorem second_in (C : Cell L a b) (neg : F L u a < 0)
    (top : 0 < F L u b ∨ ∀ᶠ z in 𝓝[<] b, 0 < F L u z) : Inside L a b u := by
  have e : ∀ᶠ z in 𝓝[<] b, 0 < F L u z :=
    top.elim (fun h => (contF L u).continuousWithinAt.tendsto.eventually (Ioi_mem_nhds h)) id
  obtain ⟨z,hz,h⟩ := (e.and (show ∀ᶠ z in 𝓝[<] b, z ∈ Ioo a b from Ioo_mem_nhdsLT C.lt)).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo h.1.le (contF L u).continuousOn
    (show (0:ℝ) ∈ Ioo (F L u a) (F L u z) from ⟨neg,hz⟩)
  exact ⟨t,⟨ht.1,ht.2.trans h.2⟩,he⟩

theorem short (hl : 0 < L) (hs : L < 1) : ∃ x y f g, Paths L x y f g := by
  have l : L*π < π := by nlinarith [mul_lt_mul_of_pos_right hs pi_pos]
  have s := sin_pos_of_pos_of_lt_pi (mul_pos hl pi_pos) l
  have C : Cell L 0 π := ⟨hl,pi_pos,le_rfl,by linarith [pi_pos],by simpa using l.le,
    Or.inl le_rfl,Or.inl l.le⟩
  have neg : ∀ u : ℝ, 0 < u → F L u π < 0 := fun u hu => by
    rw [Fpi]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) s
  obtain ⟨x,f,t⟩ := C.track (fun u hu hv => first_in C hv.le (neg u hu))
  let b := min (2*π) (π/L)
  have p : π < b := lt_min (by linarith [pi_pos]) ((lt_div_iff₀ hl).mpr (by rwa [mul_comm]))
  have v : b ≤ 2*π := min_le_left _ _
  have w : L*b ≤ π := by rw [mul_comm]; exact (le_div_iff₀ hl).mp (min_le_right _ _)
  have D : Cell L π b := ⟨hl,p,pi_pos.le,v,by linarith [mul_pos hl pi_pos],Or.inr le_rfl,Or.inl w⟩
  have sep : b = 2*π ∨ L*b = π := by
    rcases le_total (2*π) (π/L) with e|e
    · exact Or.inl (min_eq_left e)
    exact Or.inr (by rw [show b = π/L from min_eq_right e,mul_div_cancel₀ _ hl.ne'])
  have tip : ∀ u : ℝ, 0 < u → u < 4 → Inside L π b u := by
    intro u hu hv
    apply second_in D (neg u hu)
    rcases lt_or_eq_of_le v with h|h
    · left
      have r := sep.resolve_left h.ne
      simpa [F,r] using negsin p h
    rcases lt_or_eq_of_le w with i|i
    · left
      unfold F
      rw [h,cos_two_pi,sin_two_pi,zero_mul,add_zero]
      exact mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi (mul_pos hl (show 0 < 2*π by linarith [pi_pos])) (h ▸ i))
    right
    have e : ∀ᶠ z in 𝓝[<] b, u < 2*(1+cos z) :=
      (show Continuous (fun z => 2*(1+cos z)) by fun_prop).continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds (by rw [h,cos_two_pi]; linarith))
    have j : ∀ᶠ z in 𝓝[<] b, cos (L*z) < 0 :=
      (show Continuous (fun z => cos (L*z)) by fun_prop).continuousWithinAt.tendsto.eventually
        (Iio_mem_nhds (by rw [i,cos_pi]; norm_num))
    filter_upwards [e,j,Ioo_mem_nhdsLT p] with z ez jz hz
    exact add_pos (mul_pos (sub_pos.mpr ez) (sin_pos_of_pos_of_lt_pi
      (mul_pos hl (pi_pos.trans hz.1)) ((mul_lt_mul_of_pos_left hz.2 hl).trans_le w)))
      (mul_pos_of_neg_of_neg (negsin hz.1 (hz.2.trans_le v)) jz)
  obtain ⟨y,g,r⟩ := D.track tip
  have a₁ := rightEdge C t.toCut s.ne'
  have a₂ := leftEdge D r.toCut s.ne'
  have j : x = π ∨ y = π := (le_total 0 (cos (L*π)/sin (L*π))).imp a₁.mpr a₂.mpr
  have both : x = y ↔ Twice L 0 x := by
    constructor
    · intro e
      have xp := le_antisymm t.mem.2 (r.mem.1.trans_eq e.symm)
      have yp : y = π := e.symm.trans xp
      have z := le_antisymm (a₂.mp yp) (a₁.mp xp)
      have zz := (div_eq_zero_iff.mp z).resolve_right s.ne'
      simp [Twice,xp,zz]
    · intro e
      have xp := le_antisymm t.mem.2 (le_of_not_gt (fun h => C.sn ⟨first_pos C t.toCut,h⟩ e.1))
      have z := e.2.2
      rw [xp] at z
      exact xp.trans (a₂.mpr (by rw [z,zero_div])).symm
  refine ⟨x,y,f,g,atHalf C D t r (fun _ => j) both,
    fun u hu hv => ordered C D t r (neg u hu) hu hv,t.lim,r.lim,
    fun u hu hv => (t.sol u hu hv).1.2,fun u hu hv => ⟨fun _ => (r.sol u hu hv).1.1,
    fun h => ((not_le.mpr hs) h.le).elim⟩,fun h => (h.asymm hs).elim,?_,by linarith [mul_le_mul_of_nonneg_left r.mem.2 hl.le,pi_pos]⟩
  apply lt_of_le_of_ne (r.mem.2.trans v)
  intro eq
  have h := r.root
  rw [eq] at h
  have q : sin (L*(2*π)) = 0 := by
    simp [F] at h
    linarith
  have le : L*(2*π) ≤ π := by rw [← eq]; exact (mul_le_mul_of_nonneg_left r.mem.2 hl.le).trans w
  have l' := le_antisymm le (le_of_not_gt fun a => (sin_pos_of_pos_of_lt_pi
    (mul_pos hl (by linarith [pi_pos])) a).ne' q)
  have yp := a₂.mpr (by rw [show L*π = π/2 by linarith,cos_pi_div_two,zero_div])
  linarith [pi_pos]
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

theorem long (hl : 1 < L) : ∃ x y f g, Paths L x y f g := by
  have hL : 0 < L := by linarith
  let a := π/L
  have ap : 0 < a := div_pos pi_pos hL
  have aq : a < π := (div_lt_iff₀ hL).mpr (by nlinarith [mul_lt_mul_of_pos_left hl pi_pos])
  have ae : L*a = π := mul_div_cancel₀ _ hL.ne'
  have C : Cell L 0 a := ⟨hL,ap,le_rfl,by linarith [pi_pos],by simp [ae],Or.inl aq.le,Or.inl ae.le⟩
  have neg : ∀ u, F L u a < 0 := by
    intro u
    simpa [F,ae] using sin_pos_of_pos_of_lt_pi ap aq
  obtain ⟨x,f,t⟩ := C.track (fun u _ hv => first_in C hv.le (neg u))
  let b := min π (2*π/L)
  have p : a < b := lt_min aq ((lt_div_iff₀ hL).mpr (by rw [mul_comm]; linarith [pi_pos]))
  have v : b ≤ π := min_le_left _ _
  have w : L*b ≤ 2*π := by rw [mul_comm]; exact (le_div_iff₀ hL).mp (min_le_right _ _)
  have D : Cell L a b := ⟨hL,p,ap.le,by linarith [pi_pos],by linarith,
    Or.inl v,Or.inr ⟨ae.ge,w⟩⟩
  have sep : b = π ∨ L*b = 2*π := by
    rcases le_total π (2*π/L) with e|e
    · exact Or.inl (min_eq_left e)
    exact Or.inr (by rw [show b = 2*π/L from min_eq_right e,mul_div_cancel₀ _ hL.ne'])
  have tip : ∀ u : ℝ, 0 < u → u < 4 → Inside L a b u := by
    intro u hu hv
    apply second_in D (neg u)
    rcases lt_or_eq_of_le v with h|h
    · left
      have r := sep.resolve_left h.ne
      simpa [F,r] using sin_pos_of_pos_of_lt_pi (ap.trans p) h
    rcases lt_or_eq_of_le w with i|i
    · left
      rw [h,Fpi]
      rw [h] at i
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hu)
        (negsin (by nlinarith [mul_lt_mul_of_pos_right hl pi_pos]) i)
    right
    have e : ∀ᶠ z in 𝓝[<] b, 2*(1+cos z) < u :=
      (show Continuous (fun z => 2*(1+cos z)) by fun_prop).continuousWithinAt.tendsto.eventually
        (Iio_mem_nhds (by rw [h,cos_pi]; linarith))
    have j : ∀ᶠ z in 𝓝[<] b, 0 < cos (L*z) :=
      (show Continuous (fun z => cos (L*z)) by fun_prop).continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds (by rw [i,cos_two_pi]; norm_num))
    filter_upwards [e,j,Ioo_mem_nhdsLT p] with z ez jz hz
    exact add_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ez) (negsin
      (ae.ge.trans_lt (mul_lt_mul_of_pos_left hz.1 hL)) ((mul_lt_mul_of_pos_left hz.2 hL).trans_le w)))
      (mul_pos (sin_pos_of_pos_of_lt_pi (ap.trans hz.1) (hz.2.trans_le v)) jz)
  obtain ⟨y,g,r⟩ := D.track tip
  have xa := lt_of_le_of_ne t.mem.2 (fun h => (neg 0).ne (h ▸ t.root : F L 0 a = 0))
  have xy := xa.trans_le r.mem.1
  have both : x = y ↔ Twice L 0 x :=
    iff_of_false xy.ne (fun h => C.sn ⟨first_pos C t.toCut,xa⟩ h.1)
  exact ⟨x,y,f,g,atHalf C D t r (fun h => ((neg 0).ne h).elim) both,
    fun u hu hv => ordered C D t r (neg u) hu hv,t.lim,r.lim,
    fun u hu hv => (t.sol u hu hv).1.2.trans aq,fun u hu hv =>
    ⟨fun h => (h.asymm hl).elim,fun _ => (r.sol u hu hv).1.2.trans_le v⟩,
    fun _ => ae.ge.trans (mul_le_mul_of_nonneg_left r.mem.1 hL.le),
    by linarith [r.mem.2,pi_pos],(mul_le_mul_of_nonneg_left r.mem.2 hL.le).trans w⟩

theorem equal : ∃ x y f g, Paths 1 x y f g := by
  have C : Cell 1 0 π := ⟨one_pos,pi_pos,le_rfl,by linarith [pi_pos],by simp,Or.inl le_rfl,
    Or.inl (by simp)⟩
  have mid : ∀ u : ℝ, 0 ≤ u → u < 4 → Inside 1 0 π u := by
    intro u hu hv
    have e : ∀ᶠ z in 𝓝[<] π, 2+3*cos z < u :=
      (show Continuous (fun z => 2+3*cos z) by fun_prop).continuousWithinAt.tendsto.eventually
        (Iio_mem_nhds (by rw [cos_pi]; linarith))
    obtain ⟨z,hz,h⟩ := (e.and (show ∀ᶠ z in 𝓝[<] π, z ∈ Ioo 0 π from Ioo_mem_nhdsLT pi_pos)).exists
    have j : F 1 u z < 0 := by
      unfold F
      rw [one_mul]
      convert mul_neg_of_neg_of_pos (sub_neg.mpr hz) (sin_pos_of_mem_Ioo h) using 1
      ring
    obtain ⟨d,hd,he⟩ := early one_pos h.1 hv.le
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Ioo' hd.2.le (contF 1 u).continuousOn
      (show (0:ℝ) ∈ Ioo (F 1 u z) (F 1 u d) from ⟨j,he⟩)
    exact ⟨s,⟨hd.1.trans hs.1,hs.2.trans h.2⟩,hs'⟩
  obtain ⟨x,f,t⟩ := C.track (fun u hu hv => mid u hu.le hv)
  have pair : ∀ z ∈ Ioo 0 π, ∀ u, 0 ≤ u → u < 4 → F 1 u z = 0 → Pair 1 u z π := by
    intro z hz u hu hv h
    exact ⟨⟨hz.1,h⟩,⟨pi_pos,by simp⟩,hz.2.le,iff_of_false hz.2.ne (fun e => C.sn hz e.1),
      fun w hw h' => C.one hu hv.le ⟨hw.1,h'⟩ hz hw.2 h⟩
  obtain ⟨z,hz,e⟩ := mid 0 le_rfl (by norm_num)
  have ex := t.unique hz ((C.iff hz).mp e)
  subst z
  exact ⟨x,π,f,fun _ => π,pair x hz 0 le_rfl (by norm_num) e,
    fun u hu hv => pair _ (t.sol u hu hv).1 u hu.le hv (t.sol u hu hv).2,t.lim,
    tendsto_const_nhds,fun u hu hv => (t.sol u hu hv).1.2,
    fun _ _ _ => ⟨fun h => (lt_irrefl _ h).elim,fun h => (lt_irrefl _ h).elim⟩,fun h => (lt_irrefl _ h).elim,by linarith [pi_pos],by linarith [pi_pos]⟩

theorem paths (hl : 0 < L) : ∃ x y f g, Paths L x y f g := by
  rcases lt_trichotomy L 1 with h|h|h
  · exact short hl h
  · subst L; exact equal
  exact long h
end Loop



noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}

def dK (L k : ℝ) := -(1+L)*sin (k/2)*sin (L*k)+(2*L+1/2)*cos (k/2)*cos (L*k)
def dF (L k : ℝ) := -sin (k/2)*K L k + 2*cos (k/2)*dK L k
def A (L k : ℝ) := 2*k*sin (L*k)/dF L k
def U (d : ℝ) := (2*sin (d/2))^2
def Resonant (L k : ℝ) := k = π ∧ cos (L*π) = 0

theorem flux_eq (d : ℝ) : Flux (π+d) = U d := by
  have e : cos d = 2*cos (d/2)^2-1 := by simpa [mul_div_cancel₀] using cos_two_mul (d/2)
  unfold Flux U
  rw [add_comm π,cos_add_pi,e]
  nlinarith [sin_sq_add_cos_sq (d/2)]

theorem dk (L k : ℝ) : HasDerivAt (K L) (dK L k) k := by
  have i := (hasDerivAt_id' k).div_const 2
  have j := (hasDerivAt_id' k).const_mul L
  unfold K dK
  convert (((i.cos.const_mul 2).mul j.sin).add (i.sin.mul j.cos)) using 1
  ring

theorem dc (k : ℝ) : HasDerivAt (fun x => 2*cos (x/2)) (-sin (k/2)) k := by
  convert (((hasDerivAt_id' k).div_const 2).cos.const_mul 2) using 1
  ring

theorem df (L k : ℝ) : HasDerivAt (F L 0) (dF L k) k := by
  rw [show F L 0 = (fun x => 2*cos (x/2)*K L x) from funext (factor L)]
  exact (dc k).mul (dk L k)

theorem regular (hl : 0 < L) (r : Root L 0 k) (b : k < 2*π)
    (n : ¬Resonant L k) : dF L k ≠ 0 := by
  rcases eq_or_ne k π with e|e
  · subst k
    simp [dF,show cos (L*π) ≠ 0 from fun h => n ⟨rfl,h⟩]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < k/2 by linarith [r.1]) (by linarith)
  have hc : cos (k/2) ≠ 0 := by
    rcases lt_or_gt_of_ne e with i|i
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [r.1,pi_pos],by linarith⟩).ne'
    exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos])).ne
  have hk := r.2
  rw [factor] at hk
  have h := (mul_eq_zero.mp hk).resolve_left (mul_ne_zero two_ne_zero hc)
  intro eq
  rw [dF,h,mul_zero,zero_add] at eq
  have hd := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero two_ne_zero hc)
  unfold K at h
  unfold dK at hd
  have z : ((1+L)*sin (k/2)^2+(4*L+1)*cos (k/2)^2)*sin (L*k) = 0 := by
    linear_combination (2*L+1/2)*cos (k/2)*h - sin (k/2)*hd
  have s := (mul_eq_zero.mp z).resolve_left (by positivity)
  rw [s,mul_zero,zero_add] at h
  have c := (mul_eq_zero.mp h).resolve_left hs.ne'
  have t := sin_sq_add_cos_sq (L*k)
  rw [s,c] at t
  norm_num at t

theorem slope_lim {p : ℝ → ℝ} {v : ℝ} (hp : HasDerivAt p v k)
    (t : Tendsto f (𝓝[≠] 0) (𝓝 k)) :
    Tendsto (fun d => dslope p k (f d)) (𝓝[≠] 0) (𝓝 v) := by
  have e := (continuousAt_dslope_same.mpr hp.differentiableAt).tendsto.comp t
  rw [dslope_same,hp.deriv] at e
  exact e

theorem chord (p : ℝ → ℝ) (x y : ℝ) : (y-x)*dslope p x y = p y-p x :=
  sub_smul_dslope p x y

theorem scale : Tendsto (fun d => U d/d^2) (𝓝[≠] 0) (𝓝 1) := by
  have e : HasDerivAt (fun d : ℝ => 2*sin (d/2)) 1 0 := by
    convert (((hasDerivAt_id' (0:ℝ)).div_const 2).sin.const_mul 2) using 1
    norm_num
  have t := e.tendsto_slope_zero
  simpa [smul_eq_mul,U,div_eq_mul_inv,mul_comm,mul_pow] using t.pow 2

theorem small : ∀ᶠ d in 𝓝[≠] (0:ℝ), 0 < U d ∧ U d < 4 := by
  have t : Tendsto U (𝓝[≠] 0) (𝓝 0) := by
    simpa [U] using (show Continuous U by unfold U; fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ) |>.tendsto
  filter_upwards [scale.eventually (Ioi_mem_nhds zero_lt_one),
    t.eventually (Iio_mem_nhds (show (0:ℝ)<4 by norm_num))] with d h g
  exact ⟨(div_pos_iff.mp h).elim (fun j => j.1) (fun j => (not_lt.mpr (sq_nonneg d) j.2).elim),g⟩

theorem slim : Tendsto U (𝓝[≠] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,small.mono (fun _ h => h.1)⟩
  simpa [U] using (show Continuous U by unfold U; fun_prop).continuousWithinAt
    (x := 0) (s := {0}ᶜ) |>.tendsto

structure Arc (L k : ℝ) (p : ℝ → ℝ) : Prop where
  start : Root L 0 k
  bound : k < 2*π
  lim : Tendsto p (𝓝[≠] 0) (𝓝 k)
  sol : ∀ᶠ d in 𝓝[≠] (0:ℝ), F L (U d) (p d) = 0

theorem Arc.quad (h : Arc L k f) (hl : 0 < L) (n : ¬Resonant L k) :
    Tendsto (fun d => ((f d)^2-k^2)/d^2) (𝓝[≠] 0) (𝓝 (A L k)) := by
  have nd := regular hl h.start h.bound n
  have s := slope_lim (df L k) h.lim
  have st := (continuous_sin.tendsto (L*k)).comp (h.lim.const_mul L)
  have t := ((((h.lim.add_const k).mul st).mul scale).div s nd)
  rw [← two_mul,mul_one] at t
  apply t.congr'
  filter_upwards [h.sol,s.eventually_ne nd] with d e hn
  have z := chord (F L 0) k (f d)
  rw [h.start.2,sub_zero] at z
  have j : (f d-k)*dslope (F L 0) k (f d) = U d*sin (L*f d) := by
    rw [z]
    unfold F at e ⊢
    linarith only [e]
  change (f d+k)*sin (L*f d)*(U d/d^2)/dslope (F L 0) k (f d) = _
  rw [div_eq_iff hn]
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  congr 1
  linear_combination -(f d+k)*j
end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}

theorem Arc.cusp (h : Arc L π f) (hl : 0 < L) (hc : cos (L*π) = 0) :
    Tendsto (fun d => abs (((f d)^2-π^2) / (abs d))) (𝓝[≠] 0) (𝓝 (2*π/√(1+L))) := by
  have hs : sin (L*π) ≠ 0 := by
    intro e
    have v := sin_sq_add_cos_sq (L*π)
    rw [e,hc] at v
    norm_num at v
  have s := (slope_lim (dc π) h.lim).mul (slope_lim (dk L π) h.lim)
  have eq : -sin (π/2)*dK L π = (1+L)*sin (L*π) := by simp [dK]; ring
  rw [eq] at s
  have nd := mul_ne_zero (show 1+L ≠ 0 by positivity) hs
  have st := (continuous_sin.tendsto (L*π)).comp (h.lim.const_mul L)
  have t := ((((h.lim.add_const π).pow 2).mul st).mul scale).div s nd
  rw [← two_mul,mul_one,mul_div_mul_right _ _ hs] at t
  have v : Tendsto (fun d => (((f d)^2-π^2)/|d|)^2) (𝓝[≠] 0) (𝓝 ((2*π)^2/(1+L))) := by
    apply t.congr'
    filter_upwards [h.sol,s.eventually_ne nd] with d e hn
    let P := fun x => 2*cos (x/2)
    let W := dslope P π (f d)*dslope (K L) π (f d)
    have j : (f d-π)^2 * W = U d * sin (L*f d) := by
      calc
        _ = ((f d-π)*dslope P π (f d))*((f d-π)*dslope (K L) π (f d)) := by unfold W; ring
        _ = F L 0 (f d) := by rw [chord,chord,factor]; simp [P,hc]
        _ = _ := by unfold F at e ⊢; linarith
    change (f d+π)^2*sin (L*f d)*(U d/d^2)/W = _
    rw [div_eq_iff (show W ≠ 0 from hn),div_pow,sq_abs,← mul_div_assoc,div_mul_eq_mul_div]
    congr 1
    linear_combination -(f d+π)^2*j
  have t' := v.sqrt
  simpa [Real.sqrt_div (sq_nonneg (2*π)),Real.sqrt_sq_eq_abs,abs_of_pos (show 0 < 2*π by positivity),abs_of_pos pi_pos] using t'

theorem Arc.flat (h : Arc L k f) (hl : 0 < L) (n : ¬Resonant L k) :
    Tendsto (fun d => ((f d)^2-k^2)/|d|) (𝓝[≠] 0) (𝓝 0) := by
  have u : Tendsto (fun d : ℝ => |d|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have t := (h.quad hl n).mul u
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hn : d ≠ 0 := hd
  field_simp
  rw [mul_assoc,← sq,sq_abs]

end Loop


noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

variable {f g : ℝ → ℝ}
theorem pair_unique {p q : ℝ} (h : Pair L u x y) (r : Pair L u p q) :
    x = p ∧ y = q := by
  have le : ∀ {a b c}, Pair L u a b → Root L u c → a ≤ c := by
    intro a b c h t
    rcases lt_or_ge c b with i|i
    · exact (h.2.2.2.2 c t i).ge
    exact h.2.2.1.trans i
  have xp := le_antisymm (le h r.1) (le r h.1)
  subst p
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy y q with a|a|a
  · have e := r.2.2.2.2 _ h.2.1 a
    exact e.trans (r.2.2.2.1.mpr (h.2.2.2.1.mp e.symm))
  · exact a
  have e := h.2.2.2.2 _ r.2.1 a
  exact (e.trans (h.2.2.2.1.mpr (r.2.2.2.1.mp e.symm))).symm

theorem Paths.hit (p : Paths L x y f g) (hl : 0 < L) :
    (L = 1/2 ↔ x = y) ∧ (L = 1/2 → x = π) := by
  have e : L = 1/2 → x = π ∧ y = π := by
    intro h
    subst L
    have t : Pair (1/2) 0 π π := by
      obtain ⟨a,ha⟩ := (crossing (L := 1/2) (u := 0) hl le_rfl (by norm_num)).mpr ⟨rfl,rfl⟩
      have b : a ≤ π := le_of_not_gt fun g => g.ne (ha.2.2.2.2 π (rpi _) g)
      have c := (ha.2.2.2.1.mp rfl).1
      have d := le_antisymm b (le_of_not_gt fun g => (sin_pos_of_pos_of_lt_pi ha.1.1 g).ne' c)
      rwa [d] at ha
    exact pair_unique p.half t
  refine ⟨⟨fun h => (e h).1.trans (e h).2.symm,?_⟩,fun h => (e h).1⟩
  rintro rfl
  exact ((crossing hl le_rfl (by norm_num : (0:ℝ) ≤ 4)).mp ⟨x,p.half⟩).1

theorem Paths.peak (p : Paths L x y f g) (h : L = 3/2) : y = π := by
  subst L
  have l : (1:ℝ) < 3/2 := by norm_num
  have i : y ≤ π := by
    apply le_of_tendsto p.snd
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<4 by norm_num)] with u hu using
      ((p.side u hu.1 hu.2).2 l).le
  by_contra ne
  have j := lt_of_le_of_ne i ne
  have r := p.half.2.1
  have e := r.2
  rw [factor,K] at e
  have a := cos_pos_of_mem_Ioo (show y/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,r.1],by linarith⟩)
  have b := sin_pos_of_pos_of_lt_pi (show 0 < y/2 by linarith [r.1]) (by linarith [pi_pos])
  have c := cos_neg_of_pi_div_two_lt_of_lt (show π/2 < 3/2*y by linarith [p.back l,pi_pos])
    (by linarith)
  have d : sin (3/2*y) ≤ 0 := by
    rcases lt_or_eq_of_le (p.back l) with w|w
    · exact (negsin w (by linarith [pi_pos])).le
    rw [← w,sin_pi]
  exact (mul_neg_of_pos_of_neg (mul_pos two_pos a) (add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos a).le d)
    (mul_neg_of_pos_of_neg b c))).ne e

theorem resonance (hl : 0 < L) (r : Resonant L k) (b : L*k ≤ 2*π) :
    L = 1/2 ∨ L = 3/2 := by
  obtain ⟨rfl,h⟩ := r
  have ht := mul_pos hl pi_pos
  rcases lt_trichotomy (L*π) (π/2) with e|e|e
  · exact ((cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],e⟩).ne' h).elim
  · left; apply mul_right_cancel₀ pi_pos.ne'; linarith
  rcases lt_trichotomy (L*π) (π+π/2) with v|v|v
  · exact ((cos_neg_of_pi_div_two_lt_of_lt e v).ne h).elim
  · right; apply mul_right_cancel₀ pi_pos.ne'; linarith
  have t := cos_pos_of_mem_Ioo (show L*π-2*π ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith,by linarith [pi_pos]⟩)
  rw [cos_sub_two_pi] at t
  exact (t.ne' h).elim

def gap (f g : ℝ → ℝ) (d : ℝ) := g d ^ 2 - f d ^ 2

def Law (L x y : ℝ) (f g : ℝ → ℝ) : Prop :=
  Pair L 0 x y ∧ (x = y ↔ L = 1/2) ∧
  (∀ᶠ d in 𝓝[≠] (0:ℝ), Pair L (Flux (π+d)) (f d) (g d)) ∧
  Tendsto (gap f g) (𝓝[≠] 0) (𝓝 (y^2-x^2)) ∧
  (L = 1/2 → x = π ∧ Tendsto (fun d => gap f g d / |d|) (𝓝[≠] 0)
    (𝓝 (4*π/√(1+L)))) ∧
  (L = 3/2 → y = π ∧ Tendsto (fun d => (gap f g d - (y^2-x^2))/|d|) (𝓝[≠] 0)
    (𝓝 (-(2*π/√(1+L))))) ∧
  (L ≠ 1/2 → L ≠ 3/2 → Tendsto (fun d => (gap f g d - (y^2-x^2))/d^2)
    (𝓝[≠] 0) (𝓝 (A L y - A L x)))

theorem law (hl : 0 < L) : ∃ x y f g, Law L x y f g := by
  obtain ⟨x,y,f,g,p⟩ := paths hl
  have ax : Arc L x (f ∘ U) := ⟨p.half.1,p.half.2.2.1.trans_lt p.range.1,p.fst.comp slim,
    small.mono fun d h => (p.near _ h.1 h.2).1.2⟩
  have ay : Arc L y (g ∘ U) := ⟨p.half.2.1,p.range.1,p.snd.comp slim,
    small.mono fun d h => (p.near _ h.1 h.2).2.1.2⟩
  have nx : L ≠ 1/2 → ¬Resonant L x := by
    intro h n
    apply h
    apply (p.hit hl).1.mpr
    apply p.half.2.2.2.1.mpr
    simp [Twice,n.1,n.2]
  refine ⟨x,y,f ∘ U,g ∘ U,p.half,(p.hit hl).1.symm,?_,(ay.lim.pow 2).sub (ax.lim.pow 2),?_,?_,?_⟩
  · filter_upwards [small] with d hd
    rw [flux_eq]
    exact p.near _ hd.1 hd.2
  · intro e
    have b := (p.hit hl).2 e
    have c := ((p.hit hl).1.mp e).symm.trans b
    refine ⟨b,?_⟩
    subst x; subst y
    have hc : cos (L*π) = 0 := by rw [e,show (1:ℝ)/2*π=π/2 by ring,cos_pi_div_two]
    have t := (ay.cusp hl hc).add (ax.cusp hl hc)
    rw [show 2*π/√(1+L)+2*π/√(1+L)=4*π/√(1+L) by ring] at t
    apply t.congr'
    filter_upwards [small] with d hd
    have i := p.low _ hd.1 hd.2
    have j := (p.side _ hd.1 hd.2).1 (by linarith)
    have a := (p.near _ hd.1 hd.2).1.1
    simp only [Function.comp_apply,gap]
    rw [abs_of_nonneg (div_nonneg (by nlinarith [pi_pos] : 0 ≤ g (U d)^2-π^2) (abs_nonneg d)),
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith : f (U d)^2-π^2 ≤ 0) (abs_nonneg d))]
    ring
  · intro e
    have c := p.peak e
    refine ⟨c,?_⟩
    subst y
    have hc : cos (L*π) = 0 := by
      rw [e,show (3:ℝ)/2*π=π/2+π by ring,cos_add_pi,cos_pi_div_two,neg_zero]
    have t := (ay.cusp hl hc).neg.sub (ax.flat hl (nx (by linarith)))
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [small] with d hd
    have j := (p.side _ hd.1 hd.2).2 (by linarith)
    have a := (p.near _ hd.1 hd.2).2.1.1
    simp only [Function.comp_apply,gap]
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith : g (U d)^2-π^2 ≤ 0) (abs_nonneg d))]
    ring
  · intro h i
    have ny : ¬Resonant L y := fun r => (resonance hl r p.range.2).elim h i
    apply ((ay.quad hl ny).sub (ax.quad hl (nx h))).congr'
    exact Eventually.of_forall fun d => by unfold gap; ring
end Loop



noncomputable section
open Real Set Filter Topology
namespace Loop
variable {L a b x y u k : ℝ}

def FirstTwo (L φ x y : ℝ) : Prop :=
  Mode L φ x ∧ Mode L φ y ∧ x ≤ y ∧
  (x = y ↔ ∀ b d, Wave L φ x b d) ∧ ∀ z, Mode L φ z → z < y → z = x

theorem bridge {φ : ℝ} : FirstTwo L φ x y ↔ Pair L (Flux φ) x y := by
  simp only [FirstTwo,Pair,mode_iff,twice_iff]

theorem degeneracy (h : 0 < L) (φ : ℝ) :
    (∃ x y, FirstTwo L φ x y ∧ x^2 = y^2) ↔ L = 1/2 ∧ cos φ = -1 := by
  have hn : 0 ≤ Flux φ := by unfold Flux; linarith [neg_one_le_cos φ]
  have hp : Flux φ ≤ 4 := by unfold Flux; linarith [cos_le_one φ]
  have u : Flux φ = 0 ↔ cos φ = -1 := by unfold Flux; constructor <;> intro <;> linarith
  rw [← u,← crossing h hn hp]
  constructor
  · rintro ⟨x,y,g,e⟩
    have p := bridge.mp g
    have r : x = y := by nlinarith [p.1.1,p.2.1.1]
    exact ⟨x,by rwa [← r] at p⟩
  rintro ⟨x,hx⟩
  exact ⟨x,x,bridge.mpr hx,rfl⟩

theorem main (hl : 0 < L) :
    ∃ x y f g, FirstTwo L π x y ∧
      (∀ᶠ d in 𝓝[≠] (0:ℝ), FirstTwo L (π+d) (f d) (g d)) ∧ Law L x y f g := by
  obtain ⟨x,y,f,g,h⟩ := law hl
  refine ⟨x,y,f,g,bridge.mpr ?_,?_,h⟩
  · simpa [Flux] using h.1
  exact h.2.2.1.mono fun _ e => bridge.mpr e

#print axioms degeneracy
#print axioms main
end Loop

