import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace Diatomic
open Set

def Gap (m w : ℝ) := 0 < m*w-2 ∧ 0 < 2-w
def P (m a q : ℝ) := 2*(m-1)*a*q - (1-q)*(1+m*a^2*q)
def Root (m a q : ℝ) := 0 < q ∧ q < 1 ∧ P m a q = 0
def energy (a q : ℝ) := 2-a*(1-q)

variable {m a q r : ℝ}

theorem root_exists (hm : 1 < m) (ha : 0 < a) : ∃ q, Root m a q := by
  have h0 : P m a 0 < 0 := by unfold P; norm_num
  have h1 : 0 < P m a 1 := by
    unfold P
    simp only [sub_self, zero_mul, sub_zero]
    have hmp := sub_pos.mpr hm
    positivity
  have hc : Continuous (P m a) := by unfold P; fun_prop
  obtain ⟨x, ⟨hx, hy⟩, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (P m a 0) (P m a 1) from ⟨h0.le,h1.le⟩)
  exact ⟨x, lt_of_le_of_ne hx (by rintro rfl; linarith),
    lt_of_le_of_ne hy (by rintro rfl; linarith), he⟩

theorem factor : r * P m a q - q * P m a r = (q-r)*(1+m*a^2*q*r) := by
  unfold P
  ring

theorem root_unique (hm : 1 < m) (hq : Root m a q) (hr : Root m a r) : q = r := by
  have hp := hq.1
  have ht := hr.1
  have he := @factor m a q r
  rw [hq.2.2,hr.2.2,mul_zero,mul_zero,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (by positivity))

def rho (m a : ℝ) := if h : 1 < m ∧ 0 < a then
    Classical.choose (root_exists h.1 h.2) else 1

theorem spec (hm : 1 < m) (ha : 0 < a) : Root m a (rho m a) := by
  unfold rho
  rw [dif_pos (show 1 < m ∧ 0 < a from ⟨hm,ha⟩)]
  exact Classical.choose_spec (root_exists hm ha)

theorem free (hm : 1 < m) : rho m 1 = 1/m := by
  have hm0 : 0 < m := by linarith
  apply root_unique hm (spec hm one_pos)
  refine ⟨by positivity, (div_lt_one hm0).2 hm, ?_⟩
  unfold P
  field_simp
  ring

theorem balance (h : Root m a q) : (m*energy a q-2)*a*q = 1-q := by
  have e := h.2.2
  unfold P at e
  unfold energy
  linarith only [e]

theorem inside (ha : 0 < a) (h : Root m a q) : Gap m (energy a q) := by
  have ne := sub_pos.mpr h.2.1
  have hp := h.1
  constructor
  · by_contra! hn
    exact (not_le_of_gt ne) ((balance h) ▸
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn ha.le) hp.le)
  · unfold energy
    linarith [mul_pos ha ne]

theorem bound (hm : 1 < m) (ha : 0 < a) (ha1 : a ≤ 1) (h : Root m a q) :
    m*a^2*q ≤ 1 := by
  have hp := h.1
  have haux := mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1+m*a by positivity)
  have e := h.2.2
  unfold P at e
  apply le_of_mul_le_mul_right _ (show 0 < 1+q by positivity)
  linarith only [e, mul_nonneg hp.le haux]

end Diatomic
end


noncomputable section
namespace Diatomic
open Filter Topology
abbrev Seq := ℕ → ℝ

structure Tail (m w : ℝ) (x y : Seq) : Prop where
  heavy : ∀ n, x (n+1) = -x n - (m*w-2)*y n
  light : ∀ n, y (n+1) = (2-w)*x (n+1)-y n
  dx : Tendsto x atTop (𝓝 0)
  dy : Tendsto y atTop (𝓝 0)

def Half (m a w : ℝ) (x y : Seq) := Tail m w x y ∧ y 0 = (2-w-a)*x 0
def wave (q c : ℝ) : Seq := fun n => (-q)^n*c
def profile (a q c : ℝ) (x y : Seq) := x = wave q c ∧ y = wave q (-a*q*c)
variable {m a w q b : ℝ} {x y u v : Seq}

theorem wronskian (h : Tail m w x y) (k : Tail m w u v) :
    x 0*v 0-y 0*u 0 = 0 := by
  have hc : ∀ n, x n*v n-y n*u n = x 0*v 0-y 0*u 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih,h.light,k.light,h.heavy,k.heavy]
      ring
  have hl : Tendsto (fun n => x n*v n-y n*u n) atTop (𝓝 0) := by
    simpa using (h.dx.mul k.dy).sub (h.dy.mul k.dx)
  have hl' : Tendsto (fun n => x n*v n-y n*u n) atTop (𝓝 (x 0*v 0-y 0*u 0)) :=
    tendsto_const_nhds.congr (fun n => (hc n).symm)
  exact tendsto_nhds_unique hl' hl

theorem shifted (h : Tail m w x y) : Tail m w (fun i => x (i+1)) (fun i => y (i+1)) :=
  ⟨fun n => h.heavy (n+1),fun n => h.light (n+1),
    h.dx.comp (tendsto_add_atTop_nat 1),h.dy.comp (tendsto_add_atTop_nat 1)⟩

theorem propagate (h : Tail m w x y) (k : Tail m w u v)
    (hx : x 0 = u 0) (hy : y 0 = v 0) : x = u ∧ y = v := by
  have eq : ∀ i, x i = u i ∧ y i = v i := by
    intro i
    induction i with
    | zero => exact ⟨hx,hy⟩
    | succ i ih =>
      rw [h.light,k.light,h.heavy,k.heavy,ih.1,ih.2]
      exact ⟨rfl,rfl⟩
  exact ⟨funext fun i => (eq i).1, funext fun i => (eq i).2⟩

theorem zero_tail (m w : ℝ) : Tail m w 0 0 :=
  ⟨by simp, by simp, tendsto_const_nhds, tendsto_const_nhds⟩

theorem geometric (h : Tail m w x y) (hx : x 0 ≠ 0)
    (e : x 1 = -q*x 0) : x = wave q (x 0) ∧ y = wave q (y 0) := by
  have d : x 0*y 1-y 0*x 1 = 0 := wronskian h (shifted h)
  rw [e] at d
  have f : y 1 = -q*y 0 := by apply mul_left_cancel₀ hx; linarith
  have k : Tail m w (fun i => -q*x i) (fun i => -q*y i) := by
    refine ⟨fun n => ?_,fun n => ?_,?_,?_⟩
    · rw [h.heavy]; ring
    · rw [h.light]; ring
    · simpa using h.dx.const_mul (-q)
    · simpa using h.dy.const_mul (-q)
  obtain ⟨ex,ey⟩ := propagate (shifted h) k e f
  have p : ∀ i, x i = (-q)^i*x 0 ∧ y i = (-q)^i*y 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x (i+1) = -q*x i from congrFun ex i,
        show y (i+1) = -q*y i from congrFun ey i, ih.1, ih.2, pow_succ]
      constructor <;> ring
  exact ⟨funext fun i => (p i).1, funext fun i => (p i).2⟩

theorem below_one (h : Tendsto x atTop (𝓝 0)) (hx : x 0 ≠ 0)
    (he : x = wave q (x 0)) : q < 1 := by
  by_contra! hn
  obtain ⟨n,hlt⟩ := (h.eventually (Ioo_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hx))
    (abs_pos.mpr hx))).exists
  have hl := abs_lt.mpr hlt
  rw [congrFun he n, wave, abs_mul,abs_pow,abs_neg,abs_of_pos (show 0 < q by linarith)] at hl
  exact (not_le_of_gt hl) (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hn))

theorem necessary (g : Gap m w) (h : Half m a w x y) (hx : x 0 ≠ 0) :
    0 < a ∧ ∃ q, Root m a q ∧ w = energy a q ∧ profile a q (x 0) x y := by
  let q := 1+(m*w-2)*(2-w-a)
  have e : x 1 = -q*x 0 := by
    rw [show x 1 = _ from h.1.heavy 0,h.2]
    dsimp [q]
    ring
  obtain ⟨ex,ey⟩ := geometric h.1 hx e
  have hq := below_one h.1.dx hx ex
  have f : y 1 = -q*y 0 := by simpa [wave] using congrFun ey 1
  have l : y 1 = (2-w)*x 1-y 0 := h.1.light 0
  rw [f,e,h.2] at l
  have D : 2-w = a*(1-q) := by apply mul_right_cancel₀ hx; linarith only [l]
  have ha : 0 < a := pos_of_mul_pos_left (D ▸ g.2 : 0 < a*(1-q)) (by linarith)
  have E : w = energy a q := by unfold energy; linarith only [D]
  have eq : (m*w-2)*a*q = 1-q := by
    have defq : q = 1+(m*w-2)*(2-w-a) := rfl
    rw [D] at defq
    linarith only [defq]
  have qp := pos_of_mul_pos_right (eq.symm ▸ sub_pos.mpr hq : 0 < (m*w-2)*a*q)
    (mul_pos g.1 ha).le
  have hp : P m a q = 0 := by
    rw [E] at eq
    unfold energy at eq
    unfold P
    linarith only [eq]
  have hy : y 0 = -a*q*x 0 := by rw [h.2,D]; ring
  exact ⟨ha,q,⟨qp,hq,hp⟩,E,ex,by rw [← hy]; exact ey⟩

theorem wave_decay (h : Root m a q) (c : ℝ) : Tendsto (wave q c) atTop (𝓝 0) := by
  have hn : ‖-q‖ < 1 := by rw [Real.norm_eq_abs,abs_neg,abs_of_pos h.1]; exact h.2.1
  simpa [wave] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const c

theorem wave_square (h : Root m a q) (c : ℝ) : Summable (fun n => wave q c n ^ 2) := by
  have hn : ‖(-q)^2‖ < 1 := by
    rw [norm_pow,Real.norm_eq_abs,abs_neg,abs_of_pos h.1]
    exact pow_lt_one₀ h.1.le h.2.1 (by decide)
  simpa [wave,mul_pow,← pow_mul, Nat.mul_comm] using
    (summable_geometric_of_norm_lt_one hn).mul_right (c^2)

theorem construct (h : Root m a q) (c : ℝ) :
    Half m a (energy a q) (wave q c) (wave q (-a*q*c)) := by
  refine ⟨⟨fun n => ?_,fun n => ?_,wave_decay h _,wave_decay h _⟩,?_⟩
  · simp only [wave,pow_succ]
    linarith only [congrArg (fun z : ℝ => z*((-q)^n*c)) (balance h)]
  · simp only [wave,energy,pow_succ]; ring
  · simp [wave,energy]; ring

def Mode (m a w : ℝ) := Gap m w ∧ ∃ x y, Half m a w x y ∧ x 0 ≠ 0

theorem classification (hm : 1 < m) :
    Mode m a w ↔ 0 < a ∧ w = energy a (rho m a) := by
  constructor
  · rintro ⟨g,x,y,h,hx⟩
    obtain ⟨ha,q,hq,E,_⟩ := necessary g h hx
    exact ⟨ha,E.trans (congrArg _ (root_unique hm hq (spec hm ha)))⟩
  · rintro ⟨ha,rfl⟩
    have h := spec hm ha
    exact ⟨inside ha h,_,_,construct h 1,by simp [wave]⟩

theorem simple (hm : 1 < m) (g : Gap m w) (h : Half m a w x y) :
    profile a (rho m a) (x 0) x y := by
  by_cases hx : x 0 = 0
  · obtain ⟨ex,ey⟩ := propagate h.1 (zero_tail m w) hx (by simp [h.2,hx])
    subst x y
    simp [profile,wave,funext_iff]
  obtain ⟨ha,r,hr,_,pr⟩ := necessary g h hx
  rwa [← root_unique hm hr (spec hm ha)]

theorem distinct (h : Mode m a w) (k : Mode m b w) : a = b := by
  obtain ⟨_,x,y,h,hx⟩ := h
  obtain ⟨_,u,v,k,hu⟩ := k
  have d := wronskian h.1 k.1
  rw [h.2,k.2] at d
  apply mul_right_cancel₀ (mul_ne_zero hx hu)
  linarith only [d]

end Diatomic
end


noncomputable section
namespace Diatomic
open Real Set Filter Topology

def xi (q : ℝ) := 1 / (-log q)
def approxLen (m a : ℝ) := (1+m*a^2)/(2*(m-1)*a)
def err (m a : ℝ) := xi (rho m a) - approxLen m a

variable {m a q : ℝ}

theorem log_sandwich (hp : 0 < q) (hl : q < 1) :
    1/(1-q)-1/(1+q) < xi q ∧ xi q < 1/(1-q)-1/2 := by
  have neg := neg_pos.mpr (log_neg hp hl)
  have sp := sub_pos.mpr hl
  have tp : 0 < 1+q := by positivity
  have pos : ∀ x ∈ Icc q 1, 0 < x := fun _ h => hp.trans_le h.1
  have F : StrictMonoOn (fun x : ℝ => x-1/x-2*log x) (Icc q 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have hn := (pos x hx).ne'
      exact (((continuousAt_id.sub (continuousAt_const.div continuousAt_id hn)).sub
        (continuousAt_const.mul (continuousAt_log hn))).continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have h := hp.trans hx.1
    have d := ((hasDerivAt_id' x).sub ((hasDerivAt_const x (1:ℝ)).div
      (hasDerivAt_id' x) h.ne')).sub ((hasDerivAt_log h.ne').const_mul 2)
    rw [d.deriv]
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)
    field_simp
    linarith [mul_pos h hh]
  have G : StrictMonoOn (fun x : ℝ => log x + 2*(1-x)/(1+x)) (Icc q 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      have h := pos x hx
      have hn : 1+x ≠ 0 := by positivity
      exact ((continuousAt_log h.ne').add ((continuousAt_const.mul
        (continuousAt_const.sub continuousAt_id)).div (continuousAt_const.add continuousAt_id)
        hn)).continuousWithinAt
    intro x hx
    rw [interior_Icc] at hx
    have h := hp.trans hx.1
    have hn : 1+x ≠ 0 := by positivity
    have d := (hasDerivAt_log h.ne').add ((((hasDerivAt_const x (1:ℝ)).sub
      (hasDerivAt_id' x)).const_mul 2).div ((hasDerivAt_const x (1:ℝ)).add
        (hasDerivAt_id' x)) hn)
    rw [d.deriv]
    have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)
    field_simp
    linarith
  have f := F (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
  have g := G (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
  simp only [log_one,div_one] at f g
  unfold xi
  constructor
  · rw [lt_div_iff₀ neg]
    field_simp at f ⊢
    rw [div_lt_iff₀ hp] at f
    rw [div_lt_iff₀ (mul_pos sp tp)]
    linarith only [f]
  · rw [div_lt_iff₀ neg]
    field_simp at g ⊢
    rw [div_lt_iff₀ tp] at g
    rw [lt_div_iff₀ (mul_pos sp (by norm_num : (0:ℝ)<2))]
    linarith only [g]

theorem bracket (hm : 1 < m) (ha : 0 < a) :
    let r := rho m a
    1/(1+m*a^2*r)-1/(1+r) < err m a ∧ err m a < 1/(1+m*a^2*r)-1/2 := by
  let r := rho m a
  have h : Root m a r := spec hm ha
  have hp := h.1
  have hs := sub_pos.mpr h.2.1
  have hn := sub_pos.mpr hm
  have key : 1/(1-r) = approxLen m a + 1/(1+m*a^2*r) := by
    have e := h.2.2
    unfold P at e
    unfold approxLen
    field_simp
    linarith only [e,congrArg (fun z : ℝ => z*(m*a^2)) e]
  obtain ⟨l,u⟩ := log_sandwich hp h.2.1
  change 1/(1+m*a^2*r)-1/(1+r) < xi r - approxLen m a ∧
    xi r - approxLen m a < 1/(1+m*a^2*r)-1/2
  constructor <;> linarith only [key,l,u]

theorem half_cell (hm : 1 < m) (ha : 0 < a) (ha1 : a ≤ 1) :
    |err m a| < 1/2 := by
  have h := spec hm ha
  have hp := h.1
  have b := bound hm ha ha1 h
  have t : 0 < 1+m*a^2*rho m a := by positivity
  obtain ⟨l,u⟩ := bracket hm ha
  have low : (1:ℝ)/2 ≤ 1/(1+m*a^2*rho m a) := by
    rw [le_div_iff₀ t]; linarith
  have high : 1/(1+m*a^2*rho m a) < 1 := by
    rw [div_lt_one t]
    have := mul_pos (mul_pos (show 0 < m by linarith) (pow_pos ha 2)) hp
    linarith
  have aux : 1/(1+rho m a) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [abs_lt]
  constructor <;> linarith

end Diatomic
end


noncomputable section
namespace Diatomic
open Filter Topology Real

variable {m : ℝ}

theorem rho_limit (hm : 1 < m) : Tendsto (rho m) (𝓝[>] 0) (𝓝 1) := by
  have hl : Tendsto (fun a : ℝ => 1-2*(m-1)*a) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun a : ℝ => 1-2*(m-1)*a) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    obtain ⟨p,l,e⟩ := spec hm ha
    unfold P at e
    have k := sub_pos.mpr hm
    have s := sub_pos.mpr l
    have e1 : 0 < (1-rho m a)*(m*a^2*rho m a) := by positivity
    have e2 : 0 < 2*(m-1)*a*(1-rho m a) := by positivity
    linarith only [e,e1,e2]
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (spec hm ha).2.1.le

theorem upper_sharp (hm : 1 < m) : Tendsto (err m) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hr := rho_limit hm
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto (fun a => 1/(1+m*a^2*rho m a)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Pi.div_def, one_add_one_eq_two] using (tendsto_const_nhds (x := (1:ℝ))).div
      (((ha.pow 2).const_mul m |>.mul hr).const_add 1) (by norm_num)
  have hB : Tendsto (fun a => 1/(1+rho m a)) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa [Pi.div_def, one_add_one_eq_two] using (tendsto_const_nhds (x := (1:ℝ))).div (hr.const_add 1) (by norm_num)
  have l := hA.sub hB
  have u := hA.sub_const (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at l u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using (bracket hm ha).1.le
  · filter_upwards [self_mem_nhdsWithin] with a ha using (bracket hm ha).2.le

theorem lower_sharp : Tendsto (fun m => err m 1) atTop (𝓝 (-(1/2))) := by
  have hl : Tendsto (fun m => 1/log m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hr : Tendsto (fun m : ℝ => 1/(m-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  have hh := hl.sub (hr.const_add (1/2))
  rw [add_zero,zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with m hm
  simp only [err,free hm,xi,one_div,log_inv,neg_neg,approxLen]
  have h := sub_pos.mpr hm
  field_simp
  ring

theorem second_term (hm : 1 < m) :
    Tendsto (fun t => xi (rho m (1-2*t)) - 1/(4*(m-1)*(1/2-t)))
      (𝓝[<] (1/2 : ℝ)) (𝓝 (1/2)) := by
  have ht : Tendsto (fun t : ℝ => 1-2*t) (𝓝[<] (1/2 : ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[<] (1/2 : ℝ)) (𝓝 (1/2)) := nhdsWithin_le_nhds
    simpa using (hi.const_mul 2).const_sub 1
  have hp : ∀ᶠ t in 𝓝[<] (1/2 : ℝ), 0 < 1-2*t := by
    filter_upwards [self_mem_nhdsWithin] with t h
    change t < 1/2 at h
    linarith
  have h := (upper_sharp hm).comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hp⟩)
  have l := h.add (ht.const_mul (m/(2*(m-1))))
  rw [mul_zero,add_zero] at l
  refine l.congr' ?_
  filter_upwards [hp] with t ha
  simp only [Function.comp_apply, err,approxLen]
  rw [show (1:ℝ)/2-t = (1-2*t)/2 by ring]
  have k := sub_pos.mpr hm
  field_simp
  ring

theorem critical (hm : 1 < m) :
    Tendsto (fun t => (1/2-t)*xi (rho m (1-2*t)))
      (𝓝[<] (1/2 : ℝ)) (𝓝 (1/(4*(m-1)))) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝[<] (1/2 : ℝ)) (𝓝 (1/2)) := nhdsWithin_le_nhds
  have h := ((hi.const_sub (1/2)).mul (second_term hm)).add_const (1/(4*(m-1)))
  rw [sub_self, zero_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < 1/2 at ht
  have hp := sub_pos.mpr ht
  have cancel (z : ℝ) (hz : 0 < z) : z*(1/(4*(m-1)*z)) = 1/(4*(m-1)) := by
    have hm' := sub_pos.mpr hm
    field_simp
    ring
  rw [mul_sub, cancel _ hp, sub_add_cancel]

end Diatomic
end


noncomputable section
namespace Diatomic
open Filter Topology
variable {m t w : ℝ} {x y u v : Seq}

/-- The two pairs are indexed from the central light sites outwards. -/
def Chain (m t w : ℝ) (x y u v : Seq) :=
  Tail m w x y ∧ Tail m w u v ∧
  y 0 = (1+t-w)*x 0-t*u 0 ∧ v 0 = (1+t-w)*u 0-t*x 0

theorem combine (h : Tail m w x y) (k : Tail m w u v) (c d : ℝ) :
    Tail m w (fun n => c*x n+d*u n) (fun n => c*y n+d*v n) := by
  refine ⟨fun n => ?_,fun n => ?_,?_,?_⟩
  · rw [h.heavy,k.heavy]; ring
  · rw [h.light,k.light]; ring
  · simpa using (h.dx.const_mul c).add (k.dx.const_mul d)
  · simpa using (h.dy.const_mul c).add (k.dy.const_mul d)

theorem split_chain : Chain m t w x y u v ↔
    Half m 1 w (x+u) (y+v) ∧ Half m (1-2*t) w (x-u) (y-v) := by
  constructor
  · rintro ⟨h,k,e,f⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · simpa only [one_mul,Pi.add_def] using combine h k 1 1
    · simp only [Pi.add_apply]; linarith
    · simpa only [one_mul,neg_one_mul,sub_eq_add_neg,Pi.sub_def,Pi.add_def,Pi.neg_def]
        using combine h k 1 (-1)
    · simp only [Pi.sub_apply]; linarith
  · rintro ⟨⟨h,e⟩,⟨k,f⟩⟩
    simp only [Pi.add_apply,Pi.sub_apply] at e f
    have inv (a b : Seq) : (fun n => 1/2*(a+b) n+1/2*(a-b) n) = a := by
      funext n; simp only [Pi.add_apply,Pi.sub_apply]; ring
    have inv' (a b : Seq) : (fun n => 1/2*(a+b) n+(-1/2)*(a-b) n) = b := by
      funext n; simp only [Pi.add_apply,Pi.sub_apply]; ring
    refine ⟨?_,?_,by linarith,by linarith⟩
    · simpa only [inv] using combine h k (1/2) (1/2)
    · simpa only [inv'] using combine h k (1/2) (-1/2)

theorem parity :
    (Chain m t w x y x y ↔ Half m 1 w x y) ∧
    (Chain m t w x y (-x) (-y) ↔ Half m (1-2*t) w x y) := by
  simp only [Chain,Half,Pi.neg_apply]
  have hn : Tail m w x y → Tail m w (-x) (-y) := by
    intro h
    simpa only [neg_one_mul,zero_mul,add_zero,Pi.neg_def] using combine h h (-1) 0
  refine ⟨⟨fun h => ⟨h.1,?_⟩,?_⟩,⟨fun h => ⟨h.1,?_⟩,?_⟩⟩
  · linarith [h.2.2.1]
  · rintro ⟨h,e⟩; exact ⟨h,h,by linarith,by linarith⟩
  · linarith [h.2.2.1]
  · rintro ⟨h,e⟩; exact ⟨h,hn h,by linarith,by linarith⟩

theorem full_profile (hm : 1 < m) (g : Gap m w) (h : Chain m t w x y u v) :
    profile 1 (1/m) (x 0+u 0) (x+u) (y+v) ∧
    profile (1-2*t) (rho m (1-2*t)) (x 0-u 0) (x-u) (y-v) := by
  obtain ⟨h,k⟩ := split_chain.mp h
  rw [← free hm]
  exact ⟨simple hm g h,simple hm g k⟩

theorem counts (hm : 1 < m) (t : ℝ) :
    (∀ w, (Gap m w ∧ ∃ x y, Chain m t w x y x y ∧ x 0 ≠ 0) ↔ w = 1+1/m) ∧
    (∀ w, (Gap m w ∧ ∃ x y, Chain m t w x y (-x) (-y) ∧ x 0 ≠ 0) ↔
      t < 1/2 ∧ w = energy (1-2*t) (rho m (1-2*t))) ∧
    ((∃ w, Mode m 1 w ∧ Mode m (1-2*t) w) ↔ t = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro w
    simp only [parity.1]
    rw [← Mode,classification hm,free hm, and_iff_right one_pos]
    unfold energy
    ring_nf
  · intro w
    simp only [parity.2]
    rw [← Mode,classification hm]
    exact and_congr_left' (by constructor <;> intro h <;> linarith)
  · constructor
    · rintro ⟨w,h,k⟩; linarith [distinct h k]
    · intro e
      rw [e,mul_zero,sub_zero]
      exact ⟨_,(classification hm).2 ⟨one_pos,rfl⟩,(classification hm).2 ⟨one_pos,rfl⟩⟩

end Diatomic
end


noncomputable section
namespace Diatomic
open Filter Topology
variable {m t a w : ℝ} {x y u v : Seq}

def Sq (x : Seq) := Summable (fun n => x n ^ 2)

theorem sq_decay (h : Sq x) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hl := (show Summable (fun n => x n ^ 2) from h).tendsto_atTop_zero
  filter_upwards [hl.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [Real.dist_eq,sub_zero]
  change x n ^ 2 < ε ^ 2 at hn
  exact abs_lt.mpr (by constructor <;> nlinarith)

theorem half_square (g : Gap m w) (h : Half m a w x y) : Sq x ∧ Sq y := by
  by_cases e : x 0 = 0
  · obtain ⟨hx,hy⟩ := propagate h.1 (zero_tail m w) e (by simp [h.2,e])
    subst x y
    simp [Sq]
    exact summable_zero
  obtain ⟨_,q,r,_,hx,hy⟩ := necessary g h e
  rw [hx,hy]
  exact ⟨wave_square r _,wave_square r _⟩

theorem unmix (h : Sq (x+u)) (k : Sq (x-u)) : Sq x ∧ Sq u := by
  unfold Sq at *
  have s := h.add k
  constructor
  · apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ s
    intro n
    simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith [sq_nonneg (x n),sq_nonneg (u n)]
  · apply Summable.of_nonneg_of_le (fun n => sq_nonneg _) _ s
    intro n
    simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith [sq_nonneg (x n),sq_nonneg (u n)]

def motion (m w : ℝ) (x y : Seq) :=
  (∀ n, x n + x (n+1) = (2-m*w)*y n) ∧ (∀ n, y n + y (n+1) = (2-w)*x (n+1))

def physical (m t w : ℝ) (x y u v : Seq) :=
  motion m w x y ∧ motion m w u v ∧
  w*x 0 = x 0-y 0+t*(x 0-u 0) ∧ w*u 0 = u 0-v 0+t*(u 0-x 0) ∧
  Sq x ∧ Sq y ∧ Sq u ∧ Sq v

theorem equivalence (g : Gap m w) : physical m t w x y u v ↔ Chain m t w x y u v := by
  constructor
  · rintro ⟨⟨p,r⟩,⟨s,j⟩,e,f,hx,hy,hu,hv⟩
    exact ⟨⟨fun n => by linarith only [p n], fun n => by linarith only [r n],
      sq_decay hx,sq_decay hy⟩,⟨fun n => by linarith only [s n],
      fun n => by linarith only [j n],sq_decay hu,sq_decay hv⟩,
      by linarith only [e],by linarith only [f]⟩
  · intro h
    obtain ⟨i,j⟩ := split_chain.mp h
    obtain ⟨p,r⟩ := half_square g i
    obtain ⟨s,k⟩ := half_square g j
    obtain ⟨hx,hu⟩ := unmix p s
    obtain ⟨hy,hv⟩ := unmix r k
    obtain ⟨l,b,e,f⟩ := h
    exact ⟨⟨fun n => by linarith only [l.heavy n],fun n => by linarith only [l.light n]⟩,
      ⟨fun n => by linarith only [b.heavy n],fun n => by linarith only [b.light n]⟩,
      by linarith only [e],by linarith only [f],hx,hy,hu,hv⟩

theorem edge (hm : 1 < m) (h : Half m a w x y) (e : w = 2 ∨ m*w = 2) :
    x = 0 ∧ y = 0 := by
  suffices hx : x 0 = 0 from propagate h.1 (zero_tail m w) hx (by simp [h.2,hx])
  by_contra hx
  have ex : x 1 = -1*x 0 := by
    have he : x 1 = -x 0 - (m*w-2)*y 0 := h.1.heavy 0
    rcases e with rfl|e
    · have d : x 0*y 1-y 0*x 1 = 0 := wronskian h.1 (shifted h.1)
      have l : y 1 = (2-(2:ℝ))*x 1-y 0 := h.1.light 0
      rw [l,he] at d
      have z : (m*2-2)*(y 0)^2 = 0 := by linarith only [d]
      have hy := (mul_eq_zero.mp z).resolve_left (by linarith)
      rw [sq_eq_zero_iff.mp hy] at he
      linarith
    · rw [e] at he; linarith
  exact (lt_irrefl (1:ℝ)) (below_one h.1.dx hx (geometric h.1 hx ex).1)

end Diatomic
end


noncomputable section
namespace Diatomic
open Filter Topology
variable {m a w : ℝ} {x y : Seq}

/-- A zero endpoint kills the channel. A nonzero endpoint fixes its energy. -/
def channel (m a w : ℝ) (x y : Seq) :=
  profile a (rho m a) (x 0) x y ∧ (x 0 ≠ 0 → 0 < a ∧ w = energy a (rho m a))

theorem channel_iff (hm : 1 < m) (g : Gap m w) : Half m a w x y ↔ channel m a w x y := by
  constructor
  · intro h
    exact ⟨simple hm g h,fun e => (classification hm).mp ⟨g,x,y,h,e⟩⟩
  · rintro ⟨⟨hx,hy⟩,k⟩
    by_cases e : x 0 = 0
    · rw [hx,hy,e]
      have hi (r : ℝ) : wave r 0 = 0 := by funext n; simp [wave]
      rw [mul_zero,hi]
      exact ⟨zero_tail _ _,by simp⟩
    obtain ⟨ha,eq⟩ := k e
    rw [hx,hy,eq]
    exact construct (spec hm ha) _

theorem all_modes (hm : 1 < m) (g : Gap m w) (t : ℝ) (x y u v : Seq) :
    physical m t w x y u v ↔
      channel m 1 w (x+u) (y+v) ∧ channel m (1-2*t) w (x-u) (y-v) := by
  rw [equivalence g,split_chain,channel_iff hm g,channel_iff hm g]

theorem detachment (hm : 1 < m) :
    Tendsto (fun a => (2-energy a (rho m a))/a^2) (𝓝[>] (0:ℝ)) (𝓝 (2*(m-1))) := by
  have hr := rho_limit hm
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (hr.const_mul (2*(m-1))).div
    (((ha.pow 2).const_mul m |>.mul hr).const_add 1) (by norm_num)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,mul_one,div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a hp
  change 0 < a at hp
  have r := spec hm hp
  have p := r.1
  have e := r.2.2
  unfold P at e
  simp only [Pi.div_apply,energy,sub_sub_cancel]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [congrArg (fun z : ℝ => a*z) e]

end Diatomic

#eval Lean.versionString
#print axioms Diatomic.all_modes
#print axioms Diatomic.counts
#print axioms Diatomic.edge
#print axioms Diatomic.half_cell
#print axioms Diatomic.upper_sharp
#print axioms Diatomic.lower_sharp
#print axioms Diatomic.second_term
#print axioms Diatomic.critical
#print axioms Diatomic.detachment
end

