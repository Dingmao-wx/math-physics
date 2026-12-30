import Star
import Mathlib.Tactic.LinearCombination
noncomputable section
open Real Set Filter Topology
namespace StarGap

variable {x j α : ℝ}

lemma weight_deriv (ha : 0 ≤ α) (d : Domain x j) (g : 0 < disc α (u α j x)) :
    HasDerivAt (weight α j) (4*energy α j x / T α x j (freq α x j)
      - 2*Q α (weight α j x) (u α j x)*H (b x) (weight α j x)*
        m α (weight α j x) (u α j x) (energy α j x)) x := by
  have ev := energy_deriv ha d
  have uv := U_deriv d ha
  have hd := (((uv.const_mul 3).sub_const α).mul (uv.sub_const α))
  have h := ((ev.add (uv.pow 2)).add_const α).div hd g.ne'
  have ep : 0 < energy α j x := pow_pos ((freq_spec d ha).1.pos d) _
  have wp := weight_pos ha d g
  have bp := d.2.1
  have eq : A x (freq α x j) = energy α j x + u α j x ^ 2 := rfl
  have rel : weight α j x * disc α (u α j x) = energy α j x + u α j x ^ 2 + α :=
    div_mul_cancel₀ _ g.ne'
  have relT : T α x j (freq α x j) = (weight α j x + b x)*disc α (u α j x) := by
    rw [T,eq,disc_eq d ha,add_mul,rel]
  have ep' : 0 < energy α j x + u α j x ^ 2 + α := by positivity
  have s := speed_eq ha d g
  have su : A x (freq α x j) + (x*A x (freq α x j)+u α j x)*speed α j x/(2*energy α j x) =
      (energy α j x + u α j x ^ 2) * (weight α j x + 1)/(weight α j x + b x) +
        2*u α j x/(weight α j x + b x) := by
    rw [s,eq]
    have bpos := add_pos wp bp
    field_simp
    unfold b
    ring
  have su' : A x (freq α x j) + (x*A x (freq α x j)+u α j x)*speed α j x/(2*energy α j x) =
      H (b x) (weight α j x)*m α (weight α j x) (u α j x) (energy α j x)*disc α (u α j x) := by
    rw [su, H, m]
    have bpos := add_pos wp bp
    have wpos := add_pos wp zero_lt_one
    generalize weight α j x = z at *
    generalize disc α (u α j x) = p at *
    generalize u α j x = y at *
    generalize energy α j x = E at *
    have eqp : p = (E+y^2+α)/z := (eq_div_iff wp.ne').mpr (by rw [mul_comm,rel])
    rw [eqp]
    field_simp
    ring
  rw [su'] at h
  convert h using 1
  dsimp only
  rw [s,relT]
  change _ = ((_ + _)*disc α (u α j x) - (energy α j x + u α j x ^ 2 + α)*_) / disc α (u α j x)^2
  nth_rw 1 [← rel]
  unfold Q
  have bpos := add_pos wp bp
  field_simp
  ring

def bend (α j x : ℝ) :=
  6 - (4*energy α j x / T α x j (freq α x j)
      - 2*Q α (weight α j x) (u α j x)*H (b x) (weight α j x)*
        m α (weight α j x) (u α j x) (energy α j x))

lemma speed_deriv (ha : 0 ≤ α) (d : Domain x j) (g : 0 < disc α (u α j x)) :
    HasDerivAt (speed α j) (speed α j x^2*bend α j x/(4*energy α j x)) x := by
  have wp := weight_pos ha d g
  have bpos := add_pos wp d.2.1
  have ep : 0 < energy α j x := pow_pos ((freq_spec d ha).1.pos d) _
  have db : HasDerivAt b (-2) x := by
    simpa using ((hasDerivAt_id' x).const_mul (2:ℝ)).const_sub 1
  have h := ((energy_deriv ha d).const_mul 4).div ((weight_deriv ha d g).add db) bpos.ne'
  have uv := U_deriv d ha
  have cont : ContinuousAt (fun y => disc α (u α j y)) x :=
    (((uv.continuousAt.const_mul 3).sub continuousAt_const).mul
      (uv.continuousAt.sub continuousAt_const))
  have ev : speed α j =ᶠ[𝓝 x] (fun y => 4*energy α j y/(weight α j y + b y)) := by
    filter_upwards [domain_open d,cont.eventually (eventually_gt_nhds g)] with y d' g'
    exact speed_eq ha d' g'
  apply HasDerivAt.congr_of_eventuallyEq _ ev
  convert h using 1
  rw [speed_eq ha d g]
  unfold bend
  field_simp
  ring
end StarGap



namespace StarGap

variable {α x : ℝ}

lemma stationary_rel (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (g : 0 < disc α (u α π x)) (e : deriv (gap α) x = 0) :
    weight α π x + b x = (energy α π x / energy α 0 x) * (weight α 0 x + b x) := by
  have d := left_dom h
  have d' := domπ h
  have l := first_low ha h
  have g0 : 0 < disc α (u α 0 x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have a := add_pos (weight_pos ha d g0) d.2.1
  have c := add_pos (weight_pos ha d' g) d'.2.1
  have ep : 0 < energy α 0 x := pow_pos ((freq_spec d ha).1.pos d) _
  rw [(left_gap ha h).deriv, sub_eq_zero,speed_eq ha d' g,speed_eq ha d g0,
    div_eq_div_iff c.ne' a.ne'] at e
  rw [div_mul_eq_mul_div,eq_div_iff ep.ne']
  linarith only [e]

lemma stationary_slope (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (g : 0 < disc α (u α π x)) (e : deriv (gap α) x = 0) :
    HasDerivAt (deriv (gap α))
      (speed α 0 x^2/(4*energy α π x) *
        (bend α π x - (energy α π x / energy α 0 x)*bend α 0 x)) x := by
  have d := left_dom h
  have d' := domπ h
  have l := first_low ha h
  have g0 : 0 < disc α (u α 0 x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have ep : 0 < energy α 0 x := pow_pos ((freq_spec d ha).1.pos d) _
  have eq : 0 < energy α π x := pow_pos ((freq_spec d' ha).1.pos d') _
  rw [(left_gap ha h).deriv, sub_eq_zero] at e
  have s := (speed_deriv ha d' g).sub (speed_deriv ha d g0)
  have ev : deriv (gap α) =ᶠ[𝓝 x] (speed α π - speed α 0) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
    exact (left_gap ha hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ ev
  convert s using 1
  rw [e]
  field_simp
  ring

lemma U_increasing (xp : 0 < x) :
    StrictMonoOn (U x) (Ioo 0 (π/x)) := by
  have der : ∀ k ∈ Ioo 0 (π/x), 0 < deriv (U x) k := by
    intro k hk
    have p := mul_pos hk.1 xp
    have sp := sin_pos_of_pos_of_lt_pi p ((lt_div_iff₀ xp).mp hk.2)
    have c := ct_deriv _ sp.ne'
    have f := (hasDerivAt_id' k).neg.mul
      (c.comp k (h := fun t => t*x) ((hasDerivAt_id' k).mul_const x))
    change 0 < deriv (fun t => -t*(ct ∘ fun t => t*x) t) k
    rw [f.deriv]
    have i := sin_lt (mul_pos (show (0:ℝ) < 2 by norm_num) p)
    rw [sin_two_mul] at i
    dsimp only [ct,Function.comp_apply]
    field_simp
    nlinarith only [i, mul_lt_mul_of_pos_right i sp, congrArg (fun t => k*x*t) (sin_sq_add_cos_sq (k*x))]
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro k hk
    exact (differentiableAt_of_deriv_ne_zero (der k hk).ne').continuousAt.continuousWithinAt
  · exact fun k hk => der k (interior_subset hk)

lemma u_order (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) : u α 0 x < u α π x := by
  have w := (freq_spec (left_dom h) ha).1
  have v := (freq_spec (domπ h) ha).1
  exact U_increasing h.1 ⟨w.pos (left_dom h),(lt_div_iff₀ h.1).mpr w.2.1⟩
    ⟨v.pos (domπ h),(lt_div_iff₀ h.1).mpr v.2.1⟩ (ordering ha h)

lemma max_height_α (ha : 0 < α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (lo : 3*u α π x < α) (e : deriv (gap α) x = 0)
    :
    0 < deriv (fun t => gap t x) α := by
  have d := left_dom h
  have d' := domπ h
  have l := first_low ha.le h
  have g : 0 < disc α (u α π x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have order := u_order ha.le h
  have g0 : disc α (u α π x) < disc α (u α 0 x) := by
    unfold disc
    linarith only [mul_pos (sub_pos.mpr order) (show 0 < 4*α-3*u α 0 x-3*u α π x by linarith)]
  rw [(left_gap ha.le h).deriv,sub_eq_zero] at e
  have f : (fun t => gap t x) = (fun t => energy t π x - energy t 0 x) := by
    ext t
    simp only [gap,if_pos h.2]
  rw [f,((energy_α ha d').sub (energy_α ha d)).deriv,sub_pos]
  have r : ∀ j, Domain x j → 0 < disc α (u α j x) →
      2*energy α j x / T α x j (freq α x j) = speed α j x/(2*disc α (u α j x)) := by
    intro j dj gj
    have tp := t_pos dj ha.le ((freq_spec dj ha.le).1.pos dj)
    unfold speed
    rw [disc_eq dj ha.le]
    field_simp
    ring
  rw [r π d' g,r 0 d (g.trans g0),e]
  exact div_lt_div_of_pos_left (first_speed ha.le h) (by positivity) (by linarith)
end StarGap



namespace StarGap


variable {r b w z a c s t L M : ℝ}

/-- The weights at a stationary point scale affinely. -/
lemma affine_scale (hr : 1 < r) (hz : 0 ≤ z) (hb : 1/2 ≤ b)
    (e : w+b = r*(z+b)) :
    r^2 * (z*(z+1)) ≤ w*(w+1) ∧ r*(3*z-1) < 3*w-1 := by
  have h : r*(z+1/2) ≤ w+1/2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr hb)]
  have hr2 : 1 < r^2 := by nlinarith
  constructor
  · have p : 0 ≤ r*(z+1/2) := mul_nonneg (by linarith) (by linarith)
    linarith only [pow_le_pow_left₀ p h 2,hr2]
  · linarith

lemma early_comparison (hr : 9/4 < r) (p : 0 < s) (_u : 0 < t)
    (hs : r*s ≤ t) (_hc : c < 0) (hL : L < 4) (hM : 0 ≤ M)
    {m n : ℝ} (hm : 0 < m) (hm' : m ≤ 1)
    (h : 6-2*r < 2*(-c)*t*n - 2*|a| *t) :
    6-(M-2*c*t*n) - r*(6-(L-2*a*s*m)) < 0 := by
  have rp : 0 < r := by linarith
  have q : -|a| *t ≤ r*a*s*m := by
    calc
      -|a| *t ≤ -|a| *(r*s*m) := by
        apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (abs_nonneg _))
        exact (mul_le_of_le_one_right (by positivity) hm').trans hs
      _ ≤ a*(r*s*m) := mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
      _ = _ := by ring
  linarith only [q,h,hM,mul_lt_mul_of_pos_left hL rp]

lemma late_comparison (hr : 1 < r) (p : 0 < s) (u : 0 < t)
    (hL : 0 ≤ L) {m n : ℝ} (hm : 0 < m) (hm' : m ≤ 1)
    (h : (3*(r-1) + M/2)/t + r*max a 0*s/t < c*n) :
    0 < 6-(M-2*c*t*n) - r*(6-(L-2*a*s*m)) := by
  have rp : 0 < r := by linarith
  have q : r*a*s*m ≤ r*max a 0*s := by
    calc
      _ ≤ r*max a 0*s*m := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_of_le_one_right (by have := le_max_right a 0; positivity) hm'
  rw [← add_div,div_lt_iff₀ u] at h
  linarith only [q,h,mul_nonneg rp.le hL]

lemma late_threshold (hb : 1/3 ≤ b) (hz : 0 < z) (hw : 1/3 < w)
    (e : w+b = r*(z+b)) (hM : M*(w+b) ≤ 4*(w-1/3)) :
    (3*(r-1) + M/2)/(w*(w+1)/(w+b)) ≤ (9*w+5-2/(3*w))/(1+w) := by
  have wp : 0 < w := by linarith
  have bp : 0 < b := by linarith
  have rp : 0 < r := pos_of_mul_pos_left (e ▸ add_pos wp bp : 0 < r*(z+b)) (by positivity)
  have q : r-1 ≤ w/b := by
    rw [le_div_iff₀ bp]
    linarith [mul_pos rp hz]
  have h : (r-1)*(w+b) ≤ w*(3*w+1) := by
    have i : r-1 ≤ 3*w := q.trans ((div_le_iff₀ bp).mpr (by nlinarith))
    linarith [mul_le_mul_of_nonneg_right i wp.le, (le_div_iff₀ bp).mp q]
  have i : (3*(r-1)+M/2)*(w+b) ≤ (9*w+5)*w-2/3 := by linarith only [h,hM]
  rw [div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have e' : (9*w+5-2/(3*w))*w = (9*w+5)*w-2/3 := by field_simp; ring
  rw [← mul_assoc,e',add_comm (1:ℝ) w]
  exact mul_le_mul_of_nonneg_right i (by positivity)

end StarGap



namespace StarGap
variable {w b r a : ℝ}

lemma affine_late (hb : 1/3 ≤ b) (hb' : b ≤ 3/5) (hw : 1/2 ≤ w) :
    (w+b)^2 ≤ 3*b*w*(w+1) := by
  have q : 0 ≤ 3*b-1 := by linarith
  have k : 0 ≤ (3*b-1)*(w^2-1/4) := mul_nonneg q (by nlinarith)
  have j := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ w-1/2 by linarith)
  linarith only [k,j,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb'),hb]

lemma late_small (hb : 1/3 ≤ b) (hb' : b ≤ 3/5) (hw : 1/3 ≤ w) :
    3*(w+b)^2 ≤ 10*b*w*(w+1) := by
  have q : 0 ≤ 10*b-3 := by linarith
  have k : 0 ≤ (10*b-3)*(w^2-1/9) := mul_nonneg q (by nlinarith)
  have j := mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ w-1/3 by linarith)
  linarith only [k,j,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb'),hb,hb']

lemma late_penalty {h y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (_hs : 0 ≤ h) (hs' : h ≤ 3*z)
    (p : a ≤ y-(3*y+2*r)*z) (q : a ≤ 2*r/3) :
    max a 0 * h ≤ (172/1000)*y := by
  rcases le_total a 0 with e|e
  · rw [max_eq_right e,zero_mul]; positivity
  rw [max_eq_left e]
  have f : a*(1+3*z) ≤ y*(1-3*z) := by linarith [mul_le_mul_of_nonneg_right q hz]
  have i : (3*z)*(1-3*z) ≤ (172/1000)*(1+3*z) := by
    nlinarith [sq_nonneg (3*z-414/1000)]
  apply le_trans (mul_le_mul_of_nonneg_left hs' e)
  apply le_of_mul_le_mul_right _ (show 0 < 1+3*z by positivity)
  linarith only [mul_le_mul_of_nonneg_right f hz,mul_le_mul_of_nonneg_right i hy]

def threshold (w : ℝ) := (9*w+5-2/(3*w))/(1+w)

lemma threshold_lt (p : 0 < w) : threshold w < 9 := by
  unfold threshold
  rw [div_lt_iff₀ (by positivity)]
  linarith [show 0 < 2/(3*w) by positivity]

lemma threshold_mono {v : ℝ} (p : 0 < w) (h : w ≤ v) : threshold w ≤ threshold v := by
  have pv := p.trans_le h
  have f := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
    (show 0 < 3*w by positivity) (show 3*w ≤ 3*v by linarith)
  unfold threshold
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,f,mul_le_mul_of_nonneg_right f p.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2/(3*w) by positivity)]

end StarGap





namespace StarGap

variable {α x j k : ℝ}

lemma center (ha : 0 ≤ α) :
    Tendsto (fun x => freq α x π) (𝓝[<] (1/3:ℝ)) (𝓝 (3*π)) := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[<] (1/3:ℝ)) (𝓝 (1/3:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have p : 0 < (1/3:ℝ) := by norm_num
  have q : 0 < b (1/3) := by unfold b; norm_num
  have v : Tendsto b (𝓝[<] (1/3:ℝ)) (𝓝 (b (1/3))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul t)
  have t1 := (tendsto_const_nhds (x := π)).div v q.ne'
  have t2 := (tendsto_const_nhds (x := π)).div t p.ne'
  rw [show π/b (1/3) = 3*π by unfold b; ring] at t1
  rw [show π/(1/3) = 3*π by ring] at t2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2
  · filter_upwards [self_mem_nhdsWithin, t.eventually (eventually_gt_nhds p)] with y hy py
    have d := domπ (x := y) ⟨py,hy⟩
    exact ((div_lt_iff₀ d.2.1).mpr (sub_pos.mp (freq_spec d ha).1.2.2.1)).le
  · filter_upwards [self_mem_nhdsWithin, t.eventually (eventually_gt_nhds p)] with y hy py
    have d := domπ (x := y) ⟨py,hy⟩
    exact ((lt_div_iff₀ py).mpr (freq_spec d ha).1.2.1).le

lemma edge_left : ∀ᶠ x in 𝓝[<] (1/3:ℝ), x ∈ Ioo (0:ℝ) (1/3) := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (show (0:ℝ) < 1/3 by norm_num)).filter_mono
      (show 𝓝[<] (1/3:ℝ) ≤ 𝓝 _ from nhdsWithin_le_nhds)] with y hy py
  exact ⟨py,hy⟩

lemma u_top (ha : 0 ≤ α) : Tendsto (u α π) (𝓝[<] (1/3:ℝ)) atTop := by
  have t : Tendsto (fun x : ℝ => x) (𝓝[<] (1/3:ℝ)) (𝓝 (1/3:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have c := center ha
  have a := c.mul t
  rw [show 3*π*(1/3) = π by ring] at a
  apply tendsto_atTop.2
  intro r
  obtain ⟨z,zp,zq,ez⟩ := ct_surj (-(|r|+1))
  filter_upwards [edge_left, a.eventually (eventually_gt_nhds zq),
    c.eventually (eventually_gt_nhds (show 1 < 3*π by linarith [pi_gt_three]))]
    with y h hy fy
  have w := (freq_spec (domπ h) ha).1
  have i := ct_anti zp w.2.1 hy
  unfold u U
  rw [neg_mul,← mul_neg]
  exact le_trans (le_abs_self r) ((show |r| ≤ |r|+1 by linarith).trans
    (by nlinarith [mul_nonneg (sub_nonneg.mpr fy.le) (show 0 ≤ |r|+1 by positivity)]))

lemma ct_half : ct (π/2) = 0 := by simp [ct]

lemma small_neg (ha : 0 ≤ α) (h : x ∈ Ioc (0:ℝ) (1/12)) :
    u α π x < -freq α x π := by
  have d := domπ (x := x) ⟨h.1,by linarith [h.2]⟩
  have w := (freq_spec d ha).1
  have p := w.pos d
  have i : freq α x π*x < π/4 := by
    have v := w.2.2.2
    unfold b at v
    linarith [mul_le_mul_of_nonneg_left h.2 p.le]
  have c := ct_anti w.1 (show π/4 < π by linarith [pi_pos]) i
  have one : ct (π/4) = 1 := by
    rw [ct, cos_pi_div_four,sin_pi_div_four,div_self (by positivity)]
  unfold u U
  linarith [mul_lt_mul_of_pos_left (one ▸ c : 1 < ct (freq α x π*x)) p]

lemma phase_cross (ha : 0 ≤ α) {r : ℝ} (pr : 0 ≤ r) (eq : disc α r = 0) :
    ∃ s ∈ Ioo (0:ℝ) (1/3), u α π s = r ∧
      (∀ x ∈ Ioo (0:ℝ) s, u α π x < r) ∧ (∀ x ∈ Ioo s (1/3:ℝ), r < u α π x) := by
  have con : ContinuousOn (fun x => u α π x - r) (Ioo (0:ℝ) (1/3)) :=
    fun x hx => ((U_deriv (domπ hx) ha).sub_const r).continuousAt.continuousWithinAt
  have step : ∀ x ∈ Ioo (0:ℝ) (1/3), u α π x - r = 0 → Up (fun y => u α π y-r) x := by
    intro x hx e
    have d := domπ hx
    have p := (freq_spec d ha).1.pos d
    have i := (U_deriv d ha).sub_const r
    have zero : speed α π x = 0 := by
      rw [speed,disc_eq d ha,sub_eq_zero.mp e,eq,mul_zero,zero_div]
    rw [zero,mul_zero,zero_div,add_zero] at i
    exact ⟨_,by unfold A; positivity,i⟩
  have v : (1/12:ℝ) ∈ Ioo (0:ℝ) (1/3) := by constructor <;> norm_num
  have neg := small_neg ha (x := 1/12) ⟨v.1,le_rfl⟩
  have p := (freq_spec (domπ v) ha).1.pos (domπ v)
  obtain ⟨y,hy,q⟩ := (edge_left.and ((u_top ha).eventually (eventually_gt_atTop r))).exists
  obtain ⟨s,hs,e,h1,h2⟩ := unique_up con step ⟨1/12,v,by linarith⟩ ⟨y,hy,sub_pos.mpr q⟩
  exact ⟨s,hs,sub_eq_zero.mp e,fun x hx => sub_neg.mp (h1 x hx),fun x hx => sub_pos.mp (h2 x hx)⟩

end StarGap



namespace StarGap

variable {x α : ℝ}

lemma phase_early (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (e : 3*u α π x < α) : freq α x π*x < freq α x π*b x - π ∧
      π/2 < freq α x π*b x - π ∧ x < 1/4 ∧ 2*π < freq α x π := by
  have d := domπ h
  obtain ⟨w,s⟩ := freq_spec d ha
  have p := w.pos d
  have f := v_eq s p
  unfold u U at e
  unfold U V at f
  have c : ct (freq α x π*b x-π) < ct (freq α x π*x) :=
    lt_of_mul_lt_mul_left (by linarith : freq α x π * ct (freq α x π*b x-π) <
      freq α x π * ct (freq α x π*x)) p.le
  have a : freq α x π*x < freq α x π*b x-π := by
    rcases lt_trichotomy (freq α x π*x) (freq α x π*b x-π) with i|i|i
    · exact i
    · rw [i] at c; linarith
    · linarith [ct_anti w.2.2.1 w.2.1 i]
  have q : π/2 < freq α x π*b x-π := by
    rcases lt_trichotomy (π/2) (freq α x π*b x-π) with i|i|i
    · exact i
    · rw [← i,ct_half] at f; rw [← i,ct_half] at c; nlinarith
    · have z := ct_anti w.2.2.1 (show π/2 < π by linarith [pi_pos]) i
      rw [ct_half] at z
      nlinarith
  have t : π < freq α x π*x+(freq α x π*b x-π) := by
    by_contra! r
    have i : ct (π - freq α x π*x) = -ct (freq α x π*x) := by
      rw [ct,ct,cos_pi_sub,sin_pi_sub,neg_div]
    have z : ct (π - freq α x π*x) ≤ ct (freq α x π*b x-π) := by
      rcases (show freq α x π*b x-π ≤ π - freq α x π*x by linarith).eq_or_lt with g|g
      · rw [g]
      · exact (ct_anti w.2.2.1 (by linarith [w.1]) g).le
    nlinarith [mul_le_mul_of_nonneg_left z p.le,
      mul_lt_mul_of_pos_left c p]
  refine ⟨a,q,?_,?_⟩
  · have l := w.2.1
    unfold b at a
    exact lt_of_mul_lt_mul_left (show freq α x π*x < freq α x π*(1/4) by linarith) p.le
  · unfold b at t
    linarith [w.1]

lemma early_r (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (e : 3*u α π x < α) : 9/4 < energy α π x / energy α 0 x := by
  have d := left_dom h
  have p := (freq_spec d ha).1.pos d
  have f := (freq_spec d ha).1.2.2.2
  have v := (phase_early ha h e).2.1
  have i := lt_of_mul_lt_mul_right (show 3/2*freq α x 0*b x < freq α x π*b x by linarith) d.2.1.le
  unfold energy
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [pow_lt_pow_left₀ i (by positivity) (show 2 ≠ 0 by decide)]

lemma early_test (ha : 0 ≤ α) :
    0 < deriv (gap α) (1/12) := by
  let x : ℝ := 1/12
  have h : x ∈ Ioo (0:ℝ) (1/3) := by unfold x; constructor <;> norm_num
  have d := domπ h
  have f := left_dom h
  have v := small_neg ha (x := x) ⟨h.1,le_rfl⟩
  have p := (freq_spec d ha).1.pos d
  have e : 3*u α π x < α := by linarith
  have g : 0 < disc α (u α π x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have t := first_low ha h
  have g0 : 0 < disc α (u α 0 x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have kp := (phase_early ha h e).2.2.2
  have w : weight α π x ≤ 1 := by
    rw [weight,div_le_iff₀ g]
    unfold energy disc
    have n : 0 < -u α π x := by linarith
    nlinarith [mul_nonneg ha n.le,pi_gt_three,sq_nonneg (α-1/2)]
  have u1 := weight_pos ha f g0
  have u2 := weight_pos ha d g
  have bp := d.2.1
  have z := early_r ha h e
  have ep : 0 < energy α 0 x := pow_pos ((freq_spec f ha).1.pos f) _
  rw [lt_div_iff₀ ep] at z
  have bx : b x = 5/6 := by unfold b x; norm_num
  change 0 < deriv (gap α) x
  rw [(left_gap ha h).deriv, sub_pos, speed_eq ha d g, speed_eq ha f g0,
    div_lt_div_iff₀ (add_pos u1 bp) (add_pos u2 bp),bx]
  have ep' : 0 < energy α π x := pow_pos p _
  linarith only [ep,z,mul_le_mul_of_nonneg_left w ep.le,mul_pos u1 ep']

end StarGap


namespace StarGap
variable {α x j : ℝ}

lemma speed_cont (ha : 0 ≤ α) (d : Domain x j) : ContinuousAt (speed α j) x := by
  have c := (dom_smooth d ha).continuousAt
  have a := (U_deriv d ha).continuousAt
  have u1 : ContinuousAt (fun y => disc α (u α j y)) x :=
    (((a.const_mul 3).sub continuousAt_const).mul (a.sub continuousAt_const))
  have ep := (energy_deriv ha d).continuousAt
  have v : ContinuousAt b x := by unfold b; fun_prop
  have t : ContinuousAt (fun y => energy α j y + u α j y ^ 2 + α + b y * disc α (u α j y)) x :=
    ((ep.add (a.pow 2)).add continuousAt_const).add (v.mul u1)
  have p := t_pos d ha ((freq_spec d ha).1.pos d)
  rw [T,disc_eq d ha] at p
  apply ContinuousAt.congr (((ep.const_mul 4).mul u1).div t p.ne')
  filter_upwards [domain_open d] with y dy
  simp only [speed,T,disc_eq dy ha]
  rfl

lemma zero_center (_ha : 0 ≤ α) : speed α 0 (1/3) = 0 := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have e : b (1/3) = 1/3 := by unfold b; norm_num
  unfold speed D V U
  rw [e,sub_zero,neg_mul,neg_sq,sub_self,mul_zero,zero_div]

lemma late_test (ha : 0 ≤ α) :
    ∀ᶠ x in 𝓝[<] (1/3:ℝ), 0 < deriv (gap α) x := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have t := (speed_cont ha d).continuousWithinAt (s := Iio (1/3:ℝ))
  have a : speed α 0 (1/3) < 1 := by rw [zero_center ha]; norm_num
  filter_upwards [edge_left, t.eventually (eventually_lt_nhds a),
    (u_top ha).eventually (eventually_gt_atTop (4*α+100)),
    (center ha).eventually (eventually_gt_nhds (show (2:ℝ) < 3*π by linarith [pi_gt_three])),
    (center ha).eventually (eventually_lt_nhds (show 3*π < 12 by linarith [pi_lt_four]))]
    with y h small big kp kq
  have ep : 4 < energy α π y := by unfold energy; nlinarith
  have eq : energy α π y < 144 := by unfold energy; nlinarith
  have up : 100 < u α π y := by linarith
  have z : energy α π y + u α π y ^ 2 + α < disc α (u α π y) := by
    unfold disc
    nlinarith [sq_nonneg α,mul_pos (sub_pos.mpr big) (show 0 < u α π y by linarith),mul_pos (sub_pos.mpr big) (show 0 < u α π y by linarith)]
  have p : 0 < disc α (u α π y) := by nlinarith [sq_nonneg (u α π y)]
  have w := weight_pos ha (domπ h) p
  have q : weight α π y < 1 := by rw [weight,div_lt_one p]; exact z
  rw [(left_gap ha h).deriv,sub_pos,speed_eq ha (domπ h) p]
  apply lt_trans small
  rw [lt_div_iff₀ (add_pos w (domπ h).2.1)]
  unfold b
  linarith [h.1]
end StarGap





namespace StarGap

variable {α x : ℝ}

def Scale (α x : ℝ) := bend α π x - energy α π x / energy α 0 x * bend α 0 x
def Profile (α p q : ℝ) :=
  p ∈ Ioo (0:ℝ) (1/3) ∧ q ∈ Ioo p (1/3) ∧
  deriv (gap α) p = 0 ∧ deriv (gap α) q = 0 ∧
  (∀ x ∈ Ioo (0:ℝ) p, 0 < deriv (gap α) x) ∧
  (∀ x ∈ Ioo p q, deriv (gap α) x < 0) ∧
  (∀ x ∈ Ioo q (1/3), 0 < deriv (gap α) x) ∧
  (∀ x ∈ Ioo (1/3:ℝ) (1/2), deriv (gap α) x < 0) ∧
  3*u α π p < α ∧ α < u α π q

lemma dg_cont (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    ContinuousAt (deriv (gap α)) x := by
  apply ((speed_cont ha (domπ h)).sub (speed_cont ha (left_dom h))).congr
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
  exact (left_gap ha hy).deriv.symm

lemma turns_of_signs (ha : 0 ≤ α)
    (early : ∀ x ∈ Ioo (0:ℝ) (1/3), 3*u α π x < α → deriv (gap α) x = 0 → Scale α x < 0)
    (late : ∀ x ∈ Ioo (0:ℝ) (1/3), α < u α π x → deriv (gap α) x = 0 → 0 < Scale α x) :
    ∃ p q, Profile α p q := by
  obtain ⟨s,hs,es,ls,rs⟩ :=
    phase_cross ha (r := α/3) (by positivity) (by unfold disc; ring)
  obtain ⟨t,ht,et,lt,rt⟩ :=
    phase_cross ha (r := α) ha (by unfold disc; ring)
  have st : s ≤ t := by
    by_contra! i
    linarith [ls t ⟨ht.1,i⟩]
  have mid : ∀ x ∈ Icc s t, deriv (gap α) x < 0 := by
    intro x hx
    have v : x ∈ Ioo (0:ℝ) (1/3) := ⟨hs.1.trans_le hx.1,hx.2.trans_lt ht.2⟩
    apply between_negative ha v
    · rcases hx.1.eq_or_lt with e|i
      · rw [← e,es]; linarith
      · linarith [rs x ⟨i,v.2⟩]
    · rcases hx.2.eq_or_lt with e|i
      · rw [e,et]
      · exact (lt x ⟨v.1,i⟩).le
  have ns := mid s ⟨le_rfl,st⟩
  have nt := mid t ⟨st,le_rfl⟩
  have aux : ∀ x ∈ Ioo (0:ℝ) (1/3), 0 < speed α 0 x^2/(4*energy α π x) := by
    intro x h
    have v := first_speed ha h
    have p : 0 < energy α π x := pow_pos ((freq_spec (domπ h) ha).1.pos (domπ h)) _
    positivity
  have lef : ∀ x ∈ Ioo (0:ℝ) s, x ∈ Ioo (0:ℝ) (1/3) := fun _ h => ⟨h.1,h.2.trans hs.2⟩
  have rig : ∀ x ∈ Ioo t (1/3:ℝ), x ∈ Ioo (0:ℝ) (1/3) := fun _ h => ⟨ht.1.trans h.1,h.2⟩
  have us : ∀ x ∈ Ioo (0:ℝ) s, -deriv (gap α) x = 0 →
      Up (fun y => -deriv (gap α) y) x := by
    intro x h e
    have i : 3*u α π x < α := by linarith [ls x h]
    have z := neg_eq_zero.mp e
    have g : 0 < disc α (u α π x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact ⟨_,neg_pos.mpr (mul_neg_of_pos_of_neg (aux x (lef x h)) (early x (lef x h) i z)),
      (stationary_slope ha (lef x h) g z).neg⟩
  have ut : ∀ x ∈ Ioo t (1/3:ℝ), deriv (gap α) x = 0 → Up (deriv (gap α)) x := by
    intro x h z
    have i := rt x h
    have g : 0 < disc α (u α π x) := mul_pos (by linarith) (by linarith)
    exact ⟨_,mul_pos (aux x (rig x h)) (late x (rig x h) i z),stationary_slope ha (rig x h) g z⟩
  have h12 : 1/12 < s := by
    have h : (1/12:ℝ) ∈ Ioo (0:ℝ) (1/3) := by constructor <;> norm_num
    have p := (freq_spec (domπ h) ha).1.pos (domπ h)
    have n := small_neg ha (x := 1/12) ⟨h.1,le_rfl⟩
    rcases lt_trichotomy (1/12) s with e|e|e
    · exact e
    · rw [← e] at es; linarith
    · linarith [rs _ ⟨e,h.2⟩]
  have nearS : ∃ y ∈ Ioo (0:ℝ) s, 0 < -deriv (gap α) y := by
    have e : ∀ᶠ y in 𝓝[<] s, y < s := self_mem_nhdsWithin
    obtain ⟨y,h,g,v⟩ := (e.and (((eventually_gt_nhds hs.1).and
      ((dg_cont ha hs).eventually (eventually_lt_nhds ns))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y,⟨g,h⟩,neg_pos.mpr v⟩
  have nearT : ∃ y ∈ Ioo t (1/3:ℝ), deriv (gap α) y < 0 := by
    have e : ∀ᶠ y in 𝓝[>] t, t < y := self_mem_nhdsWithin
    obtain ⟨y,h,g,v⟩ := (e.and (((eventually_lt_nhds ht.2).and
      ((dg_cont ha ht).eventually (eventually_lt_nhds nt))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨y,⟨h,g⟩,v⟩
  obtain ⟨y,hy,iy,vy⟩ := (edge_left.and (((eventually_gt_nhds ht.2).filter_mono
    nhdsWithin_le_nhds).and (late_test ha))).exists
  obtain ⟨p,hp,ep,lp,rp⟩ := unique_up (f := fun x => -deriv (gap α) x)
    (fun x h => (dg_cont ha (lef x h)).neg.continuousWithinAt) us
    ⟨1/12,⟨by norm_num,h12⟩,neg_neg_of_pos (early_test ha)⟩ nearS
  obtain ⟨q,hq,eq,lq,rq⟩ := unique_up (f := deriv (gap α))
    (fun x h => (dg_cont ha (rig x h)).continuousWithinAt) ut nearT ⟨y,⟨iy,hy.2⟩,vy⟩
  refine ⟨p,q,lef p hp,⟨(hp.2.trans_le st).trans hq.1,hq.2⟩,neg_eq_zero.mp ep,eq,
    fun x hx => neg_neg_iff_pos.mp (lp x hx),?_,rq,fun x h => right_gap ha h,
    by linarith [ls p hp],rt q hq⟩
  intro x hx
  by_cases a : x < s
  · exact neg_pos.mp (rp x ⟨hx.1,a⟩)
  by_cases b : t < x
  · exact lq x ⟨b,hx.2⟩
  exact mid x ⟨le_of_not_gt a,le_of_not_gt b⟩

end StarGap


