import Branches
noncomputable section
open Real Set Filter Topology
namespace StarGap

variable {α x k w z r t : ℝ}

lemma early_m (ha : 0 ≤ α) (pk : 6.28 < k) (hw : 5/8 < w)
    (e : w * disc α t = k^2+t^2+α) : 0.68 < m α w t (k^2) := by
  let N := k^2+t^2+α
  have kp : 0 < k := by linarith
  have p : 0 < N := by unfold N; positivity
  have wp : 0 < w := by linarith
  have a : 2*k*t ≤ N := by unfold N; nlinarith [sq_nonneg (k-t)]
  have c : w*(-2*k*(2*t-α)) ≤ N*(w+1) := by
    unfold disc at e
    unfold N
    linarith only [e,mul_nonneg wp.le (sq_nonneg (k+(2*t-α))),mul_nonneg wp.le ha]
  have f : k*(α-2*t/(w+1)) ≤ 2*N := by
    have i : w^2+2*w-1 ≥ 0 := by nlinarith
    have g := mul_le_mul_of_nonneg_right a (sq_nonneg w)
    have j := mul_le_mul_of_nonneg_right c (show 0 ≤ w+1 by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < 2*w*(w+1) by positivity)
    have v : 2*w*(w+1)*(k*(α-2*t/(w+1))) =
        2*w^2*(2*k*t) + (w+1)*(w*(-2*k*(2*t-α))) := by field_simp; ring
    rw [v]
    linarith only [g,j,mul_nonneg i p.le]
  unfold m
  rw [lt_sub_comm, div_lt_iff₀ p]
  apply lt_of_mul_lt_mul_left _ kp.le
  apply f.trans_lt
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) p

lemma m_first (ha : 0 ≤ α) (pk : 1 < k) (hw : 0 < w) (l : 3*t < α) :
    0 < m α w t (k^2) ∧ m α w t (k^2) ≤ 1 := by
  have kp : 0 < k := by linarith
  have p : 0 < k^2+t^2+α := by positivity
  have wp : 0 < w+1 := by positivity
  unfold m
  constructor
  · rw [sub_pos,div_lt_iff₀ p]
    have c : -(k^2+t^2) < 2*t/(w+1) := by
      rw [lt_div_iff₀ wp]
      nlinarith [sq_nonneg (t+1),mul_pos hw (show 0 < k^2+t^2 by positivity)]
    linarith
  · apply sub_le_self
    apply div_nonneg _ p.le
    rw [sub_nonneg,div_le_iff₀ wp]
    nlinarith

lemma first_pi (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    π < freq α x 0 := by
  have d := left_dom h
  obtain ⟨w,s⟩ := freq_spec d ha
  have p := w.pos d
  by_contra! q
  have i : freq α x 0*b x-0 < π - freq α x 0*x := by
    unfold b
    linarith [w.1]
  have c := ct_anti w.2.2.1 (show π - freq α x 0*x < π by linarith [w.1]) i
  rw [ct, cos_pi_sub,sin_pi_sub,neg_div,← ct] at c
  have y := ct_anti w.1 w.2.2.2 (show freq α x 0*x < freq α x 0*b x-0 by
    rw [sub_zero]; exact mul_lt_mul_of_pos_left (by unfold b;linarith [h.2]) p)
  unfold Sec at s
  linarith [div_nonneg ha p.le]

lemma q_small {q v E : ℝ} (ha : 0 ≤ α) (ep : 0 < E) (hr : 9/4 < r)
    (hz : z ≤ 1/3) (hw : 5/8 < w) (sv : v < 0)
    (f : r^2*(z*(z+1)) ≤ w*(w+1))
    (a : q^2 = α^2*z*(z+1)+(3*z-1)*(E+α))
    (c : v^2 = α^2*w*(w+1)+(3*w-1)*(r*E+α)) :
    |q| ≤ 4/9*(-v) := by
  have rp : 0 < r := by linarith
  have e : r^2*q^2 ≤ v^2 := by
    rw [a,c]
    linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg α),
      mul_nonpos_of_nonpos_of_nonneg (show 3*z-1 ≤ 0 by linarith)
        (show 0 ≤ r^2*(E+α) by positivity),
      mul_nonneg (show 0 ≤ 3*w-1 by linarith) (show 0 ≤ r*E+α by positivity)]
  have g : r*|q| ≤ -v := by
    by_contra! t
    have u := pow_lt_pow_left₀ t (neg_nonneg.mpr sv.le) (show 2 ≠ 0 by decide)
    rw [mul_pow,sq_abs,neg_sq] at u
    linarith
  linarith [mul_le_mul_of_nonneg_right hr.le (abs_nonneg q)]

lemma q_large {q v E : ℝ} (ha : 0 ≤ α) (ep : 9.85 < E) (hr : 9/4 < r)
    (hz : 1/3 < z) (sv : v < 0) (l : α^2 ≤ 3*E+3*α)
    (f : r^2*(z*(z+1)) ≤ w*(w+1)) (g : r*(3*z-1) < 3*w-1)
    (a : q^2 = α^2*z*(z+1)+(3*z-1)*(E+α))
    (c : v^2 = α^2*w*(w+1)+(3*w-1)*(r*E+α)) :
    |q| ≤ 0.59*(-v) := by
  have rp : 0 < r := by linarith
  have p : 0 < E := by linarith
  have i : α ≤ 3/4*E := by
    by_contra! u
    have m : 7.3 < α := by linarith
    nlinarith
  have h : 0 < 3*z-1 := by linarith
  have j : 0 < 3*w-1 := by linarith [mul_pos rp h]
  have wp : 0 < w := by linarith
  have e : r^2*q^2 ≤ 7/4*v^2 := by
    rw [a,c]
    linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg α),
      mul_nonneg (sq_nonneg α) (show 0 ≤ w*(w+1) by positivity),
      mul_le_mul_of_nonneg_left i (show 0 ≤ r^2*(3*z-1) by positivity),
      mul_lt_mul_of_pos_right g (mul_pos rp p),mul_nonneg j.le ha]
  have y := mul_le_mul_of_nonneg_right (show (9/4:ℝ)^2 ≤ r^2 by nlinarith) (sq_nonneg q)
  by_contra! t
  have u := pow_lt_pow_left₀ t (show 0 ≤ 0.59*(-v) by nlinarith) (show 2 ≠ 0 by decide)
  rw [sq_abs] at u
  linarith only [u,y,e,sq_nonneg v]

end StarGap


namespace StarGap

variable {α x j k w z t r : ℝ}

lemma H_pos (hb : 0 < x) (hw : 0 < w) : 0 < H x w := by unfold H; positivity

lemma common_weight (g : 0 < disc α (u α j x)) :
    weight α j x * disc α (u α j x) = energy α j x + u α j x ^ 2 + α :=
  div_mul_cancel₀ _ g.ne'

lemma qneg (ha : 0 ≤ α) (hw : 1/3 < w) (h : 3*t < α) : Q α w t < 0 := by
  unfold Q
  linarith only [mul_lt_mul_of_pos_left h (show 0 < 3*w-1 by linarith),
    mul_nonneg ha (show 0 ≤ 3*w+1 by linarith)]

lemma early_delta {a c n b E : ℝ} (ha : 0 ≤ α) (he : 9.85 < E)
    (hr : 9/4 < r) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hz : 0 < z) (st : w+b = r*(z+b))
    (q1 : a^2 = α^2*z*(z+1)+(3*z-1)*(E+α))
    (q2 : c^2 = α^2*w*(w+1)+(3*w-1)*(r*E+α))
    (kc : 6.28^2 < r*E) (nc : c < 0) (nm : 0.68 < n)
    (l : 1/3 < z → α^2 ≤ 3*E+3*α) :
    6-2*r < 2*(-c)*H b w*n - 2*|a| *H b w := by
  have rp : 1 < r := by linarith
  obtain ⟨f,g⟩ := affine_scale rp hz.le hb st
  have hw : 5/8 < w := by
    linarith [mul_lt_mul_of_pos_right hr (show 0 < z+b by linarith)]
  have j : w ≤ H b w := by
    rw [H,le_div_iff₀ (by linarith : 0 < w+b)]
    nlinarith
  have hp : 0 < H b w := by linarith
  have wp : 0 < w := by linarith
  have i : (3*w-1)*6.28^2 < c^2 := by
    linarith only [q2, mul_lt_mul_of_pos_left (kc.trans_le (le_add_of_nonneg_right ha))
      (show 0 < 3*w-1 by linarith),show 0 ≤ α^2*w*(w+1) by positivity]
  have m := mul_lt_mul_of_pos_left nm (mul_pos (neg_pos.mpr nc) hp)
  rcases le_or_gt z (1/3) with y|y
  · have u := q_small ha (by linarith : 0 < E) hr y hw nc f q1 q2
    have v : 5.8 < -c := by by_contra! h; nlinarith
    linarith only [hr,m,mul_le_mul_of_nonneg_right u hp.le,
      mul_lt_mul_of_pos_right v hp,j,hw]
  · have u := q_large ha he hr y nc (l y) f g q1 q2
    have w' : 11/8 < w := by
      linarith [mul_lt_mul_of_pos_right hr (show 0 < z+b by linarith)]
    have v : 11 < -c := by by_contra! h; nlinarith
    linarith only [hr,m,mul_le_mul_of_nonneg_right u hp.le,
      mul_lt_mul_of_pos_right v hp,j,w']

lemma first_Q_bounds (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (g : 0 < disc α (u α 0 x)) :
    0 < m α (weight α 0 x) (u α 0 x) (energy α 0 x) ∧
    m α (weight α 0 x) (u α 0 x) (energy α 0 x) ≤ 1 :=
  m_first ha (lt_trans (by linarith [pi_gt_three] : 1 < π) (first_pi ha h))
    (weight_pos ha (left_dom h) g) (first_low ha h)

theorem peak_sign (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (lo : 3*u α π x < α) (e : deriv (gap α) x = 0) : Scale α x < 0 := by
  have d := left_dom h
  have d' := domπ h
  have l := first_low ha h
  have g : 0 < disc α (u α π x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have f : 0 < disc α (u α 0 x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have st := stationary_rel ha h g e
  have hr := early_r ha h lo
  have hz := weight_pos ha d f
  have hw := weight_pos ha d' g
  have p := first_pi ha h
  have q := (phase_early ha h lo).2.2.2
  have hx := (phase_early ha h lo).2.2.1
  have hb : 1/2 ≤ b x := by unfold b; linarith
  have hb' : b x < 1 := by unfold b; linarith [h.1]
  have bp := d.2.1
  have hp := H_pos bp hz
  have hq := H_pos bp hw
  have he : 9.85 < energy α 0 x := by unfold energy; nlinarith [pi_gt_d2]
  have ep : 0 < energy α 0 x := by linarith
  have eq : 0 < energy α π x := by unfold energy; nlinarith [pi_pos]
  have i : 5/8 < weight α π x := by
    linarith only [hz,hb,st,mul_lt_mul_of_pos_right hr (add_pos hz bp)]
  have c := qneg ha (show 1/3 < weight α π x by linarith) lo
  have u0 := first_Q_bounds ha h f
  have rpos : 1 < energy α π x / energy α 0 x := by linarith
  have hscale : energy α π x / energy α 0 x * H (b x) (weight α 0 x) ≤
      H (b x) (weight α π x) := by
    rw [H,H,st,← mul_div_assoc,div_le_div_iff₀ (add_pos hz bp) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (affine_scale rpos hz.le hb st).1 (add_pos hz bp).le]
  have t := t_pos d ha ((freq_spec d ha).1.pos d)
  have t' := t_pos d' ha ((freq_spec d' ha).1.pos d')
  have l4 : 4*energy α 0 x/T α x 0 (freq α x 0) < 4 := by
    rw [div_lt_iff₀ t,T,disc_eq d ha]
    change 4*energy α 0 x < 4*(energy α 0 x+u α 0 x ^2+α+b x*disc α (u α 0 x))
    linarith [sq_nonneg (u α 0 x),mul_pos bp f]
  apply early_comparison hr hp hq hscale c l4 (by positivity : 0 ≤ 4*energy α π x/T α x π (freq α x π)) u0.1 u0.2
  have id2 : energy α π x / energy α 0 x * energy α 0 x = energy α π x := div_mul_cancel₀ _ ep.ne'
  have q1 := Q_sq _ _ _ _ (common_weight f)
  have q2 := Q_sq _ _ _ _ (common_weight g)
  have k : 6.28 < freq α x π := by linarith [pi_gt_d2]
  have v := early_m ha k i (common_weight g)
  apply early_delta ha he hr hb hb' hz st q1 (by rw [id2];exact q2)
    (by rw [id2]; unfold energy; nlinarith) c v
  intro z
  have w := (freq_spec d ha).1
  have r := w.2.2.2
  have u : freq α x 0 * x < π/2 := by
    have b' : 2*x < b x := by unfold b; linarith
    linarith [mul_lt_mul_of_pos_left b' (w.pos d)]
  have ctpos := ct_anti w.1 (show π/2 < π by linarith [pi_pos]) u
  rw [ct_half] at ctpos
  have n : StarGap.u α 0 x < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (w.pos d)) ctpos
  have a := mul_lt_mul_of_pos_right z f
  rw [common_weight f] at a
  unfold disc at a
  linarith only [a,mul_nonpos_of_nonneg_of_nonpos ha n.le]

end StarGap


namespace StarGap

variable {x α : ℝ}

lemma late_phase_angle (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (l : α ≤ u α π x) :
    π/2 ≤ freq α x π*x ∧ freq α x π*(1-x) ≤ 2*π ∧
    (u α π x = α → freq α x π*(1-x) = 2*π) := by
  have d := domπ h
  obtain ⟨w,s⟩ := freq_spec d ha
  have p := w.pos d
  have v := v_eq s p
  have i : ct (π-freq α x π*x) = -ct (freq α x π*x) := by
    rw [ct,ct,cos_pi_sub,sin_pi_sub,neg_div]
  have m : ct (freq α x π*b x-π) ≥ ct (π-freq α x π*x) := by
    apply le_of_mul_le_mul_left _ p
    rw [i]
    unfold u U at l
    unfold V U at v
    linarith
  have q : freq α x π*b x-π ≤ π-freq α x π*x := by
    by_contra! a
    exact not_lt_of_ge m (ct_anti (by linarith [w.2.1]) w.2.2.2 a)
  refine ⟨?_,by unfold b at q;linarith,?_⟩
  · by_contra! a
    have g := ct_anti w.1 (show π/2 < π by linarith [pi_pos]) a
    rw [ct_half] at g
    unfold u U at l
    linarith [mul_pos p g]
  intro e
  have r : π-freq α x π*x ≤ freq α x π*b x-π := by
    by_contra! a
    have g := ct_anti w.2.2.1 (show π-freq α x π*x < π by linarith [w.1]) a
    rw [i] at g
    unfold u U at e
    unfold V U at v
    linarith [mul_lt_mul_of_pos_left g p]
  unfold b at q r
  linarith

lemma late_geometry (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (l : α < u α π x) : 1/5 < x ∧ 7.85 < freq α x π ∧ freq α x π < 9.43 := by
  obtain ⟨s,hs,es,ls,rs⟩ := phase_cross ha (r := α) ha (by unfold disc; ring)
  have sx : s < x := by
    rcases lt_trichotomy s x with i|i|i
    · exact i
    · rw [i] at es;linarith
    · linarith [ls x ⟨h.1,i⟩]
  have v := late_phase_angle ha hs es.ge
  have g := v.2.2 es
  have p := (freq_spec (domπ hs) ha).1.pos (domπ hs)
  have q := (freq_spec (domπ h) ha).1.pos (domπ h)
  have m : 1/5 ≤ s := le_of_mul_le_mul_left
    (show freq α s π*(1/5) ≤ freq α s π*s by linarith [v.1]) p
  have upper := (late_phase_angle ha h l.le).2.1
  have r : Icc s x ⊆ Ioo (0:ℝ) (1/3) := fun _ hy => ⟨hs.1.trans_le hy.1,hy.2.trans_lt h.2⟩
  have mon : StrictMonoOn (energy α π) (Icc s x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y hy => (energy_deriv ha (domπ (r hy))).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have i := rs y ⟨hy.1,hy.2.trans h.2⟩
      have d := domπ (x := y) ⟨hs.1.trans hy.1,hy.2.trans h.2⟩
      rw [(energy_deriv ha d).deriv]
      exact speed_pos ha d (mul_pos (by linarith) (by linarith))
  have a := mon (left_mem_Icc.mpr sx.le) (right_mem_Icc.mpr sx.le) sx
  unfold energy at a
  have w : freq α s π < freq α x π := by nlinarith
  exact ⟨m.trans_lt sx,by linarith [v.1,pi_gt_d2],
    by linarith [mul_lt_mul_of_pos_left h.2 q,pi_lt_d4]⟩

end StarGap




namespace StarGap

variable {α x w k a v R c : ℝ}

lemma bound_ct12 : ct (5*π/12) < 0.28 := by
  have d := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : (0:ℝ) < 5*π/12)
    (by linarith [pi_pos])
  rw [ct,div_lt_iff₀ d,show 5*π/12 = π/4+π/6 by ring,cos_add,sin_add,
    cos_pi_div_four,sin_pi_div_four,cos_pi_div_six,sin_pi_div_six]
  have i : √3 < (1.74:ℝ) := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
  linarith only [mul_lt_mul_of_pos_left i (show 0 < √2 by positivity), show 0 < √2 by positivity]

lemma bound_ct8 : ct (3*π/8) < 0.42 := by
  rw [ct,show 3*π/8 = π/2-π/8 by ring,cos_pi_div_two_sub,sin_pi_div_two_sub,
    sin_pi_div_eight,cos_pi_div_eight,div_lt_iff₀ (by positivity)]
  have i : (1.41:ℝ) < √2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
  have j : √2 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  by_contra! h
  have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.42*(√(2+√2)/2) by positivity) h 2
  nlinarith only [q,i,Real.sq_sqrt (show (0:ℝ) ≤ 2-√2 by linarith),
    Real.sq_sqrt (show (0:ℝ) ≤ 2+√2 by positivity)]

lemma bound_ct3 : ct (π/3) < 0.58 := by
  rw [ct,cos_pi_div_three,sin_pi_div_three,div_lt_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]

lemma small_y (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (p : 0 < R) (q : 0 < a) (pc : 0 < c) (u : ct a < c*R)
    (gr : freq α x π*x > R*a) (r : energy α π x / energy α 0 x ≤ R^2) :
    max (-StarGap.u α 0 x) 0 ≤ c*freq α x π := by
  have d := left_dom h
  have g := (freq_spec d ha).1
  have fp := g.pos d
  have kp := (freq_spec (domπ h) ha).1.pos (domπ h)
  have t : freq α x π / R ≤ freq α x 0 := by
    rw [div_le_iff₀ p]
    unfold energy at r
    rw [div_le_iff₀ (by positivity)] at r
    by_contra! m
    have z := pow_lt_pow_left₀ m (by positivity) (show 2 ≠ 0 by decide)
    linarith
  have l : a < freq α x π / R*x := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ p]
    linarith
  have il := (mul_le_mul_of_nonneg_right t h.1.le).trans_lt g.2.1
  have cc := (ct_anti q il l).trans u
  have m := (U_increasing h.1).monotoneOn (show freq α x π/R ∈ Ioo 0 (π/x) from
    ⟨by positivity,(lt_div_iff₀ h.1).mpr il⟩)
    ⟨fp,(lt_div_iff₀ h.1).mpr g.2.1⟩ t
  apply max_le _ (by positivity)
  have i := mul_lt_mul_of_pos_left cc (show 0 < freq α x π/R by positivity)
  rw [show freq α x π/R*(c*R) = c*freq α x π by field_simp;ring] at i
  unfold StarGap.u U
  unfold U at m
  linarith

lemma large_y (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) (i : 1/5 < x) :
    max (-u α 0 x) 0 ≤ 5 := by
  apply max_le _ (by norm_num)
  have d := left_dom h
  have w := (freq_spec d ha).1
  have p := w.pos d
  unfold u U
  rw [neg_mul, neg_neg]
  by_cases v : freq α x 0*x < π/2
  · have g := lt_tan w.1 v
    rw [tan_eq_sin_div_cos,lt_div_iff₀ (cos_pos_of_mem_Ioo
      ⟨by linarith [w.1,pi_pos],v⟩)] at g
    have y := sin_pos_of_pos_of_lt_pi w.1 w.2.1
    rw [ct,← mul_div_assoc,div_le_iff₀ y]
    apply le_of_mul_le_mul_right _ h.1
    linarith only [g,mul_lt_mul_of_pos_right i y]
  · have z := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt v)
      (by linarith [w.2.1,pi_pos])
    have r := div_nonpos_of_nonpos_of_nonneg z (sin_pos_of_pos_of_lt_pi w.1 w.2.1).le
    unfold ct
    linarith [mul_nonpos_of_nonneg_of_nonpos p.le r]
end StarGap




namespace StarGap

variable {α x w z r t k E y L v n : ℝ}

lemma late_weight (ha : 0 ≤ α) (l : α < t) (p : 0 < k)
    (g : 0 < disc α t) (e : w*disc α t = k^2+t^2+α) :
    1/3 < w ∧ 0 < Q α w t ∧ k^2 ≤ (w-1/3)*disc α t ∧ k^2 ≤ (3*w-1)*t^2 := by
  have d : disc α t ≤ 3*t^2 := by unfold disc; nlinarith
  have h : 1/3 < w := by
    apply lt_of_mul_lt_mul_right _ g.le
    nlinarith
  have u : 0 < Q α w t := by
    apply lt_of_mul_lt_mul_right _ g.le
    have i : Q α w t * disc α t = (3*t-2*α)*(k^2+α)+α*t*(2*t-α) := by
      rw [show Q α w t = (3*t-2*α)*w-t by unfold Q; ring,sub_mul,mul_assoc,e]
      unfold disc
      ring
    rw [zero_mul,i]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by positivity))
      (mul_nonneg (mul_nonneg ha (ha.trans l.le)) (by linarith))
  exact ⟨h,u,by linarith,by linarith [mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ w)]⟩

lemma late_m (ha : 0 ≤ α) (l : α < t) (p : 7.85 < k) (wp : 1/3 < w) :
    0.93 < m α w t (k^2) ∧ (w ≤ 1 → 1 ≤ m α w t (k^2)) := by
  have tp := ha.trans_lt l
  have wp' : 0 < w+1 := by linarith
  have kp : 0 < k := by linarith
  have bp : 0 < k^2+t^2+α := by positivity
  unfold m
  constructor
  · rw [lt_sub_comm,div_lt_iff₀ bp]
    nlinarith [sq_nonneg (k-t),mul_lt_mul_of_pos_right p tp,
      div_pos (show 0 < 2*t by positivity) wp']
  · intro h
    apply (le_sub_self_iff _).mpr
    apply div_nonpos_of_nonpos_of_nonneg _ bp.le
    rw [sub_nonpos, le_div_iff₀ wp']
    nlinarith

lemma late_bias (ha : 0 ≤ α) (l : 3*t < α) (wp : 0 < z) (ep : 0 < E)
    (e : z*disc α t = E+t^2+α) (hb : 1/3 ≤ x) :
    max (Q α z t) 0 * H x z ≤ 0.172 * max (-t) 0 := by
  have bp : 0 < x := by linarith
  rcases le_total t 0 with i|i
  · rw [max_eq_left (neg_nonneg.mpr i)]
    have q : Q α z t ≤ 2*α/3 := by
      have v : 0 < disc α t := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have a : Q α z t*disc α t = (3*t-2*α)*(E+α)+α*t*(2*t-α) := by
        rw [show Q α z t = (3*t-2*α)*z-t by unfold Q;ring,sub_mul,mul_assoc,e]
        unfold disc
        ring
      apply le_of_mul_le_mul_right _ v
      rw [a]
      unfold disc
      linarith only [mul_nonpos_of_nonpos_of_nonneg (show 3*t-2*α ≤ 0 by linarith)
        (add_nonneg ep.le ha),mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) i,
        pow_nonneg ha 3]
    have j : H x z ≤ 3*z := by
      rw [H,div_le_iff₀ (add_pos wp bp)]
      nlinarith
    rw [show (0.172:ℝ) = 172/1000 by norm_num]
    exact late_penalty (neg_nonneg.mpr i) wp.le (H_pos bp wp).le j
      (by unfold Q; linarith) q
  · have a : Q α z t ≤ 0 := by
      unfold Q
      linarith [mul_lt_mul_of_pos_right l wp,mul_nonneg ha wp.le]
    rw [max_eq_right a,zero_mul,max_eq_right (neg_nonpos.mpr i),mul_zero]

lemma H_late (hb : 1/3 ≤ x) (hb' : x ≤ 3/5) (hr : 1 < r) (hz : 0 < z)
    (hw : 1/3 < w) (st : w+x = r*(z+x)) :
    r ≤ (10/3)*H x w ∧ (1/2 ≤ w → r ≤ 3*H x w) := by
  have bp : 0 < x := by linarith
  have wp : 0 < w := by linarith
  have v : r*x ≤ w+x := by linarith [mul_pos (by linarith : 0 < r) hz]
  constructor
  · rw [H,← mul_div_assoc,le_div_iff₀ (add_pos wp bp)]
    apply le_of_mul_le_mul_left _ bp
    linarith only [late_small hb hb' hw.le,mul_le_mul_of_nonneg_right v (add_pos wp bp).le]
  · intro h
    rw [H,← mul_div_assoc,le_div_iff₀ (add_pos wp bp)]
    apply le_of_mul_le_mul_left _ bp
    linarith only [affine_late hb hb' h,mul_le_mul_of_nonneg_right v (add_pos wp bp).le]

lemma y_angle (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) (l : α < u α π x)
    (_wp : 1/3 < w) (uw : energy α π x ≤ (3*w-1)*u α π x^2) :
    (w ≤ 2/3 → 3*π/4 ≤ freq α x π*x) ∧ (w ≤ 1 → 2*π/3 < freq α x π*x) := by
  have d := domπ h
  have w0 := (freq_spec d ha).1
  have p := w0.pos d
  have up := ha.trans_lt l
  unfold energy at uw
  constructor
  · intro hw
    by_contra! a
    have c := ct_anti w0.1 (show 3*π/4 < π by linarith [pi_pos]) a
    have e : ct (3*π/4) = -1 := by
      rw [ct,show 3*π/4 = π-π/4 by ring,cos_pi_sub,sin_pi_sub,cos_pi_div_four,sin_pi_div_four,
        neg_div,div_self (by positivity)]
    rw [e] at c
    have v : u α π x < freq α x π := by unfold u U; linarith [mul_lt_mul_of_pos_left c p]
    nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (u α π x))]
  · intro hw
    by_contra! a
    have e : ct (2*π/3) = -ct (π/3) := by
      rw [ct,show 2*π/3 = π-π/3 by ring,cos_pi_sub,sin_pi_sub,neg_div,ct]
    have v : -0.58 < ct (freq α x π*x) := by
      rcases a.eq_or_lt with i|i
      · rw [i,e]; linarith [bound_ct3]
      · linarith [ct_anti w0.1 (show 2*π/3 < π by linarith [pi_pos]) i,bound_ct3]
    have t : u α π x < 0.58*freq α x π := by unfold u U;linarith [mul_lt_mul_of_pos_left v p]
    nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (u α π x)),
      pow_lt_pow_left₀ t up.le (show 2 ≠ 0 by decide)]
end StarGap


namespace StarGap

variable {α x w z r t k E y L v n : ℝ}

lemma late_alpha_bound (ha : 0 ≤ α) (hz : 0 < z) (l : 3*t < α) (hr : 0 < r)
    (e : z*disc α t = E+t^2+α) (st : r*z ≤ w) :
    r*E ≤ w*(α+2*max (-t) 0)^2 := by
  have h : disc α t ≤ (α+2*max (-t) 0)^2 := by
    unfold disc
    rcases le_total t 0 with i|i
    · rw [max_eq_left (neg_nonneg.mpr i)]; nlinarith
    · rw [max_eq_right (neg_nonpos.mpr i)]
      nlinarith [mul_le_mul_of_nonneg_right l.le i]
  have g : E ≤ z*(α+2*max (-t) 0)^2 := by
    linarith [mul_le_mul_of_nonneg_left h hz.le,sq_nonneg t]
  linarith only [mul_le_mul_of_nonneg_left g hr.le,
    mul_le_mul_of_nonneg_right st (sq_nonneg (α+2*max (-t) 0))]

lemma alpha_sq {d : ℝ} (hw : 0 < w) (hd : 0 < d) (hd' : d < 1)
    (e : k^2 ≤ w*(α+2*y)^2) (u : 4*w*y^2 ≤ (1-d)^2*k^2) :
    d^2*k^2 ≤ w*α^2 := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd')
  linarith only [mul_le_mul_of_nonneg_left e (mul_pos hd (sub_pos.mpr hd')).le,
    mul_le_mul_of_nonneg_left u hd.le,mul_nonneg hw.le (sq_nonneg ((1-d)*α-2*d*y))]

lemma late_lower {d Y V : ℝ} (ha : 0 ≤ α) (hw : 1/3 < w) (wp : w ≤ V)
    (_hk : 7.85 < k) (hy : 0 ≤ y) (yu : y ≤ Y*k)
    (hd : 0 < d) (hd' : d < 1) (dy : 4*V*Y^2 ≤ (1-d)^2)
    (e : k^2 ≤ w*(α+2*y)^2)
    (q : v^2 = α^2*w*(w+1)+(3*w-1)*(k^2+α)) :
    (d^2*(w+1)+(3*w-1))*k^2 ≤ v^2 := by
  have p : 0 < w := by linarith
  have u : 4*w*y^2 ≤ (1-d)^2*k^2 := by
    have g := pow_le_pow_left₀ hy yu 2
    linarith only [mul_le_mul_of_nonneg_left g p.le,mul_le_mul_of_nonneg_right wp (sq_nonneg (Y*k)),
      mul_le_mul_of_nonneg_right dy (sq_nonneg k)]
  have i := alpha_sq p hd hd' e u
  linarith only [q,mul_le_mul_of_nonneg_right i (show 0 ≤ w+1 by linarith),
    mul_nonneg (show 0 ≤ 3*w-1 by linarith) ha]

lemma small_tail (ha : 0 ≤ α) (hw : 1/3 < w) (hw' : w ≤ 1)
    (hk : 7.85 < k) (hk' : k < 9.43) (hy : 0 ≤ y)
    (y1 : w ≤ 1/2 → y ≤ 0.17*k) (y2 : w ≤ 2/3 → y ≤ 0.22*k) (y3 : y ≤ 0.29*k)
    (e : k^2 ≤ w*(α+2*y)^2) (q : v^2 = α^2*w*(w+1)+(3*w-1)*(k^2+α))
    (pv : 0 < v) : threshold w + 0.574*y < v := by
  have p : 0 < w := by linarith
  have kp : 7.85^2 < k^2 := by nlinarith
  rcases le_or_gt w (1/2) with h|h
  · have g := late_lower ha hw h hk hy (y1 h) (d := 0.75) (by norm_num) (by norm_num)
      (by norm_num) e q
    have u : 6.7 < v := by
      by_contra! i
      nlinarith [mul_lt_mul_of_pos_right hw (show 0 < k^2 by nlinarith)]
    have b : threshold (1/2) ≤ 5.45 := by norm_num [threshold]
    linarith [threshold_mono p h,y1 h]
  rcases le_or_gt w (2/3) with h'|h'
  · have g := late_lower ha hw h' hk hy (y2 h') (d := 0.64) (by norm_num) (by norm_num)
      (by norm_num) e q
    have u : 8 < v := by
      by_contra! i
      nlinarith [mul_lt_mul_of_pos_right h (show 0 < k^2 by nlinarith)]
    have b : threshold (2/3) ≤ 6 := by norm_num [threshold]
    linarith [threshold_mono p h',y2 h']
  · have g := late_lower ha hw hw' hk hy y3 (d := 0.42) (by norm_num) (by norm_num)
      (by norm_num) e q
    have u : 8.8 < v := by
      by_contra! i
      nlinarith [mul_lt_mul_of_pos_right h' (show 0 < k^2 by nlinarith)]
    have b : threshold 1 ≤ 6.67 := by norm_num [threshold]
    linarith [threshold_mono p hw']

lemma large_tail (ha : 0 ≤ α) (hw : 1 ≤ w) (hk : 7.85 < k)
    (hy : y ≤ 5) (pv : 0 < v) (m : 0.93 < n)
    (q : v^2 = α^2*w*(w+1)+(3*w-1)*(k^2+α)) :
    threshold w + 0.516*y < v*n := by
  have p : 0 < w := by linarith
  have l : (3*w-1)*7.85^2 < v^2 := by
    linarith only [q,show 0 ≤ α^2*w*(w+1) by positivity,
      mul_lt_mul_of_pos_left (show 7.85^2 < k^2+α by nlinarith) (show 0 < 3*w-1 by linarith)]
  rcases le_or_gt w (3/2) with h|h
  · have u : 11 < v := by by_contra! i; nlinarith
    have b : threshold (3/2) ≤ 7.23 := by norm_num [threshold]
    linarith [threshold_mono p h,mul_lt_mul_of_pos_left m pv]
  · have u : 14 < v := by by_contra! i; nlinarith
    linarith [threshold_lt p,mul_lt_mul_of_pos_left m pv]
end StarGap




namespace StarGap

variable {α x w z r t k E y L v n : ℝ}

lemma y_cases (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) (l : α < u α π x)
    (wp : 1/3 < w) (uw : energy α π x ≤ (3*w-1)*u α π x^2)
    (sc : energy α π x / energy α 0 x ≤ 1+3*w) (hw : w ≤ 1) :
    let y := max (-u α 0 x) 0
    let k := freq α x π
    (w ≤ 1/2 → y ≤ 0.17*k) ∧ (w ≤ 2/3 → y ≤ 0.22*k) ∧ y ≤ 0.29*k := by
  have v := y_angle ha h l wp uw
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · exact small_y ha h (R := 5/3) (a := 5*π/12) (by norm_num) (by positivity) (by norm_num)
      (by linarith [bound_ct12]) (by linarith [v.1 (by linarith),pi_pos]) (by linarith)
  · exact small_y ha h (R := 1.95) (a := 3*π/8) (by norm_num) (by positivity) (by norm_num)
      (by linarith [bound_ct8]) (by linarith [v.1 i,pi_pos]) (by linarith)
  · exact small_y ha h (R := 2) (a := π/3) (by norm_num) (by positivity) (by norm_num)
      (by linarith [bound_ct3]) (by linarith [v.2 hw]) (by linarith)

lemma valley_compare {a b M P : ℝ} (ha : 0 ≤ α) (hr : 1 < r) (hz : 0 < z)
    (hw : 1/3 < w) (hb : 1/3 ≤ b) (hb' : b ≤ 3/5)
    (st : w+b = r*(z+b)) (hk : 7.85 < k) (hk' : k < 9.43)
    (hy : 0 ≤ y) (hy' : y ≤ 5)
    (byCase : w ≤ 1 → (w ≤ 1/2 → y ≤ 0.17*k) ∧ (w ≤ 2/3 → y ≤ 0.22*k) ∧ y ≤ 0.29*k)
    (e : k^2 ≤ w*(α+2*y)^2) (vpos : 0 < v)
    (q : v^2 = α^2*w*(w+1)+(3*w-1)*(k^2+α))
    (m0 : 0 < P ∧ P ≤ 1) (m2 : 0.93 < n ∧ (w ≤ 1 → 1 ≤ n))
    (p : max a 0 * H b z ≤ 0.172*y)
    (hL : 0 ≤ L) (hM : M*(w+b) ≤ 4*(w-1/3)) :
    0 < 6-(M-2*v*H b w*n) - r*(6-(L-2*a*H b z*P)) := by
  have bp : 0 < b := by linarith
  have wp : 0 < w := by linarith
  have hp := H_pos bp wp
  apply late_comparison hr (H_pos bp hz) hp hL m0.1 m0.2
  have i := late_threshold hb hz hw st hM
  have g := H_late hb hb' hr hz hw st
  have rp : 0 < r := by linarith
  apply lt_of_le_of_lt (add_le_add i (le_refl _))
  have j := mul_le_mul_of_nonneg_left p rp.le
  rcases le_or_gt w 1 with u|u
  · obtain ⟨y1,y2,y3⟩ := byCase u
    have c : r*max a 0*H b z/H b w ≤ 0.574*y := by
      rw [div_le_iff₀ hp]
      linarith only [j,mul_le_mul_of_nonneg_right g.1 hy,mul_nonneg hy hp.le]
    have v1 := small_tail ha hw u hk hk' hy y1 y2 y3 e q vpos
    change threshold w + _ < _
    linarith only [c,v1,mul_le_mul_of_nonneg_left (m2.2 u) vpos.le]
  · have c : r*max a 0*H b z/H b w ≤ 0.516*y := by
      rw [div_le_iff₀ hp]
      linarith only [j,mul_le_mul_of_nonneg_right (g.2 (by linarith)) hy]
    change threshold w + _ < _
    linarith only [c,large_tail ha u.le hk hy' vpos m2.1 q]

theorem valley_sign (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3))
    (lo : α < u α π x) (e : deriv (gap α) x = 0) : 0 < Scale α x := by
  have d := left_dom h
  have d' := domπ h
  have l := first_low ha h
  have g : 0 < disc α (u α π x) := mul_pos (by linarith) (by linarith)
  have f : 0 < disc α (u α 0 x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have st := stationary_rel ha h g e
  have hz := weight_pos ha d f
  have hw := weight_pos ha d' g
  have p := (freq_spec d ha).1.pos d
  have q := (freq_spec d' ha).1.pos d'
  have ep : 0 < energy α 0 x := pow_pos p _
  have rp : 1 < energy α π x / energy α 0 x := by
    rw [lt_div_iff₀ ep]
    unfold energy
    nlinarith [ordering ha h]
  obtain ⟨i,kp,kq⟩ := late_geometry ha h lo
  have hb : 1/3 ≤ b x := by unfold b;linarith [h.2]
  have hb' : b x ≤ 3/5 := by unfold b;linarith
  obtain ⟨w,v,a,c⟩ := late_weight ha lo q g (common_weight g)
  have hscale : energy α π x / energy α 0 x ≤ 1+3*weight α π x := by
    linarith only [st,mul_nonneg (sub_nonneg.mpr rp.le) (sub_nonneg.mpr hb),
      mul_pos (by linarith : 0 < energy α π x / energy α 0 x) hz]
  have af := late_alpha_bound ha hz l (by linarith : 0 < energy α π x / energy α 0 x)
    (common_weight f) (show energy α π x / energy α 0 x * weight α 0 x ≤ weight α π x by
      linarith [mul_pos (sub_pos.mpr rp) d.2.1])
  rw [div_mul_cancel₀ _ ep.ne'] at af
  have tp := t_pos d ha p
  have tp' := t_pos d' ha q
  have tl : 4*energy α π x / T α x π (freq α x π) * (weight α π x+b x) ≤
      4*(weight α π x-1/3) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ tp']
    have te : T α x π (freq α x π) = (weight α π x+b x)*disc α (u α π x) := by
      rw [T,disc_eq d' ha,add_mul,common_weight g]
      rfl
    rw [te]
    change energy α π x ≤ _ at a
    linarith only [mul_le_mul_of_nonneg_right a (add_pos hw d'.2.1).le]
  exact valley_compare ha rp hz w hb hb' st kp kq (le_max_right _ _) (large_y ha h i)
    (y_cases ha h lo w c hscale) af v (Q_sq _ _ _ _ (common_weight g)) (first_Q_bounds ha h f)
    (late_m ha lo kp w) (late_bias ha l hz ep (common_weight f) hb)
    (by positivity : 0 ≤ 4*energy α 0 x/T α x 0 (freq α x 0)) tl

theorem profile_exists (ha : 0 ≤ α) : ∃ p q, Profile α p q :=
  turns_of_signs ha (fun _ h => peak_sign ha h) (fun _ h => valley_sign ha h)
end StarGap


namespace StarGap

variable {α x j p q : ℝ}

lemma par_freq (ha : 0 ≤ α) (d : Domain x j) :
    ContinuousWithinAt (fun a => freq a x j) (Ici 0) α :=
  freq_limit d ha (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds self_mem_nhdsWithin

lemma par_u (ha : 0 ≤ α) (d : Domain x j) :
    ContinuousWithinAt (fun a => u a j x) (Ici 0) α := by
  have c := par_freq ha d
  have w := (freq_spec d ha).1
  have ct' := ct_deriv _ (sin_pos_of_pos_of_lt_pi w.1 w.2.1).ne'
  have t : Tendsto (fun t => ct (freq t x j*x)) (𝓝[Ici 0] α) (𝓝 (ct (freq α x j*x))) :=
    ct'.continuousAt.tendsto.comp (c.mul_const x)
  exact c.neg.mul t

lemma par_speed (ha : 0 ≤ α) (d : Domain x j) :
    ContinuousWithinAt (fun a => speed a j x) (Ici 0) α := by
  have c := par_freq ha d
  have v := par_u ha d
  have a : ContinuousWithinAt (fun a => disc a (u a j x)) (Ici 0) α :=
    (((v.const_mul 3).sub continuousWithinAt_id).mul (v.sub continuousWithinAt_id))
  have ep := c.pow 2
  have t := ((ep.add (v.pow 2)).add continuousWithinAt_id).add (a.const_mul (b x))
  have p := t_pos d ha ((freq_spec d ha).1.pos d)
  rw [T,disc_eq d ha] at p
  apply ContinuousWithinAt.congr (((ep.const_mul 4).mul a).div t p.ne')
  · intro y hy
    simp only [speed,T,disc_eq d (show 0 ≤ y from hy)]
    rfl
  · simp only [speed,T,disc_eq d ha]
    rfl

lemma par_dg (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) :
    ContinuousWithinAt (fun a => deriv (gap a) x) (Ici 0) α := by
  apply ((par_speed ha (domπ h)).sub (par_speed ha (left_dom h))).congr
  · intro y hy
    exact (left_gap hy h).deriv
  · exact (left_gap ha h).deriv

lemma gap_limit {ι : Type} {L : Filter ι} {a y : ι → ℝ}
    (h : x ∈ Ioo (0:ℝ) (1/3)) (ha : 0 ≤ α) (ta : Tendsto a L (𝓝 α))
    (ty : Tendsto y L (𝓝 x)) (ea : ∀ᶠ i in L, 0 ≤ a i) :
    Tendsto (fun i => gap (a i) (y i)) L (𝓝 (gap α x)) := by
  rw [gap,if_pos h.2]
  apply (((freq_limit (domπ h) ha ta ty ea).pow 2).sub
    ((freq_limit (left_dom h) ha ta ty ea).pow 2)).congr'
  filter_upwards [ty.eventually (eventually_lt_nhds h.2)] with i hi
  simp only [gap,if_pos hi,energy]

lemma early_before_valley (ha : 0 ≤ α) (P : Profile α p q)
    (h : x ∈ Ioo (0:ℝ) (1/3)) (l : 3*u α π x < α) : x < q := by
  obtain ⟨s,hs,es,ls,rs⟩ := phase_cross ha (r := α) ha (by unfold disc;ring)
  have g := P.2.2.2.2.2.2.2.2.2
  have qh : q ∈ Ioo (0:ℝ) (1/3) := ⟨P.1.1.trans P.2.1.1,P.2.1.2⟩
  have sq : s < q := by
    rcases lt_trichotomy s q with i|i|i
    · exact i
    · rw [i] at es;linarith
    · linarith [ls _ ⟨qh.1,i⟩]
  rcases lt_trichotomy s x with i|i|i
  · linarith [rs _ ⟨i,h.2⟩]
  · exact i ▸ sq
  · exact i.trans sq
end StarGap



namespace StarGap

variable {α x p q : ℝ}

def peaks (a : ℝ) : ℝ × ℝ := by
  classical
  exact if h : 0 ≤ a then
    ⟨(profile_exists h).choose,(profile_exists h).choose_spec.choose⟩ else (0,0)
def peak (a : ℝ) := (peaks a).1
def valley (a : ℝ) := (peaks a).2
def height (a : ℝ) := gap a (peak a)
def crown (a : ℝ) := gap a (1/3)
lemma prof (ha : 0 ≤ α) : Profile α (peak α) (valley α) := by
  unfold peak valley peaks
  rw [dif_pos ha]
  exact (profile_exists ha).choose_spec.choose_spec

lemma early_open (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/3)) (l : 3*u α π x < α) :
    ∀ᶠ t in 𝓝[Ici 0] α, x < valley t := by
  have v := (par_u ha (domπ h)).const_mul 3
  have t : ContinuousWithinAt (fun t => t - 3*u t π x) (Ici 0) α :=
    continuousWithinAt_id.sub v
  filter_upwards [self_mem_nhdsWithin,t.eventually (eventually_gt_nhds (sub_pos.mpr l))]
    with a pa ya
  exact early_before_valley pa (prof pa) h (sub_pos.mp ya)

lemma peak_cont (ha : 0 ≤ α) : ContinuousWithinAt peak (Ici 0) α := by
  obtain ⟨hp,hq,ep,eq,lp,mp,rq,_,pe,_⟩ := prof ha
  have t := (U_deriv (domπ hp) ha).continuousAt.const_mul 3
  have op : ∀ᶠ y in 𝓝 (peak α), 3*u α π y < α := t.eventually (eventually_lt_nhds pe)
  apply tendsto_order.2
  constructor
  · intro r hr
    have l : ∀ᶠ x in 𝓝[<] (peak α), x < peak α := self_mem_nhdsWithin
    obtain ⟨z,zp,rz,az,g⟩ := (l.and (((eventually_gt_nhds hr).and
      ((eventually_gt_nhds hp.1).and op)).filter_mono nhdsWithin_le_nhds)).exists
    have hz : z ∈ Ioo (0:ℝ) (1/3) := ⟨az,zp.trans hp.2⟩
    have c := par_dg ha hz
    filter_upwards [self_mem_nhdsWithin,early_open ha hz g,
      c.eventually (eventually_gt_nhds (lp z ⟨az,zp⟩))] with b hb vz dz
    obtain ⟨_,_,e,_,_,m,_⟩ := prof hb
    rcases lt_trichotomy z (peak b) with i|i|i
    · exact rz.trans i
    · rw [i] at dz;linarith
    · linarith [m z ⟨i,vz⟩]
  · intro r hr
    obtain ⟨z,pz,zr⟩ := exists_between (lt_min hr hq.1)
    have zq := (lt_min_iff.mp zr).2
    have hz : z ∈ Ioo (0:ℝ) (1/3) := ⟨hp.1.trans pz,zq.trans hq.2⟩
    filter_upwards [self_mem_nhdsWithin,
      (par_dg ha hz).eventually (eventually_lt_nhds (mp z ⟨pz,zq⟩))] with b hb dz
    obtain ⟨_,_,e,_,l,_⟩ := prof hb
    rcases lt_trichotomy (peak b) z with i|i|i
    · exact i.trans (lt_min_iff.mp zr).1
    · rw [← i] at dz;linarith
    · linarith [l z ⟨hz.1,i⟩]

lemma height_cont : ContinuousOn height (Ici 0) := by
  intro a ha
  exact gap_limit (prof ha).1 ha (tendsto_id.mono_left nhdsWithin_le_nhds)
    (peak_cont ha) self_mem_nhdsWithin

lemma crown_eq (a : ℝ) : crown a = 9*π^2-energy a 0 (1/3) := by
  unfold crown gap
  rw [if_neg (lt_irrefl _)]
  ring

lemma crown_cont : ContinuousOn crown (Ici 0) := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  rw [show crown = fun a => 9*π^2-energy a 0 (1/3) from funext crown_eq]
  exact fun a ha => continuousWithinAt_const.sub ((par_freq ha d).pow 2)

lemma left_rise (ha : 0 ≤ α) (P : Profile α p q) :
    StrictMonoOn (gap α) (Ioc 0 p) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro y hy
    exact (left_gap ha ⟨hy.1,hy.2.trans_lt P.1.2⟩).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  exact P.2.2.2.2.1

lemma middle_fall (ha : 0 ≤ α) (P : Profile α p q) :
    StrictAntiOn (gap α) (Icc p q) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro y hy
    exact (left_gap ha ⟨P.1.1.trans_le hy.1,hy.2.trans_lt P.2.1.2⟩).continuousAt.continuousWithinAt
  rw [interior_Icc]
  exact P.2.2.2.2.2.1

lemma peak_bound (ha : 0 ≤ α) (h : x ∈ Ioc (0:ℝ) (valley α)) :
    gap α x ≤ height α := by
  have P := prof ha
  have q := P.2.1.1
  rcases le_total x (peak α) with u|u
  · exact (left_rise ha P).monotoneOn ⟨h.1,u⟩ ⟨P.1.1,le_rfl⟩ u
  · exact (middle_fall ha P).antitoneOn ⟨le_rfl,q.le⟩ ⟨u,h.2⟩ u

lemma height_rises (ha : 0 < α) : ∀ᶠ t in 𝓝[>] α, height α < height t := by
  obtain ⟨hp,hq,e,_,_,_,_,_,g,_⟩ := prof ha.le
  have v := max_height_α ha hp g e
  have hc := (differentiableAt_of_deriv_ne_zero v.ne').hasDerivAt
  have h : Up (fun a => gap a (peak α) - height α) α :=
    ⟨_,v,hc.sub_const (height α)⟩
  have m : 𝓝[>] α ≤ 𝓝[Ici 0] α := nhdsWithin_mono _ (fun _ h => ha.le.trans (le_of_lt h))
  filter_upwards [h.right (sub_self _), (early_open ha.le hp g).filter_mono m,
    self_mem_nhdsWithin] with t ht vt pt
  exact (sub_pos.mp ht).trans_le (peak_bound (ha.trans (show α < t from pt)).le ⟨hp.1,vt.le⟩)

end StarGap



namespace StarGap

variable {α x p q : ℝ}

lemma height_mono_pos : StrictMonoOn height (Ioi 0) := by
  intro a ha b hb ab
  have sub : Icc a b ⊆ Ici (0:ℝ) := fun _ h => (show 0 < a from ha).le.trans h.1
  obtain ⟨x,hx,g⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) (height_cont.mono sub)
  have r : ∀ y ∈ Ico a b, ∃ z ∈ Icc a b, height y < height z := by
    intro y hy
    have u : ∀ᶠ z in 𝓝[>] y, y < z := self_mem_nhdsWithin
    obtain ⟨z,yz,q,t⟩ := (u.and ((height_rises ((show 0 < a from ha).trans_le hy.1)).and
       ((eventually_lt_nhds hy.2).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨z,⟨hy.1.trans yz.le,t.le⟩,q⟩
  have e : x = b := by
    by_contra i
    obtain ⟨z,hz,v⟩ := r x ⟨hx.1,hx.2.lt_of_ne i⟩
    exact not_lt_of_ge (g hz) v
  obtain ⟨z,hz,v⟩ := r a ⟨le_rfl,ab⟩
  rw [← e]
  exact v.trans_le (g hz)

lemma height_mono : MonotoneOn height (Ici 0) := by
  intro a ha b hb ab
  rcases ab.eq_or_lt with e|h
  · rw [e]
  have t := (height_cont a ha).mono (show Ioi a ⊆ Ici (0:ℝ) from
    fun y h => (show 0 ≤ a from ha).trans (show a < y from h).le)
  apply le_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds]
    with y hy yb
  have ya : a < y := hy
  exact (height_mono_pos (lt_of_le_of_lt ha ya) (lt_of_le_of_lt ha h) yb).le

lemma crown_anti : StrictAntiOn crown (Ici 0) := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  apply strictAntiOn_of_deriv_neg (convex_Ici _) crown_cont
  rw [interior_Ici]
  intro a h
  have p : 0 < a := h
  have tp := t_pos d p.le ((freq_spec d p.le).1.pos d)
  have ep : 0 < energy a 0 (1/3) := pow_pos ((freq_spec d p.le).1.pos d) _
  have f := (energy_α p d).const_sub (9*π^2)
  rw [show crown = fun a => 9*π^2-energy a 0 (1/3) from funext crown_eq,f.deriv]
  exact neg_neg_of_pos (by positivity)

lemma at_zero : height 0 < crown 0 := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have i : (1/5:ℝ) ∈ Ioo (0:ℝ) (1/3) := by constructor <;> norm_num
  have f : freq 0 (1/3) 0 = 3*π/2 := by
    apply freq_eq d le_rfl
    · unfold Window b
      constructor
      · positivity
      · refine ⟨?_,?_,?_⟩ <;> linarith [pi_pos]
    · unfold Sec b
      rw [show 3*π/2*(1/3) = π/2 by ring,show 3*π/2*(1-2*(1/3))-0 = π/2 by ring,ct_half]
      simp
  have g : freq 0 (1/5) π = 5*π/2 := by
    apply freq_eq (domπ i) le_rfl
    · unfold Window b
      refine ⟨?_,?_,?_,?_⟩ <;> linarith [pi_pos]
    · unfold Sec b
      rw [show 5*π/2*(1/5) = π/2 by ring,show 5*π/2*(1-2*(1/5))-π = π/2 by ring,ct_half]
      simp
  have h : u 0 π (1/5) = 0 := by
    rw [u,g,U,show 5*π/2*(1/5) = π/2 by ring,ct_half,mul_zero]
  obtain ⟨s,hs,es,ls,rs⟩ := phase_cross (le_refl (0:ℝ)) (r := 0) le_rfl (by unfold disc;ring)
  have e : s = 1/5 := by
    rcases lt_trichotomy s (1/5) with v|v|v
    · linarith [rs _ ⟨v,i.2⟩]
    · exact v
    · linarith [ls _ ⟨i.1,v⟩]
  subst s
  have P := prof (le_refl (0:ℝ))
  have a := P.1
  have n := P.2.2.2.2.2.2.2.2.1
  have ps : peak 0 < 1/5 := by
    rcases lt_trichotomy (peak 0) (1/5) with v|v|v
    · exact v
    · rw [v] at n;linarith
    · linarith [rs _ ⟨v,a.2⟩]
  have mon : StrictMonoOn (energy 0 π) (Icc (peak 0) (1/5)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y hy => (energy_deriv le_rfl (domπ ⟨a.1.trans_le hy.1,hy.2.trans_lt i.2⟩)).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro y hy
    have v := ls y ⟨a.1.trans hy.1,hy.2⟩
    have dy := domπ (x := y) ⟨a.1.trans hy.1,hy.2.trans i.2⟩
    rw [(energy_deriv le_rfl dy).deriv]
    exact speed_pos le_rfl dy (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  have v := mon (left_mem_Icc.mpr ps.le) (right_mem_Icc.mpr ps.le) ps
  unfold energy at v
  rw [g] at v
  rw [height,gap,if_pos a.2,crown_eq,energy,energy,energy,f]
  linarith only [v,sq_nonneg (freq 0 (peak 0) 0),sq_nonneg π]

lemma eventually_larger : ∃ a ∈ Ici (0:ℝ), crown a < height a := by
  have p := (prof (le_refl (0:ℝ))).1
  have i : 0 < height 0 := gap_pos le_rfl ⟨p.1,by linarith [p.2]⟩
  have c : Continuous (fun k : ℝ => 9*π^2-k^2) := by fun_prop
  have t := (c.tendsto (3*π)).eventually
    (eventually_lt_nhds (show 9*π^2-(3*π)^2 < height 0 by linarith))
  have l : ∀ᶠ k in 𝓝[<] (3*π), k < 3*π := self_mem_nhdsWithin
  obtain ⟨k,q,v,r⟩ := (l.and ((t.and (eventually_gt_nhds
    (show 3*π/2 < 3*π by linarith [pi_pos]))).filter_mono nhdsWithin_le_nhds)).exists
  have kp : 0 < k := by linarith [pi_pos]
  let a := -3*k*ct (k*(1/3))
  have u := ct_anti (show 0 < π/2 by positivity)
    (show k*(1/3) < π by linarith) (show π/2 < k*(1/3) by linarith)
  rw [ct_half] at u
  have ap : 0 ≤ a := (mul_pos_of_neg_of_neg (show -3*k < 0 by nlinarith) u).le
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have f : freq a (1/3) 0 = k := by
    apply freq_eq d ap
    · unfold Window b
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · unfold Sec a
      rw [show b (1/3) = 1/3 by unfold b;norm_num,sub_zero]
      field_simp
      ring
  refine ⟨a,ap,lt_of_lt_of_le ?_ (height_mono (show (0:ℝ) ≤ 0 from le_rfl) ap ap)⟩
  rw [crown_eq,energy,f]
  exact v

def advantage (a : ℝ) := height a - crown a
theorem exchange : ∃! a, 0 < a ∧ height a = crown a := by
  have con : ContinuousOn advantage (Ici 0) := height_cont.sub crown_cont
  have m : StrictMonoOn advantage (Ici 0) := by
    intro a ha b hb ab
    unfold advantage
    linarith [height_mono ha hb ab.le,crown_anti ha hb ab]
  obtain ⟨b,hb,e⟩ := eventually_larger
  have p : 0 ≤ b := hb
  obtain ⟨a,h,v⟩ := intermediate_value_Ioo p (con.mono (Icc_subset_Ici_self))
    (show (0:ℝ) ∈ Ioo (advantage 0) (advantage b) from ⟨sub_neg.mpr at_zero,sub_pos.mpr e⟩)
  exact ⟨a,⟨h.1,sub_eq_zero.mp v⟩,fun y hy =>
    m.injOn hy.1.le h.1.le ((sub_eq_zero.mpr hy.2).trans v.symm)⟩
end StarGap


namespace StarGap

/-- On each arm the coordinate starts at the junction. -/
def Arm (E L c d : ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, f 0 = c ∧ g 0 = d ∧ f L = 0 ∧
    ∀ s ∈ Icc 0 L, HasDerivAt f (g s) s ∧ HasDerivAt g (-E*f s) s

def Mode (α x E c d e f : ℝ) : Prop :=
  Arm E x c d ∧ Arm E x c e ∧ Arm E (b x) c f ∧ d+e+f = α*c

/-- A nonzero solution is specified by nonzero junction Cauchy data. -/
def Eigen (α x E : ℝ) : Prop :=
  ∃ c d e f, Mode α x E c d e f ∧ ¬(c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)

variable {E L c d α x k : ℝ}

lemma constant_on {f : ℝ → ℝ} (g : ∀ s ∈ Icc 0 L, HasDerivAt f 0 s)
    {s : ℝ} (h : s ∈ Icc 0 L) : f s = f 0 := by
  have v : ContinuousOn f (Icc 0 L) := fun y hy => (g y hy).continuousAt.continuousWithinAt
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L) (f' := fun _ => 0) v
    (fun y hy => (g y (interior_subset hy)).hasDerivWithinAt) (fun _ _ => le_rfl)
  have n := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) (f' := fun _ => 0) v
    (fun y hy => (g y (interior_subset hy)).hasDerivWithinAt) (fun _ _ => le_rfl)
  have z := left_mem_Icc.mpr (h.1.trans h.2)
  exact le_antisymm (n z h h.1) (m z h h.1)

lemma arm_nonpositive (a : Arm E L c d) (p : 0 < L) (h : E ≤ 0) :
    c*d ≤ 0 ∧ (c*d = 0 → c = 0 ∧ d = 0) := by
  obtain ⟨f,g,u,v,w,i⟩ := a
  have j : ∀ s ∈ Icc 0 L, HasDerivAt (fun t => f t*g t) (g s*g s+f s*(-E*f s)) s :=
    fun s hs => (i s hs).1.mul (i s hs).2
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L)
    (f' := fun s => g s*g s+f s*(-E*f s))
    (show ContinuousOn (fun t => f t*g t) (Icc 0 L) from
      fun y hy => (j y hy).continuousAt.continuousWithinAt)
    (fun y hy => (j y (interior_subset hy)).hasDerivWithinAt)
    (fun y _ => by dsimp only; linarith only [sq_nonneg (g y),mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (f y))])
  have x0 := left_mem_Icc.mpr p.le
  have x1 := right_mem_Icc.mpr p.le
  have n := m x0 x1 p.le
  simp only [u,v,w,zero_mul] at n
  refine ⟨n,fun eq => ?_⟩
  have z : ∀ s ∈ Icc 0 L, f s*g s = 0 := by
    intro s hs
    have l := m x0 hs hs.1
    have r := m hs x1 hs.2
    simp only [u,v,w,eq,zero_mul] at l r
    exact le_antisymm r l
  have q : ∀ s ∈ Icc 0 L, HasDerivAt (fun t => f t*f t) 0 s := by
    intro s hs
    convert (i s hs).1.mul (i s hs).1 using 1
    linarith [z s hs]
  have ce : c = 0 := by
    have hh := constant_on q x1
    simp only [w,u] at hh
    nlinarith
  refine ⟨ce,?_⟩
  apply Classical.byContradiction
  intro nd
  have a : Up (fun t => f t*g t) 0 :=
    ⟨_,by rw [u,v,ce]; nlinarith [sq_pos_of_ne_zero nd],j 0 x0⟩
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,h1,h2,h3⟩ := (b.and ((a.right (z 0 x0)).and
    ((eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds))).exists
  linarith [z t ⟨h1.le,h3.le⟩]

lemma eigen_pos (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2)) (v : Eigen α x E) : 0 < E := by
  obtain ⟨c,d,e,f,⟨a,b,g,u⟩,n⟩ := v
  by_contra! i
  obtain ⟨p,p'⟩ := arm_nonpositive a h.1 i
  obtain ⟨q,q'⟩ := arm_nonpositive b h.1 i
  obtain ⟨r,r'⟩ := arm_nonpositive g (dom0 h).2.1 i
  have s := congrArg (fun y => c*y) u
  dsimp only at s
  have t := mul_nonneg ha (sq_nonneg c)
  exact n ⟨(p' (by linarith)).1,(p' (by linarith)).2,(q' (by linarith)).2,(r' (by linarith)).2⟩

def EndEq (k L c d : ℝ) := k*c*cos (k*L)+d*sin (k*L) = 0

lemma arm_iff (p : 0 < L) (kp : 0 < k) :
    Arm (k^2) L c d ↔ EndEq k L c d := by
  constructor
  · rintro ⟨f,g,u,v,w,i⟩
    have z : ∀ s ∈ Icc 0 L, HasDerivAt
        (fun y => k*f y*cos (k*(L-y))+g y*sin (k*(L-y))) 0 s := by
      intro s hs
      have b := ((hasDerivAt_id' s).const_sub L).const_mul k
      convert (((i s hs).1.const_mul k).mul b.cos).add ((i s hs).2.mul b.sin) using 1
      ring
    have e := constant_on z (right_mem_Icc.mpr p.le)
    simp only [w,u,v,sub_self,sub_zero,mul_zero,zero_mul,sin_zero,add_zero] at e
    exact e.symm
  · intro e
    refine ⟨fun t => c*cos (k*t)+(d/k)*sin (k*t),
      fun t => -c*k*sin (k*t)+d*cos (k*t),by simp,by simp,?_,?_⟩
    · unfold EndEq at e
      field_simp
      linarith
    · intro t ht
      have b := (hasDerivAt_id' t).const_mul k
      constructor
      · convert (b.cos.const_mul c).add (b.sin.const_mul (d/k)) using 1
        field_simp
        ring
      · convert (b.sin.const_mul (-c*k)).add (b.cos.const_mul d) using 1
        field_simp
        ring

end StarGap




namespace StarGap

variable {α x k c d e f j : ℝ}

lemma end_ct {L : ℝ} (p : sin (k*L) ≠ 0) :
    EndEq k L c d ↔ d = -(k*c)*ct (k*L) := by
  unfold EndEq ct
  rw [← mul_div_assoc,eq_div_iff p]
  constructor <;> intro h <;> linarith

lemma mode_window (h : x ∈ Ioo (0:ℝ) (1/2)) (w : Window x j k)
    (j0 : j = 0 ∨ j = π) (p : 0 < k) :
    Mode α x (k^2) c d e f ↔
      d = -(k*c)*ct (k*x) ∧ e = -(k*c)*ct (k*x) ∧
      f = -(k*c)*ct (k*b x-j) ∧ d+e+f = α*c := by
  have s := (sin_pos_of_pos_of_lt_pi w.1 w.2.1).ne'
  have u := (sin_pos_of_pos_of_lt_pi w.2.2.1 w.2.2.2).ne'
  have v : sin (k*b x) ≠ 0 := by
    rcases j0 with rfl|rfl
    · simpa using u
    · simpa [sin_sub_pi] using u
  have eq : ct (k*b x-j) = ct (k*b x) := by
    rcases j0 with rfl|rfl
    · simp
    · simp [ct,cos_sub_pi,sin_sub_pi]
  rw [Mode,arm_iff h.1 p,arm_iff h.1 p,arm_iff (dom0 h).2.1 p,end_ct s,end_ct s,end_ct v,eq]

lemma eigen_window (h : x ∈ Ioo (0:ℝ) (1/2)) (w : Window x j k)
    (j0 : j = 0 ∨ j = π) (p : 0 < k) :
    Eigen α x (k^2) ↔ Sec α x j k = 0 := by
  constructor
  · rintro ⟨c,d,e,f,m,n⟩
    obtain ⟨rfl,rfl,rfl,s⟩ := (mode_window h w j0 p).mp m
    have v : c ≠ 0 := by intro z;apply n;simp [z]
    unfold Sec
    field_simp
    apply mul_left_cancel₀ v
    linarith
  · intro u
    refine ⟨1,-(k*1)*ct (k*x),-(k*1)*ct (k*x),-(k*1)*ct (k*b x-j),
      (mode_window h w j0 p).mpr ⟨rfl,rfl,rfl,?_⟩,by simp⟩
    unfold Sec at u
    field_simp at u
    linarith

lemma single_pole (h : x ∈ Ioo (0:ℝ) (1/2)) (p : 0 < k)
    (a : k*x < π) (l : k*b x = π) : ¬ Eigen α x (k^2) := by
  rintro ⟨c,d,e,f,⟨u,v,w,r⟩,g⟩
  have q := (arm_iff (dom0 h).2.1 p).mp w
  rw [EndEq,l,cos_pi,sin_pi] at q
  have z : c = 0 := by apply mul_left_cancel₀ p.ne'; linarith
  have i := (sin_pos_of_pos_of_lt_pi (mul_pos p h.1) a).ne'
  have du := (end_ct i).mp ((arm_iff h.1 p).mp u)
  have dv := (end_ct i).mp ((arm_iff h.1 p).mp v)
  simp only [z,mul_zero,neg_zero,zero_mul] at du dv r
  exact g ⟨z,du,dv,by linarith⟩

def first (α x : ℝ) := energy α 0 x
def second (α x : ℝ) := if x < 1/3 then energy α π x else (π/x)^2

lemma first_mem (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2)) : Eigen α x (first α x) := by
  obtain ⟨w,s⟩ := freq_spec (dom0 h) ha
  exact (eigen_window h w (.inl rfl) (w.pos (dom0 h))).mpr s

lemma second_mem (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2)) : Eigen α x (second α x) := by
  unfold second
  split
  next i =>
    have d := domπ ⟨h.1,i⟩
    obtain ⟨w,s⟩ := freq_spec d ha
    exact (eigen_window h w (.inr rfl) (w.pos d)).mpr s
  next =>
    have p := div_pos pi_pos h.1
    refine ⟨0,1,-1,0,?_,by simp⟩
    rw [Mode,arm_iff h.1 p,arm_iff h.1 p,arm_iff (dom0 h).2.1 p]
    simp [EndEq,div_mul_cancel₀ _ h.1.ne']

lemma below_second (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2))
    {E : ℝ} (m : Eigen α x E) (l : E < second α x) : E = first α x := by
  have e := eigen_pos ha h m
  let k := √E
  have p : 0 < k := sqrt_pos.mpr e
  have i : k^2 = E := sq_sqrt e.le
  rw [← i] at m l ⊢
  have g : k*x < π ∧ k*b x ≤ π := by
    unfold second at l
    split at l
    next hx =>
      have d := domπ ⟨h.1,hx⟩
      have w := (freq_spec d ha).1
      have r : k < freq α x π := by unfold energy at l; nlinarith [w.pos d]
      have v := (mul_lt_mul_of_pos_right r h.1).trans w.2.1
      refine ⟨v,le_of_not_gt ?_⟩
      intro j
      have q : Window x π k := ⟨mul_pos p h.1,v,sub_pos.mpr j,
        by linarith [w.2.2.2,mul_lt_mul_of_pos_right r d.2.1]⟩
      have y := (eigen_window h q (.inr rfl) p).mp m
      exact ne_of_lt r (freq_eq d ha q y).symm
    next hx =>
      have r : k < π/x := by nlinarith [div_pos pi_pos h.1]
      have v := (lt_div_iff₀ h.1).mp r
      exact ⟨v,(mul_le_mul_of_nonneg_left (show b x ≤ x by unfold b;linarith) p.le).trans v.le⟩
  have q := g.2.lt_of_ne (fun z => single_pole h p g.1 z m)
  have d := dom0 h
  have v := mul_pos p d.2.1
  have w : Window x 0 k := ⟨mul_pos p h.1,g.1,by linarith,by linarith⟩
  have s := (eigen_window h w (.inl rfl) p).mp m
  rw [first,energy,freq_eq d ha w s]

lemma ground_simple {l : ℝ} (ha : 0 ≤ α) (h : x ∈ Ioo (0:ℝ) (1/2))
    (m : Mode α x (first α x) c d e f) (n : Mode α x (first α x) c k j l) :
    d = k ∧ e = j ∧ f = l := by
  have w := (freq_spec (dom0 h) ha).1
  have v := w.pos (dom0 h)
  obtain ⟨u,t,i,_⟩ := (mode_window h w (.inl rfl) v).mp m
  obtain ⟨r,s,g,_⟩ := (mode_window h w (.inl rfl) v).mp n
  exact ⟨u.trans r.symm,t.trans s.symm,i.trans g.symm⟩
end StarGap


