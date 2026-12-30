import Theorems
noncomputable section
open Real Set Filter Topology
namespace StarGap

variable {α x j : ℝ}

lemma continuous_center (ha : 0 ≤ α) : ContinuousAt (gap α) (1/3) := by
  have p : 0 < (1/3:ℝ) := by norm_num
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have e := (energy_deriv ha d).continuousAt
  apply ContinuousAt.sub _ e
  change ContinuousAt (second α) (1/3)
  rw [ContinuousAt,← nhdsLT_sup_nhdsGE,tendsto_sup]
  have c : second α (1/3) = (3*π)^2 := by
    rw [second,if_neg (lt_irrefl _)]
    ring
  constructor
  · rw [c]
    apply ((center ha).pow 2).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_pos (show y < 1/3 from hy) : second α y = energy α π y).symm
  · have t : ContinuousAt (fun y => (π/y)^2) (1/3:ℝ) := by fun_prop (disch := exact p.ne')
    apply ContinuousWithinAt.congr t.continuousWithinAt
    · intro y hy
      exact if_neg (not_lt_of_ge (show 1/3 ≤ y from hy))
    · exact if_neg (lt_irrefl _)

lemma right_limit (ha : 0 ≤ α) : Tendsto (gap α) (𝓝[<] (1/2:ℝ)) (𝓝 0) := by
  let L := 𝓝[<] (1/2:ℝ)
  have t : Tendsto (fun x : ℝ => x) L (𝓝 (1/2:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have near : ∀ᶠ x in L, x ∈ Ioo (1/3:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin,t.eventually (eventually_gt_nhds
      (show (1/3:ℝ) < 1/2 by norm_num))] with y hy h
    exact ⟨h,hy⟩
  have p : 0 < (1/2:ℝ) := by norm_num
  have v : Tendsto (fun y => π/y) L (𝓝 (2*π)) := by
    rw [show 2*π = π/(1/2) by ring]
    exact tendsto_const_nhds.div t p.ne'
  have tb : Tendsto b L (𝓝 0) := by
    have g : Tendsto b L (𝓝 (1-2*(1/2))) := tendsto_const_nhds.sub (tendsto_const_nhds.mul t)
    norm_num at g
    exact g
  have u := v.mul tb
  rw [mul_zero] at u
  have a : Tendsto (fun y => freq α y 0*y) L (𝓝 π) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      obtain ⟨z,hz,h'⟩ := exists_between (max_lt hr pi_pos)
      obtain ⟨w,wp,wq,e⟩ := ct_surj (-2*ct z)
      filter_upwards [near,u.eventually (eventually_lt_nhds wp)] with y hy i
      have yp : 0 < y := by linarith [hy.1]
      have d := dom0 ⟨yp,hy.2⟩
      obtain ⟨q,s⟩ := freq_spec d ha
      have j := mul_lt_mul_of_pos_right ((lt_div_iff₀ yp).mpr q.2.1) d.2.1
      have l := ct_anti q.2.2.1 wq (show freq α y 0*b y-0 < w by linarith)
      have c : ct (freq α y 0*y) < ct z := by
        unfold Sec at s
        linarith [div_nonneg ha (q.pos d).le]
      rcases le_or_gt (freq α y 0*y) r with h|h
      · linarith [ct_anti q.1 h' (h.trans_lt (max_lt_iff.mp hz).1)]
      · exact h
    · intro r hr
      filter_upwards [near] with y hy
      have d := dom0 (x := y) ⟨by linarith [hy.1],hy.2⟩
      exact (freq_spec d ha).1.2.1.trans hr
  have k := a.div t p.ne'
  have h : Tendsto (fun y => freq α y 0) L (𝓝 (2*π)) := by
    rw [show 2*π = π/(1/2) by ring]
    apply k.congr'
    filter_upwards [near] with y hy
    exact mul_div_cancel_right₀ _ (ne_of_gt (by linarith [hy.1] : 0 < y))
  have j := (v.pow 2).sub (h.pow 2)
  rw [sub_self] at j
  apply j.congr'
  filter_upwards [near] with y hy
  exact (show gap α y = (π/y)^2-freq α y 0^2 by rw [gap,if_neg (not_lt_of_ge hy.1.le),energy]).symm

lemma small_freq (ha : 0 ≤ α) (j0 : j = 0 ∨ j = π) :
    Tendsto (fun y => freq α y j) (𝓝[>] (0:ℝ)) (𝓝 (π+j)) := by
  let L := 𝓝[>] (0:ℝ)
  have t : Tendsto (fun y : ℝ => y) L (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have tb : Tendsto b L (𝓝 1) := by
    have v : Tendsto b L (𝓝 (1-2*0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul t)
    norm_num at v
    exact v
  have near : ∀ᶠ y in L, Domain y j := by
    filter_upwards [self_mem_nhdsWithin,t.eventually (eventually_lt_nhds
      (show (0:ℝ) < 1/3 by norm_num))] with y hy h
    rcases j0 with rfl|rfl
    · exact left_dom ⟨hy,h⟩
    · exact domπ ⟨hy,h⟩
  have v : Tendsto (fun y => (π+j)/b y*y) L (𝓝 0) := by
    have g := ((tendsto_const_nhds (x := π+j)).div tb one_ne_zero).mul t
    rw [mul_zero] at g
    exact g
  have u : Tendsto (fun y => freq α y j*b y-j) L (𝓝 π) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      obtain ⟨z,hz,h'⟩ := exists_between (max_lt hr pi_pos)
      obtain ⟨w,wp,wq,e⟩ := ct_surj (-ct z/2)
      filter_upwards [near,v.eventually (eventually_lt_nhds wp)] with y d i
      obtain ⟨q,s⟩ := freq_spec d ha
      have j' := mul_lt_mul_of_pos_right ((lt_div_iff₀ d.2.1).mpr
        (show freq α y j*b y < π+j by linarith [q.2.2.2])) d.1
      have l := ct_anti q.1 wq (j'.trans i)
      have c : ct (freq α y j*b y-j) < ct z := by
        unfold Sec at s
        linarith [div_nonneg ha (q.pos d).le]
      rcases le_or_gt (freq α y j*b y-j) r with h|h
      · linarith [ct_anti q.2.2.1 h' (h.trans_lt (max_lt_iff.mp hz).1)]
      · exact h
    · intro r hr
      filter_upwards [near] with y d
      exact (freq_spec d ha).1.2.2.2.trans hr
  have m := (u.add (tendsto_const_nhds (x := j))).div tb one_ne_zero
  rw [div_one] at m
  apply m.congr'
  filter_upwards [near] with y d
  simp only [Pi.div_apply,sub_add_cancel,mul_div_cancel_right₀ _ d.2.1.ne']

lemma left_limit (ha : 0 ≤ α) : Tendsto (gap α) (𝓝[>] (0:ℝ)) (𝓝 (3*π^2)) := by
  have i := ((small_freq ha (j := π) (.inr rfl)).pow 2).sub ((small_freq ha (j := 0) (.inl rfl)).pow 2)
  rw [show (π+π)^2-(π+0)^2=3*π^2 by ring] at i
  apply i.congr'
  filter_upwards [(eventually_lt_nhds (show (0:ℝ) < 1/3 by norm_num)).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with y hy
  simp only [gap,if_pos hy,energy]
end StarGap


namespace StarGap

variable {α x a : ℝ}

def valid := Ioo (0:ℝ) (1/2)
def MaxAt (α x : ℝ) := x ∈ valid ∧ ∀ y ∈ valid, gap α y ≤ gap α x

lemma last_rise (ha : 0 ≤ α) :
    StrictMonoOn (gap α) (Icc (valley α) (1/3)) := by
  obtain ⟨p,q,_,_,_,_,r,_⟩ := prof ha
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro y h
    rcases h.2.eq_or_lt with e|i
    · rw [e]; exact (continuous_center ha).continuousWithinAt
    · exact (left_gap ha ⟨(p.1.trans q.1).trans_le h.1,i⟩).continuousAt.continuousWithinAt
  rw [interior_Icc]
  exact r

lemma last_fall (ha : 0 ≤ α) : StrictAntiOn (gap α) (Ico (1/3:ℝ) (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
  · intro y h
    rcases h.1.eq_or_lt with e|i
    · rw [← e]; exact (continuous_center ha).continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (right_gap ha ⟨i,h.2⟩).ne).continuousAt.continuousWithinAt
  rw [interior_Ico]
  exact fun _ h => right_gap ha h

lemma center_valid : (1/3:ℝ) ∈ valid := by constructor <;> norm_num
lemma peak_valid (ha : 0 ≤ α) : peak α ∈ valid :=
  ⟨(prof ha).1.1,(prof ha).1.2.trans center_valid.2⟩

lemma at_most (ha : 0 ≤ α) (h : x ∈ valid) :
    x = peak α ∨ x = 1/3 ∨ gap α x < height α ∨ gap α x < crown α := by
  have P := prof ha
  have p := P.1
  have q := P.2.1
  rcases lt_trichotomy x (peak α) with i|i|i
  · exact .inr (.inr (.inl (left_rise ha P ⟨h.1,i.le⟩ ⟨p.1,le_rfl⟩ i)))
  · exact .inl i
  right
  rcases le_or_gt x (valley α) with j|j
  · exact .inr (.inl (middle_fall ha P ⟨le_rfl,q.1.le⟩ ⟨i.le,j⟩ i))
  rcases lt_trichotomy x (1/3) with k|k|k
  · exact .inr (.inr (last_rise ha ⟨j.le,k.le⟩ ⟨q.2.le,le_rfl⟩ k))
  · exact .inl k
  · exact .inr (.inr (last_fall ha ⟨le_rfl,center_valid.2⟩ ⟨k.le,h.2⟩ k))

lemma max_height (ha : 0 ≤ α) :
    MaxAt α x ↔ (x = peak α ∧ crown α ≤ height α) ∨ (x = 1/3 ∧ height α ≤ crown α) := by
  constructor
  · rintro ⟨h,g⟩
    have p : height α ≤ gap α x := g _ (peak_valid ha)
    have q : crown α ≤ gap α x := g _ center_valid
    rcases at_most ha h with i|i|i|i
    · rw [i] at q; exact .inl ⟨i,q⟩
    · rw [i] at p; exact .inr ⟨i,p⟩
    · exact (not_lt_of_ge p i).elim
    · exact (not_lt_of_ge q i).elim
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · refine ⟨peak_valid ha,fun y hy => ?_⟩
      rcases at_most ha hy with i|i|i|i
      · rw [i]
      · rw [i];exact h
      · exact i.le
      · exact i.le.trans h
    · refine ⟨center_valid,fun y hy => ?_⟩
      rcases at_most ha hy with i|i|i|i
      · rw [i];exact h
      · rw [i]
      · exact i.le.trans h
      · exact i.le

lemma maximum_rule (ha : 0 ≤ α) (p : 0 < a) (eq : height a = crown a) :
    MaxAt α x ↔ (x = peak α ∧ a ≤ α) ∨ (x = 1/3 ∧ α ≤ a) := by
  rw [max_height ha]
  rcases lt_trichotomy α a with i|i|i
  · have v : height α < crown α :=
      calc
        _ ≤ height a := height_mono ha p.le i.le
        _ = crown a := eq
        _ < _ := crown_anti ha p.le i
    simp only [not_le_of_gt v,v.le,not_le_of_gt i,i.le]
  · subst α;simp only [eq,le_refl]
  · have v : crown α < height α :=
      calc
        _ < crown a := crown_anti p.le ha i
        _ = height a := eq.symm
        _ ≤ _ := height_mono p.le ha i.le
    simp only [not_le_of_gt v,v.le,not_le_of_gt i,i.le]

lemma infimum_rule (ha : 0 ≤ α) :
    (∀ x ∈ valid, 0 < gap α x) ∧ ∀ ε : ℝ, 0 < ε → ∃ x ∈ valid, gap α x < ε := by
  refine ⟨fun _ h => gap_pos ha h,fun ε ep => ?_⟩
  have v : ∀ᶠ y in 𝓝[<] (1/2:ℝ), y < 1/2 := self_mem_nhdsWithin
  obtain ⟨y,h,t,g⟩ := (v.and (((eventually_gt_nhds (show (0:ℝ) < 1/2 by norm_num)).filter_mono
    nhdsWithin_le_nhds).and ((right_limit ha).eventually (eventually_lt_nhds ep)))).exists
  exact ⟨y,⟨t,h⟩,g⟩

lemma nondegenerate (ha : 0 ≤ α) :
    deriv (deriv (gap α)) (peak α) < 0 ∧ 0 < deriv (deriv (gap α)) (valley α) := by
  obtain ⟨p,q,e,f,_,_,_,_,l,r⟩ := prof ha
  have v : valley α ∈ Ioo (0:ℝ) (1/3) := ⟨p.1.trans q.1,q.2⟩
  have g : 0 < disc α (u α π (peak α)) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h : 0 < disc α (u α π (valley α)) := mul_pos (by linarith) (by linarith)
  have a := first_speed ha p
  have b := first_speed ha v
  have c : 0 < energy α π (peak α) := pow_pos ((freq_spec (domπ p) ha).1.pos (domπ p)) _
  have d : 0 < energy α π (valley α) := pow_pos ((freq_spec (domπ v) ha).1.pos (domπ v)) _
  rw [(stationary_slope ha p g e).deriv,(stationary_slope ha v h f).deriv]
  exact ⟨mul_neg_of_pos_of_neg (by positivity) (peak_sign ha p l e),
    mul_pos (by positivity) (valley_sign ha v r f)⟩
end StarGap


namespace StarGap

def OrderedPair (a x l₁ l₂ : ℝ) : Prop :=
  Eigen a x l₁ ∧ Eigen a x l₂ ∧ l₁ < l₂ ∧
  (∀ E, Eigen a x E → E < l₂ → E = l₁) ∧
  (∀ c d e f u v w, Mode a x l₁ c d e f → Mode a x l₁ c u v w →
    d = u ∧ e = v ∧ f = w)

/-- The abstract pair specification also pins down the numerical gap. -/
lemma pair_spec {a x : ℝ} (ha : 0 ≤ a) (hx : x ∈ valid) :
    OrderedPair a x (first a x) (second a x) ∧ gap a x = second a x - first a x :=
  ⟨⟨first_mem ha hx,second_mem ha hx,sub_pos.mp (gap_pos ha hx),
    fun _ => below_second ha hx,fun _ _ _ _ _ _ _ => ground_simple ha hx⟩,rfl⟩

lemma gap_unique {a x l m : ℝ} (ha : 0 ≤ a) (hx : x ∈ valid)
    (q : OrderedPair a x l m) : gap a x = m-l := by
  obtain ⟨⟨u,v,h,f,_⟩,e⟩ := pair_spec ha hx
  obtain ⟨u',v',h',f',_⟩ := q
  rcases lt_trichotomy m (second a x) with i|i|i
  · linarith [f m v' i,f l u' (h'.trans i)]
  · rw [i] at h' ⊢
    rw [f l u' h',e]
  · linarith [f' (second a x) v i,f' (first a x) u (h.trans i)]

def Shape (a : ℝ) : Prop :=
  Profile a (peak a) (valley a) ∧
  StrictMonoOn (gap a) (Ioc 0 (peak a)) ∧
  StrictAntiOn (gap a) (Icc (peak a) (valley a)) ∧
  StrictMonoOn (gap a) (Icc (valley a) (1/3)) ∧
  StrictAntiOn (gap a) (Ico (1/3) (1/2)) ∧
  deriv (deriv (gap a)) (peak a) < 0 ∧
  0 < deriv (deriv (gap a)) (valley a)

theorem star_gap :
    (∀ a ≥ (0:ℝ), ∀ x ∈ valid, OrderedPair a x (first a x) (second a x) ∧
      ∀ l m, OrderedPair a x l m → gap a x = m-l) ∧
    (∀ a ≥ (0:ℝ), Shape a ∧
      Tendsto (gap a) (𝓝[>] (0:ℝ)) (𝓝 (3*π^2)) ∧
      Tendsto (gap a) (𝓝[<] (1/2:ℝ)) (𝓝 0) ∧
      (∀ x ∈ valid, 0 < gap a x) ∧ (∀ ε : ℝ, 0 < ε → ∃ x ∈ valid, gap a x < ε)) ∧
    (∃! t : ℝ, 0 < t ∧ height t = crown t ∧
      ∀ a ≥ (0:ℝ), ∀ x, MaxAt a x ↔ (x = peak a ∧ t ≤ a) ∨ (x = 1/3 ∧ a ≤ t)) := by
  refine ⟨fun a ha x hx => ⟨(pair_spec ha hx).1,fun _ _ => gap_unique ha hx⟩,?_,?_⟩
  · intro a ha
    exact ⟨⟨prof ha,left_rise ha (prof ha),middle_fall ha (prof ha),
      last_rise ha,last_fall ha,nondegenerate ha⟩,left_limit ha,right_limit ha,infimum_rule ha⟩
  · obtain ⟨t,⟨ht,e⟩,uniq⟩ := exchange
    exact ⟨t,⟨ht,e,fun _ ha _ => maximum_rule ha ht e⟩,fun _ h => uniq _ ⟨h.1,h.2.1⟩⟩
#print axioms star_gap
end StarGap


namespace StarGap

variable {α : ℝ}

lemma corner_right (ha : 0 ≤ α) :
    HasDerivWithinAt (gap α) (-54*π^2) (Ici (1/3)) (1/3) := by
  have d := dom0 (x := 1/3) (by constructor <;> norm_num)
  have p : 0 < (1/3:ℝ) := by norm_num
  have h : HasDerivAt (fun y => (π/y)^2) (-54*π^2) (1/3:ℝ) := by
    convert ((hasDerivAt_const (1/3:ℝ) π).div (hasDerivAt_id' _) p.ne').pow 2 using 1
    norm_num
    ring
  have v := h.sub (energy_deriv ha d)
  rw [zero_center ha,sub_zero] at v
  apply v.hasDerivWithinAt.congr
  · intro y hy
    rw [gap,if_neg (not_lt_of_ge (show 1/3 ≤ y from hy))]
  · rw [gap,if_neg (lt_irrefl _)]

theorem corner (ha : 0 ≤ α) : ¬DifferentiableAt ℝ (gap α) (1/3) := by
  intro h
  have eq := (uniqueDiffOn_Ici (1/3:ℝ) _ Set.left_mem_Ici).eq_deriv _
    h.hasDerivAt.hasDerivWithinAt (corner_right ha)
  have i : Up (fun x => gap α (1/3)-gap α x) (1/3) := by
    exact ⟨_,neg_pos.mpr (by rw [eq];exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)),
      h.hasDerivAt.const_sub _⟩
  have q := (prof ha).2.1.2
  have e : ∀ᶠ x in 𝓝[<] (1/3:ℝ), x < 1/3 := self_mem_nhdsWithin
  obtain ⟨y,l,r,g⟩ := (e.and (((eventually_gt_nhds q).filter_mono nhdsWithin_le_nhds).and
    (i.left (sub_self _)))).exists
  have v := last_rise ha ⟨r.le,l.le⟩ ⟨q.le,le_rfl⟩ l
  linarith

#print axioms corner
end StarGap




