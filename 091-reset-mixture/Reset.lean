import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Series
noncomputable section
open Filter Set Topology
namespace Reset
variable {c a q t Q x : ℝ}


/-- Global minimization over nonnegative rates, including the endpoint. -/
def Opt (c q t : ℝ) := 0 ≤ t ∧ IsMinOn (f c q) (Ici 0) t

@[simp] theorem fzero (c q : ℝ) : f c q 0 = (c-q)/2 := by simp [f,num,den]

theorem ident (hq : 0 ≤ q) (ht : 0 ≤ t) (c : ℝ) :
    (f c q t - f c q 0)*den q t = t*H c q t := by
  rw [← gapEq hq ht,gap,fzero,num,den,H]
  have hb : S (B q) t = 2*q*S W t := by
    unfold S B
    simp_rw [mul_assoc]
    rw [tsum_mul_left,tsum_mul_left]
  change _ = t * S (fun n => A c q n - q*(c-q)*W n) t
  rw [Ssub (eA c q) eW,hb]
  ring

theorem better (hq : 0 ≤ q) (ht : 0 < t) :
    f c q t < f c q 0 ↔ H c q t < 0 := by
  rw [← sub_neg, ← negProd (denP hq ht.le), ident hq ht.le, mul_comm t, negProd ht]

theorem worse (hq : 0 ≤ q) (ht : 0 < t) (h : 0 < H c q t) :
    f c q 0 < f c q t := by
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (denP hq ht.le).le
  rw [ident hq ht.le]
  exact mul_pos ht h

theorem optZero (hq : 0 ≤ q) (h : ∀ t, 0 < t → 0 ≤ H c q t) : Opt c q 0 := by
  refine ⟨le_rfl,?_⟩
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with e|p
  · subst t; exact le_refl (f c q 0)
  · exact not_lt.mp fun l => not_lt_of_ge (h t p) ((better hq p).mp l)

theorem onlyZero (hq : 0 ≤ q) (h : ∀ t, 0 < t → 0 < H c q t) :
    ∀ t, Opt c q t ↔ t = 0 := by
  intro t
  constructor
  · rintro ⟨ht,hm⟩
    exact (ht.eq_or_lt.resolve_right fun p => not_le_of_gt (worse hq p (h t p))
      (hm (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)))).symm
  · rintro rfl
    exact optZero hq fun t p => (h t p).le

theorem optExists (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1) : ∃ t, Opt c q t := by
  obtain ⟨T,hT,hb⟩ := bound hc
  have hn : Continuous (num c q) :=
    continuous_const.add (continuous_id.mul (eA c q).cont)
  have hd : Continuous (den q) :=
    continuous_const.add (continuous_id.mul (eB q).cont)
  have hf : ContinuousOn (f c q) (Icc 0 T) :=
    hn.continuousOn.div hd.continuousOn fun t ht => (denP hq.1 ht.1).ne'
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hf
  refine ⟨t,ht.1,?_⟩
  intro x hx
  by_cases h : x ≤ T
  · exact hm ⟨hx,h⟩
  · exact (hm (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)).trans
      (worse hq.1 (hT.trans (not_le.mp h)) (hb x (not_le.mp h).le q hq)).le

theorem optUnique (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1) (ht : 0 < t) (hx : 0 < x)
    (mt : Opt c q t) (mx : Opt c q x) : t = x :=
  unique hc hq ht hx (mt.2.isLocalMin (Ici_mem_nhds ht)) (mx.2.isLocalMin (Ici_mem_nhds hx))

theorem optAbove (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1) (h : ∃ y, 0 < y ∧ H c q y < 0) :
    ∃ x, 0 < x ∧ ∀ t, Opt c q t ↔ t = x := by
  obtain ⟨y,hy,hn⟩ := h
  have pos : ∀ t, Opt c q t → 0 < t := by
    intro t ht
    exact ht.1.lt_of_ne (by
      intro e
      subst t
      exact not_le_of_gt ((better hq.1 hy).mpr hn) (ht.2 hy.le))
  obtain ⟨x,hx⟩ := optExists hc hq
  exact ⟨x,pos x hx,fun t => ⟨fun ht => optUnique hc hq (pos t ht) (pos x hx) ht hx,
    fun e => e.symm ▸ hx⟩⟩

theorem contactOpt (hq : 0 ≤ Q) (h : Contact c Q) (ht : 0 < t) :
    Opt c Q t ↔ H c Q t = 0 := by
  have h0 := optZero hq (fun y hy => h.1 y hy.le)
  constructor
  · intro hm
    exact (h.1 t ht.le).eq_or_lt.resolve_right (fun p =>
      not_le_of_gt (worse hq ht p) (hm.2 (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)))) |>.symm
  · intro e
    have hi := ident hq ht.le c
    rw [e,mul_zero] at hi
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (denP hq ht.le).ne')
    exact ⟨ht.le,fun _ hx => he.le.trans (h0.2 hx)⟩


theorem rootUnique (hc : 1 < c) (hc' : c < 5) (ha : a ∈ Ioo (0:ℝ) (c/5))
    (hf : F c a = 0) (hQ : Q ∈ Ioc (0:ℝ) a) (h : Contact c Q)
    (ht : 0 ≤ t) (hx : 0 ≤ x) (et : H c Q t = 0) (ex : H c Q x = 0) : t = x := by
  have hq : Q ∈ Icc (0:ℝ) 1 := ⟨hQ.1.le, by linarith [ha.2,hQ.2]⟩
  have both := jumpTest hc hc' ha hf hQ h
  have no (y : ℝ) (p : 0 < y) (e : H c Q y = 0) : 0 < H c Q 0 := by
    have hlt := both.1.mpr (both.2.mp ⟨y,p,e⟩)
    have h0 := Hanti hQ.1.le hlt ha.2.le (le_refl (0:ℝ))
    rw [Hzero c a,hf,zero_div] at h0
    exact h0
  rcases ht.eq_or_lt with ht|ht <;> rcases hx.eq_or_lt with hx|hx
  · exact ht.symm.trans hx
  · subst t; exact ((no x hx ex).ne' et).elim
  · subst x; exact ((no t ht et).ne' ex).elim
  · exact optUnique hc hq ht hx ((contactOpt hQ.1.le h ht).mpr et)
      ((contactOpt hQ.1.le h hx).mpr ex)


/-- Project the compact set of bad parameters and rates. Positive optimizers satisfy
H < 0, so a limit must be the unique root of H at contact. -/
theorem rightLimit (hc : 1 < c) (hc' : c < 5) (ha : a ∈ Ioo (0:ℝ) (c/5))
    (hf : F c a = 0) (hQ : Q ∈ Ioc (0:ℝ) a) (h : Contact c Q)
    (hx : 0 ≤ x) (ex : H c Q x = 0) (r : ℝ → ℝ)
    (hr : ∀ q ∈ Icc (0:ℝ) 1, Opt c q (r q)) : Tendsto r (𝓝[>] Q) (𝓝 x) := by
  obtain ⟨T,hT,hb⟩ := bound hc
  apply tendsto_nhds.mpr
  intro s ho hs
  let bad := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T) ∩
    ({p : ℝ × ℝ | H c p.1 p.2 ≤ 0} ∩ (Prod.snd ⁻¹' sᶜ))
  have hb' : IsCompact bad := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le (Hcont c) continuous_const).inter (ho.isClosed_compl.preimage continuous_snd))
  have hn : Q ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨p,t⟩,⟨⟨_,ht⟩,ht',hu⟩,e⟩
    change p = Q at e
    subst p
    have he := rootUnique hc hc' ha hf hQ h ht.1 hx (le_antisymm ht' (h.1 t ht.1)) ex
    change t ∉ s at hu
    change t = x at he
    exact hu (he.symm ▸ hs)
  have hN := (hb'.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn
  have h1 : Q < 1 := by linarith [hQ.2,ha.2]
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hN,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds h1)] with q hq hn' hu
  change Q < q at hq
  change q < 1 at hu
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨(hQ.1.trans hq).le,hu.le⟩
  have hm := hr q hq'
  obtain ⟨y,hy,hy'⟩ := above hc hc' ha.2.le hf hQ h hq hu.le
  have low : f c q (r q) < f c q 0 :=
    (hm.2 hy.le).trans_lt ((better hq'.1 hy).mpr hy')
  have hp : 0 < r q := hm.1.lt_of_ne (by intro he; rw [← he] at low; exact lt_irrefl _ low)
  have hh := (better hq'.1 hp).mp low
  have ht : r q ≤ T := le_of_not_gt fun gt => not_lt_of_ge (hb _ gt.le q hq').le hh
  change r q ∈ s
  exact Classical.byContradiction fun hout => hn' ⟨(q,r q),⟨⟨hq',hp.le,ht⟩,hh.le,hout⟩,rfl⟩

/-- Complete phase diagram at fixed c, with limits for any minimizing selection. -/
def Diagram (c a Q x : ℝ) :=
  Q ∈ Ioc (0:ℝ) a ∧ Contact c Q ∧ 0 ≤ x ∧
  (Q < a ↔ G c a < 0) ∧ (0 < x ↔ G c a < 0) ∧
  (∀ q ∈ Ico (0:ℝ) Q, ∀ t, Opt c q t ↔ t = 0) ∧
  (∀ t, Opt c Q t ↔ t = 0 ∨ t = x) ∧
  (∀ q ∈ Ioc Q 1, ∃ y, 0 < y ∧ ∀ t, Opt c q t ↔ t = y) ∧
  (∀ r : ℝ → ℝ, (∀ q ∈ Icc (0:ℝ) 1, Opt c q (r q)) →
    Tendsto r (𝓝[<] Q) (𝓝 0) ∧ Tendsto r (𝓝[>] Q) (𝓝 x))

theorem transition (hc : 1 < c) (hc' : c < 5) :
    ∃ a ∈ Ioo (0:ℝ) (c/5), F c a = 0 ∧ ∃ Q x, Diagram c a Q x := by
  obtain ⟨a,ha,hf⟩ := alpha hc hc'
  obtain ⟨Q,hQ,h⟩ := firstContact hc hc' ha hf
  obtain ⟨x,hx,ex⟩ := h.2
  obtain ⟨test,test'⟩ := jumpTest hc hc' ha hf hQ h
  have lo (q : ℝ) (hq : q ∈ Ico (0:ℝ) Q) := onlyZero hq.1
    (fun _ ht => below hQ ha.2.le h hq.1 hq.2 ht.le)
  have he (t : ℝ) (ht : 0 ≤ t) (et : H c Q t = 0) :=
    rootUnique hc hc' ha hf hQ h ht hx et ex
  have zero := optZero hQ.1.le (fun y hy => h.1 y hy.le)
  refine ⟨a,ha,hf,Q,x,hQ,h,hx,test,?_,lo,?_,?_,?_⟩
  · refine ⟨fun p => test'.mp ⟨x,p,ex⟩,fun g => ?_⟩
    obtain ⟨t,ht,et⟩ := test'.mpr g
    exact ht.trans_eq (he t ht.le et)
  · intro t
    constructor
    · intro hm
      rcases hm.1.eq_or_lt with e|p
      · exact .inl e.symm
      · exact .inr (he t p.le ((contactOpt hQ.1.le h p).mp hm))
    · rintro (rfl|rfl)
      · exact zero
      · rcases hx.eq_or_lt with e|p
        · exact e ▸ zero
        · exact (contactOpt hQ.1.le h p).mpr ex
  · intro q hq
    exact optAbove hc ⟨(hQ.1.trans hq.1).le,hq.2⟩ (above hc hc' ha.2.le hf hQ h hq.1 hq.2)
  · intro r hr
    refine ⟨?_,rightLimit hc hc' ha hf hQ h hx ex r hr⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hQ.1)] with q hq hp
    change 0 < q at hp
    change q < Q at hq
    exact ((lo q ⟨hp.le,hq⟩ _).mp (hr q ⟨hp.le,by linarith [hQ.2,ha.2]⟩)).symm

theorem sharp : ∃ q ∈ Icc (0:ℝ) 1, ∃ x, 0 < x ∧ Opt 2 q 0 ∧ Opt 2 q x := by
  obtain ⟨a,ha,hf,Q,x,hQ,_,_,_,ht,_,hm,_⟩ := transition (c := 2) (by norm_num) (by norm_num)
  have g : G 2 a < 0 := by
    unfold F at hf
    unfold G
    linarith [ha.2]
  exact ⟨Q,⟨hQ.1.le,by linarith [hQ.2,ha.2]⟩,x,ht.mpr g,
    (hm 0).mpr (.inl rfl),(hm x).mpr (.inr rfl)⟩

theorem far (hc : 5 ≤ c) (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ t, Opt c q t ↔ t = 0 := onlyZero hq.1 (fun _ ht => big hc hq ht)
end Reset
namespace Reset


/-- Identify the optimization target with the hyperbolic renewal formula. -/
def C (t : ℝ) := Real.cosh (Real.sqrt t)
def m (n : ℕ) : ℝ := 1 / (Nat.factorial (2*n) : ℝ)

theorem em : E m := by
  intro x
  refine .of_norm_bounded _ (Real.summable_pow_div_factorial |x|) ?_
  intro n
  have p : 0 < m n := by unfold m; positivity
  rw [norm_mul,Real.norm_of_nonneg p.le,norm_pow,Real.norm_eq_abs,m,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (show n ≤ 2*n by omega))

variable {c q t x : ℝ}
theorem C_eq (ht : 0 ≤ t) : C t = S m t := by
  rw [C,Real.cosh_eq_tsum,S]
  exact tsum_congr fun n => by rw [pow_mul,Real.sq_sqrt ht,m,one_div,inv_mul_eq_div]

theorem expand (hc : 0 ≤ c) (ht : 0 ≤ t) :
    C (c*t) = 1 + t*(c/2 + t*S (U c) t) := by
  have hu : S (U c) t = c^2*S w (c*t) := by
    rw [S,S,← tsum_mul_left]
    exact tsum_congr fun n => by rw [U,pow_add,mul_pow]; ring
  rw [C_eq (mul_nonneg hc ht),em.split,em.tail.split,hu]
  change m 0 + c*t*(m 1 + c*t*S w (c*t)) = _
  have h0 : m 0 = 1 := by norm_num [m]
  have h1 : m 1 = 1/2 := by norm_num [m,Nat.factorial]
  rw [h0,h1]
  ring

theorem B_eq (q : ℝ) (n : ℕ) : B q n = q * m (n+1) := by
  unfold B W K w m
  rw [show 2*(n+2) = (2*(n+1)+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have p : (0:ℝ) < Nat.factorial (2 * (n+1)) := by positivity
  field_simp
  ring

theorem den_eq (q : ℝ) (ht : 0 ≤ t) : den q t = 1+q*(C t - 1) := by
  have h : S (B q) t = q*S (fun n => m (n+1)) t := by
    unfold S
    simp_rw [B_eq,mul_assoc,tsum_mul_left]
  rw [den,h,C_eq ht,em.split,show m 0 = 1 by norm_num [m]]
  ring

theorem num_eq (hc : 0 ≤ c) (q : ℝ) (ht : 0 ≤ t) :
    t * num c q t = C (c*t) - den q t := by
  have h : S (A c q) t = S (U c) t - q*S w t := Ssub (eU c) ew q t
  have he := expand (c := 1) zero_le_one ht
  have hu : U 1 = w := by ext n; simp [U]
  rw [one_mul,hu] at he
  rw [num,h,den_eq q ht,expand hc ht,he]
  ring

theorem formula (hc : 0 ≤ c) (hq : 0 ≤ q) (ht : 0 < t) :
    f c q t = (C (c*t) / (1+q*(C t - 1)) - 1) / t := by
  rw [← den_eq q ht.le, f,div_eq_iff (denP hq ht.le).ne']
  have p := denP hq ht.le
  have h := num_eq hc q ht.le
  field_simp
  rw [← h]
  ring

theorem center : StrictMonoOn (f 1 0) (Ici (0:ℝ)) := by
  have eq (y : ℝ) : f 1 0 y = 1/2 + y*S w y := by
    simp [f,num,den,B,A,U,S]
  intro u hu v hv h
  rw [eq,eq]
  have hu' : 0 ≤ u := hu
  have hv' := hu'.trans_lt h
  have hp := ew.positive hv' (fun n => (wp n).le) (wp 0)
  have hw : S w u ≤ S w v := by
    apply (ew u).tsum_le_tsum _ (ew v)
    intro n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu' h.le _) (wp n).le
  exact add_lt_add_left ((mul_le_mul_of_nonneg_left hw hu').trans_lt
    (mul_lt_mul_of_pos_right h hp)) _
end Reset
namespace Reset
variable {c q x : ℝ}

theorem numContinuous (c : ℝ) : Continuous (fun p : ℝ × ℝ => num c p.1 p.2) := by
  have h (p : ℝ × ℝ) : num c p.1 p.2 =
      (c-p.1)/2 + p.2*(S (U c) p.2 - p.1*S w p.2) := by
    rw [num,show S (A c p.1) p.2 = _ from Ssub (eU c) ew p.1 p.2]
  simp_rw [h]
  exact ((continuous_const.sub continuous_fst).div_const _).add (continuous_snd.mul
    (((eU c).cont.comp continuous_snd).sub (continuous_fst.mul (ew.cont.comp continuous_snd))))

theorem denContinuous : Continuous (fun p : ℝ × ℝ => den p.1 p.2) := by
  have h (p : ℝ × ℝ) : den p.1 p.2 = 1 + p.2*(2*p.1*S W p.2) := by
    unfold den S B
    simp_rw [mul_assoc,tsum_mul_left]
  simp_rw [h]
  exact continuous_const.add (continuous_snd.mul
    ((continuous_const.mul continuous_fst).mul (eW.cont.comp continuous_snd)))


/-- At a unique minimizer every selection is continuous in the weight. -/
theorem stable (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1)
    (hx : ∀ t, Opt c q t ↔ t = x)
    (r : ℝ → ℝ) (hr : ∀ p ∈ Icc (0:ℝ) 1, Opt c p (r p)) :
    Tendsto r (𝓝[Icc 0 1] q) (𝓝 x) := by
  obtain ⟨T,hT,hb⟩ := bound hc
  have mx := (hx x).mpr rfl
  let V := fun p : ℝ × ℝ => (p.1,x)
  have hv : Continuous V := continuous_fst.prodMk continuous_const
  let test := {p : ℝ × ℝ | num c p.1 p.2 * den p.1 x ≤ num c p.1 x * den p.1 p.2}
  have hcl : IsClosed test := isClosed_le ((numContinuous c).mul (denContinuous.comp hv))
    (((numContinuous c).comp hv).mul denContinuous)
  have iff (p t : ℝ) (hp : 0 ≤ p) (ht : 0 ≤ t) :
      (p,t) ∈ test ↔ f c p t ≤ f c p x :=
    (div_le_div_iff₀ (denP hp ht) (denP hp mx.1)).symm
  apply tendsto_nhds.mpr
  intro s ho hs
  let bad := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T) ∩ (test ∩ (Prod.snd ⁻¹' sᶜ))
  have hbad : IsCompact bad := (isCompact_Icc.prod isCompact_Icc).inter_right
    (hcl.inter (ho.isClosed_compl.preimage continuous_snd))
  have hn : q ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨p,t⟩,⟨⟨_,ht⟩,ht',hu⟩,e⟩
    change p = q at e
    subst p
    have hl := (iff q t hq.1 ht.1).mp ht'
    have he := (hx t).mp ⟨ht.1,fun _ hy => hl.trans (mx.2 hy)⟩
    change t ∉ s at hu
    exact hu (he.symm ▸ hs)
  have hN := (hbad.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hN]
    with p hp hn'
  have hm := hr p hp
  have ht : r p ≤ T := by
    apply le_of_not_gt
    intro gt
    exact not_le_of_gt (worse hp.1 (hT.trans gt) (hb _ gt.le p hp))
      (hm.2 (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)))
  have hl := (iff p (r p) hp.1 hm.1).mpr (hm.2 mx.1)
  change r p ∈ s
  exact Classical.byContradiction fun hout => hn' ⟨(p,r p),⟨⟨hp,hm.1,ht⟩,hl,hout⟩,rfl⟩

theorem count (hc : 1 < c) (hq : q ∈ Icc (0:ℝ) 1) :
    ∃ z : ℝ, ∀ t ∈ Ici (0:ℝ), IsLocalMinOn (f c q) (Ici 0) t → t = 0 ∨ t = z := by
  by_cases h : ∃ z, 0 < z ∧ IsLocalMin (f c q) z
  · obtain ⟨z,hz,hm⟩ := h
    refine ⟨z,fun t ht hl => ?_⟩
    rcases (show 0 ≤ t from ht).eq_or_lt with e|p
    · exact .inl e.symm
    · exact .inr (unique hc hq p hz (hl.isLocalMin (Ici_mem_nhds p)) hm)
  · refine ⟨0,fun t ht hl => .inl ?_⟩
    exact ((show 0 ≤ t from ht).eq_or_lt.resolve_right fun p =>
      h ⟨t,p,hl.isLocalMin (Ici_mem_nhds p)⟩).symm
end Reset

#print axioms Reset.formula
#print axioms Reset.fzero
#print axioms Reset.center
#print axioms Reset.unique
#print axioms Reset.count
#print axioms Reset.sharp
#print axioms Reset.optExists
#print axioms Reset.transition
#print axioms Reset.stable
#print axioms Reset.far
