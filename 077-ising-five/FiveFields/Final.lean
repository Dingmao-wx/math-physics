import FiveFields.Bounds

-- Folds
noncomputable section
open Real Set
namespace Five

lemma atMostK {a x y z v w : ℝ} (ha : 0 < a) (hx : 0 < x)
    (xy : x < y) (yz : y < z) (zv : z < v) (vw : v < w)
    (ex : K a x = 0) (ey : K a y = 0) (ez : K a z = 0)
    (ev : K a v = 0) (ew : K a w = 0) : False := by
  obtain ⟨i,⟨i₁,i₂⟩,hi⟩ := betweenK le_rfl hx (K_zero a) ex
  obtain ⟨j,⟨j₁,j₂⟩,hj⟩ := betweenK hx.le xy ex ey
  obtain ⟨k,⟨k₁,k₂⟩,hk⟩ := betweenK (by linarith) yz ey ez
  obtain ⟨l,⟨l₁,l₂⟩,hl⟩ := betweenK (by linarith) zv ez ev
  obtain ⟨m,⟨m₁,_⟩,hm⟩ := betweenK (by linarith) vw ev ew
  exact atMostFour ha i₁ (i₂.trans j₁) (j₂.trans k₁) (k₂.trans l₁) (l₂.trans m₁) hi hj hk hl hm

structure Folds (a : ℝ) where
  i : ℝ
  j : ℝ
  k : ℝ
  l : ℝ
  space : 172/100 ≤ a
  ord : a/2 < i ∧ i < j ∧ j < 3*a/2 ∧ 3*a/2 < k ∧ k < 2*a ∧ k < l
  roots : K a i = 0 ∧ K a j = 0 ∧ K a k = 0 ∧ K a l = 0
  neg1 : ∀ x ∈ Ioo 0 i, K a x < 0
  pos1 : ∀ x ∈ Ioo i j, 0 < K a x
  neg2 : ∀ x ∈ Ioo j k, K a x < 0
  pos2 : ∀ x ∈ Ioo k l, 0 < K a x
  neg3 : ∀ x ∈ Ioi l, K a x < 0

lemma sign_constant {a x y : ℝ} (h : ∀ t ∈ uIcc x y, K a t ≠ 0)
    (e : K a x < 0) : K a y < 0 := by
  by_contra! g
  rcases le_total x y with l|l
  · rw [uIcc_of_le l] at h
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc l (K_cont a).continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨e.le,g⟩)
    exact h w hw ew
  rw [uIcc_of_ge l] at h
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc' l (K_cont a).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨e.le,g⟩)
  exact h w hw ew

lemma sign_positive {a x y : ℝ} (h : ∀ t ∈ uIcc x y, K a t ≠ 0)
    (e : 0 < K a x) : 0 < K a y := by
  by_contra! g
  rcases le_total x y with l|l
  · rw [uIcc_of_le l] at h
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc' l (K_cont a).continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨g,e.le⟩)
    exact h w hw ew
  rw [uIcc_of_ge l] at h
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc l (K_cont a).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨g,e.le⟩)
  exact h w hw ew

theorem folds {p : ℝ × ℝ} (hp : cusp p) {a : ℝ} (h : p.1 < a) :
    Nonempty (Folds a) := by
  obtain ⟨⟨u,v,w,z,t,⟨lu,uv,vw,wm,mz,zu,zt⟩,eu,ev,ew,ez,et⟩⟩ := pattern hp h
  have ha := (hp.1.1.trans h).le
  have ap : 0 < a := by linarith
  obtain ⟨i,⟨ui,iv⟩,fi⟩ := intermediate_value_Ioo uv.le (K_cont a).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨eu,ev⟩)
  obtain ⟨j,⟨vj,jw⟩,fj⟩ := intermediate_value_Ioo' vw.le (K_cont a).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨ew,ev⟩)
  obtain ⟨k,⟨wk,kz⟩,fk⟩ := intermediate_value_Ioo (wm.trans mz).le (K_cont a).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨ew,ez⟩)
  obtain ⟨l,⟨zl,lt'⟩,fl⟩ := intermediate_value_Ioo' zt.le (K_cont a).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨et,ez⟩)
  have ip : 0 < i := by linarith
  have ij := iv.trans vj
  have jk := jw.trans wk
  have kl := kz.trans zl
  have mk : 3*a/2 < k := by
    obtain ⟨b,⟨bl,bu⟩,fb⟩ := betweenK le_rfl ip (K_zero a) fi
    obtain ⟨c,⟨cl,cu⟩,fc⟩ := betweenK ip.le ij fi fj
    obtain ⟨d,⟨dl,du⟩,fd⟩ := betweenK (ip.trans ij).le jk fj fk
    apply lt_of_not_ge; intro e
    exact inner_bound ap bl (bu.trans cl) (cu.trans dl) (du.trans_le e) fb fc fd
  refine ⟨⟨i,j,k,l,ha,⟨lu.trans ui,ij,jw.trans wm,mk,kz.trans zu,kl⟩,
    ⟨fi,fj,fk,fl⟩,?_,?_,?_,?_,?_⟩⟩
  · rintro x ⟨b,c⟩
    apply sign_constant _ eu
    rintro r ⟨rl,ru⟩ fr
    exact atMostK ap ((lt_min (by linarith) b).trans_le rl) (ru.trans_lt (max_lt ui c))
      ij jk kl fr fi fj fk fl
  · rintro x ⟨b,c⟩
    apply sign_positive _ ev
    rintro r ⟨rl,ru⟩ fr
    exact atMostK ap ip ((lt_min iv b).trans_le rl) (ru.trans_lt (max_lt vj c)) jk kl fi fr fj fk fl
  · rintro x ⟨b,c⟩
    apply sign_constant _ ew
    rintro r ⟨rl,ru⟩ fr
    exact atMostK ap ip ij ((lt_min jw b).trans_le rl) (ru.trans_lt (max_lt wk c)) kl fi fj fr fk fl
  · rintro x ⟨b,c⟩
    apply sign_positive _ ez
    rintro r ⟨rl,ru⟩ fr
    exact atMostK ap ip ij jk ((lt_min kz b).trans_le rl) (ru.trans_lt (max_lt zl c)) fi fj fk fr fl
  · intro x b
    change l < x at b
    apply sign_constant _ et
    rintro r ⟨rl,_⟩ fr
    exact atMostK ap ip ij jk kl ((lt_min lt' b).trans_le rl) fi fj fk fl fr

end Five


end

-- Heights
noncomputable section
open Real Set
namespace Five

namespace Folds
variable {a : ℝ} (f : Folds a)
lemma ip : 0 < f.i := by linarith [f.space,f.ord.1]
lemma jk : f.j < f.k := f.ord.2.2.1.trans f.ord.2.2.2.1
lemma dec {x y : ℝ} (hx : 0 < x) (xy : x < y)
    (g : ∀ z ∈ Ioo x y, K a z < 0) : R a y < R a x := by
  obtain ⟨t,ht,e⟩ := K_slope (a := a) hx xy
  have h := div_neg_of_neg_of_pos (g t ht) (sq_pos_of_pos (hx.trans ht.1))
  rw [e] at h
  exact lt_of_not_ge fun l => not_lt_of_ge (div_nonneg (sub_nonneg.mpr l) (sub_pos.mpr xy).le) h

lemma inc {x y : ℝ} (hx : 0 < x) (xy : x < y)
    (g : ∀ z ∈ Ioo x y, 0 < K a z) : R a x < R a y := by
  obtain ⟨t,ht,e⟩ := K_slope (a := a) hx xy
  have h := div_pos (g t ht) (sq_pos_of_pos (hx.trans ht.1))
  rw [e] at h
  exact lt_of_not_ge fun l => not_lt_of_ge
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (sub_pos.mpr xy).le) h

lemma d1 {x y : ℝ} (hx : 0 < x) (xy : x < y) (e : y ≤ f.i) : R a y < R a x :=
  dec hx xy fun _ h => f.neg1 _ ⟨hx.trans h.1,h.2.trans_le e⟩
lemma m1 {x y : ℝ} (hx : f.i ≤ x) (xy : x < y) (e : y ≤ f.j) : R a x < R a y :=
  inc (f.ip.trans_le hx) xy fun _ h => f.pos1 _ ⟨hx.trans_lt h.1,h.2.trans_le e⟩
lemma d2 {x y : ℝ} (hx : f.j ≤ x) (xy : x < y) (e : y ≤ f.k) : R a y < R a x :=
  dec ((f.ip.trans f.ord.2.1).trans_le hx) xy fun _ h =>
    f.neg2 _ ⟨hx.trans_lt h.1,h.2.trans_le e⟩
lemma m2 {x y : ℝ} (hx : f.k ≤ x) (xy : x < y) (e : y ≤ f.l) : R a x < R a y :=
  inc (((f.ip.trans f.ord.2.1).trans f.jk).trans_le hx) xy fun _ h =>
    f.pos2 _ ⟨hx.trans_lt h.1,h.2.trans_le e⟩
lemma d3 {x y : ℝ} (hx : f.l ≤ x) (xy : x < y) : R a y < R a x :=
  dec ((((f.ip.trans f.ord.2.1).trans f.jk).trans f.ord.2.2.2.2.2).trans_le hx) xy
    fun _ h => f.neg3 _ (hx.trans_lt h.1)

lemma maxJ {x : ℝ} (hx : x ∈ Icc f.i f.k) : R a x ≤ R a f.j := by
  rcases lt_trichotomy x f.j with h|h|h
  · exact (f.m1 hx.1 h le_rfl).le
  · rw [h]
  exact (f.d2 le_rfl h hx.2).le

lemma j_gt : a < f.j := by
  obtain ⟨_,_,_,mk,_,_⟩ := f.ord
  have ha := f.space
  have u := (witnesses ha).1
  have g : a * R a a < 2 := by
    rw [R,mul_div_cancel₀ _ (by linarith : a ≠ 0)]
    have e := shift a 0
    rw [S_zero,zero_add,zero_add] at e
    rw [e]
    exact V_two a 0
  apply lt_of_not_ge; intro h
  have d := f.d2 h (show a < a+34/100 by linarith) (by linarith)
  linarith [mul_lt_mul_of_pos_left d (show 0 < a by linarith)]

lemma i_lt : f.i < a := by
  have ha := f.space
  have l := (witnesses ha).2
  have h := V_anti (show 0 < a by linarith) (le_refl (0:ℝ))
    (show 0 ≤ a-36/100 by linarith) (by linarith)
  have e : V a 0 = a*R a a := by
    rw [R,mul_div_cancel₀ _ (by linarith : a ≠ 0)]
    simpa only [S_zero,zero_add,V] using (shift a 0).symm
  rw [e] at h
  apply lt_of_not_ge; intro g
  have r := f.d1 (by linarith : 0 < a-48/100) (by linarith : a-48/100 < a) g
  linarith [mul_lt_mul_of_pos_left r (show 0 < a by linarith)]

lemma j_high : 2 < a*R a f.j := by
  have ha := f.space
  have g := f.maxJ (show a+34/100 ∈ Icc f.i f.k from
    ⟨by linarith [f.i_lt],by linarith [f.ord.2.2.2.1]⟩)
  exact (witnesses ha).1.trans_le (mul_le_mul_of_nonneg_left g (by linarith))

lemma j_tail {x : ℝ} (h : 3*a/2 ≤ x) : R a x < R a f.j := by
  have ha : 0 < a := by linarith [f.space]
  apply upper_tail ha f.j_high.le _ x h
  rintro z ⟨p,q⟩
  rcases le_or_gt f.i z with l|l
  · exact f.maxJ ⟨l,q.trans f.ord.2.2.2.1.le⟩
  have b : a*R a (a/2) < 2 := by rw [halfR ha]; linarith [smallT (5*a/2)]
  have e := lt_of_mul_lt_mul_left (b.trans f.j_high) ha.le
  rcases p.eq_or_lt with p|p
  · rw [← p]; exact e.le
  exact ((f.d1 (by positivity) p l.le).trans e).le

lemma minI {x : ℝ} (hx : x ∈ Icc (a/2) a) : R a f.i ≤ R a x := by
  obtain ⟨l,r⟩ := hx
  rcases lt_trichotomy x f.i with h|h|h
  · exact (f.d1 (by linarith [f.space]) h le_rfl).le
  · rw [h]
  exact (f.m1 le_rfl h (r.trans f.j_gt.le)).le

theorem order : R a f.i < R a f.k ∧ R a f.k < R a f.l ∧ R a f.l < R a f.j ∧
    R a f.j < R a (f.j-a) := by
  obtain ⟨_,_,jm,mk,ku,kl⟩ := f.ord
  have ha : 0 < a := by linarith [f.space]
  have h := f.j_gt
  refine ⟨outer_lower f.space (fun _ h => f.minI h) ⟨mk.le,ku.le⟩,f.m2 le_rfl kl le_rfl,
    f.j_tail (mk.trans kl).le,?_⟩
  apply lt_of_not_ge; intro e
  have d := compare_upper ha (sub_pos.mpr h) e f.j_high.le
  rw [sub_add_cancel] at d
  exact lt_irrefl _ d
end Folds
end Five


end

-- Region
open Real Set
noncomputable section
namespace Five
namespace Folds
variable {a : ℝ} (f : Folds a)

lemma complete {x : ℝ} (hx : 0 < x) (he : K a x = 0) :
    x = f.i ∨ x = f.j ∨ x = f.k ∨ x = f.l := by
  rcases lt_trichotomy x f.i with h|h|h
  · exact ((f.neg1 x ⟨hx,h⟩).ne he).elim
  · exact .inl h
  right
  rcases lt_trichotomy x f.j with g|g|g
  · exact ((f.pos1 x ⟨h,g⟩).ne' he).elim
  · exact .inl g
  right
  rcases lt_trichotomy x f.k with e|e|e
  · exact ((f.neg2 x ⟨g,e⟩).ne he).elim
  · exact .inl e
  right
  rcases lt_trichotomy x f.l with l|l|l
  · exact ((f.pos2 x ⟨e,l⟩).ne' he).elim
  · exact l
  exact ((f.neg3 x l).ne he).elim

theorem levels_iff {c : ℝ} (hc : 0 < c) : hasFive a c ↔ R a f.k < c ∧ c < R a f.l := by
  have ip := f.ip
  have ij := f.ord.2.1
  have jk := f.jk
  have kl := f.ord.2.2.2.2.2
  constructor
  · rintro ⟨x,y,z,t,r,hx,hy,hz,ht,hr,e,g,d,l,m⟩
    obtain ⟨p,⟨p₁,p₂⟩,hp⟩ := betweenZeros hx hy e g
    obtain ⟨q,⟨q₁,q₂⟩,hq⟩ := betweenZeros (hx.trans hy) hz g d
    obtain ⟨s,⟨s₁,s₂⟩,hs⟩ := betweenZeros ((hx.trans hy).trans hz) ht d l
    obtain ⟨v,⟨v₁,_⟩,hv⟩ := betweenZeros (((hx.trans hy).trans hz).trans ht) hr l m
    have b := f.complete (hx.trans p₁) hp
    have b' := f.complete ((hx.trans hy).trans q₁) hq
    have b'' := f.complete (((hx.trans hy).trans hz).trans s₁) hs
    have b''' := f.complete ((((hx.trans hy).trans hz).trans ht).trans v₁) hv
    have pp : f.i ≤ p := by rcases b with h|h|h|h <;> linarith
    have qq : f.j ≤ q := by rcases b' with h|h|h|h <;> linarith
    have ss : f.k ≤ s := by rcases b'' with h|h|h|h <;> linarith
    have vv : v ≤ f.l := by rcases b''' with h|h|h|h <;> linarith
    have tc := (res_iff (show 0 < t by linarith)).mp l
    rw [← tc]
    exact ⟨f.m2 le_rfl (ss.trans_lt s₂) (v₁.le.trans vv),
      f.m2 (ss.trans s₂.le) (v₁.trans_le vv) le_rfl⟩
  · rintro ⟨k,l⟩
    obtain ⟨i,_,j,o⟩ := f.order
    have bj := f.j_gt
    have h := f.ord
    obtain ⟨half,_,mid,_,_,_⟩ := h
    have w : 0 < f.j-a := by linarith
    apply forward hc
    exact ⟨f.j-a,f.i,f.j,f.k,f.l,w,by linarith,ij,jk,kl,
      (posTest w).mpr (l.trans (j.trans o)),
      (negTest ip).mpr (i.trans k),
      (posTest (ip.trans ij)).mpr (l.trans j),
      (negTest ((ip.trans ij).trans jk)).mpr k,
      (posTest (((ip.trans ij).trans jk).trans kl)).mpr l⟩

end Folds

theorem region {p : ℝ × ℝ} (hp : cusp p) {β h : ℝ} (hb : 0 < β) :
    Eleven β h ↔ p.1 < β*|h| ∧
    ∀ f : Folds (β*|h|), R (β*|h|) f.k < 5/β ∧ 5/β < R (β*|h|) f.l := by
  have hc : 0 < 5/β := by positivity
  constructor
  · exact fun e => ⟨cusp_bound hp hb e,fun f =>
      (f.levels_iff hc).mp ((criterion hc).mpr ((original hb h).mp e))⟩
  rintro ⟨ha,e⟩
  obtain ⟨f⟩ := folds hp ha
  exact (original hb h).mpr ((criterion hc).mp ((f.levels_iff hc).mpr (e f)))

end Five

end

-- Path
noncomputable section
open Real Set
namespace Five

lemma scaled_curve (a y : ℝ) : F a y = K a (2*a-y) := rfl

lemma right_cusp {p : ℝ × ℝ} (hp : cusp p) {x : ℝ} (hx : p.2 < x) :
    R p.1 x ≤ R p.1 p.2 := by
  have h := hp.1.1
  have h1 := hp.2.1.1
  have h2 := hp.2.1.2
  have g := hp.2.2.1
  have e := hp.2.2.2
  have ha : 165/100 ≤ p.1 := by linarith
  have ap : 0 < p.1 := by linarith
  have v := J_far ap.le (show 0 < 2*p.1 by linarith) le_rfl
  have m : StrictAntiOn (K p.1) (Ici p.2) := by
    apply far_anti (by linarith)
    intro t ht
    rcases le_or_gt (2*p.1) t with l|l
    · exact J_far ap.le (by linarith) l
    apply lt_of_not_ge
    intro hn
    obtain ⟨w,⟨i,j⟩,ew⟩ := intermediate_value_Icc l.le (J_cont p.1).continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨hn,v.le⟩)
    have k := j.lt_of_ne fun ee => v.ne' (ee ▸ ew)
    exact (ht.trans_le i).ne (only_right ha hp.2.1 ⟨(h1.trans ht).trans_le i,k⟩ e ew)
  apply le_of_lt
  apply Folds.dec (by linarith) hx
  intro z hz
  exact (m (le_refl p.2) hz.1.le hz.1).trans_eq g

lemma betweenFolds {a : ℝ} (f : Folds a) {x : ℝ} (hx : 3*a/2 < x) (hk : 0 < K a x) :
    f.k < x ∧ x < f.l := by
  have g := f.ord.2.2.1.trans hx
  obtain ⟨_,_,k,l⟩ := f.roots
  constructor
  · apply lt_of_not_ge
    intro e
    rcases e.eq_or_lt with h|h
    · exact hk.ne' (h.symm ▸ k)
    exact not_lt_of_ge hk.le (f.neg2 x ⟨g,h⟩)
  apply lt_of_not_ge
  intro e
  rcases e.eq_or_lt with h|h
  · exact hk.ne' (h ▸ l)
  exact not_lt_of_ge hk.le (f.neg3 x h)

lemma K_on_path {p : ℝ × ℝ} (hp : cusp p) {a : ℝ} (h : p.1 < a) (ha : a ≤ 2) :
    0 < K a (2*a-(2*p.1-p.2)) := by
  have h0 := hp.1.1
  have h1 := hp.2.1.1
  have h2 := hp.2.1.2
  have f := F_strict (show 2*p.1-p.2 ∈ Icc (0:ℝ) (1/5) from ⟨by linarith,by linarith⟩)
    (show p.1 ∈ Icc (165/100:ℝ) 2 from ⟨by linarith,by linarith⟩)
    (show a ∈ Icc (165/100:ℝ) 2 from ⟨by linarith,ha⟩) h
  change F p.1 (2*p.1-p.2) < F a (2*p.1-p.2) at f
  unfold F at f
  rwa [sub_sub_cancel,hp.2.2.1] at f

lemma below_cusp {p : ℝ × ℝ} (hp : cusp p) {a : ℝ} (h : p.1 < a) (f : Folds a) :
    R a f.l < R p.1 p.2 := by
  have h0 := hp.1.1
  have h1 := hp.2.1.1
  have h2 := hp.2.1.2
  have u : p.2 < f.l := by
    rcases le_total a 2 with l|l
    · have v := (betweenFolds f (by linarith) (K_on_path hp h l)).2
      linarith
    have v := (betweenFolds f (by linarith) (K2 l)).2
    linarith
  exact (fixedX (show 0 < f.l by linarith) (show 0 ≤ p.1 by linarith)
    (show 0 ≤ a by linarith) h).trans_le (right_cusp hp u)

def betaStar (p : ℝ × ℝ) := 5/R p.1 p.2

theorem threshold_lower {p : ℝ × ℝ} (hp : cusp p) {β : ℝ} (e : admissible β) :
    betaStar p < β := by
  obtain ⟨hb,h,hh⟩ := e
  obtain ⟨ha,g⟩ := (region hp hb).mp hh
  obtain ⟨f⟩ := folds hp ha
  have w := (g f).2.trans (below_cusp hp ha f)
  have r := (show (0:ℝ)<5/β by positivity).trans w
  rw [betaStar,div_lt_iff₀ r,mul_comm]
  exact (div_lt_iff₀ hb).mp w

lemma admissible_at {p : ℝ × ℝ} (hp : cusp p) {β a x : ℝ} (hb : 0 < β) (h : p.1 < a)
    (hx : 3*a/2 < x) (hk : 0 < K a x) (e : residual a (5/β) x = 0) : admissible β := by
  have ap : 0 < a := by linarith [hp.1.1]
  obtain ⟨f⟩ := folds hp h
  obtain ⟨l,r⟩ := betweenFolds f hx hk
  refine ⟨hb,a/β,(region hp hb).mpr ?_⟩
  rw [abs_of_pos (div_pos ap hb),mul_div_cancel₀ _ hb.ne']
  refine ⟨h,fun b => ?_⟩
  obtain ⟨i,j⟩ := betweenFolds b hx hk
  rw [← (res_iff (show 0 < x by linarith)).mp e]
  exact ⟨b.m2 le_rfl i j.le,b.m2 i.le j le_rfl⟩

end Five


end

-- Main
noncomputable section
open Real Set
namespace Five

lemma res_path (c y : ℝ) : Continuous (fun a => residual a c (2*a-y)) := by
  have ct : Continuous tanh := continuous_iff_continuousAt.mpr fun x => (dT x).continuousAt
  unfold residual S sum5
  fun_prop

lemma start_path {p : ℝ × ℝ} (hp : cusp p) {β : ℝ} (h : betaStar p < β) :
    0 < β ∧ 0 < residual p.1 (5/β) p.2 := by
  have px : 0 < p.2 := by linarith [hp.1.1,hp.2.1.1]
  have r := R_pos p.1 px
  have hb := (div_pos (by norm_num : (0:ℝ)<5) r).trans h
  refine ⟨hb,(posTest px).mpr ?_⟩
  rw [div_lt_iff₀ hb,mul_comm]
  exact (div_lt_iff₀ r).mp h

lemma bridge (y : ℝ) (hy : y ∈ Icc (0:ℝ) (1/5)) : 0 < F 2 y := by
  have h : 0 < K 2 (4-y) := by
    have d : 96/100 ≤ D (-y) := central hy
    have q : 6/100 ≤ D (2-y) := by
      have e := (T_grid (n := 200) (l := 0) (u := 9650000000) (by decide +kernel)).2
      norm_num [M] at e
      apply le_trans _ (D_anti (show 0 ≤ 2-y by linarith [hy.2]) (show 2-y ≤ 2 by linarith [hy.1]))
      unfold D
      nlinarith [T_pos (by norm_num : (0:ℝ)<2)]
    have g : 102/100 ≤ G 2 (4-y) := by
      unfold G sum5
      rw [show 4-y-2*2 = -y by ring,show 4-y-2 = 2-y by ring]
      exact le_trans (show (102:ℝ)/100 ≤ D (-y)+D (2-y) by linarith only [d,q]) (le_trans (le_add_of_nonneg_right (D_pos (4-y)).le) (le_trans (le_add_of_nonneg_right (D_pos (4-y+2)).le) (le_add_of_nonneg_right (D_pos (4-y+2*2)).le)))
    have t : 96/100*y ≤ tanh y := by
      rcases hy.1.eq_or_lt with h|h
      · rw [← h,tanh_zero,mul_zero]
      obtain ⟨v,hv,e⟩ := exists_hasDerivAt_eq_slope tanh D h
        (continuous_iff_continuousAt.mpr fun x => (dT x).continuousAt).continuousOn
        (fun x _ => dT x)
      rw [tanh_zero,sub_zero,sub_zero] at e
      rw [D_even] at d
      exact (le_div_iff₀ h).mp ((d.trans (D_anti hv.1.le hv.2.le)).trans_eq e)
    have s : S 2 (4-y) < 4-tanh y := by
      unfold S sum5
      rw [show 4-y-2*2 = -y by ring,tanh_neg]
      linarith [smallT (4-y-2),smallT (4-y),smallT (4-y+2),smallT (4-y+2*2)]
    unfold K
    linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ 4-y by linarith [hy.2]),hy.2]
  unfold F
  rw [show (2:ℝ)*2 = 4 by norm_num]
  exact h

theorem threshold_upper {p : ℝ × ℝ} (hp : cusp p) {β : ℝ} (h : betaStar p < β) :
    admissible β := by
  obtain ⟨hb,ep⟩ := start_path hp h
  have l := hp.1.1
  have r := hp.1.2
  let y := 2*p.1-p.2
  have hy : y ∈ Icc (0:ℝ) (1/5) := by
    unfold y
    exact ⟨by linarith [hp.2.1.2],by linarith [hp.2.1.1]⟩
  have u : 0 < residual p.1 (5/β) (2*p.1-y) := by unfold y; rwa [sub_sub_cancel]
  rcases le_total (residual 2 (5/β) (2*2-y)) 0 with g|g
  · obtain ⟨a,⟨al,au⟩,e⟩ := intermediate_value_Icc' (show p.1 ≤ 2 by linarith)
      (res_path (5/β) y).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨g,u.le⟩)
    have aa : p.1 < a := al.lt_of_ne (by intro w; subst a; exact u.ne' e)
    exact admissible_at hp hb aa (by linarith [hp.2.1.1]) (K_on_path hp aa au) e
  rcases le_total (residual 2 (5/β) (2*2-0)) 0 with f|f
  · have cr : Continuous (fun z => residual 2 (5/β) (2*2-z)) :=
      (cont 2 (5/β)).comp (continuous_const.sub continuous_id)
    obtain ⟨z,⟨zl,zu⟩,e⟩ := intermediate_value_Icc hy.1 cr.continuousOn
      (show (0:ℝ) ∈ Icc _ _ from ⟨f,g⟩)
    have m : z ∈ Icc (0:ℝ) (1/5) := ⟨zl,zu.trans hy.2⟩
    exact admissible_at hp hb (show p.1 < 2 by linarith) (by linarith [m.2]) (bridge z m) e
  let b := β + 3
  have bg : 2 ≤ b := by unfold b; linarith
  have en : residual b (5/β) (2*b-0) ≤ 0 := by
    have d : 5 ≤ 5/β*(2*b-0) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hb]
      unfold b
      linarith
    let x := 2*b-0
    have s : S b x < 5 := by
      unfold S sum5
      linarith [smallT (x-2*b),smallT (x-b),smallT x,smallT (x+b),smallT (x+2*b)]
    exact sub_nonpos.mpr (s.le.trans d)
  obtain ⟨a,⟨al,_⟩,e⟩ := intermediate_value_Icc' bg (res_path (5/β) 0).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨en,f⟩)
  change residual a (5/β) (2*a-0) = 0 at e
  rw [sub_zero] at e
  exact admissible_at hp hb (by linarith) (by linarith) (K2 al) e

theorem projection {p : ℝ × ℝ} (hp : cusp p) (β : ℝ) :
    admissible β ↔ betaStar p < β :=
  ⟨threshold_lower hp,threshold_upper hp⟩

end Five

end
