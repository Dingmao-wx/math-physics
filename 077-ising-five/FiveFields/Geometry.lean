import FiveFields.Base

-- Positive
noncomputable section
namespace Five
set_option maxHeartbeats 1800000
def A0 (v b z : ℝ) := 1+v+(b+v)*z
def B0 (v b z : ℝ) := v+2-v^2+(v*b+2-v^2)*z
def Q (c d b z : ℝ) :=
  A0 c b z ^ 3 * A0 d b z ^ 3 + 2 * A0 1 b z ^ 2 *
    (B0 c b z * A0 d b z ^ 3 + B0 d b z * A0 c b z ^ 3)
def cc (s : ℝ) := 2*(1+s)^2-1
def dd (s : ℝ) := 2*(cc s)^2-1
def bb (s : ℝ) := 4*(1+s)^3-3*(1+s)

def q0 (s : ℝ) := 320*s^0 +4480*s^1 +28096*s^2 +109312*s^3 +295488*s^4 +529536*s^5 +538816*s^6 +626688*s^7 +3411968*s^8 +12429824*s^9 +25780480*s^10 +34402304*s^11 +31452160*s^12 +20228096*s^13 +9178112*s^14 +2883584*s^15 +598016*s^16 +73728*s^17 +4096*s^18
lemma pos0 {s : ℝ} (hs : 0 < s) : 0 < q0 s := by unfold q0; positivity
def q1 (s : ℝ) := 1920*s^0 +35520*s^1 +292416*s^2 +1413984*s^3 +4571136*s^4 +10825600*s^5 +19822656*s^6 +25566624*s^7 +5123712*s^8 -82856960*s^9 -252807680*s^10 -432512768*s^11 -500427776*s^12 -412052480*s^13 -245052416*s^14 -104747520*s^15 -31426560*s^16 -6287360*s^17 -753664*s^18 -40960*s^19
def q2 (s : ℝ) := 4800*s^0 +110400*s^1 +1137840*s^2 +6855840*s^3 +27093600*s^4 +76609280*s^5 +167212704*s^6 +289109760*s^7 +348588496*s^8 +71834240*s^9 -936444160*s^10 -2806441600*s^11 -4976547264*s^12 -6351355392*s^13 -6145378560*s^14 -4580475392*s^15 -2631363584*s^16 -1153953792*s^17 -378761216*s^18 -89956352*s^19 -14581760*s^20 -1441792*s^21 -65536*s^22
def q3 (s : ℝ) := 6400*s^0 +176000*s^1 +2189120*s^2 +16052960*s^3 +77320800*s^4 +262523440*s^5 +664793216*s^6 +1317216192*s^7 +2121146768*s^8 +2842700920*s^9 +3228073120*s^10 +3297968512*s^11 +3564126848*s^12 +4562566400*s^13 +5943269888*s^14 +6514155008*s^15 +5539942400*s^16 +3567196160*s^17 +1718525952*s^18 +609419264*s^19 +154435584*s^20 +26476544*s^21 +2752512*s^22 +131072*s^23
lemma pos3 {s : ℝ} (hs : 0 < s) : 0 < q3 s := by unfold q3; positivity
def q4 (s : ℝ) := 4800*s^0 +153600*s^1 +2243040*s^2 +19524000*s^3 +112648140*s^4 +458408200*s^5 +1371473004*s^6 +3119997456*s^7 +5620892004*s^8 +8625349384*s^9 +12727878256*s^10 +19814691712*s^11 +30906965440*s^12 +42816563968*s^13 +48744245760*s^14 +44154253824*s^15 +31407326208*s^16 +17379133440*s^17 +7387586560*s^18 +2363981824*s^19 +550617088*s^20 +88080384*s^21 +8650752*s^22 +393216*s^23
lemma pos4 {s : ℝ} (hs : 0 < s) : 0 < q4 s := by unfold q4; positivity
def q5 (s : ℝ) := 1920*s^0 +70080*s^1 +1176576*s^2 +11898432*s^3 +80625528*s^4 +388275356*s^5 +1377042852*s^6 +3684336126*s^7 +7599853840*s^8 +12459802256*s^9 +17150134592*s^10 +21584641088*s^11 +26663957760*s^12 +31807438464*s^13 +33802255360*s^14 +29842401280*s^15 +21056948224*s^16 +11627188224*s^17 +4939218944*s^18 +1579507712*s^19 +367591424*s^20 +58753024*s^21 +5767168*s^22 +262144*s^23
lemma pos5 {s : ℝ} (hs : 0 < s) : 0 < q5 s := by unfold q5; positivity
def q6 (s : ℝ) := 320*s^0 +13120*s^1 +249136*s^2 +2876224*s^3 +22480236*s^4 +126077380*s^5 +525091405*s^6 +1659900318*s^7 +4045878696*s^8 +7697941184*s^9 +11543755728*s^10 +13738756928*s^11 +13029848512*s^12 +9855901824*s^13 +5929134848*s^14 +2816099328*s^15 +1042160640*s^16 +294076416*s^17 +61095936*s^18 +8806400*s^19 +786432*s^20 +32768*s^21
lemma pos6 {s : ℝ} (hs : 0 < s) : 0 < q6 s := by unfold q6; positivity
lemma expandQ (s z : ℝ) : Q (cc s) (dd s) (bb s) z =
    q0 s + q1 s*z + q2 s*z^2 + q3 s*z^3 + q4 s*z^4 + q5 s*z^5 + q6 s*z^6 := by
  unfold Q A0 B0 bb dd cc q0 q1 q2 q3 q4 q5 q6
  ring

end Five
end

-- Shape

noncomputable section
open Real Set
namespace Five

def reduced (s x : ℝ) := q0 s/x + q1 s + q2 s*x + q3 s*x^2 + q4 s*x^3 +
    q5 s*x^4 + q6 s*x^5

lemma qConvex {s : ℝ} (hs : 0 < s) : StrictConvexOn ℝ (Ioi 0) (reduced s) := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioi _)
  intro x y z hx hz xy yz
  change 0 < x at hx
  change 0 < z at hz
  have hy := hx.trans xy
  have h₁ := sub_pos.mpr xy
  have h₂ := sub_pos.mpr yz
  have h₃ := sub_pos.mpr (xy.trans yz)
  have aux :
      (reduced s z - reduced s y) / (z-y) - (reduced s y - reduced s x) / (y-x) =
      (z-x) * (q0 s / (x*y*z) + q3 s + q4 s*(x+y+z) +
        q5 s*(x^2+y^2+z^2+x*y+x*z+y*z) +
        q6 s*(x^3+y^3+z^3+x^2*y+x^2*z+y^2*x+y^2*z+z^2*x+z^2*y+x*y*z)) := by
    unfold reduced
    field_simp
    ring
  rw [← sub_pos,aux]
  have := pos0 hs
  have := pos3 hs
  have := pos4 hs
  have := pos5 hs
  have := pos6 hs
  positivity

lemma noThreeQ {s u v w : ℝ} (hs : 0 < s) (hu : 0 < u) (uv : u < v) (vw : v < w)
    (eu : Q (cc s) (dd s) (bb s) u = 0) (ev : Q (cc s) (dd s) (bb s) v = 0)
    (ew : Q (cc s) (dd s) (bb s) w = 0) : False := by
  have f (x : ℝ) (hx : 0 < x) (e : Q (cc s) (dd s) (bb s) x = 0) : reduced s x = 0 := by
    rw [expandQ] at e
    apply (mul_eq_zero.mp (show reduced s x * x = 0 by
      unfold reduced
      rw [add_mul,add_mul,add_mul,add_mul,add_mul,add_mul,div_mul_cancel₀ _ hx.ne']
      linear_combination e)).resolve_right hx.ne'
  have g := (qConvex hs).lt_on_openSegment hu (hu.trans (uv.trans vw)) (uv.trans vw).ne
    (show v ∈ openSegment ℝ u w by
      rw [openSegment_eq_Ioo (uv.trans vw)]
      exact ⟨uv,vw⟩)
  rw [f u hu eu,f v (hu.trans uv) ev,f w (hu.trans (uv.trans vw)) ew,max_self] at g
  exact lt_irrefl _ g

end Five

end

-- Inner
noncomputable section
open Real Set
namespace Five

def kernel (v t : ℝ) := 4*(1+t*v)/(t+v)^2
def slopeK (v t : ℝ) := -4*(v*t+2-v^2)/(t+v)^3
def rational (c d t : ℝ) := 2/(1+t)+kernel c t+kernel d t
def ratD (c d t : ℝ) := -2/(1+t)^2+slopeK c t+slopeK d t

lemma dk {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    HasDerivAt (kernel v) (slopeK v t) t := by
  have hn := (add_pos ht hv).ne'
  convert ((((hasDerivAt_id' t).mul_const v).const_add 1).const_mul 4).div
    (((hasDerivAt_id' t).add_const v).pow 2) (pow_ne_zero _ hn) using 1
  unfold slopeK
  field_simp
  ring

lemma drat {c d t : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) :
    HasDerivAt (rational c d) (ratD c d t) t := by
  have h : HasDerivAt (fun y => 2/(1+y)) (-2/(1+t)^2) t := by
    convert (hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id' t).const_add 1)
      (by positivity) using 1
    ring
  exact (h.add (dk hc ht)).add (dk hd ht)

lemma g_rat (a : ℝ) : G a =
    rational (cosh (2*a)) (cosh (2*(2*a))) ∘ (fun x => cosh (2*x)) := by
  funext x
  rw [Function.comp_apply,rational,kernel,kernel,← pair,← pair,← D_double]
  unfold G sum5
  ring

lemma j_rat {x a : ℝ} (hx : 0 < x) (e : J a x = 0) :
    ratD (cosh (2*a)) (cosh (2*(2*a))) (cosh (2*x)) = 0 := by
  have h := dG a x
  rw [g_rat,e,mul_zero] at h
  have l := (drat (cosh_pos (2*a)) (cosh_pos (2*(2*a))) (cosh_pos (2*x))).comp x
    ((hasDerivAt_cosh (2*x)).comp x ((hasDerivAt_id' x).const_mul 2))
  have eq := l.unique h
  exact (mul_eq_zero.mp eq).resolve_right (mul_ne_zero
    (sinh_pos_iff.mpr (show 0 < 2*x by positivity)).ne' (by norm_num))

lemma homogenize {c d t b z : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < t)
    (hz : 0 < z) (he : t*(1+z) = 1+b*z) (e : ratD c d t = 0) :
    Q c d b z = 0 := by
  have f (v : ℝ) : A0 v b z = (t+v)*(1+z) := by
    unfold A0
    linear_combination -he
  have g (v : ℝ) : B0 v b z = (v*t+2-v^2)*(1+z) := by
    unfold B0
    linear_combination -v*he
  have eq : (t+c)^3*(t+d)^3+2*(1+t)^2*((c*t+2-c^2)*(t+d)^3+
      (d*t+2-d^2)*(t+c)^3) = 0 := by
    unfold ratD slopeK at e
    have hc' := add_pos ht hc
    have hd' := add_pos ht hd
    have ht' := add_pos (by norm_num : (0:ℝ)<1) ht
    field_simp at e
    linarith only [e]
  rw [Q,f,f,f,g,g]
  linear_combination (1+z)^6 * eq

def zed (a x : ℝ) := (cosh (2*x)-1)/(cosh (3*a)-cosh (2*x))

lemma t_lt {x a : ℝ} (hx : 0 < x) (h : x < 3*a/2) : cosh (2*x) < cosh (3*a) :=
  cosh_strictMonoOn (by change 0 ≤ 2*x; linarith) (by change 0 ≤ 3*a; linarith) (by linarith)

lemma zed_pos {x a : ℝ} (hx : 0 < x) (h : x < 3*a/2) : 0 < zed a x :=
  div_pos (sub_pos.mpr (one_lt_cosh.mpr (by positivity))) (sub_pos.mpr (t_lt hx h))

lemma zed_lt {x y a : ℝ} (hx : 0 < x) (xy : x < y) (hy : y < 3*a/2) :
    zed a x < zed a y := by
  have e := cosh_strictMonoOn (show 0 ≤ 2*x by linarith) (show 0 ≤ 2*y by linarith)
    (by linarith)
  unfold zed
  rw [div_lt_div_iff₀ (sub_pos.mpr (t_lt hx (xy.trans hy))) (sub_pos.mpr (t_lt (hx.trans xy) hy))]
  have b := one_lt_cosh.mpr (show 3*a ≠ 0 by linarith)
  linarith [mul_pos (sub_pos.mpr e) (sub_pos.mpr b)]

lemma toQ {x a : ℝ} (hx : 0 < x) (h : x < 3*a/2) (e : J a x = 0) :
    Q (cc (cosh a-1)) (dd (cosh a-1)) (bb (cosh a-1)) (zed a x) = 0 := by
  have c (v : ℝ) : 2*cosh v^2-1 = cosh (2*v) := by
    rw [cosh_two_mul]
    linarith [cosh_sq_sub_sinh_sq v]
  unfold dd cc bb
  rw [show 1+(cosh a-1) = cosh a by ring,c,c,← cosh_three_mul]
  apply homogenize (cosh_pos _) (cosh_pos _) (cosh_pos _) (zed_pos hx h) _ (j_rat hx e)
  have hh := (sub_pos.mpr (t_lt hx h)).ne'
  unfold zed
  field_simp
  ring

theorem inner_bound {a u v w : ℝ} (ha : 0 < a) (hu : 0 < u)
    (uv : u < v) (vw : v < w) (hw : w < 3*a/2)
    (eu : J a u = 0) (ev : J a v = 0) (ew : J a w = 0) : False :=
  noThreeQ (sub_pos.mpr (one_lt_cosh.mpr ha.ne')) (zed_pos hu (uv.trans (vw.trans hw)))
    (zed_lt hu uv (vw.trans hw)) (zed_lt (hu.trans uv) vw hw)
    (toQ hu (uv.trans (vw.trans hw)) eu) (toQ (hu.trans uv) (vw.trans hw) ev)
    (toQ (hu.trans (uv.trans vw)) hw ew)
end Five

end

-- Interlace

noncomputable section
open Real Set
namespace Five

lemma phi_neg (x : ℝ) : phi (-x) = -phi x := by simp [phi,D,tanh_neg]

lemma J_edge {a : ℝ} (ha : 0 < a) : 0 < J a (3*a/2) := by
  unfold J sum5
  rw [show 3*a/2-2*a = -(3*a/2-a) by ring,phi_neg,neg_add_cancel,zero_add]
  exact add_pos (add_pos (phi_pos (by linarith)) (phi_pos (by linarith))) (phi_pos (by linarith))

lemma J_far {x a : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (h : 2*a ≤ x) : 0 < J a x := by
  have u : 0 ≤ phi (x-2*a) := by
    rcases h.eq_or_lt with e|e
    · rw [← e,sub_self,phi,tanh_zero,zero_mul]
    · exact (phi_pos (sub_pos.mpr e)).le
  unfold J sum5
  exact add_pos (add_pos (add_pos (add_pos_of_nonneg_of_pos u
    (phi_pos (by linarith))) (phi_pos hx)) (phi_pos (by linarith))) (phi_pos (by linarith))

lemma J_split {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (e : J a x = 0) :
    (x < 3*a/2 ∨ 3*a/2 < x) ∧ x < 2*a := by
  have ne : x ≠ 3*a/2 := fun ee => (J_edge ha).ne' (ee ▸ e)
  exact ⟨lt_or_gt_of_ne ne,lt_of_not_ge fun h => (J_far ha.le hx h).ne' e⟩

lemma atMostFour {a x y z v w : ℝ} (ha : 0 < a) (hx : 0 < x)
    (xy : x < y) (yz : y < z) (zv : z < v) (vw : v < w)
    (ex : J a x = 0) (ey : J a y = 0) (ez : J a z = 0)
    (ev : J a v = 0) (ew : J a w = 0) : False := by
  rcases (J_split ha (hx.trans (xy.trans yz)) ez).1 with h|h
  · exact inner_bound ha hx xy yz h ex ey ez
  exact outer_bound ha h zv vw (J_split ha (by linarith) ew).2 ez ev ew

theorem splitFour {a x y z v : ℝ} (ha : 0 < a) (hx : 0 < x)
    (xy : x < y) (yz : y < z) (zv : z < v)
    (ex : J a x = 0) (ey : J a y = 0) (ez : J a z = 0)
    (ev : J a v = 0) : y < 3*a/2 ∧ 3*a/2 < z ∧ v < 2*a := by
  have hv := (J_split ha (by linarith) ev).2
  exact ⟨(J_split ha (hx.trans xy) ey).1.resolve_right
    (fun h => outer_bound ha h yz zv hv ey ez ev),
    (J_split ha (by linarith) ez).1.resolve_left
    (fun h => inner_bound ha hx xy yz h ex ey ez),hv⟩

lemma far_anti {a b : ℝ} (hb : 0 < b) (h : ∀ x, b < x → 0 < J a x) :
    StrictAntiOn (K a) (Ici b) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuous_iff_continuousAt.mpr fun x => (dK a x).continuousAt).continuousOn
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  rw [(dK a x).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hb.trans hx)) (h x hx)

lemma after_last {a x y z v : ℝ} (ha : 0 < a) (hx : 0 < x)
    (xy : x < y) (yz : y < z) (zv : z < v)
    (ex : J a x = 0) (ey : J a y = 0) (ez : J a z = 0)
    (ev : J a v = 0) : StrictAntiOn (K a) (Ici v) := by
  apply far_anti (by linarith)
  intro t ht
  rcases le_or_gt (2*a) t with h|h
  · exact J_far ha.le (by linarith) h
  by_contra! e
  have c : Continuous (J a) := by
    have cp : Continuous phi := continuous_iff_continuousAt.mpr fun r =>
      ((dT r).mul (dD r)).continuousAt
    unfold J sum5
    fun_prop
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc h.le c.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨e,(J_far ha.le (by linarith) le_rfl).le⟩)
  exact atMostFour ha hx xy yz zv (ht.trans_le hw.1) ex ey ez ev ew

theorem outer_peak {a c : ℝ} (ha : 0 ≤ a) (h : hasFive a c) :
    0 < a ∧ ∃ w z, 3*a/2 < w ∧ w < z ∧ z < 2*a ∧
      J a w = 0 ∧ J a z = 0 ∧ 0 < K a z := by
  obtain ⟨x,y,z,t,r,hx,hy,hz,ht,hr,e,f,g,l,m⟩ := h
  obtain ⟨p,⟨p₁,p₂⟩,hp⟩ := betweenZeros hx hy e f
  obtain ⟨q,⟨q₁,q₂⟩,hq⟩ := betweenZeros (hx.trans hy) hz f g
  obtain ⟨s,⟨s₁,s₂⟩,hs⟩ := betweenZeros ((hx.trans hy).trans hz) ht g l
  obtain ⟨v,⟨v₁,_⟩,hv⟩ := betweenZeros (((hx.trans hy).trans hz).trans ht) hr l m
  obtain ⟨i,⟨i₁,i₂⟩,hi⟩ := betweenK (le_refl 0) (hx.trans p₁) (K_zero a) hp
  obtain ⟨j,⟨j₁,j₂⟩,hj⟩ := betweenK (hx.trans p₁).le (p₂.trans q₁) hp hq
  obtain ⟨k,⟨k₁,k₂⟩,hk⟩ := betweenK (by linarith) (q₂.trans s₁) hq hs
  obtain ⟨n,⟨n₁,n₂⟩,hn⟩ := betweenK (by linarith) (s₂.trans v₁) hs hv
  have ap : 0 < a := by
    by_contra! h
    exact (J_far ha i₁ (by linarith)).ne' hi
  obtain ⟨_,kl,nl⟩ := splitFour ap i₁ (i₂.trans j₁) (j₂.trans k₁) (k₂.trans n₁) hi hj hk hn
  have mon := after_last ap i₁ (i₂.trans j₁) (j₂.trans k₁) (k₂.trans n₁) hi hj hk hn
  exact ⟨ap,k,n,kl,k₂.trans n₁,nl,hk,hn,hv ▸ mon (le_refl n) n₂.le n₂⟩

end Five


end

-- Grid

noncomputable section
open Real Set
namespace Five

lemma exponential_grid :
    10202013400/10000000000 ≤ exp (1/50) ∧ exp (1/50) ≤ 10202013401/10000000000 := by
  have h := Real.exp_bound (x := 1/50) (n := 7) (by rw [abs_of_pos (by positivity)]; norm_num) (by decide)
  rw [abs_le,abs_of_pos (by positivity : (0:ℝ)<1/50)] at h
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  constructor <;> linarith

lemma T_exp (x : ℝ) : tanh x = (exp (2*x)-1)/(exp (2*x)+1) := by
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,two_mul,exp_add,exp_neg]
  have := exp_pos x
  field_simp

def L : ℕ := 10202013400
def U : ℕ := 10202013401
def M : ℕ := 10000000000

def GridBound (n l u : ℕ) : Prop :=
  M * (L^n - M^n) ≥ l * (L^n + M^n) ∧
  M * (U^n - M^n) ≤ u * (U^n + M^n)

instance (n l u : ℕ) : Decidable (GridBound n l u) := by
  unfold GridBound
  infer_instance

lemma T_grid {n l u : ℕ} (h : GridBound n l u) :
    (l:ℝ)/M ≤ tanh ((n:ℝ)/100) ∧ tanh ((n:ℝ)/100) ≤ (u:ℝ)/M := by
  have mp : (0:ℝ) < M := by unfold M; norm_num
  have ll : M ≤ L := by decide
  have uu : M ≤ U := by decide
  have lp : M^n ≤ L^n := Nat.pow_le_pow_left ll n
  have up : M^n ≤ U^n := Nat.pow_le_pow_left uu n
  have el : (L:ℝ)/M ≤ exp (1/50) := by
    norm_num [L,M]
    linarith only [exponential_grid.1]
  have eu : exp (1/50) ≤ (U:ℝ)/M := by
    norm_num [U,M]
    exact exponential_grid.2
  have hl := pow_le_pow_left₀ (by positivity) el n
  have hu := pow_le_pow_left₀ (exp_pos _).le eu n
  rw [div_pow,div_le_iff₀ (pow_pos mp n)] at hl
  rw [div_pow,le_div_iff₀ (pow_pos mp n)] at hu
  have h1 := Nat.cast_le (α := ℝ) |>.mpr h.1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr h.2
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub lp] at h1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub up] at h2
  push_cast at h1 h2
  rw [T_exp,show 2*((n:ℝ)/100) = (n:ℝ)*(1/50) by ring, exp_nat_mul]
  let e := exp (1/50)^n
  have ep : 0 < e := pow_pos (exp_pos _) _
  have lpos : (0:ℝ) < L^n + (M:ℝ)^n := by positivity
  have upos : (0:ℝ) < U^n + (M:ℝ)^n := by positivity
  change (l:ℝ)/M ≤ (e-1)/(e+1) ∧ (e-1)/(e+1) ≤ (u:ℝ)/M
  constructor
  · apply le_trans (b := ((L:ℝ)^n-(M:ℝ)^n)/((L:ℝ)^n+(M:ℝ)^n))
    · rw [div_le_div_iff₀ mp lpos]
      linarith only [h1]
    · rw [div_le_div_iff₀ lpos (by positivity)]
      change (L:ℝ)^n ≤ e*(M:ℝ)^n at hl
      linarith only [hl]
  · apply le_trans (b := ((U:ℝ)^n-(M:ℝ)^n)/((U:ℝ)^n+(M:ℝ)^n))
    · rw [div_le_div_iff₀ (by positivity) upos]
      change e*(M:ℝ)^n ≤ (U:ℝ)^n at hu
      linarith only [hu]
    · rw [div_le_div_iff₀ upos mp]
      linarith only [h2]

end Five


end
