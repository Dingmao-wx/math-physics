import Tunnel
import Mathlib.Analysis.SpecialFunctions.Exponential
noncomputable section
namespace Tunnel
variable {m R d : ℝ}

lemma interp {U V W Y Z r s a b c R₁ S₁ A₁ B₁ C₁ : ℝ} (rs : r < s) (sa : s < a) (ab : a < b) (bc : b < c)
    (er : R₁*((r-s)*(r-a)*(r-b)*(r-c)) = q4 U V W Y Z r)
    (es : S₁*((s-r)*(s-a)*(s-b)*(s-c)) = q4 U V W Y Z s)
    (ea : A₁*((a-r)*(a-s)*(a-b)*(a-c)) = q4 U V W Y Z a)
    (eb : B₁*((b-r)*(b-s)*(b-a)*(b-c)) = q4 U V W Y Z b)
    (ec : C₁*((c-r)*(c-s)*(c-a)*(c-b)) = q4 U V W Y Z c) :
    R₁+S₁+A₁+B₁+C₁ = U := by
  let f := q4 (R₁+S₁+A₁+B₁+C₁-U)
    (-(R₁*(s+a+b+c)+S₁*(r+a+b+c)+A₁*(r+s+b+c)+B₁*(r+s+a+c)+C₁*(r+s+a+b)+V))
    (R₁*(s*a+s*b+s*c+a*b+a*c+b*c)+S₁*(r*a+r*b+r*c+a*b+a*c+b*c)+A₁*(r*s+r*b+r*c+s*b+s*c+b*c)+B₁*(r*s+r*a+r*c+s*a+s*c+a*c)+C₁*(r*s+r*a+r*b+s*a+s*b+a*b)-W)
    (-(R₁*(s*a*b+s*a*c+s*b*c+a*b*c)+S₁*(r*a*b+r*a*c+r*b*c+a*b*c)+A₁*(r*s*b+r*s*c+r*b*c+s*b*c)+B₁*(r*s*a+r*s*c+r*a*c+s*a*c)+C₁*(r*s*a+r*s*b+r*a*b+s*a*b)+Y))
    (R₁*(s*a*b*c)+S₁*(r*a*b*c)+A₁*(r*s*b*c)+B₁*(r*s*a*c)+C₁*(r*s*a*b)-Z)
  have ef (x : ℝ) : f x = (R₁*((x-s)*(x-a)*(x-b)*(x-c)))+
    (S₁*((x-r)*(x-a)*(x-b)*(x-c)))+
    (A₁*((x-r)*(x-s)*(x-b)*(x-c)))+
    (B₁*((x-r)*(x-s)*(x-a)*(x-c)))+
    (C₁*((x-r)*(x-s)*(x-a)*(x-b)))-q4 U V W Y Z x := by
    unfold f q4
    ring
  have e0 : f r = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,er,sub_self]
  have e1 : f s = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,es,sub_self]
  have e2 : f a = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,ea,sub_self]
  have e3 : f b = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,eb,sub_self]
  have e4 : f c = 0 := by simp only [ef,sub_self,mul_zero,zero_mul,zero_add,add_zero,ec,sub_self]
  exact sub_eq_zero.mp (vanish rs sa ab bc e0 e1 e2 e3 e4).1



def combo (q : Spectrum m R d) (f : ℝ → ℝ) :=
  wt m R d q.r * f q.r +
  wt m R d q.s * f q.s +
  wt m R d q.a * f q.a +
  wt m R d q.b * f q.b +
  wt m R d q.c * f q.c

lemma moment (q : Spectrum m R d) (f : ℝ → ℝ) (U V W Y Z : ℝ)
    (h : ∀ x, P m R d x = 0 → x*f x=q4 U V W Y Z x) : combo q f = U := by
  obtain ⟨r,s,a,b,c,rs,sn,ap,ab,bc,b2,dw,er,es,ea,eb,ec⟩ := q
  have sa := sn.trans_lt ap
  have e := factors rs sa ab bc er es ea eb ec
  change wt m R d r * f r + wt m R d s * f s + wt m R d a * f a + wt m R d b * f b + wt m R d c * f c = U
  apply interp (V:=V) (W:=W) (Y:=Y) (Z:=Z) rs sa ab bc
  · have ed : dp m R d r = (r-s)*(r-a)*(r-b)*(r-c) := by
      apply slope_prod
      intro t
      rw [e]
    have nz : dp m R d r ≠ 0 := by
      rw [ed]
      repeat' apply mul_ne_zero
      all_goals linarith
    rw [←ed,←h r er,wt]
    field_simp
  · have ed : dp m R d s = (s-r)*(s-a)*(s-b)*(s-c) := by
      apply slope_prod
      intro t
      rw [e]
      ring
    have nz : dp m R d s ≠ 0 := by
      rw [ed]
      repeat' apply mul_ne_zero
      all_goals linarith
    rw [←ed,←h s es,wt]
    field_simp
  · have ed : dp m R d a = (a-r)*(a-s)*(a-b)*(a-c) := by
      apply slope_prod
      intro t
      rw [e]
      ring
    have nz : dp m R d a ≠ 0 := by
      rw [ed]
      repeat' apply mul_ne_zero
      all_goals linarith
    rw [←ed,←h a ea,wt]
    field_simp
  · have ed : dp m R d b = (b-r)*(b-s)*(b-a)*(b-c) := by
      apply slope_prod
      intro t
      rw [e]
      ring
    have nz : dp m R d b ≠ 0 := by
      rw [ed]
      repeat' apply mul_ne_zero
      all_goals linarith
    rw [←ed,←h b eb,wt]
    field_simp
  · have ed : dp m R d c = (c-r)*(c-s)*(c-a)*(c-b) := by
      apply slope_prod
      intro t
      rw [e]
      ring
    have nz : dp m R d c ≠ 0 := by
      rw [ed]
      repeat' apply mul_ne_zero
      all_goals linarith
    rw [←ed,←h c ec,wt]
    field_simp

-- Two leaves, the two neighbours and the total clique amplitude.
structure V where
  l : ℝ
  r : ℝ
  y : ℝ
  z : ℝ
  s : ℝ
  deriving Inhabited

def step (m R d : ℝ) (v : V) : V :=
  ⟨(R-1+d)*v.l+v.y,(R-1-d)*v.r+v.z,v.l+v.s-v.y,v.r+v.s-v.z,
    v.l+v.r+(m-1)*v.s⟩

def src : V := ⟨1,0,0,0,0⟩
def mode (m R d x : ℝ) : V :=
  let s := h R x+d*x
  let l := (x-m)*s-1
  ⟨l,1,(x-R-d)*l,x-R+d,s⟩

def plus (u v : V) : V := ⟨u.l+v.l,u.r+v.r,u.y+v.y,u.z+v.z,u.s+v.s⟩
def scale (a : ℝ) (v : V) : V := ⟨a*v.l,a*v.r,a*v.y,a*v.z,a*v.s⟩
lemma step_add (m R d : ℝ) (u v : V) : step m R d (plus u v) =
    plus (step m R d u) (step m R d v) := by
  simp only [step,plus,V.mk.injEq]
  repeat' first | constructor | ring1

lemma step_scale (m R d a : ℝ) (v : V) : step m R d (scale a v) =
    scale a (step m R d v) := by
  simp only [step,scale,V.mk.injEq]
  repeat' first | constructor | ring1

lemma step_mode {x : ℝ} (e : P m R d x=0) :
    step m R d (mode m R d x) = scale (x-1) (mode m R d x) := by
  simp only [step,mode,scale,V.mk.injEq]
  unfold P at e
  unfold h at *
  refine ⟨by ring,by ring,?_,by ring,by ring⟩
  linear_combination -e

def modeAt (m R d x : ℝ) (n : ℕ) := scale (wt m R d x * (x-1)^n) (mode m R d x)
def decomp (q : Spectrum m R d) (n : ℕ) := (plus (plus (plus (plus (modeAt m R d q.r n) (modeAt m R d q.s n)) (modeAt m R d q.a n)) (modeAt m R d q.b n)) (modeAt m R d q.c n))

lemma init (q : Spectrum m R d) : decomp q 0 = src := by
  simp only [decomp,modeAt,scale,plus,src,pow_zero,mul_one,V.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact moment q (fun x => (mode m R d x).l) 1 (d-R-m) (-1-m*(d-R)) (m-1) 0
      (by intro x _; simp only [mode,h,q4]; ring)
  · exact moment q (fun x => (mode m R d x).r) 0 0 0 1 0
      (by intro x _; simp only [mode,q4]; ring)
  · apply moment q (fun x => (mode m R d x).y) 0 1 (d-R-m+1) (-1-m*(d-R)+d-R) (m-2)
    intro x e
    unfold P at e
    simp only [mode,q4,h]
    unfold h at e
    linear_combination e
  · exact moment q (fun x => (mode m R d x).z) 0 0 1 (d-R) 0
      (by intro x _; simp only [mode,q4]; ring)
  · exact moment q (fun x => (mode m R d x).s) 0 1 (d-R) (-1) 0
      (by intro x _; simp only [mode,h,q4]; ring)

lemma step_at {x : ℝ} (e : P m R d x=0) (n : ℕ) :
    step m R d (modeAt m R d x n) = modeAt m R d x (n+1) := by
  unfold modeAt
  rw [step_scale,step_mode e,pow_succ]
  simp only [scale,V.mk.injEq,mul_assoc]


def orbit (m R d : ℝ) : ℕ → V
 | 0 => src
 | n+1 => step m R d (orbit m R d n)

theorem walk (q : Spectrum m R d) (n : ℕ) : orbit m R d n = decomp q n := by
  induction n with
  | zero => exact (init q).symm
  | succ n ih =>
    rw [orbit,ih]
    simp only [decomp,step_add,step_at q.er,step_at q.es,step_at q.ea,step_at q.eb,step_at q.ec]

def evolution (m R d t : ℝ) :=
    ∑' n : ℕ, ((orbit m R d n).r : ℂ) * ((t:ℂ)*Complex.I)^n / (n.factorial:ℂ)

lemma scalar_sum (w x t : ℝ) :
    HasSum (fun n : ℕ => ((w*(x-1)^n:ℝ):ℂ)*((t:ℂ)*Complex.I)^n/(n.factorial:ℂ))
      ((w:ℂ)*rot ((x-1)*t)) := by
  have e : rot ((x-1)*t) = Complex.exp ((((x-1)*t:ℝ):ℂ)*Complex.I) := by
    apply Complex.ext
    · exact (Complex.exp_ofReal_mul_I_re _).symm
    · exact (Complex.exp_ofReal_mul_I_im _).symm
  rw [e,Complex.exp_eq_exp_ℂ]
  apply HasSum.congr_fun ((NormedSpace.expSeries_div_hasSum_exp ℂ _).mul_left (w:ℂ))
  intro n
  push_cast
  simp only [mul_pow]
  ring

lemma rotation (x y : ℝ) : rot (x+y) = rot x*rot y := by
  apply Complex.ext <;> simp [rot,Real.cos_add,Real.sin_add]
  ring

theorem graph_signal (q : Spectrum m R d) (t : ℝ) :
    ‖evolution m R d t‖ = signal q t := by
  have H := (((((scalar_sum (wt m R d q.r) q.r t).add
    (scalar_sum (wt m R d q.s) q.s t)).add
    (scalar_sum (wt m R d q.a) q.a t)).add
    (scalar_sum (wt m R d q.b) q.b t)).add
    (scalar_sum (wt m R d q.c) q.c t))
  have eq : evolution m R d t = (wt m R d q.r:ℂ)*rot ((q.r-1)*t) +
      (wt m R d q.s:ℂ)*rot ((q.s-1)*t) +
      (wt m R d q.a:ℂ)*rot ((q.a-1)*t) +
      (wt m R d q.b:ℂ)*rot ((q.b-1)*t) +
      (wt m R d q.c:ℂ)*rot ((q.c-1)*t) := by
    unfold evolution
    rw [←H.tsum_eq]
    apply tsum_congr
    intro n
    rw [walk q]
    simp only [decomp,plus,modeAt,scale,mode,mul_one]
    push_cast
    ring
  have phase (x : ℂ) : ‖x‖ = ‖rot ((1-q.b)*t)*x‖ := by rw [norm_mul,unit_rot,one_mul]
  rw [eq,phase]
  unfold signal amp
  have aux (x w : ℝ) : rot ((1-q.b)*t)*((w:ℂ)*rot ((x-1)*t)) =
      (w:ℂ)*rot ((x-q.b)*t) := by
    rw [show (x-q.b)*t = (1-q.b)*t+(x-1)*t by ring,rotation]
    ring
  simp only [mul_add,aux,sub_self,zero_mul]
  have z : rot 0 = 1 := by apply Complex.ext <;> simp [rot]
  rw [z,mul_one]

end Tunnel
noncomputable section
namespace Tunnel

def peakAmplitude (m R d : ℝ) := ⨆ t : ℝ, ‖evolution m R d t‖

theorem clique_transfer {m R : ℝ} (hm : 2 ≤ m) (hr : 4 ≤ R) (d : ℝ) :
    ∃ q : Spectrum m R d,
      |peakAmplitude m R d - 2*mass q*rho (share q)| ≤ 10/R ∧
      (∀ t, |‖evolution m R d t‖ - mass q * ‖profile (share q) ((q.c-q.a)*t/2)‖| ≤ 10/R) ∧
      1/2 ≤ rho (share q) ∧ rho (share q) ≤ 1 ∧
      0 < mass q ∧ mass q ≤ 1/2 ∧
      min R (size m R d) ≤ 10*(2*den m q.b (D R d q.b))^4 ∧
      (|d| ≤ 1 → den m q.b (D R d q.b) ≤ 3+20*size m R d) ∧
      (∃ g j : ℝ, g^2+j^2=(q.b-q.a)*(q.c-q.b) ∧
        g*j=mass q*(q.b-q.a)*(q.c-q.b) ∧
        ∀ x l r z, tri (q.b-q.a) (q.c-q.b) g j x l r z →
          x*(x+(q.b-q.a))*(x-(q.c-q.b))*r=mass q*(q.b-q.a)*(q.c-q.b)) := by
  obtain ⟨q⟩ := exists_spectrum hm hr d
  obtain ⟨a,b⟩ := maximum hm hr q
  have up := sub_pos.mpr q.ab
  have vp := sub_pos.mpr q.bc
  have kp : 0 < share q := by unfold share; positivity
  have kl : share q < 1 := by
    unfold share
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have dp : 2 ≤ den m q.b (D R d q.b) := by
    have bp := q.ap.trans q.ab
    linarith [dpos q.dw q.b2 m, mul_nonneg bp.le q.dw,
      mul_nonneg (sq_nonneg (q.b*(q.b-m))) q.dw]
  have mp : 0 < mass q := one_div_pos.mpr (by linarith)
  have mu : mass q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) dp
  obtain ⟨w1,w2⟩ := window hr q.b2 q.eb q.dw
  refine ⟨q,?_,?_,floor_rho kp kl,rho_one _,mp,mu,w1,w2,realization up vp mp mu⟩
  · unfold peakAmplitude
    simp_rw [graph_signal q]
    exact a
  · intro t
    rw [graph_signal q]
    exact b t

#print axioms clique_transfer
#print axioms graph_signal
#print axioms full
#print axioms balanced
#print axioms odd_case
#print axioms residues
end Tunnel


noncomputable section
namespace Tunnel
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Leaves followed by the individual coordinates of the complete graph. -/
structure State (ι : Type) where
  l : ℝ
  r : ℝ
  f : ι → ℝ

def action (i j : ι) (Q d : ℝ) (v : State ι) : State ι :=
  ⟨(Q+d)*v.l+v.f i,(Q-d)*v.r+v.f j,fun k =>
    (∑ a, v.f a) - v.f k + (if k=i then v.l else 0) + (if k=j then v.r else 0)⟩

def shrink (i j : ι) (v : State ι) : V :=
  ⟨v.l,v.r,v.f i,v.f j,∑ a, v.f a⟩

lemma intertwine {i j : ι} (hij : i ≠ j) (Q d : ℝ) (v : State ι) :
    shrink i j (action i j Q d v) =
      step (Fintype.card ι) (Q+1) d (shrink i j v) := by
  simp [shrink,action,step,hij,hij.symm,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  repeat' first | constructor | ring1

def powers (i j : ι) (Q d : ℝ) : ℕ → State ι
 | 0 => ⟨1,0,fun _ => 0⟩
 | n+1 => action i j Q d (powers i j Q d n)

lemma reduce {i j : ι} (hij : i ≠ j) (Q d : ℝ) (n : ℕ) :
    shrink i j (powers i j Q d n) = orbit (Fintype.card ι) (Q+1) d n := by
  induction n with
  | zero => simp [powers,shrink,orbit,src]
  | succ n ih => rw [powers,intertwine hij,ih,orbit]

/-- The (target,source) entry of the matrix exponential, by its power series. -/
def transfer (i j : ι) (Q d t : ℝ) : ℂ :=
  ∑' n : ℕ, ((powers i j Q d n).r : ℂ) * ((t:ℂ)*Complex.I)^n / (n.factorial:ℂ)

lemma reduce_transfer {i j : ι} (hij : i ≠ j) (Q d t : ℝ) :
    transfer i j Q d t = evolution (Fintype.card ι) (Q+1) d t := by
  unfold transfer evolution
  apply tsum_congr
  intro n
  rw [←reduce hij]
  rfl

def fidelity (i j : ι) (Q d : ℝ) := ⨆ t : ℝ, ‖transfer i j Q d t‖^2

lemma square_peak {f : ℝ → ℝ} (nn : ∀ t, 0 ≤ f t) (hb : BddAbove (Set.range f)) :
    (⨆ t : ℝ, f t ^2) = (⨆ t, f t)^2 := by
  have u (t : ℝ) : f t^2 ≤ (⨆ t, f t)^2 :=
    pow_le_pow_left₀ (nn t) (le_ciSup hb t) _
  have b : BddAbove (Set.range (fun t => f t ^2)) := ⟨_,Set.forall_mem_range.mpr u⟩
  have hi : 0 ≤ ⨆ t, f t^2 := (sq_nonneg (f 0)).trans (le_ciSup b 0)
  apply le_antisymm (ciSup_le u)
  have lo : (⨆ t, f t) ≤ Real.sqrt (⨆ t, f t^2) := by
    apply ciSup_le
    intro t
    exact (Real.le_sqrt (nn t) hi).mpr (le_ciSup b t)
  exact (pow_le_pow_left₀ ((nn 0).trans (le_ciSup hb 0)) lo 2).trans_eq (Real.sq_sqrt hi)

theorem two_leaves {i j : ι} (hij : i ≠ j) {Q : ℝ} (hQ : 3 ≤ Q) (d : ℝ) :
    ∃ q : Spectrum (Fintype.card ι) (Q+1) d,
      |Real.sqrt (fidelity i j Q d) - 2*mass q*rho (share q)| ≤ 10/(Q+1) ∧
      (∀ t, |‖transfer i j Q d t‖ - mass q * ‖profile (share q) ((q.c-q.a)*t/2)‖| ≤ 10/(Q+1)) ∧
      1/2 ≤ rho (share q) ∧ rho (share q) ≤ 1 ∧
      0 < mass q ∧ mass q ≤ 1/2 ∧
      min (Q+1) (size (Fintype.card ι) (Q+1) d) ≤
        10*(2*den (Fintype.card ι) q.b (D (Q+1) d q.b))^4 ∧
      (|d| ≤ 1 → den (Fintype.card ι) q.b (D (Q+1) d q.b) ≤
        3+20*size (Fintype.card ι) (Q+1) d) := by
  letI : Nontrivial ι := ⟨⟨i,j,hij⟩⟩
  have hm : (2:ℝ) ≤ Fintype.card ι := by
    have hn : 2 ≤ Fintype.card ι := Fintype.one_lt_card
    exact_mod_cast hn
  obtain ⟨q,h1,h2,h3,h4,h5,h6,h7,h8,_⟩ :=
    clique_transfer hm (show 4 ≤ Q+1 by linarith) d
  have bdd : BddAbove (Set.range (fun t => ‖evolution (Fintype.card ι) (Q+1) d t‖)) := by
    refine ⟨2*mass q+10/(Q+1),?_⟩
    rintro _ ⟨t,rfl⟩
    have up := sub_pos.mpr q.ab
    have vp := sub_pos.mpr q.bc
    have kp : 0 < share q := by unfold share; positivity
    have kl : share q < 1 := by unfold share; rw [div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨n,hn⟩ := profile_peak kp kl ((q.c-q.a)*t/2)
    have ph : ‖profile (share q) ((q.c-q.a)*t/2)‖ ≤ 2 := hn.trans
      (by linarith [Real.abs_sin_le_one (share q*(n*Real.pi))])
    change ‖evolution (Fintype.card ι) (Q+1) d t‖ ≤ _
    linarith only [(abs_le.mp (h2 t)).2,mul_le_mul_of_nonneg_left ph h5.le]
  refine ⟨q,?_,?_,h3,h4,h5,h6,h7,h8⟩
  · unfold fidelity
    simp_rw [reduce_transfer hij]
    rw [square_peak (fun t => norm_nonneg _) bdd,Real.sqrt_sq
      (le_trans (norm_nonneg _) (le_ciSup bdd (0:ℝ)))]
    exact h1
  · intro t
    rw [reduce_transfer hij]
    exact h2 t

#print axioms two_leaves
end Tunnel

