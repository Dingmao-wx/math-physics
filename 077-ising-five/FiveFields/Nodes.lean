import FiveFields.Geometry

-- Nodes
noncomputable section
open Real Set
namespace Five

def low (n : ℕ) := M * (L^n-M^n) / (L^n+M^n)
def high (n : ℕ) := M * (U^n-M^n) / (U^n+M^n) + 1

theorem node (n : ℕ) :
    (low n:ℝ)/M ≤ tanh ((n:ℝ)/100) ∧ tanh ((n:ℝ)/100) ≤ (high n:ℝ)/M := by
  apply T_grid
  constructor
  · exact Nat.div_mul_le_self _ _
  exact (Nat.lt_mul_div_succ _ (show 0 < U^n+M^n by unfold U M; positivity)).le.trans_eq
    (Nat.mul_comm _ _)

def FL (a y : ℕ) :=
  let s := low (a-y) + low (2*a-y) + low (3*a-y) + low (4*a-y)
  let d := low y ^ 2 + low (a-y) ^ 2 + low (2*a-y) ^ 2 + low (3*a-y) ^ 2 + low (4*a-y) ^ 2
  (100*M*s + (2*a-y)*d, 100*M*high y + (2*a-y)*5*M^2)

def checkF (a y e : ℕ) := decide ((FL a y).2 + e*M^2/10000 < (FL a y).1)

def UN (a : ℕ) :=
  a*(low 34 + low (a+34) + low (2*a+34) + low (3*a+34))
def UD (a : ℕ) := a*high (a-34) + 2*(a+34)*M
def lp (a : ℕ) := high (a-48)+high (2*a-48)+high (3*a-48)
def lm (a : ℕ) := low (a+48)+low 48
def CN (a : ℕ) := (a-48)*(low (4*a-36)+low (a+36)) + a*lm a
def CD (a : ℕ) := a*lp a
def BN (a y : ℕ) :=
  (a-48)*(low (a-y)+low (2*a-y)+low (3*a-y)+low (4*a-y)) + (2*a-y)*lm a
def BD (a y : ℕ) := (a-48)*high y + (2*a-y)*lp a

def checkRow (a e : ℕ) :=
  decide (UD a + e * M/10000 < UN a) && decide (CD a + e*M/10000 < CN a) &&
  [0,6,12,18,24,30,36].all (fun y => decide (BD a y + e*M/10000 < BN a y))

theorem F_table :
    [130,140,150,160,165].all (fun a =>
      [0,10,20,30,40,50,60,70,80,90].all (fun y => checkF a y 75000)) = true ∧
    [0,4,8,12,16,20].all (fun y => checkF 172 y 5800) = true := by
  decide +kernel

theorem B_table :
    [172,176].all (fun a => checkRow a 2500) = true ∧
    [180,190,200,210,220,230,240,250].all (fun a => checkRow a 18000) = true := by
  decide +kernel

end Five

end

-- RealNodes
noncomputable section
open Real Set
namespace Five

def F (a y : ℝ) := K a (2*a-y)
def Tn (n : ℕ) := tanh ((n:ℝ)/100)
def ln (n : ℕ) := (low n : ℝ)/10000000000
def un (n : ℕ) := (high n : ℝ)/10000000000

lemma intervalN (n : ℕ) : ln n ≤ Tn n ∧ Tn n ≤ un n := by
  simpa only [ln,Tn,un,M,Nat.cast_ofNat] using node n

lemma lowSq (n : ℕ) : ln n ^ 2 ≤ Tn n ^ 2 :=
  pow_le_pow_left₀ (by unfold ln; positivity) (intervalN n).1 _

lemma scaledF {a y : ℕ} (h : y ≤ a) :
    F (a/100) (y/100) =
      ((2*(a:ℝ)-y)/100) * (5-(Tn y^2+Tn (a-y)^2+Tn (2*a-y)^2+
        Tn (3*a-y)^2+Tn (4*a-y)^2)) + Tn y -
      (Tn (a-y)+Tn (2*a-y)+Tn (3*a-y)+Tn (4*a-y)) := by
  unfold F K S G sum5 D Tn
  rw [Nat.cast_sub h,Nat.cast_sub (by omega : y ≤ 2*a),Nat.cast_sub (by omega : y ≤ 3*a),
    Nat.cast_sub (by omega : y ≤ 4*a)]
  push_cast
  rw [show 2*((a:ℝ)/100)-y/100-2*(a/100) = -(y/100) by ring,tanh_neg,
    show 2*((a:ℝ)/100)-y/100-a/100 = (a-y)/100 by ring,
    show 2*((a:ℝ)/100)-y/100+a/100 = (3*a-y)/100 by ring,
    show 2*((a:ℝ)/100)-y/100+2*(a/100) = (4*a-y)/100 by ring,
    show 2*((a:ℝ)/100)-y/100 = (2*a-y)/100 by ring]
  ring

theorem F_node {a y e : ℕ} (h : y ≤ a) (he : checkF a y e = true) :
    F (a/100) (y/100) < -(e:ℝ)/1000000 := by
  have h₂ : y ≤ 2*a := by omega
  have hp : 0 ≤ (2*(a:ℝ)-y)/100 := by
    have hy : (y:ℝ) ≤ a := by exact_mod_cast h
    linarith
  rw [scaledF h]
  have hs := add_le_add (add_le_add (add_le_add (add_le_add (lowSq y) (lowSq (a-y)))
    (lowSq (2*a-y))) (lowSq (3*a-y))) (lowSq (4*a-y))
  have ht := add_le_add (add_le_add (add_le_add (intervalN (a-y)).1
    (intervalN (2*a-y)).1) (intervalN (3*a-y)).1) (intervalN (4*a-y)).1
  apply lt_of_le_of_lt (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hs 5) hp) (intervalN y).2) ht)
  unfold checkF at he
  have hk := of_decide_eq_true he
  have hd : e*M^2/10000 = e*10000000000000000 := by
    rw [show M^2 = 10000000000000000*10000 by decide,← mul_assoc,Nat.mul_div_cancel _ (by decide)]
  rw [hd] at hk
  have hk' := (Nat.cast_lt (α := ℝ)).mpr hk
  simp only [FL,M,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub h₂] at hk'
  unfold ln un
  linarith only [hk']

end Five

end

-- RealRows
noncomputable section
open Real Set
namespace Five

def PP (a : ℝ) := S a (a-48/100)
def ZZ (a y : ℝ) := S a (2*a-y)
def BB (a y : ℝ) := (a-48/100)*ZZ a y-(2*a-y)*PP a
def UU (a : ℝ) := a*S a (a+34/100)-2*(a+34/100)
def VV (a : ℝ) := tanh (4*a-36/100) + tanh (a+36/100)
def CC (a : ℝ) := (a-48/100)*VV a - a*PP a

lemma P_bound {a : ℕ} (ha : 48 ≤ a) :
    PP (a/100) ≤ ((lp a:ℝ)-lm a)/10000000000 := by
  have h2 : 48 ≤ 2*a := by omega
  have h3 : 48 ≤ 3*a := by omega
  have e : PP (a/100) = Tn (a-48)+Tn (2*a-48)+Tn (3*a-48) - Tn (a+48) - Tn 48 := by
    unfold PP S sum5 Tn
    rw [Nat.cast_sub ha,Nat.cast_sub h2,Nat.cast_sub h3]
    push_cast
    rw [show (a:ℝ)/100-48/100-2*(a/100) = -((a+48)/100) by ring,
      show (a:ℝ)/100-48/100-a/100 = -(48/100) by ring,tanh_neg,tanh_neg,
      show (a:ℝ)/100-48/100+a/100 = (2*a-48)/100 by ring,
      show (a:ℝ)/100-48/100+2*(a/100) = (3*a-48)/100 by ring,
      show (a:ℝ)/100-48/100 = (a-48)/100 by ring]
    ring
  rw [e]
  have h := sub_le_sub (sub_le_sub (add_le_add (add_le_add (intervalN (a-48)).2
    (intervalN (2*a-48)).2) (intervalN (3*a-48)).2) (intervalN (a+48)).1) (intervalN 48).1
  unfold lp lm
  push_cast
  unfold ln un at h
  linarith only [h]

lemma Z_bound {a y : ℕ} (h : y ≤ a) :
    ln (a-y)+ln (2*a-y)+ln (3*a-y)+ln (4*a-y)-un y ≤ ZZ (a/100) (y/100) := by
  have e : ZZ (a/100) (y/100) =
      Tn (a-y)+Tn (2*a-y)+Tn (3*a-y)+Tn (4*a-y)-Tn y := by
    unfold ZZ S sum5 Tn
    rw [Nat.cast_sub h,Nat.cast_sub (by omega : y ≤ 2*a),Nat.cast_sub (by omega : y ≤ 3*a),
      Nat.cast_sub (by omega : y ≤ 4*a)]
    push_cast
    rw [show 2*((a:ℝ)/100)-y/100-2*(a/100) = -(y/100) by ring,tanh_neg,
      show 2*((a:ℝ)/100)-y/100-a/100 = (a-y)/100 by ring,
      show 2*((a:ℝ)/100)-y/100+a/100 = (3*a-y)/100 by ring,
      show 2*((a:ℝ)/100)-y/100+2*(a/100) = (4*a-y)/100 by ring,
      show 2*((a:ℝ)/100)-y/100 = (2*a-y)/100 by ring]
    ring
  rw [e]
  exact sub_le_sub (add_le_add (add_le_add (add_le_add (intervalN _).1
    (intervalN _).1) (intervalN _).1) (intervalN _).1) (intervalN _).2

lemma castCheck {m n e : ℕ} (h : m + e*M/10000 < n) :
    (m:ℝ) + e * 1000000 < n := by
  have hd : e*M/10000 = e*1000000 := by
    rw [show M = 1000000*10000 by decide,← mul_assoc,Nat.mul_div_cancel _ (by decide)]
  rw [hd] at h
  exact_mod_cast h

theorem B_node {a y e : ℕ} (ha : 48 ≤ a) (hy : y ≤ a)
    (h : BD a y + e*M/10000 < BN a y) : (e:ℝ)/1000000 < BB (a/100) (y/100) := by
  have k := castCheck h
  unfold BD BN at k
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ha,
    Nat.cast_sub (by omega : y ≤ 2*a)] at k
  have i : (48:ℝ) ≤ a := by exact_mod_cast ha
  have j : (y:ℝ) ≤ a := by exact_mod_cast hy
  unfold BB
  apply lt_of_lt_of_le _ (sub_le_sub
    (mul_le_mul_of_nonneg_left (Z_bound hy) (by linarith))
    (mul_le_mul_of_nonneg_left (P_bound ha) (by linarith)))
  unfold ln un
  linarith only [k]

theorem C_node {a e : ℕ} (ha : 48 ≤ a) (h : CD a + e*M/10000 < CN a) :
    (e:ℝ)/1000000 < CC (a/100) := by
  have k := castCheck h
  unfold CD CN at k
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub ha] at k
  have i : (48:ℝ) ≤ a := by exact_mod_cast ha
  have v : ln (4*a-36) + ln (a+36) ≤ VV (a/100) := by
    have g := add_le_add (intervalN (4*a-36)).1 (intervalN (a+36)).1
    unfold Tn at g
    rw [Nat.cast_sub (by omega : 36 ≤ 4*a)] at g
    push_cast at g
    unfold VV
    rw [show 4*((a:ℝ)/100)-36/100 = (4*a-36)/100 by ring,
      show (a:ℝ)/100+36/100 = (a+36)/100 by ring]
    exact g
  unfold CC
  apply lt_of_lt_of_le _ (sub_le_sub
    (mul_le_mul_of_nonneg_left v (by linarith))
    (mul_le_mul_of_nonneg_left (P_bound ha) (by linarith)))
  unfold ln
  linarith only [k]

theorem U_node {a e : ℕ} (ha : 48 ≤ a) (h : UD a + e*M/10000 < UN a) :
    (e:ℝ)/1000000 < UU (a/100) := by
  have k := castCheck h
  unfold UD UN M at k
  push_cast at k
  have v : ln 34 + ln (a+34) + ln (2*a+34) + ln (3*a+34) - un (a-34) ≤
      S (a/100) (a/100+34/100) := by
    have g := sub_le_sub (add_le_add (add_le_add (add_le_add (intervalN 34).1
      (intervalN (a+34)).1) (intervalN (2*a+34)).1) (intervalN (3*a+34)).1) (intervalN (a-34)).2
    unfold Tn at g
    rw [Nat.cast_sub (by omega : 34 ≤ a)] at g
    push_cast at g
    unfold S sum5
    rw [show (a:ℝ)/100+34/100-2*(a/100) = -((a-34)/100) by ring,tanh_neg,
      show (a:ℝ)/100+34/100-a/100 = 34/100 by ring,
      show (a:ℝ)/100+34/100+a/100 = (2*a+34)/100 by ring,
      show (a:ℝ)/100+34/100+2*(a/100) = (3*a+34)/100 by ring,
      show (a:ℝ)/100+34/100 = (a+34)/100 by ring]
    linarith only [g]
  unfold UU
  apply lt_of_lt_of_le _ (sub_le_sub (mul_le_mul_of_nonneg_left v (by positivity)) le_rfl)
  unfold ln un
  linarith only [k]

end Five

end

-- Interpolate
noncomputable section
open Real Set
namespace Five

def Curved (f : ℝ → ℝ) (b l u : ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ (∀ x, HasDerivAt g (h x) x) ∧
    ∀ x ∈ Icc l u, h x ≤ b

lemma corrected {f : ℝ → ℝ} {b l u : ℝ} (hc : Curved f b l u) :
    ConcaveOn ℝ (Icc l u) (fun x => f x - b/2*x^2) := by
  obtain ⟨g,h,df,dg,hh⟩ := hc
  let r := fun x => f x - b/2*x^2
  have dr (x : ℝ) : HasDerivAt r (g x - b*x) x := by
    convert (df x).sub (((hasDerivAt_id' x).pow 2).const_mul (b/2)) using 1
    norm_num
    ring
  have dd (x : ℝ) : HasDerivAt (deriv r) (h x-b) x := by
    rw [show deriv r = fun t => g t-b*t from funext fun t => (dr t).deriv]
    simpa only [mul_one] using (dg x).sub ((hasDerivAt_id' x).const_mul b)
  apply concaveOn_of_deriv2_nonpos' (f := r) (convex_Icc _ _)
    (fun x _ => (dr x).differentiableAt.differentiableWithinAt)
    (fun x _ => (dd x).differentiableAt.differentiableWithinAt)
  intro x hx
  change deriv (deriv r) x ≤ 0
  rw [(dd x).deriv]
  exact sub_nonpos.mpr (hh x hx)

theorem interpolate {f : ℝ → ℝ} {b l u e x : ℝ} (hc : Curved f b l u)
    (hb : 0 ≤ b) (hl : e ≤ f l) (hu : e ≤ f u) (hx : x ∈ Icc l u) :
    e - b*(u-l)^2/8 ≤ f x := by
  obtain ⟨xl,xu⟩ := hx
  rcases (xl.trans xu).eq_or_lt with he|h
  · have := le_antisymm xl (xu.trans he.ge)
    subst x
    simpa [he] using hu
  have hd := sub_pos.mpr h
  have p := div_nonneg (sub_nonneg.mpr xu) hd.le
  have q := div_nonneg (sub_nonneg.mpr xl) hd.le
  have s : (u-x)/(u-l)+(x-l)/(u-l)=1 := by field_simp
  have k := (corrected hc).2 (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) p q s
  simp only [smul_eq_mul] at k
  rw [show (u-x)/(u-l)*l+(x-l)/(u-l)*u=x by field_simp; ring] at k
  have aux : e - b/2*((x-l)*(u-x)+x^2) ≤ f x - b/2*x^2 := by
    apply le_trans _ k
    have eq : e - b/2*((x-l)*(u-x)+x^2) =
        (u-x)/(u-l)*(e-b/2*l^2)+(x-l)/(u-l)*(e-b/2*u^2) := by field_simp; ring
    rw [eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub hl le_rfl) p)
      (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) q)
  linarith [mul_nonneg hb (sq_nonneg (2*x-u-l))]

lemma subrange {f : ℝ → ℝ} {b l u x y : ℝ} (hc : Curved f b l u) (hl : l ≤ x)
    (hu : y ≤ u) : Curved f b x y := by
  obtain ⟨g,h,df,dg,hh⟩ := hc
  exact ⟨g,h,df,dg,fun t ht => hh t ⟨hl.trans ht.1,ht.2.trans hu⟩⟩

def Mesh (d : ℕ) : List ℕ → Prop
| [] => True
| [_] => True
| x::y::zs => x ≤ y ∧ y ≤ x+d ∧ Mesh d (y::zs)

theorem cover (d l : ℕ) (t : List ℕ) (m : Mesh d (l::t)) (u : ℕ) (hu : u ∈ l::t)
    {x : ℝ} (hx : x ∈ Icc (l/100 : ℝ) (u/100)) :
    ∃ i ∈ l::t, ∃ j ∈ l::t, x ∈ Icc (i/100 : ℝ) (j/100) ∧ j ≤ i+d := by
  induction t generalizing l with
  | nil =>
    simp only [List.mem_singleton] at hu
    subst u
    exact ⟨l,by simp,l,by simp,hx,by omega⟩
  | cons y zs ih =>
    rw [Mesh] at m
    rcases le_total x ((y:ℝ)/100) with h|h
    · exact ⟨l,by simp,y,by simp,⟨hx.1,h⟩,m.2.1⟩
    rcases List.mem_cons.mp hu with h'|h'
    · subst u
      exact ⟨l,by simp,l,by simp,hx,by omega⟩
    obtain ⟨i,hi,j,hj,hij,e⟩ := ih y m.2.2 h' ⟨h,hx.2⟩
    exact ⟨i,List.mem_cons_of_mem _ hi,j,List.mem_cons_of_mem _ hj,hij,e⟩
end Five


end
