import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

#eval Lean.versionString
noncomputable section

namespace Theta

structure Scale where
  z : ℝ
  pos : 0 < z
  small : z ≤ 1/32

theorem Scale.le (t : Scale) : t.z ≤ 1 := by linarith [t.small]

def B (m a : ℝ) := |a| ≤ m
variable {a b c d e f m n x y : ℝ} {t : Scale}

lemma B.up (h : B m a) (l : m ≤ n) : B n a := le_trans h l
lemma B.nn (h : B m a) : 0 ≤ m := le_trans (abs_nonneg _) h
lemma B.add (h : B m a) (k : B n b) : B (m+n) (a+b) :=
  le_trans (abs_add_le _ _) (add_le_add h k)
lemma B.mul (h : B m a) (k : B n b) : B (m*n) (a*b) := by
  unfold B at *
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
lemma B.neg (h : B m a) : B m (-a) := by simpa [B] using h
lemma bz (t : Scale) : B 1 t.z := by simpa [B,abs_of_pos t.pos] using t.le
lemma b0 (hm : 0 ≤ m) : B m 0 := by simpa [B]
lemma b1 : B 1 1 := by simp [B]

structure J (t : Scale) (m x a b c : ℝ) : Prop where
  A : B m a
  D : B m b
  C : B m c
  rem : ∃ r, B m r ∧ x = a + b*t.z + c*t.z^2 + r*t.z^3

lemma J.nn (h : J t m x a b c) : 0 ≤ m := h.A.nn
lemma J.up (h : J t m x a b c) (l : m ≤ n) : J t n x a b c := by
  obtain ⟨r,w,q⟩ := h.rem
  exact ⟨h.A.up l,h.D.up l,h.C.up l,r,w.up l,q⟩
lemma J.change (h : J t m x a b c) (lx : x=y) (la : a=d) (lb : b=e) (lc : c=f) :
    J t m y d e f := by rwa [← lx,← la,← lb,← lc]
lemma J.const (t : Scale) (h : B m a) : J t m a a 0 0 :=
  ⟨h,b0 h.nn,b0 h.nn,0,b0 h.nn,by ring⟩
lemma J.var (t : Scale) : J t 1 t.z 0 1 0 :=
  ⟨b0 zero_le_one,b1,b0 zero_le_one,0,b0 zero_le_one,by ring⟩
lemma J.val (h : J t m x a b c) : B (4*m) x := by
  obtain ⟨r,w,q⟩ := h.rem
  rw [q, pow_succ t.z 2, sq]
  exact (((h.A.add (h.D.mul (bz t))).add (h.C.mul ((bz t).mul (bz t)))).add
    (w.mul (((bz t).mul (bz t)).mul (bz t)))).up (by linarith)
lemma J.err (h : J t m x a b c) : |x - (a + b*t.z + c*t.z^2)| ≤ m*t.z^3 := by
  obtain ⟨r,w,q⟩ := h.rem
  rw [q,add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos t.pos 3)]
  exact mul_le_mul_of_nonneg_right w (pow_pos t.pos _).le
lemma J.add (h : J t m x a b c) (k : J t n y d e f) :
    J t (m+n) (x+y) (a+d) (b+e) (c+f) := by
  obtain ⟨r,w,q⟩ := h.rem
  obtain ⟨s,v,p⟩ := k.rem
  exact ⟨h.A.add k.A,h.D.add k.D,h.C.add k.C,r+s,w.add v,by rw [q,p]; ring⟩
lemma J.neg (h : J t m x a b c) : J t m (-x) (-a) (-b) (-c) := by
  obtain ⟨r,w,q⟩ := h.rem
  exact ⟨h.A.neg,h.D.neg,h.C.neg,-r,w.neg,by rw [q]; ring⟩
lemma J.mul (h : J t m x a b c) (k : J t n y d e f) :
    J t (10*m*n) (x*y) (a*d) (a*e+b*d) (a*f+b*e+c*d) := by
  obtain ⟨r,w,q⟩ := h.rem
  obtain ⟨s,v,p⟩ := k.rem
  have mn := mul_nonneg h.nn k.nn
  refine ⟨(h.A.mul k.A).up (by linarith),
    ((h.A.mul k.D).add (h.D.mul k.A)).up (by linarith),
    (((h.A.mul k.C).add (h.D.mul k.D)).add (h.C.mul k.A)).up (by linarith),
    a*s + b*(f+s*t.z) + c*(e+f*t.z+s*(t.z*t.z)) + r*y, ?_, ?_⟩
  · exact ((((h.A.mul v).add (h.D.mul (k.C.add (v.mul (bz t))))).add
      (h.C.mul ((k.D.add (k.C.mul (bz t))).add (v.mul ((bz t).mul (bz t)))))).add
      (w.mul k.val)).up (by linarith)
  · rw [q,p]; ring

def ib (m : ℝ) := 1+m+m*m+m
def invB (m : ℝ) := ib m + 2*(10*m*ib m)
lemma J.inv (h : J t m x a b c) (ha : 1 ≤ a) (hx : 1/2 ≤ x) :
    J t (invB m) (1/x) (1/a) (-(b*(1/a)*(1/a)))
      ((b*b*(1/a) + -c)*(1/a)*(1/a)) := by
  have ap : 0 < a := by linarith
  have xp : 0 < x := by linarith
  have w : B 1 (1/a) := by
    unfold B
    rw [abs_of_pos (by positivity), div_le_iff₀ ap]; linarith
  have hm := h.nn
  have mm := sq_nonneg m
  let p := 1/a
  let q := -(b*p*p)
  let r := (b*b*p + -c)*p*p
  have H : J t (ib m) (p+q*t.z+r*t.z^2) p q r :=
    ⟨w.up (by unfold ib; linarith), ((h.D.mul w).mul w).neg.up (by unfold ib; linarith),
     (((((h.D.mul h.D).mul w).add h.C.neg).mul w).mul w).up (by unfold ib; linarith),
     0,b0 (by unfold ib; linarith),by ring⟩
  have G : J t (10*m*ib m) (x*(p+q*t.z+r*t.z^2)) 1 0 0 := by
    apply (h.mul H).change rfl <;> dsimp [r,q,p] <;> field_simp <;> ring
  have i : ib m ≤ invB m := by unfold invB; linarith [G.nn]
  obtain ⟨u,v,j⟩ := G.rem
  have wi : B 2 (1/x) := by
    unfold B
    rw [abs_of_pos (by positivity), div_le_iff₀ xp]; linarith
  refine ⟨H.A.up i,H.D.up i,H.C.up i,-((1/x)*u),
    (wi.mul v).neg.up (by unfold invB; linarith [H.nn]), ?_⟩
  change 1/x = p+q*t.z+r*t.z^2 + -((1/x)*u)*t.z^3
  field_simp
  linarith only [j]

end Theta

namespace Theta
variable {s x y E D Q a b : ℝ} {n : ℕ} {f g h : ℕ → ℝ}

def Sign (s : ℝ) := s = 1 ∨ s = -1

lemma Sign.sq (hs : Sign s) : s*s = 1 := by rcases hs with rfl|rfl <;> norm_num
lemma Sign.bd (hs : Sign s) : B 1 s := by rcases hs with rfl|rfl <;> norm_num [B]

structure Path (n : ℕ) (E a b : ℝ) (f : ℕ → ℝ) : Prop where
  left : f 0 = a
  right : f (n+1) = b
  eq : ∀ i, i < n → E*f (i+1) = f i + f (i+2)

lemma maxsite (f : ℕ → ℝ) (n : ℕ) : ∃ i ≤ n, ∀ j ≤ n, |f j| ≤ |f i| := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun j hj => by rw [Nat.eq_zero_of_le_zero hj]⟩
  | succ n ih =>
    obtain ⟨i,hi,v⟩ := ih
    rcases le_total |f i| |f (n+1)| with w|w
    · refine ⟨n+1,le_rfl,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|l
      · exact le_rfl
      exact (v j (by omega)).trans w
    · refine ⟨i,by omega,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|l
      · exact w
      exact v j (by omega)

lemma barrier (u : 2 < E) (l : |f 0| ≤ a) (r : |f (n+1)| ≤ a)
    (v : ∀ i, i < n → |E*f (i+1)-(f i+f (i+2))| ≤ (E-2)*a) :
    ∀ j ≤ n+1, |f j| ≤ a := by
  obtain ⟨i,hi,w⟩ := maxsite f (n+1)
  intro j hj
  apply (w j hj).trans
  by_cases p : i = 0
  · exact p ▸ l
  by_cases q : i = n+1
  · rw [q]; exact r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p
  have m := v k (by omega)
  have H := abs_add_le (E*f (k+1)-(f k+f (k+2))) (f k+f (k+2))
  rw [sub_add_cancel,abs_mul,abs_of_pos (show 0 < E by linarith)] at H
  apply le_of_mul_le_mul_left _ (sub_pos.mpr u)
  linarith only [m,H,abs_add_le (f k) (f (k+2)),w k (by omega),w (k+2) (by omega)]

lemma Path.cap (p : Path n E 1 s f) (u : 2 < E) (hs : Sign s) :
    ∀ j ≤ n+1, |f j| ≤ 1 :=
  barrier u (by rw [p.left,abs_one]) (by rw [p.right]; exact hs.bd)
    (fun i hi => by rw [p.eq i hi,sub_self,abs_zero]; linarith)

lemma Path.close (p : Path n E 1 s f) (q : Path n D 1 s g)
    (u : 2 < E) (v : 8 < D) (hs : Sign s) : |f 1-g 1| ≤ |D-E|/6 := by
  have w := abs_nonneg (D-E)
  apply barrier (f := fun i => f i-g i) (n := n) (E := D) (a := |D-E|/6)
    (by linarith) (by simp [p.left,q.left]; positivity)
    (by simp [p.right,q.right]; positivity) _ 1 (by omega)
  intro i hi
  change |D*(f (i+1)-g (i+1))-(f i-g i+(f (i+2)-g (i+2)))| ≤ _
  rw [show D*(f (i+1)-g (i+1))-(f i-g i+(f (i+2)-g (i+2))) =
        (D-E)*f (i+1) by linarith only [p.eq i hi,q.eq i hi],abs_mul]
  have W := mul_le_mul_of_nonneg_left (p.cap u hs (i+1) (by omega)) w
  nlinarith only [W,mul_nonneg (show 0 ≤ D-8 by linarith) w]

def sym (f : ℕ → ℝ) (n : ℕ) (s c : ℝ) (i : ℕ) := (f i + s*f (n+1-i))/c

lemma Path.symm (p : Path n E a b f) (hs : Sign s) (hc : a+s*b ≠ 0) :
    Path n E 1 s (sym f n s (a+s*b)) := by
  constructor
  · simp [sym,p.left,p.right,hc]
  · simp only [sym,Nat.sub_self,p.left,p.right]
    rw [div_eq_iff hc]
    linarith only [congrArg (fun x : ℝ => x*b) hs.sq]
  · intro i hi
    have r := p.eq (n-1-i) (by omega)
    rw [show n-1-i+1 = n+1-(i+1) by omega,show n-1-i+2 = n+1-i by omega,
      show n-1-i = n+1-(i+2) by omega] at r
    simp only [sym,← mul_div_assoc,← add_div]
    congr 1
    linarith only [p.eq i hi,congrArg (fun x : ℝ => s*x) r]

structure Graph where
  k : ℕ
  m : ℕ
  n : ℕ

def Live (n : ℕ) (f : ℕ → ℝ) := ∃ i ≤ n+1, f i ≠ 0

def Eigen (G : Graph) (Q E : ℝ) :=
  ∃ (a b : ℝ) (f g h : ℕ → ℝ),
    Path G.k E a b f ∧ Path (G.k+G.m) E a b g ∧ Path (G.k+G.n) E a b h ∧
    E*a = Q*a + f 1 + g 1 + h 1 ∧
    E*b = Q*b + f G.k + g (G.k+G.m) + h (G.k+G.n) ∧
    (Live G.k f ∨ Live (G.k+G.m) g ∨ Live (G.k+G.n) h)

def Mode (G : Graph) (Q E s : ℝ) :=
  ∃ f g h, Path G.k E 1 s f ∧ Path (G.k+G.m) E 1 s g ∧
    Path (G.k+G.n) E 1 s h ∧ E = Q + f 1 + g 1 + h 1

variable {G : Graph}
lemma Path.dead (p : Path n E a b f) (u : 2 < E) (ha : a = 0) (hb : b = 0) :
    ¬Live n f := by
  rintro ⟨i,hi,hf⟩
  have H := barrier (f := f) (n := n) (a := 0) u (by simp [p.left,ha])
    (by simp [p.right,hb]) (fun j hj => by simp [p.eq j hj]) i hi
  exact hf (abs_nonpos_iff.mp H)

theorem reduce (p : Eigen G Q E) (u : 2 < E) : Mode G Q E 1 ∨ Mode G Q E (-1) := by
  obtain ⟨a,b,f,g,h,F,R,H,l,r,v⟩ := p
  have aux (s : ℝ) (hs : Sign s) (hc : a+s*b ≠ 0) : Mode G Q E s := by
    refine ⟨_,_,_,F.symm hs hc,R.symm hs hc,H.symm hs hc,?_⟩
    simp only [sym,Nat.add_sub_cancel]
    field_simp
    linarith only [l,congrArg (fun x : ℝ => s*x) r]
  by_cases j : a+1*b = 0
  · right
    apply aux _ (Or.inr rfl)
    intro k
    have ha : a=0 := by linarith
    have hb : b=0 := by linarith
    exact v.elim (F.dead u ha hb) (fun t => t.elim (R.dead u ha hb) (H.dead u ha hb))
  exact Or.inl (aux _ (Or.inl rfl) j)

lemma Mode.unique (p : Mode G Q E s) (q : Mode G Q D s)
    (u : 2 < E) (v : 8 < D) (hs : Sign s) : E = D := by
  obtain ⟨f,g,h,F,R,H,l⟩ := p
  obtain ⟨i,j,k,I,J,K,r⟩ := q
  have bd := (abs_add_le (f 1-i 1+ (g 1-j 1)) (h 1-k 1)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (F.close I u v hs) (R.close J u v hs)))
      (H.close K u v hs))
  rw [show f 1-i 1+ (g 1-j 1)+(h 1-k 1) = E-D by linarith,abs_sub_comm E D] at bd
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (show |D-E| ≤ 0 by linarith))).symm
end Theta
namespace Theta
variable {s x : ℝ} {G : Graph} {t : Scale}

def V (t : Scale) := 1/t.z - 2*t.z
def en (x : ℝ) := 1/x+x
def T (k j : ℕ) (s x : ℝ) := x^j * (1/(1+s*x^(k+j+1)))
def F (G : Graph) (s x : ℝ) :=
  (1 + -(x*x)) * (T G.k 0 s x + T G.k G.m s x + T G.k G.n s x)
def pol (t : Scale) (G : Graph) (s x : ℝ) :=
  1-2*x^2-V t*x-s*x*x^G.k*F G s x

structure Root (t : Scale) (G : Graph) (s x : ℝ) : Prop where
  sign : Sign s
  pos : 0 < x
  le : x ≤ 2*t.z
  eq : pol t G s x = 0

lemma den (hs : Sign s) (hx : 0 ≤ x) (lx : x ≤ 1/16) (n : ℕ) :
    1/2 ≤ 1+s*x^(n+1) := by
  have w := pow_le_one₀ (n:=n) hx (show x ≤ 1 by linarith)
  rw [pow_succ]
  rcases hs with rfl|rfl
  · linarith [mul_nonneg (pow_nonneg hx n) hx]
  · linarith [mul_le_mul_of_nonneg_right w hx]

lemma TF (hs : Sign s) (hx : 0 < x) (lx : x ≤ 1/16) (k j : ℕ) :
    0 < T k j s x ∧ T k j s x ≤ 2 := by
  have w := den hs hx.le lx (k+j)
  have p : 0 < 1+s*x^(k+j+1) := by linarith
  unfold T
  rw [← mul_div_assoc,mul_one]
  exact ⟨by positivity, (div_le_iff₀ p).mpr (by linarith [pow_le_one₀ (n:=j) hx.le (show x ≤ 1 by linarith)])⟩

lemma FB (G : Graph) (hs : Sign s) (hx : 0 < x) (lx : x ≤ 1/16) :
    0 < F G s x ∧ F G s x ≤ 6 := by
  obtain ⟨a,b⟩ := TF hs hx lx G.k 0
  obtain ⟨c,d⟩ := TF hs hx lx G.k G.m
  obtain ⟨e,f⟩ := TF hs hx lx G.k G.n
  have u : 0 < 1+ -(x*x) := by nlinarith
  unfold F
  exact ⟨by positivity, (mul_le_mul (show 1+ -(x*x) ≤ 1 by nlinarith)
    (show T G.k 0 s x + T G.k G.m s x + T G.k G.n s x ≤ 6 by linarith)
    (by positivity) zero_le_one).trans (by norm_num)⟩

theorem root_exists (t : Scale) (G : Graph) (hs : Sign s) : ∃ x, Root t G s x := by
  have z := t.pos
  have sm := t.small
  have H (j : ℕ) : ContinuousOn (T G.k j s) (Set.Icc 0 (2*t.z)) := by
    apply (continuousOn_id.pow j).mul
    apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.pow (G.k+j+1))))
    intro y hy
    have a := den hs hy.1 (by linarith [hy.2]) (G.k+j)
    change 1+s*y^(G.k+j+1) ≠ 0
    linarith
  have W : ContinuousOn (pol t G s) (Set.Icc 0 (2*t.z)) := by
    have c := continuousOn_id (s := Set.Icc (0:ℝ) (2*t.z))
    have f : ContinuousOn (F G s) (Set.Icc 0 (2*t.z)) :=
      (continuousOn_const.add (c.mul c).neg).mul (((H 0).add (H G.m)).add (H G.n))
    exact ((continuousOn_const.sub (continuousOn_const.mul (c.pow 2))).sub
      (continuousOn_const.mul c)).sub (((continuousOn_const.mul c).mul (c.pow G.k)).mul f)
  have l : pol t G s 0 = 1 := by simp [pol]
  have r : pol t G s (2*t.z) ≤ 0 := by
    obtain ⟨p,q⟩ := FB G hs (show 0 < 2*t.z by positivity) (by linarith)
    have w := pow_le_one₀ (n:=G.k) (show 0 ≤ 2*t.z by positivity) (show 2*t.z ≤ 1 by linarith)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left w (show 0 ≤ 2*t.z by positivity)) p.le
    have b := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*t.z by positivity)
    have a : V t*(2*t.z) = 2-4*t.z^2 := by unfold V; field_simp; ring
    have e : 0 ≤ (2*t.z)*(2*t.z)^G.k*F G s (2*t.z) := by positivity
    unfold pol
    rcases hs with rfl|rfl <;> nlinarith
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' (show 0 ≤ 2*t.z by positivity) W
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨r,by linarith⟩)
  refine ⟨y,hs,lt_of_le_of_ne hy.1 ?_,hy.2,ey⟩
  intro e
  rw [← e,l] at ey
  norm_num at ey

lemma Root.sm (p : Root t G s x) : x ≤ 1/16 := by linarith [p.le,t.small]

lemma Root.high (p : Root t G s x) : 8 < en x := by
  have a : 8 < 1/x := (lt_div_iff₀ p.pos).mpr (by linarith [p.sm])
  unfold en; linarith [p.pos]

def wave (n : ℕ) (x s : ℝ) (i : ℕ) := (x^i+s*x^(n+1-i))/(1+s*x^(n+1))

lemma Root.profile (p : Root t G s x) (n : ℕ) :
    Path n (en x) 1 s (Theta.wave n x s) ∧ Theta.wave n x s n = s*Theta.wave n x s 1 := by
  have v := p.sign.sq
  have u := p.pos
  have w : 1+s*x^(n+1) ≠ 0 := by linarith [den p.sign u.le p.sm n]
  unfold Theta.wave
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · simp [w]
  · simp only [Nat.sub_self,pow_zero,mul_one]
    rw [div_eq_iff w]; linarith only [congrArg (fun a => a*x^(n+1)) v]
  · intro i hi
    rw [show n+1-i = n-1-i+2 by omega,show n+1-(i+1) = n-1-i+1 by omega,
      show n+1-(i+2) = n-1-i by omega]
    rw [← mul_div_assoc,← add_div]
    congr 1
    simp only [pow_succ,en]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,pow_one,← mul_div_assoc]
    congr 1
    linarith only [congrArg (fun a => a*x^n) v]

lemma Root.edge (p : Root t G s x) (j : ℕ) :
    wave (G.k+j) x s 1 = x + s*x^G.k*(1 + -(x*x))*T G.k j s x := by
  have w : 1+s*x^(G.k+j+1) ≠ 0 := by linarith [den p.sign p.pos.le p.sm (G.k+j)]
  simp only [Theta.wave,T,Nat.add_sub_cancel,pow_one]
  field_simp
  rw [pow_succ x (G.k+j),pow_add]
  ring

lemma Root.boundary (p : Root t G s x) :
    en x = V t + wave G.k x s 1 + wave (G.k+G.m) x s 1 + wave (G.k+G.n) x s 1 := by
  have a := p.edge 0
  rw [Nat.add_zero] at a
  rw [a,p.edge,p.edge]
  have w := p.eq
  unfold pol F at w
  unfold en
  have u := p.pos
  field_simp
  linarith only [w]

lemma Root.mode (p : Root t G s x) : Mode G (V t) (en x) s :=
  ⟨_,_,_,(p.profile _).1,(p.profile _).1,(p.profile _).1,p.boundary⟩

lemma Root.eigen (p : Root t G s x) : Eigen G (V t) (en x) := by
  refine ⟨1,s,_,_,_,(p.profile _).1,(p.profile _).1,(p.profile _).1,by simpa using p.boundary,?_,
    Or.inl ⟨0,Nat.zero_le _,by rw [(p.profile _).1.left]; norm_num⟩⟩
  rw [(p.profile _).2,(p.profile _).2,(p.profile _).2,p.boundary]
  ring
end Theta
namespace Theta
variable {s x m p q : ℝ} {G : Graph} {t : Scale}

def I (j i : ℕ) : ℝ := if j = i then 1 else 0
def A (G : Graph) := 1 + I G.m 0 + I G.n 0
def L (G : Graph) := I G.m 1 + I G.n 1
def C (G : Graph) := I G.m 2 + I G.n 2

lemma oneA (G : Graph) : 1 ≤ A G := by
  unfold A I; split_ifs <;> norm_num

def pb (m : ℝ) := 8+m+10*m*m

lemma J.powX (h : J t m x 0 p q) (u : 0 < x) (v : x ≤ 2*t.z) (j : ℕ) :
    J t (pb m) (x^j) (I j 0) (I j 1*p) (I j 1*q+I j 2*p*p) := by
  have hm := h.nn
  have mm := sq_nonneg m
  match j with
  | 0 =>
    simp [I]
    exact (J.const t b1).up (by unfold pb; linarith)
  | 1 =>
    simp [I]; exact h.up (by unfold pb; linarith)
  | 2 =>
    simp [I,sq]
    simpa using (h.mul h).up (show 10*m*m ≤ pb m by unfold pb; linarith)
  | j+3 =>
    simp [I]
    have l : 8 ≤ pb m := by unfold pb; linarith
    have b := b0 (show 0 ≤ pb m by linarith)
    have z := t.pos
    refine ⟨b,b,b,x^(j+3)/t.z^3,?_,by field_simp⟩
    unfold B
    rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity),pow_add]
    calc
      _ ≤ 1*(2*t.z)^3 := by
        exact mul_le_mul (pow_le_one₀ (n:=j) u.le (by linarith [t.small]))
          (pow_le_pow_left₀ u.le v 3) (by positivity) zero_le_one
      _ = 8*t.z^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)

def tb (m : ℝ) := 10*pb m*invB (1+10*1*pb m)
def fb (m : ℝ) := 10*(1+10*m*m)*(tb m+tb m+tb m)

lemma Root.term (r : Root t G s x) (h : J t m x 0 p q) (j : ℕ) :
    J t (tb m) (T G.k j s x) (I j 0) ((I j 1-s*I G.k 0*I j 0)*p)
      ((I j 1-s*I G.k 0*I j 0)*q+(I j 2+(I G.k 0-s*I G.k 1)*I j 0)*p*p) := by
  have f := h.powX r.pos r.le
  have D := (J.const t b1).add ((J.const t r.sign.bd).mul (f (G.k+j+1)))
  have di := D.inv (by simp [I]) (den r.sign r.pos.le r.sm _)
  apply ((f j).mul di).change rfl
  · simp [I]
  · cases j <;> simp [I] <;> ring
  · have hs := r.sign
    rcases hs with rfl|rfl <;> cases j <;> cases G.k <;> simp [I] <;> (try split_ifs) <;> ring

lemma Root.fjet (r : Root t G s x) (h : J t m x 0 p q) :
    J t (fb m) (F G s x) (A G) ((L G-s*I G.k 0*A G)*p)
      ((L G-s*I G.k 0*A G)*q+(C G+(I G.k 0-s*I G.k 1-1)*A G)*p*p) := by
  have g := r.term h
  apply (((J.const t b1).add (h.mul h).neg).mul (((g 0).add (g G.m)).add (g G.n))).change rfl
    <;> simp [A,L,C,show I 0 0 = 1 by rfl,show I 0 1 = 0 by rfl,show I 0 2 = 0 by rfl] <;> ring

def ub (m : ℝ) := 1+10*(10*(10*1*pb m)*fb m)*invB (1+10*(10*2*1)*m)
lemma Root.ueq (r : Root t G s x) :
    x/t.z = 1 + -(s*x^(G.k+1)*F G s x*(1/(1+2*t.z*x))) := by
  have z := t.pos
  have a := r.pos
  have w := r.eq
  unfold pol V at w
  have y : 0 < 1+2*t.z*x := by positivity
  field_simp at w ⊢
  rw [pow_succ]
  linarith only [w]

lemma Root.ujet (r : Root t G s x) (h : J t m x 0 p q) :
    J t (ub m) (x/t.z) 1 (-s*I G.k 0*p*A G)
      (-s*(I G.k 0*p*((L G-s*I G.k 0*A G)*p)+(I G.k 0*q+I G.k 1*p*p)*A G)) := by
  have d := (J.const t b1).add (((J.const t (show B 2 2 by norm_num [B])).mul
    (J.var t)).mul h)
  have u := r.pos
  have z := t.pos
  have di := d.inv (by norm_num) (by linarith [mul_pos z u])
  have f := ((J.const t r.sign.bd).mul (h.powX u r.le (G.k+1))).mul (r.fjet h)
  apply ((J.const t b1).add (f.mul di).neg).change r.ueq.symm <;> simp [I] <;> split_ifs <;> ring

def xb (m : ℝ) := 10*1*ub m
lemma Root.next (r : Root t G s x) (h : J t m x 0 p q) :
    J t (xb m) x 0 1 (-s*I G.k 0*p*A G) := by
  have z := t.pos
  apply ((J.var t).mul (r.ujet h)).change (by field_simp) <;> ring

def X := xb (xb 2)
lemma Root.xjet (r : Root t G s x) : J t X x 0 1 (-s*I G.k 0*1*A G) := by
  have z := t.pos
  have u := r.pos
  have h : J t 2 x 0 (x/t.z) 0 :=
    ⟨b0 (by norm_num),by unfold B; rw [abs_of_pos (by positivity),div_le_iff₀ z]; exact r.le,
     b0 (by norm_num),0,b0 (by norm_num),by field_simp⟩
  exact r.next (r.next h)
end Theta

namespace Theta
variable {s x : ℝ} {G : Graph} {t : Scale}

lemma power_diff (k : ℕ) (u : ℝ) (v : |u| ≤ 2) : |u^k-1| ≤ 4^k*|u-1| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have w : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
    rw [pow_succ,pow_succ,show u^k*u-1 = (u^k-1)*u+(u-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h := mul_le_mul ih v (abs_nonneg _) (by positivity)
    nlinarith only [h,mul_le_mul_of_nonneg_right w (abs_nonneg (u-1)),abs_nonneg (u-1)]

lemma Root.tail (r : Root t G s x) (j : ℕ) (hj : G.k=j+2) :
    |(x/t.z)^G.k-1| ≤ 768*t.z^3 := by
  have z := t.pos
  have u := r.pos
  have v : |x/t.z| ≤ 2 := by rw [abs_of_pos (by positivity),div_le_iff₀ z]; exact r.le
  obtain ⟨p,q⟩ := FB G r.sign u r.sm
  have e : |x/t.z-1| ≤ 6*x^(G.k+1) := by
    rw [r.ueq,add_sub_cancel_left]
    have w : B 1 (1/(1+2*t.z*x)) := by
      unfold B
      rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
      linarith [mul_pos z u]
    exact ((((r.sign.bd.mul (show B (x^(G.k+1)) (x^(G.k+1)) by
      unfold B; rw [abs_of_pos (by positivity)])).mul
        (show B 6 (F G s x) by unfold B; rw [abs_of_pos p]; exact q)).mul w).neg.up (by linarith))
  apply (power_diff _ _ v).trans
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  rw [hj]
  calc
    _ = 96*(4*x)^j*x^3 := by rw [pow_add,pow_succ x (j+2),pow_add,mul_pow]; ring
    _ ≤ 96*1*(2*t.z)^3 := by
      have w : (4*x)^j ≤ 1 := pow_le_one₀ (by positivity) (by linarith [r.sm])
      exact mul_le_mul (mul_le_mul_of_nonneg_left w (by norm_num))
        (pow_le_pow_left₀ u.le r.le 3) (by positivity) (by norm_num)
    _ = _ := by ring

def U := 768+ub X
lemma Root.power (r : Root t G s x) :
    J t U ((x/t.z)^G.k) 1 0 (-s*I G.k 1*A G) := by
  have h := r.ujet r.xjet
  have w : 768 ≤ U := by unfold U; linarith [h.nn]
  have wu : ub X ≤ U := by unfold U; linarith
  have z := t.pos
  match e : G.k with
  | 0 =>
    simp [I]
    exact (J.const t b1).up (by linarith)
  | 1 =>
    rw [e] at h
    apply (h.up wu).change <;> simp [I]
  | j+2 =>
    simp [I]
    have a := b0 (show 0 ≤ U by linarith)
    refine ⟨b1.up (by linarith),a,a,((x/t.z)^(j+2)-1)/t.z^3,?_,by field_simp; ring⟩
    unfold B
    rw [abs_div,abs_of_pos (pow_pos z _),div_le_iff₀ (by positivity)]
    have b := r.tail j e
    rw [e] at b
    exact b.trans (mul_le_mul_of_nonneg_right w (by positivity))

lemma Root.identity (r : Root t G s x) :
    s*(en x-en t.z)/t.z^G.k = (x/t.z)^G.k*F G s x*
      ((1 + -(t.z*x))*(1/(1+2*t.z*x))) := by
  have z := t.pos
  have p := r.pos
  have y : 0 < 1+2*t.z*x := by positivity
  have e : t.z-x = s*x^(G.k+1)*F G s x*t.z/(1+2*t.z*x) := by
    have a := r.ueq
    field_simp at a ⊢
    linarith only [a]
  rw [show en x-en t.z = (t.z-x)*(1 + -(t.z*x))/(x*t.z) by unfold en; field_simp; ring,e,
      div_pow,pow_succ x G.k]
  field_simp
  rcases r.sign with a|a <;> rw [a] <;> ring

def Loss (G : Graph) := 4*A G-I G.k 0*A G-I G.k 0*(A G)^2
def OddC (G : Graph) := I G.k 1*A G + I G.k 0*A G*L G + I G.k 1*A G^2

def W := 10*(10*U*fb X)*(10*(1+10*1*X)*invB (1+10*(10*2*1)*X))

set_option maxHeartbeats 900000 in
lemma Root.branch (r : Root t G s x) :
    J t W (s*(en x-en t.z)/t.z^G.k) (A G) (L G-s*I G.k 0*A G)
      (C G-Loss G-s*OddC G) := by
  have h := r.xjet
  have d := (J.const t b1).add (((J.const t (show B 2 2 by norm_num [B])).mul
    (J.var t)).mul h)
  have di := d.inv (by norm_num) (by linarith [mul_pos t.pos r.pos])
  have j := ((J.const t b1).add ((J.var t).mul h).neg).mul di
  apply ((r.power.mul (r.fjet h)).mul j).change r.identity.symm
  · ring
  · ring
  · unfold Loss OddC
    rcases r.sign with e|e <;> rw [e] <;> cases G.k <;> simp [I] <;> (try split_ifs) <;> ring
end Theta

namespace Theta
variable {t : Scale} {s x y : ℝ}

lemma triple (p : Root t ⟨0,0,0⟩ s x) : en x = V t + 3*s := by
  have d := (p.profile 0).1.right
  have v := p.boundary
  change wave 0 x s 1 = s at d
  change en x = V t + wave 0 x s 1 + wave 0 x s 1 + wave 0 x s 1 at v
  linarith

lemma pair (p : Root t ⟨0,2,2⟩ s x) : (en x-s-V t)*(en x-s) = 2 := by
  have d := (p.profile 0).1.right
  have v := p.boundary
  change wave 0 x s 1 = s at d
  change en x = V t + wave 0 x s 1 + wave 2 x s 1 + wave 2 x s 1 at v
  have h := (p.profile 2).1.eq 0 (by decide)
  rw [(p.profile 2).1.left] at h
  change en x*wave 2 x s 1 = 1+wave 2 x s 2 at h
  rw [(p.profile 2).2] at h
  rw [show en x-s-V t = 2*wave 2 x s 1 by linarith]
  linarith only [h]

theorem exactPair (p : Root t ⟨0,2,2⟩ 1 x) (q : Root t ⟨0,2,2⟩ (-1) y) :
    en x - en y = 2 := by
  have a := pair p
  have b := pair q
  have u := p.high
  have v := q.high
  have w : 0 < en x-1-V t := pos_of_mul_pos_left (by rw [a]; norm_num)
    (show 0 ≤ en x-1 by linarith)
  have h : (en x-en y-2)*(en x-1-V t+(en y+1)) = 0 := by linarith only [a,b]
  linarith [ (mul_eq_zero.mp h).resolve_right (by linarith) ]

theorem exactTriple (p : Root t ⟨0,0,0⟩ 1 x) (q : Root t ⟨0,0,0⟩ (-1) y) :
    en x - en y = 6 := by rw [triple p,triple q]; ring
end Theta
namespace Theta

def M := 10*1*(W+W)
def readout (E D : ℝ) := Real.pi/(E-D)
def HighPair (G : Graph) (Q E D : ℝ) :=
  Eigen G Q E ∧ Eigen G Q D ∧ 2 < D ∧ D < E ∧
  Mode G Q E 1 ∧ Mode G Q D (-1) ∧
  ∀ e : ℝ, 2 < e → Eigen G Q e → e = E ∨ e = D

lemma cover (Q : ℝ) (h : 32 ≤ Q) : ∃ t : Scale, V t = Q ∧ Q*t.z ≤ 1 := by
  let f (z : ℝ) := 1 - Q*z - 2*z^2
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1/32 by norm_num)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc (f (1/32)) (f 0) by
      constructor <;> unfold f <;> linarith)
  unfold f at e
  have p : 0 < z := lt_of_le_of_ne hz.1 (by intro w; rw [← w] at e; norm_num at e)
  refine ⟨⟨z,p,hz.2⟩,?_,?_⟩
  · change 1/z-2*z = Q
    field_simp; linarith
  · change Q*z ≤ 1; nlinarith

lemma bottom {t : Scale} {m x a b c : ℝ} (h : J t m x a b c)
    (ha : 1 ≤ a) (hs : 6*m*t.z ≤ 1) : 1/2 ≤ x := by
  obtain ⟨r,w,q⟩ := h.rem
  have l : B (3*m) (b+c*t.z+r*(t.z*t.z)) :=
    ((h.D.add (h.C.mul (bz t))).add (w.mul ((bz t).mul (bz t)))).up (by linarith)
  have a1 := (abs_le.mp l).1
  linarith only [q,ha,hs,mul_le_mul_of_nonneg_right a1 t.pos.le]

lemma gap {t : Scale} {G : Graph} {x y : ℝ}
    (p : Root t G 1 x) (q : Root t G (-1) y) :
    J t M ((en x-en y)/(2*t.z^G.k)) (A G) (L G) (C G-Loss G) := by
  have j := (J.const t (show B 1 (1/2) by unfold B; rw [abs_of_pos (by norm_num)]; norm_num)).mul (p.branch.add q.branch)
  apply j.change
  · have z := t.pos
    field_simp <;> ring
  all_goals ring

def Prediction (G : Graph) (z : ℝ) :=
  A G + L G*z + (C G-Loss G)*z^2
def TimePrediction (G : Graph) (z : ℝ) :=
  1/A G + (-L G/A G^2)*z + (L G^2/A G^3+(Loss G-C G)/A G^2)*z^2

theorem tunnel (G : Graph) (Q : ℝ) (h : max 32 (6*M) ≤ Q) :
    ∃ (t : Scale) (E D : ℝ), V t = Q ∧ HighPair G Q E D ∧
    |(E-D)/(2*t.z^G.k) - Prediction G t.z| ≤ M*t.z^3 ∧
    |2*t.z^G.k*readout E D/Real.pi - TimePrediction G t.z| ≤ invB M*t.z^3 := by
  obtain ⟨t,rfl,zq⟩ := cover Q (le_trans (le_max_left _ _) h)
  obtain ⟨x,p⟩ := root_exists t G (show Sign 1 from Or.inl rfl)
  obtain ⟨y,q⟩ := root_exists t G (show Sign (-1) from Or.inr rfl)
  have g := gap p q
  have z := t.pos
  have a := oneA G
  have l := bottom g a ((mul_le_mul_of_nonneg_right
    (le_trans (le_max_right _ _) h) z.le).trans zq)
  have w : en y < en x := by
    have j := (le_div_iff₀ (show 0 < 2*t.z^G.k by positivity)).mp l
    linarith [pow_pos z G.k]
  refine ⟨t,en x,en y,rfl,⟨p.eigen,q.eigen,by linarith [q.high],w,p.mode,q.mode,?_⟩,
    g.err,?_⟩
  · intro e u i
    exact (reduce i u).imp (fun m => m.unique p.mode u p.high p.sign)
      (fun m => m.unique q.mode u q.high q.sign)
  · have v := g.inv a l
    have j : 2*t.z^G.k*readout (en x) (en y)/Real.pi = 1/((en x-en y)/(2*t.z^G.k)) := by
      unfold readout
      have u := Real.pi_pos
      have yx := sub_pos.mpr w
      field_simp <;> ring
    rw [j]
    rw [show TimePrediction G t.z = 1/A G + (-(L G*(1/A G)*(1/A G)))*t.z +
      ((L G*L G*(1/A G)+ -(C G-Loss G))*(1/A G)*(1/A G))*t.z^2 by
        unfold TimePrediction; ring]
    exact v.err

lemma linear_zero (G : Graph) : L G = 0 ↔ G.m ≠ 1 ∧ G.n ≠ 1 := by
  unfold L I
  split_ifs <;> simp_all

theorem cancel (G : Graph) : Loss G = C G ↔ G = ⟨0,2,2⟩ ∨ G = ⟨0,0,0⟩ := by
  rcases G with ⟨k,m,n⟩
  simp only [Loss,A,C,I,Graph.mk.injEq]
  split_ifs <;> norm_num <;> omega

def beat (a b E D u : ℝ) := a^2+b^2-2*a*b*Real.cos ((E-D)*u)

theorem firstPeak {E D a b : ℝ} (h : D < E) (ha : 0 < a) (hb : 0 < b) :
    0 < readout E D ∧
    (∀ u, beat a b E D u ≤ beat a b E D (readout E D)) ∧
    (∀ u, 0 ≤ u → u < readout E D → beat a b E D u < beat a b E D (readout E D)) := by
  have w := sub_pos.mpr h
  have f : (E-D)*readout E D = Real.pi := by unfold readout; field_simp
  have m : 0 < 2*a*b := by positivity
  refine ⟨div_pos Real.pi_pos w,?_,?_⟩
  · intro u
    unfold beat
    rw [f,Real.cos_pi]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) m.le) _
  · intro u p q
    unfold beat
    rw [f]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi
      (mul_nonneg w.le p) le_rfl ((mul_lt_mul_of_pos_left q w).trans_eq f)) m) _

theorem specialGaps (Q : ℝ) (h : 32 ≤ Q) :
    (∀ E D, HighPair ⟨0,2,2⟩ Q E D → E-D = 2) ∧
    (∀ E D, HighPair ⟨0,0,0⟩ Q E D → E-D = 6) := by
  obtain ⟨t,rfl,_⟩ := cover Q h
  have eq (G : Graph) (E D x y : ℝ) (v : HighPair G (V t) E D)
      (p : Root t G 1 x) (q : Root t G (-1) y) : E-D = en x-en y := by
    obtain ⟨_,_,a,b,u,w,_⟩ := v
    rw [u.unique p.mode (a.trans b) p.high p.sign,w.unique q.mode a q.high q.sign]
  constructor
  · intro E D v
    obtain ⟨x,p⟩ := root_exists t ⟨0,2,2⟩ (show Sign 1 from Or.inl rfl)
    obtain ⟨y,q⟩ := root_exists t ⟨0,2,2⟩ (show Sign (-1) from Or.inr rfl)
    exact (eq _ E D x y v p q).trans (exactPair p q)
  · intro E D v
    obtain ⟨x,p⟩ := root_exists t ⟨0,0,0⟩ (show Sign 1 from Or.inl rfl)
    obtain ⟨y,q⟩ := root_exists t ⟨0,0,0⟩ (show Sign (-1) from Or.inr rfl)
    exact (eq _ E D x y v p q).trans (exactTriple p q)

#print axioms specialGaps
#print axioms firstPeak
#print axioms tunnel
#print axioms linear_zero
#print axioms cancel
#print axioms exactPair
#print axioms exactTriple
end Theta
