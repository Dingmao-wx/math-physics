import Bounds
open Real Set
namespace Rect.Cert

theorem zeroV : Valid (num 0) 0 := by simpa using Valid.numV 0
theorem twoV : Valid (num 2) 2 := by simpa using Valid.numV 2
theorem threeV : Valid (num 3) 3 := by simpa using Valid.numV 3

def floorB (a : Box) : Box := ⟨max 1 a.lo,a.hi⟩
def ratio (a b : Box) := quot a (floorB b)
theorem Valid.ratioV {a b : Box} {x y : ℝ} (ha : Valid a x) (hb : Valid b y)
    (hy : 1/4 ≤ y) : Valid (ratio a b) (x/y) := by
  have fb : Valid (floorB b) y := by
    refine ⟨?_,hb.2⟩
    simp only [floorB,Nat.cast_max,Nat.cast_one]
    exact max_le (by norm_num [base];linarith) hb.1
  exact ha.quotV fb (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

structure Values where
  v : Box
  c : Box
  b : Box
  l : Box
  g : Box
  i : Box
  X : Box
  u : Box

structure Holds (a : Values) (x : ℝ) : Prop where
  v : Valid a.v (th x)
  c : Valid a.c (T x/th x)
  b : Valid a.b (beta x)
  l : Valid a.l (th x/x)
  g : Valid a.g (G x)
  i : Valid a.i (x/(sinh x*cosh x))
  X : Valid a.X (Rect.X x)
  u : Valid a.u (p x/x^3)

def readFields (t : Box) (a : Fields) : Values :=
  let inv := ratio (num 1) (times a.S a.C)
  ⟨ratio (times t a.S) a.C,minus (num 1) inv,
    ratio (cube a.S) (times a.C a.Q),ratio a.S a.C,
    ratio (scale 2 a.S) (times a.C a.Q),inv,
    ratio a.Q (times a.C a.P),ratio a.P a.C⟩

theorem readOK {x : ℝ} (hx : 0 < x) {t : Box} {a : Fields}
    (ht : Valid t x) (ha : Encl a x) : Holds (readFields t a) x := by
  obtain ⟨s,c,r,q⟩ := ha
  obtain ⟨ev,ec,eb,el,eg,ei,ex,eu⟩ := fieldIdentities hx
  have sc : 1 ≤ sh x*cosh x := one_le_mul_of_one_le_of_one_le
    ((one_le_div hx).mpr (self_le_sinh_iff.mpr hx.le)) (one_le_cosh x)
  have cp : 1/4 ≤ cosh x*pa x := by
    obtain ⟨t,ht',e,_⟩ := paRatio.value hx
    change pa x = sh t/3 at e
    have h : 1 ≤ sh t := (one_le_div ht'.1).mpr (self_le_sinh_iff.mpr ht'.1.le)
    nlinarith [one_le_cosh x,mul_nonneg (sub_nonneg.mpr (one_le_cosh x))
      (show 0 ≤ pa x by linarith)]
  have cq : 1/4 ≤ cosh x*qa x := by
    nlinarith [one_le_cosh x,qa_lower hx,mul_nonneg (sub_nonneg.mpr (one_le_cosh x))
      (show 0 ≤ qa x by linarith [qa_lower hx])]
  have cc : 1/4 ≤ cosh x := by linarith [one_le_cosh x]
  have inv := oneV.ratioV (s.timesV c) (by linarith)
  constructor
  · rw [ev]; exact (ht.timesV s).ratioV c cc
  · rw [ec]; exact oneV.minusV inv (one_div_le_one_div_of_le one_pos sc |>.trans (by norm_num))
  · unfold beta; rw [eb]; exact s.cubeV.ratioV (c.timesV q) cq
  · rw [el]; exact s.ratioV c cc
  · rw [eg]; exact (s.scaleV 2).ratioV (c.timesV q) cq
  · rw [ei]; exact inv
  · rw [ex]; exact q.ratioV (c.timesV r) cp
  · rw [eu]; exact r.ratioV c cc

def atBox (t : Box) := readFields t (ladder t 12)
theorem atBoxOK {t : Box} {x : ℝ} (h : Valid t x) (hx : 0 < x) (h8 : x ≤ 8) :
    Holds (atBox t) x :=
  readOK hx h (ladderEncl 12 h hx (by norm_num;exact h8))

def merge (a b : Values) : Values :=
  ⟨between a.v b.v,between a.c b.c,between b.b a.b,between b.l a.l,
   between b.g a.g,between b.i a.i,between b.X a.X,between b.u a.u⟩

theorem cMono : MonotoneOn (fun s => T s/th s) (Ioi 0) := by
  have aux : ∀ t : ℝ, 0 < t → T t/th t = 1-t/(sinh t*cosh t) := by
    intro t ht
    obtain ⟨_,c,_,_,_,i,_⟩ := fieldIdentities ht
    rw [c,i]
  intro x hx y hy e
  dsimp only
  rw [aux x hx,aux y hy]
  exact sub_le_sub_left (invAnti hx hy e) _

theorem mergeOK {a b : Values} {x y z : ℝ} (ha : Holds a x) (hb : Holds b z)
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) : Holds (merge a b) y := by
  have hy := hx.trans_le xy
  have hz := hy.trans_le yz
  exact ⟨ha.v.betweenV hb.v (thMono xy) (thMono yz),
    ha.c.betweenV hb.c (cMono hx hy xy) (cMono hy hz yz),
    hb.b.betweenV ha.b (betaAnti hy hz yz) (betaAnti hx hy xy),
    hb.l.betweenV ha.l (thOver hy hz yz) (thOver hx hy xy),
    hb.g.betweenV ha.g (Ganti hy hz yz) (Ganti hx hy xy),
    hb.i.betweenV ha.i (invAnti hy hz yz) (invAnti hx hy xy),
    hb.X.betweenV ha.X (Xanti hy hz yz) (Xanti hx hy xy),
    hb.u.betweenV ha.u (uAnti hy hz yz) (uAnti hx hy xy)⟩

def rangeV (t : Box) := merge (atBox ⟨t.lo,max t.lo 1⟩) (atBox (point t.hi))

theorem rangeOK {t : Box} {x : ℝ} (ht : Valid t x) (hx : 0 < x)
    (hu : t.hi ≤ 8*base) : Holds (rangeV t) x := by
  have hp := base_pos
  let z : ℝ := t.hi/(base:ℝ)
  have zv : Valid (point t.hi) z := by
    simp [Valid,point,z,div_mul_cancel₀ _ hp.ne']
  have hz : z ≤ 8 := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
  have xz : x ≤ z := (le_div_iff₀ hp).mpr ht.2
  let y : ℝ := min x (max (t.lo:ℝ) 1/base)
  have hy : 0 < y := lt_min hx (div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hp)
  have yv : Valid ⟨t.lo,max t.lo 1⟩ y := by
    simp only [Valid,y,Nat.cast_max,Nat.cast_one]
    exact ⟨(div_le_iff₀ hp).mp (le_min ((div_le_iff₀ hp).mpr ht.1)
      (div_le_div_of_nonneg_right (le_max_left _ _) hp.le)), (le_div_iff₀ hp).mp (min_le_right _ _)⟩
  have yx : y ≤ x := min_le_left _ _
  exact mergeOK (atBoxOK yv hy (yx.trans (xz.trans hz)))
    (atBoxOK zv (hx.trans_le xz) hz) hy yx xz

end Rect.Cert
namespace Rect.Cert

structure Diff where
  a : Box
  b : Box
def Fits (d : Diff) (x : ℝ) := ∃ a b, Valid d.a a ∧ Valid d.b b ∧ x=a-b

namespace Diff
def up (a : Box) : Diff := ⟨a,num 0⟩
def pos (a : Diff) := minus a.a a.b
def neg (a : Diff) := minus a.b a.a
def trim (a : Diff) : Diff := ⟨a.pos,a.neg⟩
def add (a b : Diff) : Diff := ⟨plus a.a b.a,plus a.b b.b⟩
def sub (a b : Diff) : Diff := ⟨plus a.a b.b,plus a.b b.a⟩
def wt (a : Diff) (b : Box) : Diff := ⟨times a.a b,times a.b b⟩
def prod (a b : Diff) : Diff :=
  ⟨plus (times a.a b.a) (times a.b b.b),plus (times a.a b.b) (times a.b b.a)⟩
def lt (a : Diff) : Bool := a.a.hi < a.b.lo
def gt (a : Diff) : Bool := a.b.hi < a.a.lo
end Diff

theorem Valid.clip {a b : Box} {x y : ℝ} (hx : Valid a x) (hy : Valid b y) :
    Valid (minus a b) (max (x-y) 0) := by
  rcases le_total y x with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact hx.minusV hy h
  have t : a.lo ≤ b.hi := by
    exact_mod_cast hx.1.trans ((mul_le_mul_of_nonneg_right h base_pos.le).trans hy.2)
  rw [max_eq_right (sub_nonpos.mpr h)]
  simp [Valid,minus,Nat.sub_eq_zero_of_le t]

namespace Fits
variable {a b : Diff} {x y : ℝ}
theorem up {c : Box} (h : Valid c x) : Fits (Diff.up c) x :=
  ⟨x,0,h,by simp [Valid,Diff.up,num,point],by ring⟩

theorem pos (h : Fits a x) (hp : 0 ≤ x) : Valid a.pos x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact hu.minusV hv (sub_nonneg.mp hp)

theorem neg (h : Fits a x) (hp : x ≤ 0) : Valid a.neg (-x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  rw [neg_sub]
  exact hv.minusV hu (sub_nonpos.mp hp)

theorem trim (h : Fits a x) : Fits a.trim x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  refine ⟨_,_,hu.clip hv,hv.clip hu,?_⟩
  rcases le_total u v with k|k
  · rw [max_eq_right (sub_nonpos.mpr k),max_eq_left (sub_nonneg.mpr k)];ring
  rw [max_eq_left (sub_nonneg.mpr k),max_eq_right (sub_nonpos.mpr k)];ring

theorem add (h : Fits a x) (g : Fits b y) : Fits (a.add b) (x+y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := g
  exact ⟨_,_,hu.plusV hs,hv.plusV ht,by ring⟩

theorem sub (h : Fits a x) (g : Fits b y) : Fits (a.sub b) (x-y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := g
  exact ⟨_,_,hu.plusV ht,hv.plusV hs,by ring⟩

theorem wt {c : Box} (h : Fits a x) (g : Valid c y) : Fits (a.wt c) (x*y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,hu.timesV g,hv.timesV g,by ring⟩

theorem prod (h : Fits a x) (g : Fits b y) : Fits (a.prod b) (x*y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨s,t,hs,ht,rfl⟩ := g
  exact ⟨_,_,(hu.timesV hs).plusV (hv.timesV ht),(hu.timesV ht).plusV (hv.timesV hs),by ring⟩

theorem lt (h : Fits a x) (e : a.lt = true) : x < 0 := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_neg.mpr (hu.strictV hv (of_decide_eq_true e))

theorem gt (h : Fits a x) (e : a.gt = true) : 0 < x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_pos.mpr (hv.strictV hu (of_decide_eq_true e))
end Fits

def signTest (a j az jz e : Diff) : Bool :=
  (a.gt && j.gt) || (a.lt && j.lt) ||
  (let e2 := e.trim.prod e.trim
   ((az.wt (num 4)).add e2).lt && ((jz.wt (num 4)).add e2).lt) ||
  (e.gt && (((az.wt j.neg).add (jz.wt a.pos)).add (e.wt (times a.pos j.neg))).lt)

theorem signOK {a i az iz : ℝ} {A I AZ IZ E : Diff}
    (ha : Fits A a) (hi : Fits I i) (hz : Fits AZ az) (hu : Fits IZ iz)
    (he : Fits E (a-i)) (pass : signTest A I AZ IZ E = true) : Good a i az iz := by
  simp only [signTest,Bool.or_eq_true,Bool.and_eq_true] at pass
  rcases pass with ((⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩)|⟨p,q⟩
  · exact goodPlus (ha.gt p) (hi.gt q)
  · exact goodMinus (ha.lt p) (hi.lt q)
  · have v4 : Valid (num 4) 4 := by simpa using Valid.numV 4
    have t := he.trim.prod he.trim
    exact goodUniform (by linarith only [((hz.wt v4).add t).lt p])
      (by linarith only [((hu.wt v4).add t).lt q])
  · apply goodCross (he.gt p)
    intro ax ix
    have x := ha.pos ax
    have y := hi.neg ix
    have z := (((hz.wt y).add (hu.wt x)).add (he.wt (x.timesV y))).lt q
    linarith only [z]
end Rect.Cert

