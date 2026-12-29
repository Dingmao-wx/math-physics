import Intervals
open Real Set
namespace Rect.Cert

def cap (a : Box) : Box := ⟨a.lo,min a.hi base⟩
def unit : Box := ⟨0,base⟩
def shareB (a b : Box) : Box :=
  if 0 < a.lo+b.lo then cap (quot a (plus a b)) else unit

theorem Valid.capV {a : Box} {x : ℝ} (v : Valid a x) (h : x ≤ 1) :
    Valid (cap a) x := by
  refine ⟨v.1,?_⟩
  simp only [cap,Nat.cast_min]
  exact le_min v.2 (mul_le_of_le_one_left base_pos.le h)

theorem Valid.shareV {a b : Box} {x y : ℝ} (v : Valid a x) (h : Valid b y)
    (hp : 0 < x+y) : Valid (shareB a b) (x/(x+y)) := by
  have e := (div_le_one hp).mpr (le_add_of_nonneg_right h.nonneg)
  unfold shareB
  split
  · next t => exact (v.quotV (v.plusV h) t).capV e
  exact ⟨by simp only [unit,Nat.cast_zero];exact mul_nonneg (div_nonneg v.nonneg hp.le) base_pos.le,
    mul_le_of_le_one_left base_pos.le e⟩

def HB (s : Box) (a : Values) : Diff :=
  let o := Diff.up
  ((((o a.g).sub (o (num 2))).sub (o a.i)).add
    (o (scale 2 (times s a.v)))).trim.wt a.g

theorem HOK {x : ℝ} {s : Box} {a : Values} (hs : Valid s x) (h : Holds a x) :
    Fits (HB s a) (H x) := by
  unfold H
  rw [mul_comm (G x),mul_assoc (2:ℝ)]
  exact ((((Fits.up h.g).sub (Fits.up twoV)).sub (Fits.up h.i)).add
    (Fits.up ((hs.timesV h.v).scaleV 2))).trim.wt h.g

def finish (Q L N W g G : Box) (h H : Diff) : Bool :=
  let o := Diff.up
  let M := minus (num 1) N
  let d := times (minus g G) W
  let K := times (plus (minus (num 3) g) (times N (minus g G))) W
  let A := plus (num 1) L
  let B := scale 3 Q
  let C := scale 3 N
  let a : Diff := ⟨A,B⟩
  let j : Diff := ⟨plus A K,C⟩
  let e : Diff := ⟨C,plus B K⟩
  let T := times L (minus (num 1) L)
  let az := Diff.mk T (times B (minus (num 1) Q))
  let t1 := ((o (num 1)).sub (o d)).trim.prod (((o (num 3)).sub (o d)).trim)
  let t2 := (Diff.mk (plus (num 1) K) (scale 2 (plus N W))).trim
  let jz := (((o T).sub (t1.wt (times M N))).add (t2.wt K)).add
    (((h.wt M).add (H.wt N)).wt (sq W))
  signTest a j az jz e

theorem finishOK {q l n w g G h z : ℝ} {Q L N W U V : Box} {R Z : Diff}
    (hq : Valid Q q) (hl : Valid L l) (hn : Valid N n) (hw : Valid W w)
    (hx : Valid U g) (hy : Valid V G) (hr : Fits R h) (hz : Fits Z z)
    (q1 : q ≤ 1) (l1 : l ≤ 1) (n1 : n ≤ 1) (gg : G ≤ g) (g3 : g ≤ 3)
    (ok : finish Q L N W U V R Z = true) :
    let k := w*(3-(1-n)*g-n*G)
    let d := w*(g-G)
    Good (1+l-3*q) (1+l-3*n+k) (l*(1-l)-3*q*(1-q))
      (l*(1-l)-(1-n)*n*(1-d)*(3-d)+k*(1-2*n+k-2*w)+w^2*((1-n)*h+n*z)) := by
  let d := w*(g-G)
  let k := w*(3-(1-n)*g-n*G)
  let K := times (plus (minus (num 3) U) (times N (minus U V))) W
  have m := oneV.minusV hn n1
  have diff := hx.minusV hy gg
  have vd : Valid (times (minus U V) W) d := by
    simpa only [d,mul_comm w] using diff.timesV hw
  have vk : Valid K k := by
    have e := ((threeV.minusV hx g3).plusV (hn.timesV diff)).timesV hw
    rw [show k=(3-g+n*(g-G))*w by unfold k; ring]
    exact e
  have va := oneV.plusV hl
  have vb : Valid (scale 3 Q) (3*q) := hq.scaleV 3
  have vc : Valid (scale 3 N) (3*n) := hn.scaleV 3
  have vt := hl.timesV (oneV.minusV hl l1)
  have t1 := ((Fits.up oneV).sub (Fits.up vd)).trim.prod
    (((Fits.up threeV).sub (Fits.up vd)).trim)
  have t2 : Fits (Diff.mk (plus (num 1) K) (scale 2 (plus N W))).trim (1-2*n+k-2*w) := by
    rw [show 1-2*n+k-2*w=1+k-2*(n+w) by ring]
    exact Fits.trim ⟨_,_,oneV.plusV vk,(hn.plusV hw).scaleV 2,rfl⟩
  have vz := (((Fits.up vt).sub (t1.wt (m.timesV hn))).add (t2.wt vk)).add
    (((hr.wt m).add (hz.wt hn)).wt hw.sqV)
  unfold finish at ok
  dsimp only at ok ⊢
  apply signOK _ _ _ _ _ ok
  · exact ⟨_,_,va,vb,rfl⟩
  · exact ⟨_,_,va.plusV vk,vc,by unfold k; ring⟩
  · exact ⟨_,_,vt,vb.timesV (oneV.minusV hq q1),rfl⟩
  · convert vz using 1
    unfold d k
    ring
  · exact ⟨_,_,vc,vb.plusV vk,by unfold k; ring⟩

def inspect (d : Box) (a : Values) (h : Diff) : Bool :=
  let f := minus (num 1) (times a.c d)
  let x := cap (times a.v f)
  let t := rangeV x
  let u := times (times t.u a.b) (cube f)
  let q := shareB u d
  let l := shareB (times (times u f) a.l) d
  let denom := plus (num 1) (times t.X d)
  let n := cap (ratio (num 1) denom)
  let w := ratio d denom
  (f.hi == 0) || finish q l n w t.g a.g (HB x t) h

def tailFields : Values :=
  let a := atBox (num 8)
  ⟨between a.v (num 1),between a.c (num 1),between (num 1) a.b,
   between (num 0) a.l,between (num 0) a.g,between (num 0) a.i,num 0,num 0⟩
def tailH := Diff.up (scale 18 tailFields.g)

def test (d y : Box) (tail : Bool) : Bool :=
  if tail then inspect d tailFields tailH
  else let t := rangeV y
       inspect d t (HB y t)

def mid (x : Box) := (x.lo+x.hi)/2
def left (x : Box) : Box := ⟨x.lo,mid x⟩
def right (x : Box) : Box := ⟨mid x,x.hi⟩

def verify (tail : Bool) (d y : Box) : ℕ → Bool
  | 0 => test d y tail
  | n+1 => test d y tail ||
    (if tail || (4*(d.hi-d.lo) ≥ y.hi-y.lo) then
       verify tail (left d) y n && verify tail (right d) y n
     else verify tail d (left y) n && verify tail d (right y) n)

end Rect.Cert

