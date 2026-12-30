import CrossCore
open Set Filter Topology
set_option exponentiation.threshold 400
/-! ## Voltage symmetries and cosine reconstruction -/

namespace LY
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
def tr (j : ℕ) := j/9*9+((j/3+1)%3)*3+j%3
def swap (j : ℕ) := (if j < 9 then 9 else 0)+j%3*3+j/3%3
def rev (j : ℕ) := j/9*9+(3-j/3%3)%3*3+(3-j%3)%3
def rot (b : ℕ) := b/2 + 4*(b%2)
def flip (a : ℕ) := a%2 + 2*(a/4) + 4*((a/2)%2)
def bit (a i : ℕ) := (a / 2^i) % 2
def productAt (a b c j : ℕ) :=
  row a b c [(0,j),(1,j),(2,j)]
lemma row_eq (a b c : ℕ) (l : List ℕ) :
    row a b c (wires l) = (l.map (productAt a b c)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,←ih]
    unfold productAt wires row
    rw [List.flatMap_cons,List.map_append,List.prod_append]

def sv (g : ℕ → ℕ) := ((List.range 8).map g).sum
lemma sv_rot (g : ℕ → ℕ) : sv (fun i => g (rot i)) = sv g := by
  unfold sv
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num only [rot,flip,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
  ac_rfl
lemma sv_flip (g : ℕ → ℕ) : sv (fun i => g (flip i)) = sv g := by
  unfold sv
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  norm_num only [rot,flip,Nat.reduceDiv,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
  ac_rfl
lemma sv_congr {f g : ℕ → ℕ} (h : ∀ i, i < 8 → f i = g i) : sv f = sv g := by
  unfold sv
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))
lemma sv_swap (f : ℕ → ℕ → ℕ) :
    sv (fun i => sv (fun j => f j i)) = sv (fun j => sv (fun i => f j i)) := by
  have e (l : List ℕ) : sv (fun i => (l.map (fun j => f j i)).sum) =
      (l.map (fun j => sv (fun i => f j i))).sum := by
    induction l with
    | nil => simp [sv]
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [← ih]
      exact List.sum_map_add
  exact e (List.range 8)

def term (l : List ℕ) (a b c : ℕ) := (l.map (productAt a b c)).prod * slot^(bits a+bits b+bits c)
theorem gen_sv (l : List ℕ) : gen l = sv (fun a => sv (fun b => sv (term l a b))) := by
  simp only [gen,sv,row_eq]; rfl
theorem gen_perm {l r : List ℕ} (h : l.Perm r) : gen l = gen r := by
  simp only [gen_sv,term]
  exact sv_congr (fun a _ => sv_congr (fun b _ => sv_congr (fun c _ =>
    congrArg (fun n => n * slot^(bits a+bits b+bits c)) (h.map (productAt a b c)).prod_eq)))

lemma rot_fact : ∀ b : Fin 8, bits (rot b) = bits b ∧
    ∀ i : Fin 3, bit b ((i.val+1)%3) = bit (rot b) i := by decide +kernel
lemma flip_fact : ∀ b : Fin 8, bits (flip b) = bits b ∧
    ∀ i : Fin 3, bit b ((3-i.val)%3) = bit (flip b) i := by decide +kernel
lemma tr_prod (a b c j : ℕ) (hb : b < 8) :
    productAt a b c (tr j) = productAt a (rot b) c j := by
  have e (t : ℕ) : pixel a b c t (tr j) = pixel a (rot b) c t j := by
    have hf := (rot_fact ⟨b,hb⟩).2 ⟨(t+j/3)%3,by omega⟩
    have h1 : (t+tr j/3)%3 = ((t+j/3)%3+1)%3 := by unfold tr;omega
    have h2 : (tr j)%3 = j%3 := by unfold tr;omega
    simp only [bit] at hf
    have h3 : tr j < 9 ↔ j < 9 := by unfold tr; omega
    simp only [pixel,h1,h2,hf,h3]
  simp only [productAt,row,List.map_cons,List.map_nil,e]
lemma swap_prod (a b c j : ℕ) (hj : j < 18) :
    productAt a b c (swap j) = productAt a c b j := by
  have e (t : ℕ) : pixel a b c t (swap j) = pixel a c b t j := by
    have cut : ∀ i : Fin 18, swap i.val / 3 % 3 = i.val % 3 := by decide +kernel
    have h1 : (t+swap j/3)%3 = (t+j%3)%3 := by
      have u : swap j / 3 % 3 = j % 3 := cut ⟨j,hj⟩
      rw [Nat.add_mod t (swap j/3), u, Nat.mod_add_mod]
    have h2 : (t+swap j%3)%3 = (t+j/3)%3 := by unfold swap; split <;> omega
    have h3 : swap j < 9 ↔ ¬ j < 9 := by unfold swap; split <;> omega
    simp only [pixel,h1,h2,h3,ite_not]
  simp only [productAt,row,List.map_cons,List.map_nil,e]
end LY

namespace LY
set_option maxHeartbeats 800000
lemma rev_prod (a b c j : ℕ) (ha : a < 8) (hb : b < 8) (hc : c < 8) (hj : j < 18) :
    productAt a b c (rev j) = productAt (flip a) (flip b) (flip c) j := by
  have e (t : ℕ) (ht : t < 3) :
      pixel a b c ((3-t)%3) (rev j) = pixel (flip a) (flip b) (flip c) t j := by
    have hf := (flip_fact ⟨a,ha⟩).2 ⟨t,ht⟩
    have hg := (flip_fact ⟨b,hb⟩).2 ⟨(t+j/3)%3,by omega⟩
    have hh := (flip_fact ⟨c,hc⟩).2 ⟨(t+j%3)%3,by omega⟩
    have h1 : ((3-t)%3+rev j/3)%3 = (3-(t+j/3)%3)%3 := by unfold rev;omega
    have h2 : ((3-t)%3+rev j%3)%3 = (3-(t+j%3)%3)%3 := by unfold rev;omega
    simp only [bit] at hf hg hh
    have h3 : rev j < 9 ↔ j < 9 := by unfold rev; omega
    simp only [pixel,h1,h2,hf,hg,hh,h3]
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  norm_num only [Nat.reduceSub,Nat.reduceMod] at e0 e1 e2
  simp only [productAt,row,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,e0,e1,e2]
  ac_rfl

theorem gen_tr (l : List ℕ) : gen (l.map tr) = gen l := by
  rw [gen_sv,gen_sv]
  apply sv_congr; intro a ha
  rw [←sv_rot (fun b => sv (term l a b))]
  apply sv_congr; intro b hb
  apply sv_congr; intro c hc
  have h1 : bits (rot b) = bits b := (rot_fact ⟨b,hb⟩).1
  simp only [term,List.map_map,Function.comp_def,h1,tr_prod a b c _ hb]

def Good (l : List ℕ) := ∀ j ∈ l, j < 18
theorem gen_swap (l : List ℕ) (h : Good l) : gen (l.map swap) = gen l := by
  rw [gen_sv,gen_sv]
  apply sv_congr; intro a ha
  rw [← sv_swap (term l a)]
  apply sv_congr;intro b hb
  apply sv_congr;intro c hc
  have he : (l.map swap).map (productAt a b c) = l.map (productAt a c b) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j hj => swap_prod a b c j (h j hj))
  simp only [term,he,Nat.add_right_comm (bits a) (bits b) (bits c)]

theorem gen_rev (l : List ℕ) (h : Good l) : gen (l.map rev) = gen l := by
  rw [gen_sv,gen_sv]
  rw [← sv_flip (fun a => sv (fun b => sv (term l a b)))]
  apply sv_congr;intro a ha
  rw [← sv_flip (fun b => sv (term l (flip a) b))]
  apply sv_congr;intro b hb
  rw [← sv_flip (term l (flip a) (flip b))]
  apply sv_congr;intro c hc
  have he : (l.map rev).map (productAt a b c) = l.map (productAt (flip a) (flip b) (flip c)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j hj => rev_prod a b c j ha hb hc (h j hj))
  have h1 : bits (flip a) = bits a := (flip_fact ⟨a,ha⟩).1
  have h2 : bits (flip b) = bits b := (flip_fact ⟨b,hb⟩).1
  have h3 : bits (flip c) = bits c := (flip_fact ⟨c,hc⟩).1
  simp only [term,he,h1,h2,h3]

set_option maxHeartbeats 800000
theorem same_lift {l r : List ℕ} (h : gen l = gen r) (hl : l.length = 4) (hr : r.length = 4)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    LiftZ x y l hl = LiftZ x y r hr := by
  have e (i : ℕ) : (Cell.coeff l hl i).val x y = (Cell.coeff r hr i).val x y := by
    have ht := Lin.add (mass_fit x y l hl i) (Lin.neg (mass_fit x y r hr i))
    rw [h,add_neg_cancel] at ht
    change Lin (2^(351+1)) (box 12 24) (bval x y)
      (mass x y l i + -mass x y r i) (↑(0:ℕ)) (325*2^57+325*2^57) at ht
    have h0 := Lin.sign (b:=351) (n:=0) (k:=1600) ht (by decide)
      (by intro j hj;unfold box width at hj;omega)
      (by intro j;unfold bval;positivity) (by simp)
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg];exact h0.2.mpr rfl)
  unfold LiftZ
  apply congrArg Z
  funext t
  simp only [poly,liftP,basis,Cell.vsub,Cell.vadd,vscale,e]
end LY

namespace LY
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
def reps : List (List ℕ) := [[0, 0, 9, 10],
  [0, 0, 9, 12],
  [0, 0, 9, 13],
  [0, 0, 9, 14],
  [0, 0, 10, 10],
  [0, 0, 10, 11],
  [0, 0, 10, 12],
  [0, 0, 10, 13],
  [0, 0, 10, 14],
  [0, 0, 10, 15],
  [0, 0, 10, 16],
  [0, 0, 10, 17],
  [0, 0, 12, 13],
  [0, 0, 12, 14],
  [0, 0, 12, 15],
  [0, 0, 12, 16],
  [0, 0, 12, 17],
  [0, 0, 13, 13],
  [0, 0, 13, 14],
  [0, 0, 13, 16],
  [0, 0, 13, 17],
  [0, 0, 14, 14],
  [0, 0, 14, 16],
  [0, 1, 9, 10],
  [0, 1, 9, 11],
  [0, 1, 9, 12],
  [0, 1, 9, 13],
  [0, 1, 9, 14],
  [0, 1, 9, 15],
  [0, 1, 9, 16],
  [0, 1, 9, 17],
  [0, 1, 11, 12],
  [0, 1, 11, 13],
  [0, 1, 11, 14],
  [0, 1, 12, 13],
  [0, 1, 12, 14],
  [0, 1, 12, 16],
  [0, 1, 12, 17],
  [0, 1, 13, 14],
  [0, 1, 13, 15],
  [0, 1, 13, 17],
  [0, 1, 14, 17],
  [0, 3, 9, 10],
  [0, 3, 9, 11],
  [0, 3, 9, 13],
  [0, 3, 9, 14],
  [0, 3, 9, 16],
  [0, 3, 9, 17],
  [0, 3, 10, 11],
  [0, 3, 10, 14],
  [0, 3, 10, 15],
  [0, 3, 10, 17],
  [0, 3, 11, 13],
  [0, 3, 11, 15],
  [0, 3, 11, 16],
  [0, 3, 16, 17],
  [0, 4, 9, 13],
  [0, 4, 9, 14],
  [0, 4, 9, 16],
  [0, 4, 9, 17],
  [0, 4, 10, 12],
  [0, 4, 10, 14],
  [0, 4, 10, 17],
  [0, 4, 11, 15],
  [0, 4, 11, 16],
  [0, 5, 9, 14],
  [0, 5, 9, 16],
  [0, 5, 10, 12],
  [0, 5, 10, 17]]
def more (g : ℕ → ℕ) (l : List ℕ) := [l, l.map g]
def both (g : ℕ → ℕ) (l : List ℕ) := [l,l.map g,(l.map g).map g]
def other (j : ℕ) := swap (tr (swap j))
def images (l : List ℕ) :=
  (((more rev l).flatMap (more swap)).flatMap (both tr)).flatMap (both other)
def sortL (l : List ℕ) := l.insertionSort (· ≤ ·)
def findIdx (a b c : ℕ) : ℕ :=
  (5616750986897477793391094750249057333070812899771935467594257755004685732132094044728252323900527060482018217989139683610950057026570493057479260918767093034731595657888905547601645400083745588212246663645147255239682437423114505213380268433955196608605279140403636842006390305360543341691132845162801669496850426640789921916592448003118938250136195103151685802656412779994519388618278715344086847955968695152338003547710807442066742578048190264873378573976676910086252116004183871462879813186025115460464414263313943279224528158576180103126607544065874027879685240679634358295782626231016572336541931169999799615172710270766150221613502197323404705938865620652596835249956442133185152675404902133998219252595301215916570700906258585243606551931598228246042616999113342846984750770528199871832513968441334822857190592887706535810131715806974664976229548919681810860904741463840717066133470710940032633530944189202358892767233628442574363898188832859365736139683627274727326231613854026501187286093393324218860140395018633004574080654339112818856867336165688232474484097425336686164409486207186839140545511813202109028910595067011266538560220424797749137378899144020803907873631233552357633057913543716461790794357541872726423092132710331050925934708652491478354507739954210890790892136074566377815143595729313232586419272641463665190703383506500290824602662538865785283307137406074371254562761841175169223757565009430622916041646657876480775082982568418164060698411440722967775420549175187509994255454824617873983508647430411723569313477229709944244940452369507048496393764200475075623513671178660894931093165508643499862977813705980009678228479647050519576812813426155336926110907883132977617203346156590927523869979300207351196169886967011911567050205267225367938264597999346040517861875986817595087737887710596155049879263747431186627808926214338087893245255219076074732626307812159850604335153283082484630134307483300077968751162670057653171789326563557165480517942348699001614733126177266219466129002533814277356960167077507798807245822459643774207970678149390873767920307010748624543897735527555144106265395116062101362719272327311254769560244835694956486328974366213182972148355534032681514519890506746867848645848542888316652860882230594193735780970864337140688748904107005866062405898564815610920663525631797993625368634038376327180076119174754524517530471684020984528473937965426007079381971701823819446267939147824774763295571274424805017276239315473266262188280351773010776978789107483276152830143098629483008167596175292296789185266400443654333602048448514576566877417357524404434846071845019646739715023725558925099008 >>> (12*(81*a+9*b+c))) % 4096
def getImage (i : ℕ) :=
  (reps[i/36]?).bind (fun r => ((images r)[i%36]?).map sortL)
theorem total : ∀ a b c : Fin 9, (a.val ≠ 0 ∨ b.val ≠ 0 ∨ c.val ≠ 0) →
    getImage (findIdx a b c) = some (sortL [0,a,9+b.val,9+c.val]) := by decide +kernel

lemma sortedWitness {l : List ℕ} {i : ℕ} (ht : getImage i = some (sortL l)) :
    ∃ r ∈ reps, ∃ d ∈ images r, sortL d = sortL l := by
  unfold getImage at ht
  cases e : reps[i/36]? with
  | none => simp [e] at ht
  | some r =>
    rw [e] at ht
    change ((images r)[i%36]?).map sortL = some (sortL l) at ht
    cases e' : (images r)[i%36]? with
    | none => simp [e'] at ht
    | some d =>
      exact ⟨r,List.mem_of_getElem? e,d,List.mem_of_getElem? e',by simpa [e'] using ht⟩

def Symmetry (g : ℕ → ℕ) :=
  (∀ i, i < 18 → g i < 18) ∧ ∀ l, Good l → gen (l.map g) = gen l

theorem S_tr : Symmetry tr := ⟨by intro i hi;unfold tr;omega, fun l _ => gen_tr l⟩
theorem S_swap : Symmetry swap := ⟨by intro i hi;unfold swap; split <;> omega, gen_swap⟩
theorem S_rev : Symmetry rev := ⟨by intro i hi;unfold rev;omega, gen_rev⟩
theorem good_map {g : ℕ → ℕ} (h : Symmetry g) {l : List ℕ} (hl : Good l) :
    Good (l.map g) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact h.1 _ (hl j hj)

lemma compS {g f : ℕ → ℕ} (h : Symmetry g) (k : Symmetry f) : Symmetry (g ∘ f) := by
  refine ⟨fun i hi => h.1 _ (k.1 _ hi),?_⟩
  intro l hl
  rw [← List.map_map,h.2 _ (good_map k hl),k.2 l hl]
theorem S_other : Symmetry other := compS S_swap (compS S_tr S_swap)

theorem preserved {l r : List ℕ} (hl : Good l) (hr : r ∈ images l) :
    Good r ∧ gen r = gen l := by
  have f {g : ℕ → ℕ} (h : Symmetry g) {t u : List ℕ} (ht : Good t ∧ gen t = gen l)
      (hu : u ∈ both g t) : Good u ∧ gen u = gen l := by
    simp only [both,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact ht
    · exact ⟨good_map h ht.1,(h.2 _ ht.1).trans ht.2⟩
    · exact ⟨good_map h (good_map h ht.1),
        (h.2 _ (good_map h ht.1)).trans ((h.2 _ ht.1).trans ht.2)⟩
  have g {g : ℕ → ℕ} {t u : List ℕ} (h : u ∈ more g t) : u ∈ both g t := by
    simp [more] at h; simp [both];tauto
  obtain ⟨a,ha,hra⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,hab⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,hc,hbc⟩ := List.mem_flatMap.mp hb
  exact f S_other (f S_tr (f S_swap (f S_rev ⟨hl,rfl⟩ (g hc)) (g hbc)) hab) hra
end LY
namespace LY
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
def cheb (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z-3
  | n+2 => (z-2)*cheb z (n+1) - cheb z n

lemma cheb_spec (t : ℝ) (n : ℕ) :
    Real.cos t * cheb (field t) n = Real.cos ((2*(n:ℝ)+1)*t) := by
  induction n using cheb.induct with
  | case1 => simp [cheb]
  | case2 =>
    rw [cheb,Nat.cast_one,show (2:ℝ)*1+1=3 by norm_num,Real.cos_three_mul]
    unfold field
    ring
  | case3 n ih jh =>
    rw [cheb,mul_sub,mul_left_comm,jh,ih]
    push_cast
    have e := Real.cos_add_cos ((2*((n:ℝ)+2)+1)*t) ((2*(n:ℝ)+1)*t)
    rw [show ((2*((n:ℝ)+2)+1)*t+(2*(n:ℝ)+1)*t)/2=(2*((n:ℝ)+1)+1)*t by ring,
        show ((2*((n:ℝ)+2)+1)*t-(2*(n:ℝ)+1)*t)/2=2*t by ring,Real.cos_two_mul] at e
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    unfold field
    linarith
def right (x y : ℝ) (a b c : ℕ) : ℕ → (ℕ → ℝ) → ℝ
  | 0,z => z (a+b+c)
  | n+1,z =>
    let u := if n < 2 then b else c
    let v := if n < 2 then c+a else b+a
    oneArm x y u v * right x y a b c n z +
      oneArm x y (1-u) (2-v) * right x y a b c n (fun k => z (k+1))

def baseMass (x y : ℝ) (k : ℕ) :=
  ((List.range 2).map fun a =>
    ((List.range 2).map fun b =>
      ((List.range 2).map fun c => right x y a b c 4 (target k)).sum).sum).sum

def cosinePair (n : ℕ) (t : ℝ) (w : ℕ → ℝ) : ℝ :=
  2*((List.range (n+1)).map fun i => w (n-i) * Real.cos ((2*(i:ℝ)+1)*t)).sum

def smallPartition (x y t : ℝ) := cosinePair 3 t (baseMass x y)
def largePartition (x y : ℝ) (l : List ℕ) (t : ℝ) := cosinePair 10 t (mass x y l)
end
end LY

namespace LY
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
lemma pair_cheb (n : ℕ) (t : ℝ) (w : ℕ → ℝ) :
    cosinePair n t w = 2*Real.cos t *
     ((List.range (n+1)).map fun i => w (n-i)*cheb (field t) i).sum := by
  unfold cosinePair
  rw [mul_assoc,← List.sum_map_mul_left _ _ (Real.cos t)]
  simp only [← cheb_spec]
  congr 2
  apply List.map_congr_left
  intro i hi
  ring

lemma small_weights (x y : ℝ) :
    baseMass x y 0 = D.val x y ∧ baseMass x y 1 = W1.val x y ∧
    baseMass x y 2 = W2.val x y ∧ baseMass x y 3 = W3.val x y := by
  simp only [baseMass,show List.range 2 = [0,1] by rfl,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,right,oneArm,target,D,W1,W2,W3,mon,Cell.vadd,Cell.vmul,Cell.vone,vcp,vscale,Cell.vx,Cell.vy]
  norm_num
  all_goals ring_nf
  all_goals simp

lemma small_eq (x y : ℝ) : smallPartition x y = BaseZ x y := by
  funext t
  obtain ⟨h0,h1,h2,h3⟩ := small_weights x y
  rw [smallPartition,pair_cheb]
  unfold BaseZ Z G
  congr 1
  simp only [show List.range (3+1) = [0,1,2,3] by rfl,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.reduceSub,h0,h1,h2,h3,cheb,A,E,C,Cell.vsub,Cell.vadd,vscale]
  push_cast
  ring

lemma basis_eq (w : ℕ → Cell) (x y z : ℝ) :
    ((List.range 11).map fun i => (w (10-i)).val x y*cheb z i).sum =
       poly x y z (basis w) := by
  simp only [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by rfl,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.reduceSub,poly,basis,Cell.vsub,Cell.vadd,vscale,cheb]
  push_cast
  ring

lemma large_eq (x y : ℝ) (l : List ℕ) (h : l.length = 4) :
    largePartition x y l = LiftZ x y l h := by
  funext t
  rw [largePartition,pair_cheb]
  exact congrArg (fun a => 2*Real.cos t*a) (basis_eq (Cell.coeff l h) x y (field t))
end
end LY

