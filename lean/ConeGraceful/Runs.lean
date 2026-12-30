module

public import ConeGraceful.Blocks

@[expose] public section

namespace ConeGraceful.Affine

def Run.lo (r : Run) := if r.up then r.x else r.last
def Run.hi (r : Run) := if r.up then r.last else r.x

def lower (u : Bool) (x : Int) (k : Nat) := if u then x else x - k
def upper (u : Bool) (x : Int) (k : Nat) := if u then x + k else x

theorem endpoints {n : Nat} (hn : n ≥ 1) (r : Run) :
    ev n r.lo = lower r.up (ev n r.x) (r.factor*(n-1)) ∧
    ev n r.hi = upper r.up (ev n r.x) (r.factor*(n-1)) := by
  cases h : r.up <;> simp [Run.lo,Run.hi,h,ev_last hn,dir,lower,upper,Int.sub_eq_add_neg]

theorem walk_count (u : Bool) (k : Nat) (x d : Int) :
    walk (fun z => decide (z = d)) u k x =
    if lower u x k ≤ d ∧ d ≤ upper u x k then 1 else 0 := by
  induction k generalizing x with
  | zero =>
    cases u <;> simp [lower,upper,walk,hit] <;> split <;> split <;> omega
  | succ k ih =>
    rw [walk,ih]
    cases u <;> simp [lower,upper,dir,hit] <;> split <;> split <;> split <;> omega

theorem walk_congr (u : Bool) (k : Nat) (x : Int) (f g : Int → Bool)
    (h : ∀ z, lower u x k ≤ z → z ≤ upper u x k → f z = g z) :
    walk f u k x = walk g u k x := by
  induction k generalizing x with
  | zero =>
    rw [walk,walk,h x] <;> cases u <;> simp [lower,upper]
  | succ k ih =>
    have hx := h x (by cases u <;> simp [lower] <;> omega) (by cases u <;> simp [upper] <;> omega)
    rw [walk,walk,hx,ih (x + dir u)]
    intro z hl hu
    apply h <;> cases u <;> simp [lower,upper,dir] at * <;> omega

theorem walk_zero (u : Bool) (k : Nat) (x : Int) :
    walk (fun _ => false) u k x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [walk,ih,hit]

theorem score_congr {n : Nat} (hn : n ≥ 1) (r : Run) (t : Test) (g : Int → Bool)
    (h : ∀ z, ev n r.lo ≤ z → z ≤ ev n r.hi → t.pred r.kind z = g z) :
    r.score n t = walk g r.up (r.factor*(n-1)) (ev n r.x) := by
  rw [(endpoints hn r).1,(endpoints hn r).2] at h
  exact walk_congr _ _ _ _ _ h

/-- A query selects a subset of runs, translating or reflecting their values. -/
structure Image where
  take : Bool
  reflect : Bool
  offset : Lin

def Image.bands (a : Image) (r : Run) : List Band :=
  if a.take then
    if a.reflect then [(minus a.offset r.hi, minus a.offset r.lo)]
    else [(plus r.lo a.offset, plus r.hi a.offset)]
  else []

def Image.test (a : Image) (n : Nat) (z d : Int) :=
  a.take && decide ((if a.reflect then ev n a.offset - z else z + ev n a.offset) = d)

theorem image_score {n : Nat} (hn : n ≥ 1) (r : Run) (t : Test) (a : Image) (d : Int)
    (h : ∀ z, ev n r.lo ≤ z → z ≤ ev n r.hi → t.pred r.kind z = a.test n z d) :
    r.score n t = tally n d (a.bands r) := by
  by_cases ht : a.take = true
  · by_cases hf : a.reflect = true
    · rw [score_congr hn r t (fun z => decide (z = ev n a.offset - d)) (by
        intro z hl hu
        rw [h z hl hu]
        simp [Image.test,ht,hf]
        omega),walk_count,← (endpoints hn r).1,← (endpoints hn r).2]
      simp [Image.bands,ht,hf,tally,List.countP_cons]
      split <;> split <;> omega
    · rw [score_congr hn r t (fun z => decide (z = d - ev n a.offset)) (by
        intro z hl hu
        rw [h z hl hu]
        simp [Image.test,ht,hf]
        omega),walk_count,← (endpoints hn r).1,← (endpoints hn r).2]
      simp [Image.bands,ht,hf,tally,List.countP_cons]
      split <;> split <;> omega
  · rw [score_congr hn r t (fun _ => false) (by
      intro z hl hu
      rw [h z hl hu]
      simp [Image.test,ht]),walk_zero]
    simp [Image.bands,ht,tally]

def ltAll (x y : Lin) := leAll (plus x (const 1)) y
theorem lt_sound {x y : Lin} (h : ltAll x y = true) {n : Nat} (hn : n ≥ 1) :
    ev n x < ev n y := by
  have ht := leAll_sound h n hn
  simp only [ev_plus,ev_const] at ht
  omega

structure Family where
  D : Nat
  r : Nat
  a : Nat
  b0 : Nat
  blocks : List Block

namespace Family

def size (u : Family) (n : Nat) := u.D * n + u.r
def p (u : Family) : Lin := (u.D,u.r)
def m (u : Family) := plus u.p u.p
def pair (u : Family) := u.D == 16
def b (u : Family) : Lin := (if u.pair then 18 else 4,u.b0)
def c (u : Family) := plus u.b ((u.D / 2 : Nat),(u.r / 2 : Nat))
def runs (u : Family) := compile u.blocks

@[simp] theorem ev_p (u : Family) (n : Nat) : ev n u.p = u.size n := by
  simp [ev,p,size]
@[simp] theorem ev_m (u : Family) (n : Nat) : ev n u.m = 2 * (u.size n : Int) := by
  simp [m]; omega

def floorBase (u : Family) (h : Bool) : Lin :=
  if u.pair then const 1 else if h then plus u.p (const 1) else const 0
def ceilingBase (u : Family) (h : Bool) : Lin :=
  if h then u.m else minus (if u.pair then u.b else u.p) (const 1)

end Family

def Kind.axis (k : Kind) (u : Family) : Lin :=
  match k with
  | .vertex _ => const u.a
  | .rim _ _ => const 0

def Kind.mobile : Kind → Bool
  | .vertex h => h
  | .rim a b => a != b

def Kind.oriented : Kind → Bool → Bool
  | .vertex _, _ => true
  | .rim a b, neg => (a == b) || (if neg then a else b)

def Kind.safe (k : Kind) (u : Family) (n : Nat) (z : Int) : Bool :=
  match k with
  | .vertex h => decide (ev n (u.floorBase h) ≤ z ∧ z ≤ ev n (u.ceilingBase h))
  | .rim a b => decide ((a = false ∧ b = true → 0 < z) ∧
                          (a = true ∧ b = false → z < 0))

def bad (u : Family) (n : Nat) : Test where
  pred k z := !(k.safe u n z)
  rev := by
    intro a b d
    cases a <;> cases b <;> simp [Kind.safe]

/-- The signed value of a high vertex is minus its decoded base. -/
def signOK (h : Bool) (x : Lin) :=
  if h then leAll (minus (const 0) x) (const (-1)) else leAll (const 0) x

def Run.bounds (r : Run) (u : Family) :=
  match r.kind with
  | .vertex h => signOK h r.x && signOK h r.last &&
    leAll (u.floorBase h) r.lo && leAll r.hi (u.ceilingBase h)
  | .rim _ _ => true

def Run.neg (r : Run) (u : Family) := ltAll r.hi (r.kind.axis u)
def Run.check (u : Family) (r : Run) :=
  r.bounds u && (r.neg u || ltAll (r.kind.axis u) r.lo) &&
    r.kind.oriented (r.neg u)

theorem run_side {u : Family} {r : Run} (h : r.check u = true)
    {n : Nat} (hn : n ≥ 1) {z} (hl : ev n r.lo ≤ z) (hu : z ≤ ev n r.hi) :
    if r.neg u then z < ev n (r.kind.axis u) else ev n (r.kind.axis u) < z := by
  simp only [Run.check,Bool.and_eq_true,Bool.or_eq_true] at h
  split
  · next he => exact Int.lt_of_le_of_lt hu (lt_sound he hn)
  · next he => exact Int.lt_of_lt_of_le (lt_sound (h.1.2.resolve_left he) hn) hl

theorem run_safe {u : Family} {r : Run} (h : r.check u = true)
    {n : Nat} (hn : n ≥ 1) {z} (hl : ev n r.lo ≤ z) (hu : z ≤ ev n r.hi) :
    r.kind.safe u n z = true := by
  have hs := run_side h hn hl hu
  simp only [Run.check,Bool.and_eq_true] at h
  obtain ⟨⟨hb,_⟩,ho⟩ := h
  cases hk : r.kind with
  | vertex a =>
    simp only [Run.bounds,hk,Bool.and_eq_true] at hb
    exact decide_eq_true ⟨Int.le_trans (leAll_sound hb.1.2 n hn) hl,
      Int.le_trans hu (leAll_sound hb.2 n hn)⟩
  | rim a b =>
    cases a <;> cases b <;> cases he : r.neg u <;>
      simp [hk,he,Kind.oriented,Kind.axis,Kind.safe] at ho hs ⊢ <;> omega

def mag (z : Int) := if z < 0 then -z else z

def wheel (u : Family) (n : Nat) (moving : Bool) (d : Int) : Test where
  pred k z := (k.mobile == moving) && decide (mag (z - ev n (k.axis u)) = d)
  rev := by
    intro a b z
    have e : mag (-z) = mag z := by unfold mag; split <;> split <;> omega
    simp [Kind.mobile,Kind.axis,e,bne_comm]

def Run.wheelImage (u : Family) (moving : Bool) (r : Run) : Image :=
  ⟨r.kind.mobile == moving, r.neg u,
    if r.neg u then r.kind.axis u else minus (const 0) (r.kind.axis u)⟩

theorem wheel_score {u : Family} {r : Run} (h : r.check u = true)
    {n : Nat} (hn : n ≥ 1) (moving : Bool) (d : Int) :
    r.score n (wheel u n moving d) = tally n d ((r.wheelImage u moving).bands r) := by
  apply image_score hn
  intro z hl hu
  have hs := run_side h hn hl hu
  cases he : r.neg u <;> simp [he,Run.wheelImage,wheel,Image.test,mag] at hs ⊢ <;>
    split <;> first | omega | rfl | rw [show -(z - ev n (r.kind.axis u)) = ev n (r.kind.axis u) - z by omega]

namespace Family

def top (u : Family) (second : Bool) := if second then u.c else u.b
def highOff (u : Family) (second : Bool) :=
  minus (if u.pair then u.m else const 0) (u.top second)
def lowOff (u : Family) (second : Bool) :=
  plus (if u.pair then const 0 else u.p) (u.top second)

end Family

def seedTest (u : Family) (n : Nat) (second : Bool) (d : Int) : Test where
  pred k z := match k with
    | .vertex h => decide ((if h then z + ev n (u.highOff second)
                             else ev n (u.lowOff second) - z) = d)
    | .rim _ _ => false
  rev := by intros; rfl

def Run.seedImage (u : Family) (second : Bool) (r : Run) : Image :=
  match r.kind with
  | .vertex h => ⟨true,!h,if h then u.highOff second else u.lowOff second⟩
  | .rim _ _ => ⟨false,false,const 0⟩

theorem seed_score (u : Family) (r : Run) {n : Nat} (hn : n ≥ 1) (second : Bool) (d : Int) :
    r.score n (seedTest u n second d) = tally n d ((r.seedImage u second).bands r) := by
  apply image_score hn
  intro z _ _
  cases hk : r.kind with
  | vertex a => cases a <;> simp [Run.seedImage,hk,Image.test,seedTest]
  | rim => simp [Run.seedImage,hk,Image.test,seedTest]

end ConeGraceful.Affine
