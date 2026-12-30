module

public import ConeGraceful.Runs

@[expose] public section

namespace ConeGraceful.Affine

def width : List Block → Lin
  | [] => const 0
  | .one _ :: bs => plus (const 1) (width bs)
  | .alt _ _ _ :: bs => plus (2,0) (width bs)

theorem path_length (k x y u) : (path k x y u).length = 2*(k+1) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp [path,ih]; omega

theorem expand_length {n : Nat} (hn : n ≥ 1) (bs : List Block) :
    ((expand n bs).length : Int) = ev n (width bs) := by
  induction bs with
  | nil => simp [expand,width]
  | cons b bs ih =>
    change ((b.expand n ++ expand n bs).length : Int) = _
    cases b <;> simp [Block.expand,width,path_length,ih]
    · omega
    · show _ = ev n (2,0) + _
      rw [show ev n (2,0) = 2*n by simp [ev]]
      omega

def bands (rs : List Run) (f : Run → Image) :=
  rs.flatMap (fun r => (f r).bands r)

theorem tally_append (n d xs ys) :
    tally n d (xs ++ ys) = tally n d xs + tally n d ys := by
  simp [tally]

theorem scores_bands (n d rs t f)
    (h : ∀ r ∈ rs, Run.score n t r = tally n d ((f r : Image).bands r)) :
    scores n t rs = tally n d (bands rs f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have ht := ih (fun s hs => h s (by simp [hs]))
    change r.score n t + scores n t rs = tally n d ((f r).bands r ++ bands rs f)
    rw [tally_append,ht,h r (by simp)]

def shift (xs : List Band) (k : Lin) := xs.map (fun i => (plus i.1 k,plus i.2 k))
def ordered (xs : List Band) := xs.all (fun i => leAll i.1 i.2)
def equalBands (xs ys : List Band) := ordered xs && ordered ys && balance xs ys

theorem equalBands_sound {xs ys : List Band} (h : equalBands xs ys = true)
    {n : Nat} (hn : n ≥ 1) (d : Int) : tally n d xs = tally n d ys := by
  simp only [equalBands,ordered,Bool.and_eq_true,List.all_eq_true] at h
  exact balance_sound h.2 n d (fun i hi => leAll_sound (h.1.1 i hi) n hn)
    (fun i hi => leAll_sound (h.1.2 i hi) n hn)

theorem tally_shift (n d xs k) :
    tally n d (shift xs k) = tally n (d - ev n k) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [shift,List.map_cons,tally,List.countP_cons,ev_plus,decide_eq_true_eq] at ih ⊢
    rw [ih]
    split <;> split <;> omega

namespace Family

def F (u : Family) := bands u.runs (Run.wheelImage u false)
def R (u : Family) := bands u.runs (Run.wheelImage u true)
def seeds (u : Family) (second : Bool) := bands u.runs (Run.seedImage u second)

def pre (u : Family) :=
  if u.pair then
    decide (u.D = 16 ∧ u.r % 4 = 2 ∧ u.r % 2 = 0 ∧ u.a = 0) &&
    leAll (const 6) u.p && ltAll (const 0) u.b && ltAll u.b u.c && ltAll u.c u.m
  else
    decide (u.D = 12 ∧ u.r % 4 ≠ 2) && leAll (const 3) u.p &&
    ltAll (const u.a) u.p && leAll (const 0) u.b && ltAll u.b u.p

def delta (u : Family) :=
  if u.pair then equalBands (u.seeds false ++ u.seeds true) (u.R ++ shift u.F u.m)
  else equalBands (u.seeds false ++ shift u.R u.p)
    (u.R ++ [(plus u.m (const 1),plus u.m u.p)])

end Family

def checkFamily (u : Family) :=
  u.pre && decide (width u.blocks = u.p) && u.runs.all (Run.check u) &&
    equalBands (u.F ++ u.R) [(const 1,u.m)] && u.delta

structure Checked (u : Family) : Prop where
  pre : u.pre = true
  len : width u.blocks = u.p
  good : ∀ r ∈ u.runs, r.check u = true
  wheel : equalBands (u.F ++ u.R) [(const 1,u.m)] = true
  delta : u.delta = true

theorem checked {u : Family} (h : checkFamily u = true) : Checked u := by
  simp only [checkFamily,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def atIdx (u : Family) (n : Nat) (i : Fin (u.size n)) : Pt :=
  (expand n u.blocks).getD i.val (false,0)

theorem as_list {u : Family} (h : Checked u) {n : Nat} (hn : n ≥ 1) :
    List.ofFn (atIdx u n) = expand n u.blocks := by
  have hl := expand_length hn u.blocks
  rw [h.len,Family.ev_p] at hl
  apply List.ext_getElem
  · simp; omega
  intro i h₁ h₂
  rw [List.getElem_ofFn]
  simp [atIdx,List.getD,h₂]

def observations (u : Family) (n : Nat) (t : Test) :=
  countFin (u.size n) (fun i => t.edge (atIdx u n i,atIdx u n (SingleTemplate.nextIdx i))) +
  countFin (u.size n) (fun i => t.vert (atIdx u n i))

theorem count_runs {u : Family} (h : Checked u) {n : Nat} (hn : n ≥ 1)
    (hp : u.size n > 0) (t : Test) : observations u n t = scores n t u.runs := by
  have he : point n (origin u.blocks) = atIdx u n ⟨0,hp⟩ := by
    unfold origin
    rw [← expand_head,← as_list h hn]
    have head {p : Nat} (hp : p > 0) (f : Fin p → Pt) (d : Pt) :
        (List.ofFn f).headD d = f ⟨0,hp⟩ := by
      cases p with
      | zero => omega
      | succ => simp [List.ofFn_succ]
    exact head hp _ _
  unfold Family.runs compile
  rw [← measure_chain hn,← as_list h hn,he]
  unfold measure arcs observations
  rw [cycle_ofFn hp,count_ofFn,count_ofFn,Nat.add_comm]

theorem count_bad {u : Family} (h : Checked u) {n : Nat} (hn : n ≥ 1)
    (hp : u.size n > 0) : observations u n (bad u n) = 0 := by
  rw [count_runs h hn hp]
  have hz (rs : List Run) (hg : ∀ r ∈ rs, r.check u = true) : scores n (bad u n) rs = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      change r.score n (bad u n) + scores n (bad u n) rs = 0
      rw [ih (fun s hs => hg s (by simp [hs])),Nat.add_zero]
      rw [score_congr hn r _ (fun _ => false) (by
        intro z hl hu
        simp [bad,run_safe (hg r (by simp)) hn hl hu]),walk_zero]
  exact hz _ h.good

theorem count_wheel {u : Family} (h : Checked u) {n : Nat} (hn : n ≥ 1)
    (hp : u.size n > 0) (moving : Bool) (d : Int) :
    observations u n (wheel u n moving d) =
    tally n d (bands u.runs (Run.wheelImage u moving)) := by
  rw [count_runs h hn hp]
  exact scores_bands _ _ _ _ _ (fun r hr => wheel_score (h.good r hr) hn moving d)

theorem count_seeds {u : Family} (h : Checked u) {n : Nat} (hn : n ≥ 1)
    (hp : u.size n > 0) (second : Bool) (d : Int) :
    observations u n (seedTest u n second d) = tally n d (u.seeds second) := by
  rw [count_runs h hn hp]
  exact scores_bands _ _ _ _ _ (fun r _ => seed_score u r hn second d)

end ConeGraceful.Affine
