module

public import ConeGraceful.Bridge

@[expose] public section

namespace ConeGraceful.Affine

def plus (x y : Lin) : Lin := (x.1+y.1,x.2+y.2)
def minus (x y : Lin) : Lin := (x.1-y.1,x.2-y.2)
def const (z : Int) : Lin := (0,z)
@[simp] theorem ev_plus (n x y) : ev n (plus x y) = ev n x + ev n y := by
  unfold ev plus
  simp only [Int.add_mul]
  omega
@[simp] theorem ev_minus (n x y) : ev n (minus x y) = ev n x - ev n y := by
  unfold ev minus
  simp only [Int.sub_mul]
  omega
@[simp] theorem ev_const (n z) : ev n (const z) = z := by simp [ev,const]

abbrev Pt := Bool × Int
abbrev Node := Bool × Lin
def point (n : Nat) (x : Node) : Pt := (x.1, ev n x.2)
def dir (u : Bool) : Int := if u then 1 else -1
@[simp] theorem dir_not (u) : dir (!u) = -dir u := by cases u <;> decide

/-- An alternating block stores decoded bases. Its two sides take opposite unit steps. -/
inductive Block where
  | one (x : Node)
  | alt (x y : Node) (up : Bool)

def path : Nat → Pt → Pt → Bool → List Pt
  | 0, x, y, _ => [x,y]
  | k+1, x, y, u =>
    x :: y :: path k (x.1,x.2 + dir u) (y.1,y.2 - dir u) u

def Block.expand (n : Nat) : Block → List Pt
  | .one x => [point n x]
  | .alt x y u => path (n-1) (point n x) (point n y) u

def expand (n : Nat) (bs : List Block) := bs.flatMap (Block.expand n)
def first : Block → Node
  | .one x | .alt x _ _ => x

def start (bs : List Block) (z : Node) : Node := (bs.head?.map first).getD z

/-- A rim run records right base minus left base. Reversed pairs are tested symmetrically. -/
inductive Kind where
  | vertex (high : Bool)
  | rim (left right : Bool)

structure Run where
  kind : Kind
  x : Lin
  up : Bool
  factor : Nat

def Run.last (r : Run) : Lin :=
  let s := dir r.up * (r.factor : Int)
  plus r.x (s,-s)
def link (x y : Node) : Run := ⟨.rim x.1 y.1, minus y.2 x.2, true, 0⟩

def Block.compile (z : Node) : Block → List Run
  | .one x => [⟨.vertex x.1,x.2,true,0⟩,link x z]
  | .alt x y u =>
    let a : Run := ⟨.vertex x.1,x.2,u,1⟩
    let b : Run := ⟨.vertex y.1,y.2,!u,1⟩
    [a,b,⟨.rim x.1 y.1,minus y.2 x.2,!u,2⟩,link (y.1,b.last) z]

def chain (z : Node) : List Block → List Run
  | [] => []
  | b::bs => b.compile (start bs z) ++ chain z bs

def origin (bs : List Block) := start bs (false,const 0)
def compile (bs : List Block) := chain (origin bs) bs

structure Test where
  pred : Kind → Int → Bool
  rev : ∀ a b d, pred (.rim a b) d = pred (.rim b a) (-d)

def Test.vert (t : Test) (x : Pt) := t.pred (.vertex x.1) x.2
def Test.edge (t : Test) (e : Pt × Pt) :=
  t.pred (.rim e.1.1 e.2.1) (e.2.2 - e.1.2)

def arcs (xs : List Pt) (z : Pt) := xs.zip (xs.tail ++ [z])
def measure (t : Test) (xs : List Pt) (z : Pt) :=
  xs.countP t.vert + (arcs xs z).countP t.edge

def hit (b : Bool) : Nat := if b then 1 else 0
def walk (f : Int → Bool) (u : Bool) : Nat → Int → Nat
  | 0,x => hit (f x)
  | k+1,x => hit (f x) + walk f u k (x + dir u)

def Run.score (n : Nat) (t : Test) (r : Run) :=
  walk (t.pred r.kind) r.up (r.factor * (n-1)) (ev n r.x)
def scores (n : Nat) (t : Test) (rs : List Run) :=
  (rs.map (Run.score n t)).sum

theorem measure_cons (t : Test) (x z : Pt) (xs : List Pt) :
    measure t (x::xs) z =
      hit (t.vert x) + hit (t.edge (x,xs.headD z)) + measure t xs z := by
  cases xs <;> simp [measure,arcs,List.countP_cons,hit,List.headD] <;> ac_rfl

theorem measure_append (t : Test) (xs ys : List Pt) (z : Pt) :
    measure t (xs ++ ys) z = measure t xs (ys.headD z) + measure t ys z := by
  induction xs with
  | nil => simp [measure,arcs]
  | cons x xs ih =>
    rw [List.cons_append,measure_cons,measure_cons,ih]
    have he : (xs ++ ys).headD z = xs.headD (ys.headD z) := by cases xs <;> rfl
    rw [he]; omega

theorem path_head (k x y u z) : (path k x y u).headD z = x := by cases k <;> rfl

theorem measure_path (t : Test) (k : Nat) (x y z : Pt) (u : Bool) :
    measure t (path k x y u) z =
    walk (t.pred (.vertex x.1)) u k x.2 +
    walk (t.pred (.vertex y.1)) (!u) k y.2 +
    walk (t.pred (.rim x.1 y.1)) (!u) (2*k) (y.2-x.2) +
    hit (t.edge ((y.1,y.2 - dir u * k),z)) := by
  induction k generalizing x y with
  | zero =>
    rw [path,measure_cons,measure_cons]
    simp [walk,measure,arcs,Test.vert,Test.edge,List.headD]
    omega
  | succ k ih =>
    rw [path,measure_cons,measure_cons,path_head,ih,Nat.mul_succ,walk,walk,
      walk,walk]
    simp only [List.headD_cons,Test.vert,Test.edge,dir_not,Int.natCast_succ,Int.mul_add,
      Int.mul_one]
    rw [t.rev y.1 x.1]
    rw [show -(x.2 + dir u - y.2) = y.2 - x.2 + -dir u by omega,
      show y.2 - dir u - (x.2 + dir u) = y.2 - x.2 + -dir u + -dir u by omega,
      show y.2 - dir u - dir u * k = y.2 - (dir u * k + dir u) by omega,
      show y.2 + -dir u = y.2 - dir u by omega]
    omega

theorem ev_last {n : Nat} (hn : n ≥ 1) (r : Run) :
    ev n r.last = ev n r.x + dir r.up * (↑(r.factor * (n-1) : Nat) : Int) := by
  unfold Run.last
  dsimp only
  rw [ev_plus]
  simp only [ev,Int.natCast_mul,Int.natCast_sub hn,Int.natCast_one,
    Int.mul_sub,Int.mul_one,Int.mul_assoc]
  omega

theorem measure_block {n : Nat} (hn : n ≥ 1) (t : Test) (b : Block) (z : Node) :
    measure t (b.expand n) (point n z) = scores n t (b.compile z) := by
  cases b with
  | one x =>
    rw [Block.expand,measure_cons]
    simp [scores,Block.compile,Run.score,link,walk,measure,arcs,Test.vert,Test.edge,point]
  | alt x y u =>
    rw [Block.expand,measure_path]
    simp [scores,Block.compile,Run.score,link,walk,Test.edge,point,ev_last hn,Int.sub_eq_add_neg,Int.neg_mul,Nat.add_assoc]

theorem expand_head (n bs z) :
    (expand n bs).headD (point n z) = point n (start bs z) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases b with
    | one => rfl
    | alt => unfold expand; simp only [List.flatMap_cons,Block.expand]; cases n-1 <;> rfl

theorem measure_chain {n : Nat} (hn : n ≥ 1) (t : Test) (bs : List Block) (z : Node) :
    measure t (expand n bs) (point n z) = scores n t (chain z bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change measure t (b.expand n ++ expand n bs) _ = _
    rw [measure_append,expand_head,measure_block hn,ih,chain]
    simp [scores]

end ConeGraceful.Affine
