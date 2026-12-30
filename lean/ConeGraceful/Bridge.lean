module

public import ConeGraceful.Lifting

@[expose] public section

namespace ConeGraceful

namespace Affine

abbrev Lin := Int × Int
abbrev Band := Lin × Lin
def ev (n : Nat) (x : Lin) : Int := x.1 * (n : Int) + x.2
def leAll (x y : Lin) : Bool := decide (x.1 ≤ y.1 ∧ x.1+x.2 ≤ y.1+y.2)
theorem leAll_sound {x y : Lin} (h : leAll x y = true) (n : Nat) (hn : n ≥ 1) :
    ev n x ≤ ev n y := by
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  have hmul := Int.mul_nonneg (show 0 ≤ y.1 - x.1 by omega) (show 0 ≤ (n:Int)-1 by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_one,Int.mul_one] at hmul
  unfold ev; omega

def stop (i : Band) : Lin := (i.2.1, i.2.2+1)
def lex (x y : Lin) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))
def events (xs ys : List Band) : List Lin := xs.map Prod.fst ++ ys.map stop
/-- Structural recursion. Even insufficient fuel preserves the input multiset. -/
def mix : Nat → List Lin → List Lin → List Lin
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if lex x y then x :: mix k xs (y::ys) else y :: mix k (x::xs) ys

theorem mix_perm (k : Nat) (xs ys : List Lin) : (mix k xs ys).Perm (xs ++ ys) := by
  induction k generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp [mix]
      | cons y ys =>
        rw [mix]
        split
        · exact List.Perm.cons x (ih xs (y::ys))
        · exact (List.Perm.cons y (ih (x::xs) ys)).trans List.perm_middle.symm

def sortN : Nat → List Lin → List Lin
  | 0, xs => xs
  | k+1, xs =>
    if xs.length ≤ 1 then xs else
      let j := xs.length / 2
      mix xs.length (sortN k (xs.take j)) (sortN k (xs.drop j))

theorem sortN_perm (k : Nat) (xs : List Lin) : (sortN k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [sortN]
    split
    · exact List.Perm.refl _
    · dsimp only
      apply (mix_perm _ _ _).trans
      have h := (ih (xs.take (xs.length/2))).append (ih (xs.drop (xs.length/2)))
      rw [List.take_append_drop] at h
      exact h

def balance (xs ys : List Band) : Bool :=
  decide (sortN 10 (events xs ys) = sortN 10 (events ys xs))
def tally (n : Nat) (d : Int) (xs : List Band) :=
  xs.countP (fun i => decide (ev n i.1 ≤ d ∧ d ≤ ev n i.2))

theorem interval_identity (n : Nat) (d : Int) (xs : List Band)
    (h : ∀ i ∈ xs, ev n i.1 ≤ ev n i.2) :
    (xs.map Prod.fst).countP (fun x => decide (ev n x ≤ d)) =
    tally n d xs + (xs.map stop).countP (fun x => decide (ev n x ≤ d)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := h i (by simp)
    have hr := ih (fun j hj => h j (by simp [hj]))
    have he : ev n (stop i) = ev n i.2 + 1 := by unfold ev stop; simp [Int.add_assoc]
    simp only [tally, List.map_cons, List.countP_cons, decide_eq_true_eq, he] at hr ⊢
    split <;> split <;> split <;> omega

theorem balance_sound {xs ys : List Band} (h : balance xs ys = true)
    (n : Nat) (d : Int) (hx : ∀ i ∈ xs, ev n i.1 ≤ ev n i.2)
    (hy : ∀ i ∈ ys, ev n i.1 ≤ ev n i.2) :
    tally n d xs = tally n d ys := by
  have hp : (events xs ys).Perm (events ys xs) := by
    have ht := (sortN_perm 10 (events xs ys)).symm
    rw [of_decide_eq_true h] at ht
    exact ht.trans (sortN_perm _ _)
  have he := hp.countP_eq (fun x => decide (ev n x ≤ d))
  unfold events at he
  rw [List.countP_append, List.countP_append, interval_identity n d xs hx,
    interval_identity n d ys hy] at he
  omega

theorem count_ofFn {α} {p : Nat} (f : Fin p → α) (P : α → Bool) :
    (List.ofFn f).countP P = countFin p (fun i => P (f i)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.ofFn_succ, List.countP_cons, ih]
    unfold countFin
    rw [sumNat_succ_zero, Nat.add_comm]
    rfl
end Affine
end ConeGraceful

namespace ConeGraceful.Affine

theorem cycle_ofFn {α} {p : Nat} (hp : p > 0) (f : Fin p → α) :
    (List.ofFn f).zip ((List.ofFn f).tail ++ [f ⟨0,hp⟩]) =
    List.ofFn (fun i => (f i, f (SingleTemplate.nextIdx i))) := by
  apply List.ext_getElem
  · simp only [List.length_zip,List.length_append,List.length_tail,List.length_ofFn,
      List.length_singleton]; omega
  intro i h1 h2
  have hi : i < p := by simpa using h2
  rw [List.getElem_zip, List.getElem_ofFn, List.getElem_ofFn]
  apply Prod.ext
  · rfl
  · simp only [List.getElem_append]
    split
    · next h =>
      rw [List.getElem_tail, List.getElem_ofFn]
      apply congrArg f
      apply Fin.ext
      simp only [SingleTemplate.nextIdx]
      simp only [List.length_tail,List.length_ofFn] at h
      rw [Nat.mod_eq_of_lt (by omega : i+1 < p)]
    · next h =>
      have he : i - (List.ofFn f).tail.length = 0 := by simp; omega
      simp only [List.length_tail,List.length_ofFn] at h
      have ht : i+1 = p := by omega
      simp only [he, List.getElem_cons_zero]
      apply congrArg f
      apply Fin.ext
      simp [SingleTemplate.nextIdx, ht]

end ConeGraceful.Affine
