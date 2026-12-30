module

@[expose] public section

/-!
# Complete Classification of Graceful Generalized Cone Graphs for All `p >= 18`

A generalized cone graph `G(p, q) = C_p + Kbar_q` is the join of a `p`-cycle
`C_p` (`p >= 3`) and an independent set of `q` apex vertices (`q >= 1`), with
`p + q` vertices and `m = p * (q + 1)` edges. A graceful labeling is an
injective vertex labeling `f : V -> {0, 1, ..., m}` whose induced edge weights
`|f(u) - f(v)|` form a bijection onto `{1, 2, ..., m}`.

This Challenge has zero external imports (pure Lean 4.36.0 core) and states the
six flagship theorems of the classification:
1. `main_classification_all_ge_18`: for all `p >= 18` and `q >= 1`, `G(p, q)`
   is graceful if and only if `not (p % 4 = 2 and q % 2 = 0)` (indexed edges).
2. `main_classification_unordered_ge_18`: the same biconditional under the
   canonical unordered `Sym2Edge` / `ConeAdj` representation.
3. `graceful_non_exceptional`: `G(p, q)` is graceful for all `p >= 3` with
   `p % 4 != 2` and all `q >= 1` (at `q = 2`, resolving Redl's open question on
   double cones).
4. `graceful_exceptional_odd`: `G(p, q)` is graceful for all `p >= 18` with
   `p % 4 = 2` and all odd `q >= 1` (disproving Conjecture 2 of Zhou et al.
   (2019) at every `p = 2 (mod 4)` with `p >= 18`).
5. `parity_obstruction`: Rosa's (1967) parity obstruction showing `G(p, q)` is
   not graceful whenever `p % 4 = 2` and `q` is even.
6. `graceful_small_exceptional_known`: gracefulness of all 8 known positive
   instances at `p in {6, 10, 14}`.

Odd `q` remains open at `p = 6` (`q >= 37`), `p = 10` (`q >= 27`), and
`p = 14` (`q >= 11`).
-/

namespace ConeGraceful

/-- Vertices of the generalized cone graph `G(p, q) = C_p + Kbar_q`. -/
inductive Vertex (p q : Nat) where
  | rim (i : Fin p)
  | apex (j : Fin q)
  deriving DecidableEq, Repr

/-- Adjacency relation of `G(p, q)`: rim cycle edges plus all rim-apex spokes,
    no apex-apex edges. -/
def ConeAdj (p q : Nat) : Vertex p q → Vertex p q → Prop
  | .rim i, .rim j => (i.val + 1) % p = j.val ∨ (j.val + 1) % p = i.val
  | .rim _, .apex _ => True
  | .apex _, .rim _ => True
  | .apex _, .apex _ => False

theorem ConeAdj_symm {p q : Nat} {u v : Vertex p q} (h : ConeAdj p q u v) :
    ConeAdj p q v u := by
  cases u <;> cases v
  · exact h.symm
  · exact h
  · exact h
  · exact h

/-- Unordered pairs of elements of `α`, defined as the quotient of `α × α` by swap. -/
def Sym2 (α : Type) : Type :=
  Quot (fun (a b : α × α) => a = b ∨ (a.1 = b.2 ∧ a.2 = b.1))

/-- Adjacency lifted to unordered pairs of vertices. -/
def AdjSym2 (p q : Nat) : Sym2 (Vertex p q) → Prop :=
  Quot.lift (fun uv => ConeAdj p q uv.1 uv.2) (by
    intro a b hab
    apply propext
    rcases hab with rfl | ⟨h1, h2⟩
    · rfl
    · constructor
      · intro h; rw [← h1, ← h2] at *; exact ConeAdj_symm h
      · intro h; rw [h1, h2]; exact ConeAdj_symm h)

/-- The canonical unordered edge set of `G(p, q)`. -/
def Sym2Edge (p q : Nat) : Type :=
  { e : Sym2 (Vertex p q) // AdjSym2 p q e }

/-- Explicit indexed edge type of `G(p, q)`: `p` rim edges and `p * q` spoke edges. -/
inductive Edge (p q : Nat) where
  | rim (i : Fin p)
  | spoke (i : Fin p) (j : Fin q)
  deriving DecidableEq, Repr

/-- Endpoints of an indexed edge. -/
def Edge.endpoints {p q : Nat} : Edge p q → Vertex p q × Vertex p q
  | .rim i =>
    (.rim i, .rim ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)
  | .spoke i j => (.rim i, .apex j)

/-- Absolute difference of two natural numbers. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem natAbsDiff_symm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff
  split
  · next h1 =>
    split
    · next h2 => rw [Nat.le_antisymm h2 h1]
    · rfl
  · next h1 =>
    split
    · rfl
    · next h2 => exact absurd (Nat.le_of_lt (Nat.lt_of_not_ge h1)) h2

/-- Induced edge weight `|f(u) - f(v)|` on `Edge p q`. -/
def edgeWeight {p q : Nat} (f : Vertex p q → Nat) (e : Edge p q) : Nat :=
  let uv := e.endpoints
  natAbsDiff (f uv.1) (f uv.2)

/-- Induced edge weight lifted directly to unordered pairs `Sym2 (Vertex p q)`. -/
def sym2Weight {p q : Nat} (f : Vertex p q → Nat) : Sym2 (Vertex p q) → Nat :=
  Quot.lift (fun uv => natAbsDiff (f uv.1) (f uv.2)) (by
    intro a b hab
    rcases hab with rfl | ⟨h1, h2⟩
    · rfl
    · rw [h1, h2]; exact natAbsDiff_symm _ _)

/-- Standard definition of a graceful labeling of `G(p, q) = C_p + Kbar_q`. -/
structure IsGracefulLabeling (p q : Nat) (f : Vertex p q → Nat) : Prop where
  le_m : ∀ v : Vertex p q, f v ≤ p * (q + 1)
  inj : Function.Injective f
  weight_range : ∀ e : Edge p q, 1 ≤ edgeWeight f e ∧ edgeWeight f e ≤ p * (q + 1)
  weight_bij : ∀ d : Nat, 1 ≤ d → d ≤ p * (q + 1) →
    ∃ e : Edge p q, edgeWeight f e = d ∧ ∀ e' : Edge p q, edgeWeight f e' = d → e' = e

/-- `G(p, q)` is graceful if it has a graceful labeling. -/
def IsGraceful (p q : Nat) : Prop :=
  ∃ f : Vertex p q → Nat, IsGracefulLabeling p q f

/-- Canonical unordered-edge (`Sym2Edge`) formulation of gracefulness of `G(p, q)`. -/
def IsGracefulUnordered (p q : Nat) : Prop :=
  ∃ f : Vertex p q → Nat,
    (∀ v, f v ≤ p * (q+1)) ∧ Function.Injective f ∧
    (∀ e : Sym2Edge p q, 1 ≤ sym2Weight f e.val ∧ sym2Weight f e.val ≤ p * (q+1)) ∧
    ∀ d : Nat, 1 ≤ d → d ≤ p * (q+1) →
      ∃ e : Sym2Edge p q, sym2Weight f e.val = d ∧
        ∀ e' : Sym2Edge p q, sym2Weight f e'.val = d → e' = e

/-- Complete biconditional classification for all `p >= 18` and `q >= 1`
(indexed-edge formulation). -/
theorem main_classification_all_ge_18 (p q : Nat) (hp : p ≥ 18) (hq : q ≥ 1) :
    IsGraceful p q ↔ ¬ (p % 4 = 2 ∧ q % 2 = 0) := by
  sorry

/-- Complete biconditional classification for all `p >= 18` and `q >= 1`
(canonical unordered `Sym2Edge` / `ConeAdj` formulation). -/
theorem main_classification_unordered_ge_18 (p q : Nat) (hp : p ≥ 18) (hq : q ≥ 1) :
    IsGracefulUnordered p q ↔ ¬ (p % 4 = 2 ∧ q % 2 = 0) := by
  sorry

/-- All non-exceptional generalized cones (`p >= 3`, `p % 4 != 2`, `q >= 1`) are
graceful. At `q = 2` this resolves Redl's open question on double cones. -/
theorem graceful_non_exceptional (p q : Nat) (hp : p ≥ 3) (hmod : p % 4 ≠ 2)
    (hq : q ≥ 1) : IsGraceful p q := by
  sorry

/-- All exceptional generalized cones with `p >= 18`, `p % 4 = 2`, and odd
`q >= 1` are graceful (disproving Conjecture 2 of Zhou et al. 2019 for every
`p = 2 (mod 4)` with `p >= 18`). -/
theorem graceful_exceptional_odd (p q : Nat) (hp : p ≥ 18) (hmod : p % 4 = 2)
    (hq : q ≥ 1) (hodd : q % 2 = 1) : IsGraceful p q := by
  sorry

/-- Rosa's (1967) parity obstruction: `G(p, q)` is not graceful whenever
`p % 4 = 2` and `q` is even. -/
theorem parity_obstruction (p q : Nat) (hp : p ≥ 3) (hq : q ≥ 1)
    (hp2 : p % 4 = 2) (hq2 : q % 2 = 0) : ¬ IsGraceful p q := by
  sorry

/-- All 8 known positive graceful instances at the small exceptional rim sizes
`p in {6, 10, 14}`. -/
theorem graceful_small_exceptional_known :
    IsGraceful 6 1 ∧ IsGraceful 6 3 ∧ IsGraceful 10 1 ∧ IsGraceful 10 3 ∧
    IsGraceful 10 5 ∧ IsGraceful 14 1 ∧ IsGraceful 14 3 ∧ IsGraceful 14 5 := by
  sorry

end ConeGraceful
