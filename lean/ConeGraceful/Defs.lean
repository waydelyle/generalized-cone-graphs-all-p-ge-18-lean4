module

@[expose] public section

/-!
# Generalized Cone Graph Gracefulness: Core Definitions

Defines the generalized cone graph `G(p, q) = C_p + Kbar_q` on `p` rim vertices
and `q` independent apex vertices, its adjacency relation `ConeAdj`, its unordered
edge set `Sym2Edge`, an explicit edge enumeration `Edge p q` proved bijective with
both `Sym2Edge p q` (for `p >= 3`) and `Fin (p * (q + 1))`, and the standard
definition of a graceful labeling `IsGraceful p q`.

Pure Lean 4.36.0 stdlib (zero Mathlib).
-/

namespace ConeGraceful

/-- Standard bijectivity predicate (pure stdlib). -/
def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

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

/-- Helper for modular successor on `Fin p`. -/
theorem succ_mod_eq {p i : Nat} (hi : i < p) :
    (i + 1) % p = if i + 1 < p then i + 1 else 0 := by
  split
  · next h => exact Nat.mod_eq_of_lt h
  · next h =>
    have heq : i + 1 = p := by omega
    rw [heq, Nat.mod_self]

theorem ConeAdj_irrefl {p q : Nat} (hp : p ≥ 3) (u : Vertex p q) :
    ¬ ConeAdj p q u u := by
  cases u with
  | rim i =>
    simp only [ConeAdj]
    intro h
    have hi := i.isLt
    have hm := succ_mod_eq hi
    rcases h with h | h <;> (rw [hm] at h; split at h <;> omega)
  | apex j =>
    simp [ConeAdj]

/-- Unordered pairs of elements of `α`, defined as the quotient of `α × α` by swap. -/
def Sym2 (α : Type) : Type :=
  Quot (fun (a b : α × α) => a = b ∨ (a.1 = b.2 ∧ a.2 = b.1))

def Sym2.mk {α : Type} (u v : α) : Sym2 α :=
  Quot.mk _ (u, v)

theorem Sym2.mk_symm {α : Type} (u v : α) : Sym2.mk u v = Sym2.mk v u :=
  Quot.sound (Or.inr ⟨rfl, rfl⟩)

/-- Unordered pair equality criterion. -/
theorem Sym2.mk_eq_iff {α : Type} (u v u' v' : α) :
    Sym2.mk u v = Sym2.mk u' v' ↔ (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  constructor
  · intro h
    let P : Sym2 α → Prop :=
      Quot.lift (fun p => (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)) (by
        intro a b hab
        apply propext
        rcases hab with rfl | ⟨h1, h2⟩
        · rfl
        · rw [h1, h2]; exact or_comm)
    have h1 : P (Sym2.mk u v) := Or.inl ⟨rfl, rfl⟩
    rw [h] at h1
    exact h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Sym2.mk_symm u v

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

theorem Edge.endpoints_adj {p q : Nat} (e : Edge p q) :
    ConeAdj p q e.endpoints.1 e.endpoints.2 := by
  cases e with
  | rim i => simp [Edge.endpoints, ConeAdj]
  | spoke i j => simp [Edge.endpoints, ConeAdj]

/-- Map from indexed edges `Edge p q` to unordered edges `Sym2Edge p q`. -/
def Edge.toSym2 {p q : Nat} (e : Edge p q) : Sym2Edge p q :=
  ⟨Sym2.mk e.endpoints.1 e.endpoints.2, e.endpoints_adj⟩

/-- For `p >= 3`, `Edge p q` is in exact bijection with the unordered edge set `Sym2Edge p q`. -/
theorem Edge.toSym2_bijective {p q : Nat} (hp : p ≥ 3) :
    Bijective (Edge.toSym2 (p := p) (q := q)) := by
  constructor
  · intro e1 e2 h
    have hval : Sym2.mk e1.endpoints.1 e1.endpoints.2 = Sym2.mk e2.endpoints.1 e2.endpoints.2 :=
      congrArg Subtype.val h
    rw [Sym2.mk_eq_iff] at hval
    cases e1 with
    | rim i1 =>
      cases e2 with
      | rim i2 =>
        simp only [Edge.endpoints, Vertex.rim.injEq] at hval
        rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact congrArg Edge.rim h1
        · have hi1 := i1.isLt
          have hi2 := i2.isLt
          have h1v : i1.val = (i2.val + 1) % p := congrArg Fin.val h1
          have h2v : (i1.val + 1) % p = i2.val := congrArg Fin.val h2
          rw [succ_mod_eq hi2] at h1v
          rw [succ_mod_eq hi1] at h2v
          split at h1v <;> split at h2v <;> omega
      | spoke i2 j2 =>
        simp [Edge.endpoints] at hval
    | spoke i1 j1 =>
      cases e2 with
      | rim i2 =>
        simp [Edge.endpoints] at hval
      | spoke i2 j2 =>
        simp only [Edge.endpoints, Vertex.rim.injEq, Vertex.apex.injEq] at hval
        rcases hval with ⟨h1, h2⟩ | ⟨h1, _⟩
        · subst h1; subst h2; rfl
        · cases h1
  · rintro ⟨e, he⟩
    refine Quot.inductionOn e (fun uv huv => ?_) he
    rcases uv with ⟨u, v⟩
    cases u with
    | rim i =>
      cases v with
      | rim j =>
        change ConeAdj p q (.rim i) (.rim j) at huv
        simp only [ConeAdj] at huv
        rcases huv with h | h
        · refine ⟨.rim i, Subtype.ext ?_⟩
          simp only [Edge.toSym2, Edge.endpoints]
          have hj : (⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin p) = j :=
            Fin.ext h
          rw [hj]
          rfl
        · refine ⟨.rim j, Subtype.ext ?_⟩
          simp only [Edge.toSym2, Edge.endpoints]
          have hi : (⟨(j.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ : Fin p) = i :=
            Fin.ext h
          rw [hi]
          exact Sym2.mk_symm (Vertex.rim j) (Vertex.rim i)
      | apex j =>
        refine ⟨.spoke i j, Subtype.ext rfl⟩
    | apex j =>
      cases v with
      | rim i =>
        refine ⟨.spoke i j, Subtype.ext ?_⟩
        exact Sym2.mk_symm (Vertex.rim i) (Vertex.apex j)
      | apex k =>
        exact False.elim huv

/-- Bijection between `Edge p q` and `Fin (p * (q + 1))`, proving `|E(G(p, q))| = p * (q + 1)`. -/
def Edge.toFin {p q : Nat} : Edge p q → Fin (p * (q + 1))
  | .rim i => ⟨i.val, by
      have hi := i.isLt
      have h1 : p ≤ p * (q + 1) := by
        calc p = p * 1 := (Nat.mul_one p).symm
          _ ≤ p * (q + 1) := Nat.mul_le_mul_left p (Nat.succ_le_succ (Nat.zero_le q))
      omega⟩
  | .spoke i j => ⟨(j.val + 1) * p + i.val, by
      have hi := i.isLt
      have hj := j.isLt
      have hle : (j.val + 1) * p + p ≤ p * (q + 1) := by
        have h1 : j.val + 2 ≤ q + 1 := by omega
        calc (j.val + 1) * p + p = (j.val + 1 + 1) * p := (Nat.succ_mul (j.val + 1) p).symm
          _ = p * (j.val + 2) := Nat.mul_comm _ _
          _ ≤ p * (q + 1) := Nat.mul_le_mul_left p h1
      omega⟩

def Edge.ofFin {p q : Nat} (hp : p > 0) (k : Fin (p * (q + 1))) : Edge p q :=
  if h : k.val < p then
    .rim ⟨k.val, h⟩
  else
    .spoke ⟨k.val % p, Nat.mod_lt _ hp⟩ ⟨k.val / p - 1, by
      have hk : k.val < (q + 1) * p := Nat.mul_comm p (q + 1) ▸ k.isLt
      have hge : 1 ≤ k.val / p := by
        rw [Nat.le_div_iff_mul_le hp]
        omega
      have hlt : k.val / p < q + 1 := by
        rw [Nat.div_lt_iff_lt_mul hp]
        exact hk
      omega⟩

theorem Edge.ofFin_toFin {p q : Nat} (hp : p > 0) (e : Edge p q) :
    Edge.ofFin hp (Edge.toFin e) = e := by
  cases e with
  | rim i =>
    simp [Edge.ofFin, Edge.toFin, i.isLt]
  | spoke i j =>
    have hi := i.isLt
    have hnot : ¬ ((j.val + 1) * p + i.val < p) := by
      have : p ≤ (j.val + 1) * p := by
        calc p = 1 * p := (Nat.one_mul p).symm
          _ ≤ (j.val + 1) * p := Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.zero_le _))
      omega
    simp only [Edge.ofFin, Edge.toFin, hnot, ↓reduceDIte]
    have hmod : ((j.val + 1) * p + i.val) % p = i.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
    have hdiv : ((j.val + 1) * p + i.val) / p = j.val + 1 := by
      rw [Nat.mul_comm (j.val + 1) p, Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.add_zero]
    congr 1
    · exact Fin.ext hmod
    · exact Fin.ext (by simp only []; omega)

theorem Edge.toFin_ofFin {p q : Nat} (hp : p > 0) (k : Fin (p * (q + 1))) :
    Edge.toFin (Edge.ofFin hp k) = k := by
  unfold Edge.ofFin
  split
  · next h => exact Fin.ext rfl
  · next h =>
    apply Fin.ext
    simp only [Edge.toFin]
    have hge : 1 ≤ k.val / p := by
      rw [Nat.le_div_iff_mul_le hp]; omega
    have hsub : k.val / p - 1 + 1 = k.val / p := by omega
    rw [hsub]
    have hdm := Nat.div_add_mod k.val p
    rw [Nat.mul_comm]
    omega

theorem Edge.toFin_bijective {p q : Nat} (hp : p > 0) :
    Bijective (Edge.toFin (p := p) (q := q)) :=
  ⟨fun e1 e2 h => by rw [← Edge.ofFin_toFin hp e1, ← Edge.ofFin_toFin hp e2, h],
   fun k => ⟨Edge.ofFin hp k, Edge.toFin_ofFin hp k⟩⟩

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

theorem natAbsDiff_mod2 (a b : Nat) : natAbsDiff a b % 2 = (a + b) % 2 := by
  unfold natAbsDiff; split <;> omega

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

theorem sym2Weight_toSym2 {p q : Nat} (f : Vertex p q → Nat) (e : Edge p q) :
    sym2Weight f e.toSym2.val = edgeWeight f e := rfl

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

/-- Equivalence with the direct unordered-edge (`Sym2Edge`) formulation for `p >= 3`. -/
theorem IsGracefulLabeling.sym2_weight_bij {p q : Nat} (hp : p ≥ 3)
    {f : Vertex p q → Nat} (hf : IsGracefulLabeling p q f) :
    ∀ d : Nat, 1 ≤ d → d ≤ p * (q + 1) →
      ∃ e : Sym2Edge p q, sym2Weight f e.val = d ∧
        ∀ e' : Sym2Edge p q, sym2Weight f e'.val = d → e' = e := by
  intro d hd1 hdm
  obtain ⟨e, he, huniq⟩ := hf.weight_bij d hd1 hdm
  refine ⟨e.toSym2, he, ?_⟩
  intro e' he'
  obtain ⟨e0, rfl⟩ := (Edge.toSym2_bijective hp).2 e'
  have : e0 = e := huniq e0 he'
  rw [this]

end ConeGraceful

namespace ConeGraceful

/-- Both directions of the unordered-edge characterization. -/
theorem labeling_iff_unordered {p q : Nat} (hp : p ≥ 3) (f : Vertex p q → Nat) :
    IsGracefulLabeling p q f ↔
    (∀ v, f v ≤ p * (q+1)) ∧ Function.Injective f ∧
    (∀ e : Sym2Edge p q, 1 ≤ sym2Weight f e.val ∧ sym2Weight f e.val ≤ p * (q+1)) ∧
    ∀ d : Nat, 1 ≤ d → d ≤ p * (q+1) →
      ∃ e : Sym2Edge p q, sym2Weight f e.val = d ∧
        ∀ e' : Sym2Edge p q, sym2Weight f e'.val = d → e' = e := by
  constructor
  · intro h
    refine ⟨h.le_m,h.inj,?_,h.sym2_weight_bij hp⟩
    intro e
    obtain ⟨i,rfl⟩ := (Edge.toSym2_bijective hp).2 e
    exact h.weight_range i
  · rintro ⟨hle,hi,hr,hb⟩
    refine ⟨hle,hi,fun i => hr i.toSym2,?_⟩
    intro d h1 hm
    obtain ⟨e,he,hu⟩ := hb d h1 hm
    obtain ⟨i,rfl⟩ := (Edge.toSym2_bijective hp).2 e
    exact ⟨i,he,fun j hj => (Edge.toSym2_bijective hp).1 (hu j.toSym2 hj)⟩


def IsGracefulUnordered (p q : Nat) : Prop :=
  ∃ f : Vertex p q → Nat,
    (∀ v, f v ≤ p * (q+1)) ∧ Function.Injective f ∧
    (∀ e : Sym2Edge p q, 1 ≤ sym2Weight f e.val ∧ sym2Weight f e.val ≤ p * (q+1)) ∧
    ∀ d : Nat, 1 ≤ d → d ≤ p * (q+1) →
      ∃ e : Sym2Edge p q, sym2Weight f e.val = d ∧
        ∀ e' : Sym2Edge p q, sym2Weight f e'.val = d → e' = e

theorem graceful_iff_unordered {p q : Nat} (hp : p ≥ 3) :
    IsGraceful p q ↔ IsGracefulUnordered p q :=
  exists_congr (labeling_iff_unordered hp)

end ConeGraceful
