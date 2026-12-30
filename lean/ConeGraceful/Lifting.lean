module

public import ConeGraceful.Defs
public import ConeGraceful.Parity

@[expose] public section

/-!
# Single-Step and Paired-Step Lifting Meta-Theorems

Proves the two core infinite-lifting meta-theorems in pure Lean 4.36.0 stdlib
(zero Mathlib):

1. `single_step_lifting`: Given `p >= 3`, `a, b < p`, and a valid single-step
   template `tok : Fin p → Int` satisfying the finite `q = 1` wheel gracefulness
   and `q = 2` delta/spoke multiset identity, proves `∀ q ≥ 1, IsGraceful p q`.

2. `paired_step_lifting`: Given `p >= 6`, `p % 4 = 2`, `0 < b < c < 2 * p`, and
   a valid paired-step template `tok : Fin p → Int` satisfying the finite `t = 0`
   wheel partition into `F, R` and `t = 1` spoke multiset identity
   `seeds = R ++ (F + 2p)`, proves `∀ t : Nat, IsGraceful p (2 * t + 1)`.
-/

namespace ConeGraceful

/-! ## Section 1: Finite Counting Machinery -/

/-- Number of indices `i : Fin n` satisfying `P i = true`. -/
def countFin (n : Nat) (P : Fin n → Bool) : Nat :=
  sumNat n (fun i => if P i then 1 else 0)

theorem countFin_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    countFin n P = countFin n Q :=
  sumNat_congr (fun i => by rw [h i])

theorem countFin_eq_zero_iff {n : Nat} (P : Fin n → Bool) :
    countFin n P = 0 ↔ ∀ i : Fin n, P i = false := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n ih =>
    simp only [countFin, sumNat]
    constructor
    · intro h i
      have h1 : countFin n (fun j => P j.castSucc) = 0 := by
        dsimp [countFin]; split at h <;> omega
      have h2 : P (Fin.last n) = false := by
        cases hlast : P (Fin.last n)
        · rfl
        · rw [hlast] at h; simp at h
      by_cases hi : i = Fin.last n
      · rw [hi]; exact h2
      · have hilt : i.val < n := by
          have := i.isLt
          have hne : i.val ≠ n := fun hv => hi (Fin.ext hv)
          omega
        have hcast : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
        rw [← hcast]
        exact (ih (fun j => P j.castSucc)).mp h1 ⟨i.val, hilt⟩
    · intro hall
      have h1 : sumNat n (fun j => if P j.castSucc then 1 else 0) = 0 :=
        (ih (fun j => P j.castSucc)).mpr (fun j => hall j.castSucc)
      rw [h1, hall (Fin.last n)]
      rfl

theorem countFin_eq_one_iff {n : Nat} (P : Fin n → Bool) :
    countFin n P = 1 ↔ ∃ i : Fin n, P i = true ∧ ∀ j : Fin n, P j = true → j = i := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [countFin, sumNat] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [countFin, sumNat]
    cases hlast : P (Fin.last n)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      constructor
      · intro h
        obtain ⟨i, hi, huniq⟩ := (ih (fun j => P j.castSucc)).mp h
        refine ⟨i.castSucc, hi, ?_⟩
        intro j hj
        by_cases hjl : j = Fin.last n
        · rw [hjl, hlast] at hj; cases hj
        · have hjlt : j.val < n := by
            have := j.isLt
            have hne : j.val ≠ n := fun hv => hjl (Fin.ext hv)
            omega
          have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
          rw [← hcast] at hj ⊢
          exact congrArg Fin.castSucc (huniq ⟨j.val, hjlt⟩ hj)
      · rintro ⟨i, hi, huniq⟩
        apply (ih (fun j => P j.castSucc)).mpr
        by_cases hil : i = Fin.last n
        · rw [hil, hlast] at hi; cases hi
        · have hilt : i.val < n := by
            have := i.isLt
            have hne : i.val ≠ n := fun hv => hil (Fin.ext hv)
            omega
          have hcast : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
          refine ⟨⟨i.val, hilt⟩, by rw [hcast]; exact hi, ?_⟩
          intro j hj
          have heq := huniq j.castSucc hj
          have hv : j.val = i.val := congrArg Fin.val heq
          exact Fin.ext hv
    · simp only [↓reduceIte]
      constructor
      · intro h
        have hzero : countFin n (fun j => P j.castSucc) = 0 := by
          dsimp [countFin]; omega
        have hall := (countFin_eq_zero_iff (fun j => P j.castSucc)).mp hzero
        refine ⟨Fin.last n, hlast, ?_⟩
        intro j hj
        by_cases hjl : j = Fin.last n
        · exact hjl
        · have hjlt : j.val < n := by
            have := j.isLt
            have hne : j.val ≠ n := fun hv => hjl (Fin.ext hv)
            omega
          have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
          have hfalse := hall ⟨j.val, hjlt⟩
          rw [hcast, hj] at hfalse
          cases hfalse
      · rintro ⟨i, _, huniq⟩
        have hil : Fin.last n = i := huniq (Fin.last n) hlast
        have hall : ∀ j : Fin n, P j.castSucc = false := by
          intro j
          cases hj : P j.castSucc
          · rfl
          · have heq := (huniq j.castSucc hj).trans hil.symm
            have hv := congrArg Fin.val heq
            simp [Fin.last] at hv
            omega
        have hzero := (countFin_eq_zero_iff (fun j => P j.castSucc)).mpr hall
        dsimp [countFin] at hzero
        rw [hzero]

theorem countFin_pos_of_witness {n : Nat} (P : Fin n → Bool) (i : Fin n) (hi : P i = true) :
    countFin n P ≥ 1 := by
  by_cases h0 : countFin n P = 0
  · have hf := (countFin_eq_zero_iff P).mp h0 i
    rw [hi] at hf; cases hf
  · omega

/-- Reversal bijection on `Fin n`: `i ↦ n - 1 - i`. -/
theorem finRev_bijective (n : Nat) :
    Bijective (fun i : Fin n => (⟨n - 1 - i.val, by omega⟩ : Fin n)) := by
  constructor
  · intro x y h
    have hv := congrArg Fin.val h
    simp only [] at hv
    exact Fin.ext (by omega)
  · intro y
    refine ⟨⟨n - 1 - y.val, by omega⟩, Fin.ext ?_⟩
    simp only []
    omega

theorem countFin_rev (n : Nat) (P : Fin n → Bool) :
    countFin n (fun i => P ⟨n - 1 - i.val, by omega⟩) = countFin n P :=
  sumNat_bij (fun i : Fin n => ⟨n - 1 - i.val, by omega⟩) (finRev_bijective n)
    (fun i => if P i then 1 else 0)

/-- Swapping the order of two nested `sumNat` summations. -/
theorem sumNat_comm (a b : Nat) (g : Fin a → Fin b → Nat) :
    sumNat a (fun i => sumNat b (fun j => g i j)) =
      sumNat b (fun j => sumNat a (fun i => g i j)) := by
  induction a with
  | zero =>
    simp only [sumNat]
    have h0 : sumNat b (fun _ => 0) = 0 := by rw [sumNat_const]; simp
    exact h0.symm
  | succ a ih =>
    simp only [sumNat]
    rw [ih (fun i j => g i.castSucc j), ← sumNat_add]

/-- Helper: boolean `decide` equality from logical equivalence. -/
theorem decide_eq_decide {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    decide P = decide Q := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · have hnq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hnq]

/-- Splitting `countFin n P` by a boolean filter `B`: total = (B = false) + (B = true). -/
theorem countFin_split_bool (n : Nat) (B P : Fin n → Bool) :
    countFin n P =
      countFin n (fun i => !B i && P i) + countFin n (fun i => B i && P i) := by
  dsimp [countFin]
  rw [← sumNat_add]
  apply sumNat_congr
  intro i
  by_cases hB : B i = true <;> by_cases hP : P i = true <;> simp [hB, hP]

/-- Total count of edges in `G(p, q)` having weight `d`. -/
def countEdge (p q : Nat) (f : Vertex p q → Nat) (d : Nat) : Nat :=
  countFin p (fun i => decide (edgeWeight f (.rim i) = d)) +
  sumNat q (fun j => countFin p (fun i => decide (edgeWeight f (.spoke i j) = d)))

/-- `countEdge` equals `countFin (p * (q + 1))` over `Edge.ofFin`. -/
theorem countEdge_eq_countFin {p q : Nat} (hp0 : p > 0) (f : Vertex p q → Nat) (d : Nat) :
    countEdge p q f d =
      countFin (p * (q + 1)) (fun k => decide (edgeWeight f (Edge.ofFin hp0 k) = d)) := by
  dsimp [countEdge, countFin]
  rw [sumNat_mul_succ p q (fun k => if decide (edgeWeight f (Edge.ofFin hp0 k) = d) then 1 else 0)]
  congr 1
  · apply sumNat_congr
    intro i
    have hid : Edge.ofFin (q := q) hp0 ⟨i.val, rimIdx_lt i⟩ = Edge.rim i :=
      Edge.ofFin_toFin hp0 (Edge.rim i)
    rw [hid]
  · apply sumNat_congr
    intro j
    apply sumNat_congr
    intro i
    have hid : Edge.ofFin (q := q) hp0 ⟨(j.val + 1) * p + i.val, spokeIdx_lt i j⟩ = Edge.spoke i j :=
      Edge.ofFin_toFin hp0 (Edge.spoke i j)
    rw [hid]

/-- Bridge theorem: verifying vertex range, injectivity, and exact `countEdge` yields `IsGracefulLabeling`. -/
theorem isGraceful_of_countEdge {p q : Nat} (hp0 : p > 0) (f : Vertex p q → Nat)
    (hle : ∀ v : Vertex p q, f v ≤ p * (q + 1))
    (hinj : Function.Injective f)
    (hcount : ∀ d : Nat, countEdge p q f d = if 1 ≤ d ∧ d ≤ p * (q + 1) then 1 else 0) :
    IsGracefulLabeling p q f := by
  refine ⟨hle, hinj, ?_, ?_⟩
  · intro e
    let d := edgeWeight f e
    have hpos : countFin (p * (q + 1)) (fun k => decide (edgeWeight f (Edge.ofFin hp0 k) = d)) ≥ 1 := by
      apply countFin_pos_of_witness _ (Edge.toFin e)
      rw [Edge.ofFin_toFin hp0 e]
      simp [d]
    rw [← countEdge_eq_countFin hp0 f d, hcount d] at hpos
    by_cases hr : 1 ≤ d ∧ d ≤ p * (q + 1)
    · exact hr
    · simp [hr] at hpos
  · intro d hd1 hdm
    have hc1 : countFin (p * (q + 1)) (fun k => decide (edgeWeight f (Edge.ofFin hp0 k) = d)) = 1 := by
      rw [← countEdge_eq_countFin hp0 f d, hcount d]
      simp [hd1, hdm]
    obtain ⟨k, hk, huniq⟩ := (countFin_eq_one_iff _).mp hc1
    have hkd : edgeWeight f (Edge.ofFin hp0 k) = d := of_decide_eq_true hk
    refine ⟨Edge.ofFin hp0 k, hkd, ?_⟩
    intro e' he'
    have hk' : Edge.toFin e' = k := huniq (Edge.toFin e') (by
      rw [Edge.ofFin_toFin hp0 e', he']
      simp)
    rw [← hk', Edge.ofFin_toFin hp0 e']

/-- Splitting `sumNat (n + 1) g` into `g 0` and `sumNat n (fun j => g (j + 1))`. -/
theorem sumNat_succ_zero (n : Nat) (g : Fin (n + 1) → Nat) :
    sumNat (n + 1) g =
      g ⟨0, Nat.succ_pos n⟩ + sumNat n (fun j => g ⟨j.val + 1, by omega⟩) := by
  induction n with
  | zero =>
    simp [sumNat, Fin.last]
  | succ n ih =>
    change sumNat (n + 1) (fun k => g k.castSucc) + g (Fin.last (n + 1)) = _
    rw [ih (fun k => g k.castSucc)]
    simp only [sumNat, Fin.last, Fin.val_castSucc, Fin.castSucc_mk]
    omega

/-- Splitting `sumNat (2 * t) g` into `t` consecutive pairs `(2*k, 2*k + 1)`. -/
theorem sumNat_two_mul (t : Nat) (g : Fin (2 * t) → Nat) :
    sumNat (2 * t) g =
      sumNat t (fun k => g ⟨2 * k.val, by omega⟩ + g ⟨2 * k.val + 1, by omega⟩) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [sumNat_cast_eq h2 g]
    have hstep1 : sumNat (2 * t + 2) (fun i => g ⟨i.val, by omega⟩) =
        sumNat (2 * t + 1) (fun i => g ⟨i.val, by omega⟩) + g ⟨2 * t + 1, by omega⟩ := rfl
    have hstep2 : sumNat (2 * t + 1) (fun i => g ⟨i.val, by omega⟩) =
        sumNat (2 * t) (fun i => g ⟨i.val, by omega⟩) + g ⟨2 * t, by omega⟩ := rfl
    rw [hstep1, hstep2, ih (fun i => g ⟨i.val, by omega⟩)]
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    omega

/-! ## Section 2: Single-Step Lifting Meta-Theorem -/

/-- A single-step lifting template for `G(p, q)` (all `q >= 1`). -/
structure SingleTemplate (p : Nat) where
  a : Nat
  b : Nat
  tok : Fin p → Int

namespace SingleTemplate

def isHigh {p : Nat} (T : SingleTemplate p) (i : Fin p) : Bool :=
  decide (T.tok i < 0)

def base {p : Nat} (T : SingleTemplate p) (i : Fin p) : Nat :=
  if T.tok i ≥ 0 then (T.tok i).toNat else (2 * p + 1 + T.tok i).toNat

def nextIdx {p : Nat} (i : Fin p) : Fin p :=
  ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Rim edge `i` is moving iff its endpoints lie in opposite bands. -/
def isMovingRim {p : Nat} (T : SingleTemplate p) (i : Fin p) : Bool :=
  T.isHigh i != T.isHigh (nextIdx i)

/-- Spoke seed for rim vertex `i` against the first interior apex `p + b` at `q = 2`. -/
def seed {p : Nat} (T : SingleTemplate p) (i : Fin p) : Nat :=
  if T.isHigh i then T.base i - T.b else p + T.b - T.base i

/-- Lifted vertex labeling of `G(p, t + 1)` (`q = t + 1`, `m = p * (t + 2)`). -/
def label {p : Nat} (T : SingleTemplate p) (t : Nat) : Vertex p (t + 1) → Nat
  | .rim i => if T.isHigh i then T.base i + p * t else T.base i
  | .apex j => if j.val = 0 then T.a else j.val * p + T.b

/-- Multiplicity of weight `d` among fixed wheel edges at `q = 1`. -/
def cntF {p : Nat} (T : SingleTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => !T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
  countFin p (fun i => !T.isHigh i && decide (natAbsDiff (T.base i) T.a = d))

/-- Multiplicity of weight `d` among moving wheel edges at `q = 1`. -/
def cntM {p : Nat} (T : SingleTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
  countFin p (fun i => T.isHigh i && decide (natAbsDiff (T.base i) T.a = d))

/-- Multiplicity of weight `d` among the `p` interior-spoke seeds at `q = 2`. -/
def cntB {p : Nat} (T : SingleTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => decide (T.seed i = d))

/-- Finite, kernel-decidable validity predicate for a single-step lifting template. -/
structure Valid {p : Nat} (T : SingleTemplate p) (hp : p ≥ 3) : Prop where
  ha : T.a < p
  hb : T.b < p
  htok : ∀ i : Fin p, -(p : Int) ≤ T.tok i ∧ T.tok i < (p : Int)
  hbase_inj : ∀ i j : Fin p, T.base i = T.base j → i = j
  hbase_ne_a : ∀ i : Fin p, T.base i ≠ T.a
  hwheel : ∀ d : Fin (2 * p + 1),
    T.cntF d.val + T.cntM d.val = if 1 ≤ d.val ∧ d.val ≤ 2 * p then 1 else 0
  hdelta : ∀ d : Fin (3 * p + 1),
    T.cntB d.val + (if d.val ≥ p then T.cntM (d.val - p) else 0) =
      T.cntM d.val + (if 2 * p + 1 ≤ d.val ∧ d.val ≤ 3 * p then 1 else 0)

theorem base_low_lt {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (i : Fin p) (hl : T.isHigh i = false) : T.base i < p := by
  have h1 := hT.htok i
  simp only [isHigh, decide_eq_false_iff_not] at hl
  unfold base
  have hge : T.tok i ≥ 0 := by omega
  simp only [hge, ↓reduceIte]
  omega

theorem base_high_bounds {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (i : Fin p) (hh : T.isHigh i = true) : p + 1 ≤ T.base i ∧ T.base i ≤ 2 * p := by
  have h1 := hT.htok i
  simp only [isHigh, decide_eq_true_eq] at hh
  unfold base
  have hnot : ¬ (T.tok i ≥ 0) := by omega
  simp only [hnot, ↓reduceIte]
  omega

theorem base_le_2p {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (i : Fin p) : T.base i ≤ 2 * p := by
  cases h : T.isHigh i
  · have := base_low_lt hT i h; omega
  · exact (base_high_bounds hT i h).2

theorem cntF_eq_zero_of_gt {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    {d : Nat} (hd : d > 2 * p) : T.cntF d = 0 := by
  unfold cntF
  have h1 : countFin p (fun i => !T.isMovingRim i &&
      decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_le_2p hT i
    have hb2 := base_le_2p hT (nextIdx i)
    have hne : natAbsDiff (T.base i) (T.base (nextIdx i)) ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  have h2 : countFin p (fun i => !T.isHigh i && decide (natAbsDiff (T.base i) T.a = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_le_2p hT i
    have ha := hT.ha
    have hne : natAbsDiff (T.base i) T.a ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  rw [h1, h2]

theorem cntM_eq_zero_of_gt {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    {d : Nat} (hd : d > 2 * p) : T.cntM d = 0 := by
  unfold cntM
  have h1 : countFin p (fun i => T.isMovingRim i &&
      decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_le_2p hT i
    have hb2 := base_le_2p hT (nextIdx i)
    have hne : natAbsDiff (T.base i) (T.base (nextIdx i)) ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  have h2 : countFin p (fun i => T.isHigh i && decide (natAbsDiff (T.base i) T.a = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_le_2p hT i
    have ha := hT.ha
    have hne : natAbsDiff (T.base i) T.a ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  rw [h1, h2]

theorem cntB_eq_zero_of_gt {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    {d : Nat} (hd : d > 2 * p) : T.cntB d = 0 := by
  unfold cntB
  apply (countFin_eq_zero_iff _).mpr
  intro i
  have hb := hT.hb
  have hne : T.seed i ≠ d := by
    unfold seed
    cases h : T.isHigh i
    · have := base_low_lt hT i h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := base_high_bounds hT i h; simp only [↓reduceIte]; omega
  simp [hne]

theorem hwheel_all {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp) (d : Nat) :
    T.cntF d + T.cntM d = if 1 ≤ d ∧ d ≤ 2 * p then 1 else 0 := by
  by_cases hd : d ≤ 2 * p
  · exact hT.hwheel ⟨d, by omega⟩
  · have hgt : d > 2 * p := by omega
    rw [cntF_eq_zero_of_gt hT hgt, cntM_eq_zero_of_gt hT hgt]
    simp [hd]

theorem hdelta_all {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp) (d : Nat) :
    T.cntB d + (if d ≥ p then T.cntM (d - p) else 0) =
      T.cntM d + (if 2 * p + 1 ≤ d ∧ d ≤ 3 * p then 1 else 0) := by
  by_cases hd : d ≤ 3 * p
  · exact hT.hdelta ⟨d, by omega⟩
  · have hgt3 : d > 3 * p := by omega
    have hgt2 : d > 2 * p := by omega
    have hgt2m : d - p > 2 * p := by omega
    rw [cntB_eq_zero_of_gt hT hgt2, cntM_eq_zero_of_gt hT hgt2, cntM_eq_zero_of_gt hT hgt2m]
    simp [hd]

/-- Range bound for all vertices at step `t`. -/
theorem label_le_m {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (t : Nat) (v : Vertex p (t + 1)) : T.label t v ≤ p * (t + 2) := by
  have hm : p * (t + 2) = 2 * p + p * t := by
    rw [Nat.mul_add, Nat.mul_comm p 2]; omega
  cases v with
  | rim i =>
    dsimp [label]
    cases h : T.isHigh i
    · have := base_low_lt hT i h; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := base_high_bounds hT i h; simp only [↓reduceIte]; omega
  | apex j =>
    dsimp [label]
    split
    · have := hT.ha; omega
    · have hj := j.isLt
      have hb := hT.hb
      have hmul : j.val * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
      rw [Nat.mul_comm t p] at hmul
      omega

/-- Injectivity of `T.label t` for all `t : Nat`. -/
theorem label_inj {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (t : Nat) : Function.Injective (T.label t) := by
  have ha := hT.ha
  have hb := hT.hb
  intro u v huv
  cases u with
  | rim i1 =>
    cases v with
    | rim i2 =>
      dsimp [label] at huv
      cases h1 : T.isHigh i1 <;> cases h2 : T.isHigh i2
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        exact congrArg Vertex.rim (hT.hbase_inj i1 i2 huv)
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        have := base_low_lt hT i1 h1
        have := base_high_bounds hT i2 h2
        omega
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        have := base_high_bounds hT i1 h1
        have := base_low_lt hT i2 h2
        omega
      · rw [h1, h2] at huv; simp only [↓reduceIte] at huv
        exact congrArg Vertex.rim (hT.hbase_inj i1 i2 (by omega))
    | apex j2 =>
      by_cases hj0 : j2.val = 0
      · have hap : T.label t (.apex j2) = T.a := by simp [label, hj0]
        rw [hap] at huv
        dsimp [label] at huv
        cases h1 : T.isHigh i1
        · rw [h1] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
          exact absurd huv (hT.hbase_ne_a i1)
        · rw [h1] at huv; simp only [↓reduceIte] at huv
          have := base_high_bounds hT i1 h1
          omega
      · have hap : T.label t (.apex j2) = j2.val * p + T.b := by simp [label, hj0]
        rw [hap] at huv
        dsimp [label] at huv
        have hjlt := j2.isLt
        have hlo : p ≤ j2.val * p := Nat.le_mul_of_pos_left p (by omega)
        have hhi : j2.val * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_comm t p] at hhi
        cases h1 : T.isHigh i1
        · rw [h1] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
          have := base_low_lt hT i1 h1
          omega
        · rw [h1] at huv; simp only [↓reduceIte] at huv
          have := base_high_bounds hT i1 h1
          omega
  | apex j1 =>
    cases v with
    | rim i2 =>
      by_cases hj0 : j1.val = 0
      · have hap : T.label t (.apex j1) = T.a := by simp [label, hj0]
        rw [hap] at huv
        dsimp [label] at huv
        cases h2 : T.isHigh i2
        · rw [h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
          exact absurd huv.symm (hT.hbase_ne_a i2)
        · rw [h2] at huv; simp only [↓reduceIte] at huv
          have := base_high_bounds hT i2 h2
          omega
      · have hap : T.label t (.apex j1) = j1.val * p + T.b := by simp [label, hj0]
        rw [hap] at huv
        dsimp [label] at huv
        have hjlt := j1.isLt
        have hlo : p ≤ j1.val * p := Nat.le_mul_of_pos_left p (by omega)
        have hhi : j1.val * p ≤ t * p := Nat.mul_le_mul_right p (by omega)
        rw [Nat.mul_comm t p] at hhi
        cases h2 : T.isHigh i2
        · rw [h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
          have := base_low_lt hT i2 h2
          omega
        · rw [h2] at huv; simp only [↓reduceIte] at huv
          have := base_high_bounds hT i2 h2
          omega
    | apex j2 =>
      dsimp [label] at huv
      split at huv <;> split at huv
      · next h1 h2 => exact congrArg Vertex.apex (Fin.ext (by omega))
      · next h1 h2 =>
        have : p ≤ j2.val * p := Nat.le_mul_of_pos_left p (by omega)
        omega
      · next h1 h2 =>
        have : p ≤ j1.val * p := Nat.le_mul_of_pos_left p (by omega)
        omega
      · next h1 h2 =>
        have hmul : j1.val * p = j2.val * p := by omega
        have hj : j1.val = j2.val := Nat.eq_of_mul_eq_mul_right (by omega) hmul
        exact congrArg Vertex.apex (Fin.ext hj)

/-- Exact edge-weight count decomposition for `T.label t` at any step `t : Nat`. -/
theorem countEdge_decomp {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (t d : Nat) :
    countEdge p (t + 1) (T.label t) d =
      T.cntF d +
      (if d ≥ p * t then T.cntM (d - p * t) else 0) +
      sumNat t (fun j => if d ≥ p * j.val then T.cntB (d - p * j.val) else 0) := by
  unfold countEdge
  -- Split spoke sum into apex 0 and interior apices 1..t
  rw [sumNat_succ_zero t]
  -- 1. Rim edges: split into fixed and moving
  have hrim_w : ∀ i : Fin p, edgeWeight (T.label t) (.rim i) =
      natAbsDiff (if T.isHigh i then T.base i + p * t else T.base i)
                 (if T.isHigh (nextIdx i) then T.base (nextIdx i) + p * t else T.base (nextIdx i)) :=
    fun _ => rfl
  have hrim : countFin p (fun i => decide (edgeWeight (T.label t) (.rim i) = d)) =
      countFin p (fun i => !T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
      (if d ≥ p * t then
        countFin p (fun i => T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d - p * t))
       else 0) := by
    rw [countFin_split_bool p T.isMovingRim]
    congr 1
    · apply countFin_congr
      intro i
      rw [hrim_w i]
      cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
      · have hm : T.isMovingRim i = false := by simp [isMovingRim, h1, h2]
        simp [hm]
      · simp [isMovingRim, h1, h2]
      · simp [isMovingRim, h1, h2]
      · have hm : T.isMovingRim i = false := by simp [isMovingRim, h1, h2]
        simp only [hm, Bool.not_false, Bool.true_and, ↓reduceIte]
        have hdiff : natAbsDiff (T.base i + p * t) (T.base (nextIdx i) + p * t) =
            natAbsDiff (T.base i) (T.base (nextIdx i)) := by
          unfold natAbsDiff; split <;> split <;> omega
        rw [hdiff]
    · by_cases hdt : d ≥ p * t
      · simp only [hdt, ↓reduceIte]
        apply countFin_congr
        intro i
        rw [hrim_w i]
        cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
        · simp [isMovingRim, h1, h2]
        · have hm : T.isMovingRim i = true := by simp [isMovingRim, h1, h2]
          have hlo := base_low_lt hT i h1
          have hhi := base_high_bounds hT (nextIdx i) h2
          simp only [hm, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hw : natAbsDiff (T.base i) (T.base (nextIdx i) + p * t) =
              natAbsDiff (T.base i) (T.base (nextIdx i)) + p * t := by
            unfold natAbsDiff; split <;> split <;> omega
          rw [hw]
          exact decide_eq_decide (by omega)
        · have hm : T.isMovingRim i = true := by simp [isMovingRim, h1, h2]
          have hhi := base_high_bounds hT i h1
          have hlo := base_low_lt hT (nextIdx i) h2
          simp only [hm, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hw : natAbsDiff (T.base i + p * t) (T.base (nextIdx i)) =
              natAbsDiff (T.base i) (T.base (nextIdx i)) + p * t := by
            unfold natAbsDiff; split <;> split <;> omega
          rw [hw]
          exact decide_eq_decide (by omega)
        · simp [isMovingRim, h1, h2]
      · simp only [hdt, ↓reduceIte]
        apply (countFin_eq_zero_iff _).mpr
        intro i
        rw [hrim_w i]
        cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
        · simp [isMovingRim, h1, h2]
        · have hlo := base_low_lt hT i h1
          have hhi := base_high_bounds hT (nextIdx i) h2
          have hne : natAbsDiff (T.base i) (T.base (nextIdx i) + p * t) ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [isMovingRim, h1, h2, hne]
        · have hhi := base_high_bounds hT i h1
          have hlo := base_low_lt hT (nextIdx i) h2
          have hne : natAbsDiff (T.base i + p * t) (T.base (nextIdx i)) ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [isMovingRim, h1, h2, hne]
        · simp [isMovingRim, h1, h2]
  -- 2. Spokes to apex 0: split into low (fixed) and high (moving)
  have hsp0_w : ∀ i : Fin p, edgeWeight (T.label t) (.spoke i ⟨0, Nat.succ_pos t⟩) =
      natAbsDiff (if T.isHigh i then T.base i + p * t else T.base i) T.a :=
    fun _ => rfl
  have hsp0 : countFin p (fun i => decide (edgeWeight (T.label t) (.spoke i ⟨0, Nat.succ_pos t⟩) = d)) =
      countFin p (fun i => !T.isHigh i && decide (natAbsDiff (T.base i) T.a = d)) +
      (if d ≥ p * t then
        countFin p (fun i => T.isHigh i && decide (natAbsDiff (T.base i) T.a = d - p * t))
       else 0) := by
    rw [countFin_split_bool p T.isHigh]
    congr 1
    · apply countFin_congr
      intro i
      rw [hsp0_w i]
      cases h1 : T.isHigh i <;> simp
    · by_cases hdt : d ≥ p * t
      · simp only [hdt, ↓reduceIte]
        apply countFin_congr
        intro i
        rw [hsp0_w i]
        cases h1 : T.isHigh i
        · simp
        · have hhi := base_high_bounds hT i h1
          have ha := hT.ha
          simp only [Bool.true_and, ↓reduceIte]
          have hw : natAbsDiff (T.base i + p * t) T.a = natAbsDiff (T.base i) T.a + p * t := by
            unfold natAbsDiff; split <;> split <;> omega
          rw [hw]
          exact decide_eq_decide (by omega)
      · simp only [hdt, ↓reduceIte]
        apply (countFin_eq_zero_iff _).mpr
        intro i
        rw [hsp0_w i]
        cases h1 : T.isHigh i
        · simp
        · have hhi := base_high_bounds hT i h1
          have ha := hT.ha
          have hne : natAbsDiff (T.base i + p * t) T.a ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [hne]
  -- 3. Interior spokes (apices 1..t): swap summation order, reverse high indices, swap back
  have hextra :
      sumNat t (fun j => countFin p (fun i =>
        decide (edgeWeight (T.label t) (.spoke i ⟨j.val + 1, by omega⟩) = d))) =
      sumNat t (fun j => if d ≥ p * j.val then T.cntB (d - p * j.val) else 0) := by
    dsimp [countFin]
    rw [sumNat_comm t p]
    have hinner : ∀ i : Fin p,
        sumNat t (fun j => if decide (edgeWeight (T.label t) (.spoke i ⟨j.val + 1, by omega⟩) = d) then 1 else 0) =
        sumNat t (fun j => if decide (T.seed i + p * j.val = d) then 1 else 0) := by
      intro i
      have hb := hT.hb
      cases hi : T.isHigh i
      · apply sumNat_congr
        intro j
        have hlo := base_low_lt hT i hi
        have hw : edgeWeight (T.label t) (.spoke i ⟨j.val + 1, by omega⟩) = T.seed i + p * j.val := by
          simp only [edgeWeight, Edge.endpoints, label, hi, seed, Bool.false_eq_true, ↓reduceIte]
          have hnz : j.val + 1 ≠ 0 := by omega
          simp only [hnz, ↓reduceIte]
          have hmul : (j.val + 1) * p = p + p * j.val := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j.val p]; omega
          unfold natAbsDiff; split <;> omega
        rw [hw]
      · have hhi := base_high_bounds hT i hi
        have hrev := countFin_rev t (fun j => decide (T.seed i + p * j.val = d))
        dsimp [countFin] at hrev
        rw [← hrev]
        apply sumNat_congr
        intro j
        have hjlt := j.isLt
        have hw : edgeWeight (T.label t) (.spoke i ⟨j.val + 1, by omega⟩) =
            T.seed i + p * (t - 1 - j.val) := by
          simp only [edgeWeight, Edge.endpoints, label, hi, seed, ↓reduceIte]
          have hnz : j.val + 1 ≠ 0 := by omega
          simp only [hnz, ↓reduceIte]
          have hmul1 : (j.val + 1) * p + p * (t - 1 - j.val) = p * t := by
            rw [Nat.mul_comm (j.val + 1) p, ← Nat.mul_add]
            congr 1; omega
          unfold natAbsDiff; split <;> omega
        rw [hw]
    rw [sumNat_congr hinner, sumNat_comm p t]
    apply sumNat_congr
    intro j
    by_cases hdj : d ≥ p * j.val
    · simp only [hdj, ↓reduceIte, cntB, countFin]
      apply sumNat_congr
      intro i
      have hdec : decide (T.seed i + p * j.val = d) = decide (T.seed i = d - p * j.val) :=
        decide_eq_decide (by omega)
      rw [hdec]
    · simp only [hdj, ↓reduceIte]
      have h0 : countFin p (fun i => decide (T.seed i + p * j.val = d)) = 0 := by
        apply (countFin_eq_zero_iff _).mpr
        intro i
        have hne : T.seed i + p * j.val ≠ d := by omega
        simp [hne]
      exact h0
  rw [hrim, hsp0, hextra]
  unfold cntF cntM
  split <;> omega

/-- Induction on `t` proves exact bijectivity of edge weights for all `t : Nat`. -/
theorem countEdge_exact {p : Nat} {T : SingleTemplate p} {hp : p ≥ 3} (hT : T.Valid hp)
    (t d : Nat) :
    countEdge p (t + 1) (T.label t) d = if 1 ≤ d ∧ d ≤ p * (t + 2) then 1 else 0 := by
  induction t with
  | zero =>
    rw [countEdge_decomp hT 0 d]
    simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, sumNat, Nat.add_zero]
    have hmul : p * (0 + 2) = 2 * p := by rw [Nat.mul_comm]
    rw [hmul]
    exact hwheel_all hT d
  | succ t ih =>
    have hprev := countEdge_decomp hT t d
    have hcurr := countEdge_decomp hT (t + 1) d
    rw [hprev] at ih
    rw [hcurr]
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    have hpt1 : p * (t + 1) = p * t + p := Nat.mul_succ p t
    have hpt2 : p * (t + 2) = p * t + 2 * p := by
      rw [Nat.mul_add, Nat.mul_comm p 2]
    have hpt3 : p * (t + 1 + 2) = p * t + 3 * p := by
      have h3 : t + 1 + 2 = t + 3 := by omega
      rw [h3, Nat.mul_add, Nat.mul_comm p 3]
    by_cases hdt : d ≥ p * t
    · simp only [hdt, ↓reduceIte] at ih ⊢
      have hsub : (if d ≥ p * (t + 1) then T.cntM (d - p * (t + 1)) else 0) =
          (if d - p * t ≥ p then T.cntM (d - p * t - p) else 0) := by
        by_cases hu : d - p * t ≥ p
        · have hd1 : d ≥ p * (t + 1) := by omega
          have hdu : d - p * (t + 1) = d - p * t - p := by omega
          simp [hu, hd1, hdu]
        · have hd1 : ¬ (d ≥ p * (t + 1)) := by omega
          simp [hu, hd1]
      rw [hsub]
      have hdel := hdelta_all hT (d - p * t)
      by_cases hu : d - p * t ≥ p
      · simp only [hu, ↓reduceIte] at hdel ⊢
        split at ih <;> split <;> split at hdel <;> omega
      · simp only [hu, ↓reduceIte] at hdel ⊢
        split at ih <;> split <;> split at hdel <;> omega
    · have hd1 : ¬ (d ≥ p * (t + 1)) := by omega
      simp only [hdt, hd1, ↓reduceIte] at ih ⊢
      split at ih <;> split <;> omega

end SingleTemplate

/-- **Single-Step Lifting Theorem:**
    Any valid single-step template for `p >= 3` yields a graceful labeling of
    `G(p, q) = C_p + Kbar_q` for ALL `q >= 1`. -/
theorem single_step_lifting {p : Nat} (hp : p ≥ 3) (T : SingleTemplate p) (hT : T.Valid hp) :
    ∀ q : Nat, q ≥ 1 → IsGraceful p q := by
  intro q hq
  have hp0 : p > 0 := by omega
  have hqeq : (q - 1) + 1 = q := by omega
  rw [← hqeq]
  refine ⟨T.label (q - 1), ?_⟩
  exact isGraceful_of_countEdge hp0 (T.label (q - 1))
    (T.label_le_m hT (q - 1))
    (T.label_inj hT (q - 1))
    (T.countEdge_exact hT (q - 1))

/-! ## Section 3: Paired-Step Lifting Meta-Theorem -/

/-- A paired-step lifting template for `G(p, 2t + 1)` (all odd `q >= 1`). -/
structure PairedTemplate (p : Nat) where
  b : Nat
  c : Nat
  tok : Fin p → Int

namespace PairedTemplate

def isHigh {p : Nat} (T : PairedTemplate p) (i : Fin p) : Bool :=
  decide (T.tok i < 0)

def base {p : Nat} (T : PairedTemplate p) (i : Fin p) : Nat :=
  if T.tok i ≥ 0 then (T.tok i).toNat else (2 * p + 1 + T.tok i).toNat

def nextIdx {p : Nat} (i : Fin p) : Fin p :=
  ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def isMovingRim {p : Nat} (T : PairedTemplate p) (i : Fin p) : Bool :=
  T.isHigh i != T.isHigh (nextIdx i)

/-- Spoke seeds `(seedB i, seedC i)` for rim vertex `i` at `t = 1` against `(b, c)`. -/
def seedB {p : Nat} (T : PairedTemplate p) (i : Fin p) : Nat :=
  if T.isHigh i then 2 * p + T.base i - T.b else T.b - T.base i

def seedC {p : Nat} (T : PairedTemplate p) (i : Fin p) : Nat :=
  if T.isHigh i then 2 * p + T.base i - T.c else T.c - T.base i

/-- Lifted vertex labeling of `G(p, 2t + 1)` (`m = 2 * p * (t + 1)`). -/
def label {p : Nat} (T : PairedTemplate p) (t : Nat) : Vertex p (2 * t + 1) → Nat
  | .rim i => if T.isHigh i then T.base i + (2 * p) * t else T.base i
  | .apex j =>
    if j.val = 0 then 0
    else
      let k := (j.val - 1) / 2
      if (j.val - 1) % 2 = 0 then T.b + (2 * p) * k else T.c + (2 * p) * k

/-- Multiplicity of weight `d` among fixed wheel edges at `t = 0`. -/
def cntF {p : Nat} (T : PairedTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => !T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
  countFin p (fun i => !T.isHigh i && decide (T.base i = d))

/-- Multiplicity of weight `d` among moving wheel edges at `t = 0`. -/
def cntR {p : Nat} (T : PairedTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
  countFin p (fun i => T.isHigh i && decide (T.base i = d))

/-- Multiplicity of weight `d` among the `2 * p` spoke seeds at `t = 1`. -/
def cntSeeds {p : Nat} (T : PairedTemplate p) (d : Nat) : Nat :=
  countFin p (fun i => decide (T.seedB i = d)) +
  countFin p (fun i => decide (T.seedC i = d))

/-- Finite, kernel-decidable validity predicate for a paired-step lifting template. -/
structure Valid {p : Nat} (T : PairedTemplate p) (hp : p ≥ 6) (hp2 : p % 4 = 2) : Prop where
  hb0 : 0 < T.b
  hbc : T.b < T.c
  hcw : T.c < 2 * p
  hbase_low : ∀ i : Fin p, T.isHigh i = false → 0 < T.base i ∧ T.base i < T.b
  hbase_high : ∀ i : Fin p, T.isHigh i = true →
    1 ≤ T.base i ∧ T.base i ≤ 2 * p ∧ T.c < 2 * p + T.base i
  hbase_inj : ∀ i j : Fin p, T.base i = T.base j → i = j
  hmixed_sign : ∀ i : Fin p,
    (T.isHigh i = false ∧ T.isHigh (nextIdx i) = true → T.base i < T.base (nextIdx i)) ∧
    (T.isHigh i = true ∧ T.isHigh (nextIdx i) = false → T.base (nextIdx i) < T.base i)
  hwheel : ∀ d : Fin (2 * p + 1),
    T.cntF d.val + T.cntR d.val = if 1 ≤ d.val ∧ d.val ≤ 2 * p then 1 else 0
  hseeds : ∀ d : Fin (4 * p + 1),
    T.cntSeeds d.val = T.cntR d.val + (if d.val ≥ 2 * p then T.cntF (d.val - 2 * p) else 0)

theorem base_bounds {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (i : Fin p) : 1 ≤ T.base i ∧ T.base i ≤ 2 * p := by
  have hbc := hT.hbc
  have hcw := hT.hcw
  cases h : T.isHigh i
  · have hl := hT.hbase_low i h; omega
  · have hh := hT.hbase_high i h; omega

theorem cntF_eq_zero_of_gt {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) {d : Nat} (hd : d > 2 * p) : T.cntF d = 0 := by
  unfold cntF
  have h1 : countFin p (fun i => !T.isMovingRim i &&
      decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hb2 := base_bounds hT (nextIdx i)
    have hne : natAbsDiff (T.base i) (T.base (nextIdx i)) ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  have h2 : countFin p (fun i => !T.isHigh i && decide (T.base i = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hne : T.base i ≠ d := by omega
    simp [hne]
  rw [h1, h2]

theorem cntR_eq_zero_of_gt {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) {d : Nat} (hd : d > 2 * p) : T.cntR d = 0 := by
  unfold cntR
  have h1 : countFin p (fun i => T.isMovingRim i &&
      decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hb2 := base_bounds hT (nextIdx i)
    have hne : natAbsDiff (T.base i) (T.base (nextIdx i)) ≠ d := by
      unfold natAbsDiff; split <;> omega
    simp [hne]
  have h2 : countFin p (fun i => T.isHigh i && decide (T.base i = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hne : T.base i ≠ d := by omega
    simp [hne]
  rw [h1, h2]

theorem cntSeeds_eq_zero_of_gt {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) {d : Nat} (hd : d > 4 * p) : T.cntSeeds d = 0 := by
  unfold cntSeeds
  have hb0 := hT.hb0
  have hbc := hT.hbc
  have hcw := hT.hcw
  have h1 : countFin p (fun i => decide (T.seedB i = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hne : T.seedB i ≠ d := by
      unfold seedB; split <;> omega
    simp [hne]
  have h2 : countFin p (fun i => decide (T.seedC i = d)) = 0 := by
    apply (countFin_eq_zero_iff _).mpr
    intro i
    have hb1 := base_bounds hT i
    have hne : T.seedC i ≠ d := by
      unfold seedC; split <;> omega
    simp [hne]
  rw [h1, h2]

theorem hwheel_all {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (d : Nat) :
    T.cntF d + T.cntR d = if 1 ≤ d ∧ d ≤ 2 * p then 1 else 0 := by
  by_cases hd : d ≤ 2 * p
  · exact hT.hwheel ⟨d, by omega⟩
  · have hgt : d > 2 * p := by omega
    rw [cntF_eq_zero_of_gt hT hgt, cntR_eq_zero_of_gt hT hgt]
    simp [hd]

theorem hseeds_all {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (d : Nat) :
    T.cntSeeds d = T.cntR d + (if d ≥ 2 * p then T.cntF (d - 2 * p) else 0) := by
  by_cases hd : d ≤ 4 * p
  · exact hT.hseeds ⟨d, by omega⟩
  · have hgt4 : d > 4 * p := by omega
    have hgt2 : d > 2 * p := by omega
    have hgt2m : d - 2 * p > 2 * p := by omega
    rw [cntSeeds_eq_zero_of_gt hT hgt4, cntR_eq_zero_of_gt hT hgt2, cntF_eq_zero_of_gt hT hgt2m]
    simp

/-- Range bound for all vertices of `G(p, 2t + 1)` under `T.label t`. -/
theorem label_le_m {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (t : Nat) (v : Vertex p (2 * t + 1)) :
    T.label t v ≤ p * (2 * t + 1 + 1) := by
  have hm : p * (2 * t + 1 + 1) = 2 * p + (2 * p) * t := by
    have h1 : 2 * t + 1 + 1 = 2 + 2 * t := by omega
    rw [h1, Nat.mul_add, Nat.mul_comm p 2, ← Nat.mul_assoc, Nat.mul_comm p 2]
  have hbc := hT.hbc
  have hcw := hT.hcw
  cases v with
  | rim i =>
    have hb := base_bounds hT i
    dsimp [label]
    split <;> omega
  | apex j =>
    dsimp [label]
    split
    · omega
    · next hj0 =>
      have hj := j.isLt
      have hk : (j.val - 1) / 2 < t := by omega
      have hmul : (2 * p) * ((j.val - 1) / 2) + 2 * p ≤ (2 * p) * t := by
        have h1 : (j.val - 1) / 2 + 1 ≤ t := by omega
        calc (2 * p) * ((j.val - 1) / 2) + 2 * p
            = (2 * p) * ((j.val - 1) / 2 + 1) := (Nat.mul_succ (2 * p) _).symm
          _ ≤ (2 * p) * t := Nat.mul_le_mul_left (2 * p) h1
      split <;> omega

/-- Injectivity of `T.label t` for all `t : Nat`. -/
theorem label_inj {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (t : Nat) : Function.Injective (T.label t) := by
  have hb0 := hT.hb0
  have hbc := hT.hbc
  have hcw := hT.hcw
  -- Helper: any interior apex j (j.val >= 1) lies in [b, c + 2p*(t-1)]
  have hapex_bounds : ∀ (j : Fin (2 * t + 1)), j.val ≠ 0 →
      T.b ≤ T.label t (.apex j) ∧
      T.label t (.apex j) + 2 * p ≤ T.c + (2 * p) * t := by
    intro j hj0
    have hj := j.isLt
    have hk : (j.val - 1) / 2 + 1 ≤ t := by omega
    have hmul : (2 * p) * ((j.val - 1) / 2) + 2 * p ≤ (2 * p) * t := by
      calc (2 * p) * ((j.val - 1) / 2) + 2 * p
          = (2 * p) * ((j.val - 1) / 2 + 1) := (Nat.mul_succ (2 * p) _).symm
        _ ≤ (2 * p) * t := Nat.mul_le_mul_left (2 * p) hk
    dsimp [label]
    simp only [hj0, ↓reduceIte]
    split <;> omega
  -- Helper: two high/low rim labels cannot collide when t >= 1
  intro u v huv
  cases u with
  | rim i1 =>
    cases v with
    | rim i2 =>
      dsimp [label] at huv
      cases h1 : T.isHigh i1 <;> cases h2 : T.isHigh i2
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        exact congrArg Vertex.rim (hT.hbase_inj i1 i2 huv)
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        by_cases ht0 : t = 0
        · subst ht0; simp at huv; exact congrArg Vertex.rim (hT.hbase_inj i1 i2 huv)
        · have hl := hT.hbase_low i1 h1
          have hh := hT.hbase_high i2 h2
          have hwt : 2 * p ≤ (2 * p) * t := Nat.le_mul_of_pos_right (2 * p) (by omega)
          omega
      · rw [h1, h2] at huv; simp only [Bool.false_eq_true, ↓reduceIte] at huv
        by_cases ht0 : t = 0
        · subst ht0; simp at huv; exact congrArg Vertex.rim (hT.hbase_inj i1 i2 huv)
        · have hh := hT.hbase_high i1 h1
          have hl := hT.hbase_low i2 h2
          have hwt : 2 * p ≤ (2 * p) * t := Nat.le_mul_of_pos_right (2 * p) (by omega)
          omega
      · rw [h1, h2] at huv; simp only [↓reduceIte] at huv
        exact congrArg Vertex.rim (hT.hbase_inj i1 i2 (by omega))
    | apex j2 =>
      by_cases hj0 : j2.val = 0
      · have h0 : T.label t (.apex j2) = 0 := by simp [label, hj0]
        rw [h0] at huv
        have hb := base_bounds hT i1
        dsimp [label] at huv
        split at huv <;> omega
      · have hab := hapex_bounds j2 hj0
        cases h1 : T.isHigh i1
        · have hl := hT.hbase_low i1 h1
          have hr : T.label t (.rim i1) = T.base i1 := by simp [label, h1]
          omega
        · have hh := hT.hbase_high i1 h1
          have hr : T.label t (.rim i1) = T.base i1 + (2 * p) * t := by simp [label, h1]
          omega
  | apex j1 =>
    cases v with
    | rim i2 =>
      by_cases hj0 : j1.val = 0
      · have h0 : T.label t (.apex j1) = 0 := by simp [label, hj0]
        rw [h0] at huv
        have hb := base_bounds hT i2
        dsimp [label] at huv
        split at huv <;> omega
      · have hab := hapex_bounds j1 hj0
        cases h2 : T.isHigh i2
        · have hl := hT.hbase_low i2 h2
          have hr : T.label t (.rim i2) = T.base i2 := by simp [label, h2]
          omega
        · have hh := hT.hbase_high i2 h2
          have hr : T.label t (.rim i2) = T.base i2 + (2 * p) * t := by simp [label, h2]
          omega
    | apex j2 =>
      by_cases hj1 : j1.val = 0 <;> by_cases hj2 : j2.val = 0
      · exact congrArg Vertex.apex (Fin.ext (by omega))
      · have h0 : T.label t (.apex j1) = 0 := by simp [label, hj1]
        have hab := hapex_bounds j2 hj2
        omega
      · have h0 : T.label t (.apex j2) = 0 := by simp [label, hj2]
        have hab := hapex_bounds j1 hj1
        omega
      · dsimp [label] at huv
        simp only [hj1, hj2, ↓reduceIte] at huv
        have hw0 : 2 * p > 0 := by omega
        -- Compare modulo 2 * p and quotient by 2 * p
        split at huv <;> split at huv
        · next hm1 hm2 =>
          have hmul : (2 * p) * ((j1.val - 1) / 2) = (2 * p) * ((j2.val - 1) / 2) := by omega
          have hk : (j1.val - 1) / 2 = (j2.val - 1) / 2 := Nat.eq_of_mul_eq_mul_left hw0 hmul
          exact congrArg Vertex.apex (Fin.ext (by omega))
        · next hm1 hm2 =>
          have hmod := congrArg (· % (2 * p)) huv
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · next hm1 hm2 =>
          have hmod := congrArg (· % (2 * p)) huv
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · next hm1 hm2 =>
          have hmul : (2 * p) * ((j1.val - 1) / 2) = (2 * p) * ((j2.val - 1) / 2) := by omega
          have hk : (j1.val - 1) / 2 = (j2.val - 1) / 2 := Nat.eq_of_mul_eq_mul_left hw0 hmul
          exact congrArg Vertex.apex (Fin.ext (by omega))

/-- Exact edge-weight count decomposition for `T.label t` at any step `t : Nat`. -/
theorem countEdge_decomp {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (t d : Nat) :
    countEdge p (2 * t + 1) (T.label t) d =
      T.cntF d +
      (if d ≥ (2 * p) * t then T.cntR (d - (2 * p) * t) else 0) +
      sumNat t (fun k => if d ≥ (2 * p) * k.val then T.cntSeeds (d - (2 * p) * k.val) else 0) := by
  unfold countEdge
  rw [sumNat_succ_zero (2 * t)]
  -- 1. Rim edges: split into fixed and moving
  have hrim_w : ∀ i : Fin p, edgeWeight (T.label t) (.rim i) =
      natAbsDiff (if T.isHigh i then T.base i + (2 * p) * t else T.base i)
                 (if T.isHigh (nextIdx i) then T.base (nextIdx i) + (2 * p) * t else T.base (nextIdx i)) :=
    fun _ => rfl
  have hrim : countFin p (fun i => decide (edgeWeight (T.label t) (.rim i) = d)) =
      countFin p (fun i => !T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d)) +
      (if d ≥ (2 * p) * t then
        countFin p (fun i => T.isMovingRim i && decide (natAbsDiff (T.base i) (T.base (nextIdx i)) = d - (2 * p) * t))
       else 0) := by
    rw [countFin_split_bool p T.isMovingRim]
    congr 1
    · apply countFin_congr
      intro i
      rw [hrim_w i]
      cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
      · have hm : T.isMovingRim i = false := by simp [isMovingRim, h1, h2]
        simp [hm]
      · simp [isMovingRim, h1, h2]
      · simp [isMovingRim, h1, h2]
      · have hm : T.isMovingRim i = false := by simp [isMovingRim, h1, h2]
        simp only [hm, Bool.not_false, Bool.true_and, ↓reduceIte]
        have hdiff : natAbsDiff (T.base i + (2 * p) * t) (T.base (nextIdx i) + (2 * p) * t) =
            natAbsDiff (T.base i) (T.base (nextIdx i)) := by
          unfold natAbsDiff; split <;> split <;> omega
        rw [hdiff]
    · by_cases hdt : d ≥ (2 * p) * t
      · simp only [hdt, ↓reduceIte]
        apply countFin_congr
        intro i
        rw [hrim_w i]
        cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
        · simp [isMovingRim, h1, h2]
        · have hm : T.isMovingRim i = true := by simp [isMovingRim, h1, h2]
          have hlt := (hT.hmixed_sign i).1 ⟨h1, h2⟩
          simp only [hm, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hw : natAbsDiff (T.base i) (T.base (nextIdx i) + (2 * p) * t) =
              natAbsDiff (T.base i) (T.base (nextIdx i)) + (2 * p) * t := by
            unfold natAbsDiff; split <;> split <;> omega
          rw [hw]
          exact decide_eq_decide (by omega)
        · have hm : T.isMovingRim i = true := by simp [isMovingRim, h1, h2]
          have hlt := (hT.hmixed_sign i).2 ⟨h1, h2⟩
          simp only [hm, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          have hw : natAbsDiff (T.base i + (2 * p) * t) (T.base (nextIdx i)) =
              natAbsDiff (T.base i) (T.base (nextIdx i)) + (2 * p) * t := by
            unfold natAbsDiff; split <;> split <;> omega
          rw [hw]
          exact decide_eq_decide (by omega)
        · simp [isMovingRim, h1, h2]
      · simp only [hdt, ↓reduceIte]
        apply (countFin_eq_zero_iff _).mpr
        intro i
        rw [hrim_w i]
        cases h1 : T.isHigh i <;> cases h2 : T.isHigh (nextIdx i)
        · simp [isMovingRim, h1, h2]
        · have hlt := (hT.hmixed_sign i).1 ⟨h1, h2⟩
          have hne : natAbsDiff (T.base i) (T.base (nextIdx i) + (2 * p) * t) ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [isMovingRim, h1, h2, hne]
        · have hlt := (hT.hmixed_sign i).2 ⟨h1, h2⟩
          have hne : natAbsDiff (T.base i + (2 * p) * t) (T.base (nextIdx i)) ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [isMovingRim, h1, h2, hne]
        · simp [isMovingRim, h1, h2]
  -- 2. Spokes to apex 0 (label 0): low fixed (`base i`), high moving (`base i + 2p*t`)
  have hsp0_w : ∀ i : Fin p, edgeWeight (T.label t) (.spoke i ⟨0, Nat.succ_pos _⟩) =
      natAbsDiff (if T.isHigh i then T.base i + (2 * p) * t else T.base i) 0 :=
    fun _ => rfl
  have hsp0 : countFin p (fun i => decide (edgeWeight (T.label t) (.spoke i ⟨0, Nat.succ_pos _⟩) = d)) =
      countFin p (fun i => !T.isHigh i && decide (T.base i = d)) +
      (if d ≥ (2 * p) * t then
        countFin p (fun i => T.isHigh i && decide (T.base i = d - (2 * p) * t))
       else 0) := by
    rw [countFin_split_bool p T.isHigh]
    congr 1
    · apply countFin_congr
      intro i
      rw [hsp0_w i]
      cases h1 : T.isHigh i <;> simp [natAbsDiff]
    · by_cases hdt : d ≥ (2 * p) * t
      · simp only [hdt, ↓reduceIte]
        apply countFin_congr
        intro i
        rw [hsp0_w i]
        cases h1 : T.isHigh i
        · simp
        · simp only [Bool.true_and, ↓reduceIte]
          have hw : natAbsDiff (T.base i + (2 * p) * t) 0 = T.base i + (2 * p) * t := by
            unfold natAbsDiff; simp
          rw [hw]
          exact decide_eq_decide (by omega)
      · simp only [hdt, ↓reduceIte]
        apply (countFin_eq_zero_iff _).mpr
        intro i
        rw [hsp0_w i]
        cases h1 : T.isHigh i
        · simp
        · have hne : natAbsDiff (T.base i + (2 * p) * t) 0 ≠ d := by
            unfold natAbsDiff; split <;> omega
          simp [hne]
  -- 3. Extra paired spokes (`2 * t` apices grouped into `t` pairs `(b + 2pk, c + 2pk)`)
  have hextra :
      sumNat (2 * t) (fun j => countFin p (fun i =>
        decide (edgeWeight (T.label t) (.spoke i ⟨j.val + 1, by omega⟩) = d))) =
      sumNat t (fun k => if d ≥ (2 * p) * k.val then T.cntSeeds (d - (2 * p) * k.val) else 0) := by
    rw [sumNat_two_mul t]
    have hsplit_pair :
        sumNat t (fun k =>
          countFin p (fun i => decide (edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1, by omega⟩) = d)) +
          countFin p (fun i => decide (edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1 + 1, by omega⟩) = d))) =
        sumNat t (fun k => countFin p (fun i => decide (T.seedB i + (2 * p) * k.val = d))) +
        sumNat t (fun k => countFin p (fun i => decide (T.seedC i + (2 * p) * k.val = d))) := by
      rw [sumNat_add]
      have hbc := hT.hbc
      congr 1
      · -- First half: apex `b + 2p*k`
        dsimp [countFin]
        rw [sumNat_comm t p]
        have hinnerB : ∀ i : Fin p,
            sumNat t (fun k => if decide (edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1, by omega⟩) = d) then 1 else 0) =
            sumNat t (fun k => if decide (T.seedB i + (2 * p) * k.val = d) then 1 else 0) := by
          intro i
          cases hi : T.isHigh i
          · apply sumNat_congr
            intro k
            have hl := hT.hbase_low i hi
            have hw : edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1, by omega⟩) =
                T.seedB i + (2 * p) * k.val := by
              simp only [edgeWeight, Edge.endpoints, label, hi, seedB, Bool.false_eq_true, ↓reduceIte]
              have hnz : 2 * k.val + 1 ≠ 0 := by omega
              have hdiv : (2 * k.val + 1 - 1) / 2 = k.val := by omega
              have hmod : (2 * k.val + 1 - 1) % 2 = 0 := by omega
              simp only [hnz, hdiv, hmod, ↓reduceIte]
              unfold natAbsDiff; split <;> omega
            rw [hw]
          · have hh := hT.hbase_high i hi
            have hrev := countFin_rev t (fun k => decide (T.seedB i + (2 * p) * k.val = d))
            dsimp [countFin] at hrev
            rw [← hrev]
            apply sumNat_congr
            intro k
            have hklt := k.isLt
            have hw : edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1, by omega⟩) =
                T.seedB i + (2 * p) * (t - 1 - k.val) := by
              simp only [edgeWeight, Edge.endpoints, label, hi, seedB, ↓reduceIte]
              have hnz : 2 * k.val + 1 ≠ 0 := by omega
              have hdiv : (2 * k.val + 1 - 1) / 2 = k.val := by omega
              have hmod : (2 * k.val + 1 - 1) % 2 = 0 := by omega
              simp only [hnz, hdiv, hmod, ↓reduceIte]
              have hsumk : (2 * p) * k.val + 2 * p + (2 * p) * (t - 1 - k.val) = (2 * p) * t := by
                have h1 : (2 * p) * k.val + 2 * p = (2 * p) * (k.val + 1) := (Nat.mul_succ (2 * p) _).symm
                rw [h1, ← Nat.mul_add]
                congr 1; omega
              unfold natAbsDiff; split <;> omega
            rw [hw]
        rw [sumNat_congr hinnerB, sumNat_comm p t]
      · -- Second half: apex `c + 2p*k`
        dsimp [countFin]
        rw [sumNat_comm t p]
        have hinnerC : ∀ i : Fin p,
            sumNat t (fun k => if decide (edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1 + 1, by omega⟩) = d) then 1 else 0) =
            sumNat t (fun k => if decide (T.seedC i + (2 * p) * k.val = d) then 1 else 0) := by
          intro i
          cases hi : T.isHigh i
          · apply sumNat_congr
            intro k
            have hl := hT.hbase_low i hi
            have hw : edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1 + 1, by omega⟩) =
                T.seedC i + (2 * p) * k.val := by
              simp only [edgeWeight, Edge.endpoints, label, hi, seedC, Bool.false_eq_true, ↓reduceIte]
              have hnz : 2 * k.val + 1 + 1 ≠ 0 := by omega
              have hdiv : (2 * k.val + 1 + 1 - 1) / 2 = k.val := by omega
              have hmod : (2 * k.val + 1 + 1 - 1) % 2 ≠ 0 := by omega
              simp only [hnz, hdiv, hmod, ↓reduceIte]
              unfold natAbsDiff; split <;> omega
            rw [hw]
          · have hh := hT.hbase_high i hi
            have hrev := countFin_rev t (fun k => decide (T.seedC i + (2 * p) * k.val = d))
            dsimp [countFin] at hrev
            rw [← hrev]
            apply sumNat_congr
            intro k
            have hklt := k.isLt
            have hw : edgeWeight (T.label t) (.spoke i ⟨2 * k.val + 1 + 1, by omega⟩) =
                T.seedC i + (2 * p) * (t - 1 - k.val) := by
              simp only [edgeWeight, Edge.endpoints, label, hi, seedC, ↓reduceIte]
              have hnz : 2 * k.val + 1 + 1 ≠ 0 := by omega
              have hdiv : (2 * k.val + 1 + 1 - 1) / 2 = k.val := by omega
              have hmod : (2 * k.val + 1 + 1 - 1) % 2 ≠ 0 := by omega
              simp only [hnz, hdiv, hmod, ↓reduceIte]
              have hsumk : (2 * p) * k.val + 2 * p + (2 * p) * (t - 1 - k.val) = (2 * p) * t := by
                have h1 : (2 * p) * k.val + 2 * p = (2 * p) * (k.val + 1) := (Nat.mul_succ (2 * p) _).symm
                rw [h1, ← Nat.mul_add]
                congr 1; omega
              unfold natAbsDiff; split <;> omega
            rw [hw]
        rw [sumNat_congr hinnerC, sumNat_comm p t]
    rw [hsplit_pair, ← sumNat_add]
    apply sumNat_congr
    intro k
    by_cases hdk : d ≥ (2 * p) * k.val
    · simp only [hdk, ↓reduceIte, cntSeeds]
      congr 1
      · apply countFin_congr; intro i
        exact decide_eq_decide (by omega)
      · apply countFin_congr; intro i
        exact decide_eq_decide (by omega)
    · simp only [hdk, ↓reduceIte]
      have h0B : countFin p (fun i => decide (T.seedB i + (2 * p) * k.val = d)) = 0 := by
        apply (countFin_eq_zero_iff _).mpr; intro i
        have hne : T.seedB i + (2 * p) * k.val ≠ d := by omega
        simp [hne]
      have h0C : countFin p (fun i => decide (T.seedC i + (2 * p) * k.val = d)) = 0 := by
        apply (countFin_eq_zero_iff _).mpr; intro i
        have hne : T.seedC i + (2 * p) * k.val ≠ d := by omega
        simp [hne]
      rw [h0B, h0C]
  rw [hrim, hsp0, hextra]
  unfold cntF cntR
  split <;> omega

/-- Induction on `t` proves exact bijectivity of edge weights for all `t : Nat`. -/
theorem countEdge_exact {p : Nat} {T : PairedTemplate p} {hp : p ≥ 6} {hp2 : p % 4 = 2}
    (hT : T.Valid hp hp2) (t d : Nat) :
    countEdge p (2 * t + 1) (T.label t) d = if 1 ≤ d ∧ d ≤ p * (2 * t + 1 + 1) then 1 else 0 := by
  have hm_eq : ∀ s : Nat, p * (2 * s + 1 + 1) = (2 * p) * (s + 1) := by
    intro s
    have h1 : 2 * s + 1 + 1 = 2 * (s + 1) := by omega
    rw [h1, ← Nat.mul_assoc, Nat.mul_comm p 2]
  induction t with
  | zero =>
    rw [countEdge_decomp hT 0 d, hm_eq 0]
    simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, sumNat, Nat.add_zero]
    have hm0 : (2 * p) * (0 + 1) = 2 * p := Nat.mul_one (2 * p)
    rw [hm0]
    exact hwheel_all hT d
  | succ t ih =>
    have hprev := countEdge_decomp hT t d
    have hcurr := countEdge_decomp hT (t + 1) d
    rw [hprev, hm_eq t] at ih
    rw [hcurr, hm_eq (t + 1)]
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    have hw1 : (2 * p) * (t + 1) = (2 * p) * t + 2 * p := Nat.mul_succ (2 * p) t
    have hw2 : (2 * p) * (t + 1 + 1) = (2 * p) * t + 4 * p := by
      have h1 : t + 1 + 1 = t + 2 := by omega
      rw [h1, Nat.mul_add]
      omega
    by_cases hdt : d ≥ (2 * p) * t
    · simp only [hdt, ↓reduceIte] at ih ⊢
      have hsub : (if d ≥ (2 * p) * (t + 1) then T.cntR (d - (2 * p) * (t + 1)) else 0) =
          (if d - (2 * p) * t ≥ 2 * p then T.cntR (d - (2 * p) * t - 2 * p) else 0) := by
        by_cases hu : d - (2 * p) * t ≥ 2 * p
        · have hd1 : d ≥ (2 * p) * (t + 1) := by omega
          have hdu : d - (2 * p) * (t + 1) = d - (2 * p) * t - 2 * p := by omega
          simp [hu, hd1, hdu]
        · have hd1 : ¬ (d ≥ (2 * p) * (t + 1)) := by omega
          simp [hu, hd1]
      rw [hsub]
      have hsd := hseeds_all hT (d - (2 * p) * t)
      by_cases hu : d - (2 * p) * t ≥ 2 * p
      · have hw_sub := hwheel_all hT (d - (2 * p) * t - 2 * p)
        simp only [hu, ↓reduceIte] at hsd ⊢
        split at ih <;> split <;> split at hw_sub <;> omega
      · simp only [hu, ↓reduceIte] at hsd ⊢
        split at ih <;> split <;> omega
    · have hd1 : ¬ (d ≥ (2 * p) * (t + 1)) := by omega
      simp only [hdt, hd1, ↓reduceIte] at ih ⊢
      split at ih <;> split <;> omega

end PairedTemplate

/-- **Paired-Step Lifting Theorem:**
    Any valid paired-step template for `p >= 6`, `p % 4 = 2` yields a graceful
    labeling of `G(p, 2 * t + 1) = C_p + Kbar_{2t+1}` for ALL `t : Nat` (all odd `q >= 1`). -/
theorem paired_step_lifting {p : Nat} (hp : p ≥ 6) (hp2 : p % 4 = 2)
    (T : PairedTemplate p) (hT : T.Valid hp hp2) :
    ∀ t : Nat, IsGraceful p (2 * t + 1) := by
  intro t
  have hp0 : p > 0 := by omega
  refine ⟨T.label t, ?_⟩
  exact isGraceful_of_countEdge hp0 (T.label t)
    (T.label_le_m hT t)
    (T.label_inj hT t)
    (T.countEdge_exact hT t)

end ConeGraceful

namespace ConeGraceful
namespace Packed
/-- Count how many values hit [1,2p], and how many miss it. -/
theorem census {p : Nat} (f : Fin p → Nat) :
    sumNat (2*p) (fun d => countFin p (fun i => decide (f i = d.val+1))) +
    countFin p (fun i => !decide (1 ≤ f i ∧ f i ≤ 2*p)) = p := by
  unfold countFin
  rw [sumNat_comm, ← sumNat_add]
  have e : sumNat p (fun _ => 1) = p := by rw [sumNat_const, Nat.mul_one]
  conv => rhs; rw [← e]
  apply sumNat_congr
  intro i
  by_cases h : 1 ≤ f i ∧ f i ≤ 2*p
  · have hc : countFin (2*p) (fun d => decide (f i = d.val+1)) = 1 := by
      apply (countFin_eq_one_iff _).mpr
      refine ⟨⟨f i-1, by omega⟩, ?_, ?_⟩
      · simp only [decide_eq_true_eq]; omega
      · intro j hj
        apply Fin.ext
        simp only [decide_eq_true_eq] at hj
        simp only []; omega
    unfold countFin at hc
    simpa [h] using hc
  · have hc : countFin (2*p) (fun d => decide (f i = d.val+1)) = 0 := by
      apply (countFin_eq_zero_iff _).mpr
      intro d
      simp [show f i ≠ d.val+1 by omega]
    unfold countFin at hc
    simpa [h] using hc

theorem wheel_inj {p : Nat} (R S : Fin p → Nat) (r s : Fin p → Bool)
    (hw : ∀ d : Fin (2*p+1),
      (countFin p (fun i => !r i && decide (R i = d.val)) +
       countFin p (fun i => !s i && decide (S i = d.val))) +
      (countFin p (fun i => r i && decide (R i = d.val)) +
       countFin p (fun i => s i && decide (S i = d.val))) =
        if 1 ≤ d.val ∧ d.val ≤ 2*p then 1 else 0) :
    Function.Injective S ∧ ∀ i, S i ≠ 0 := by
  have he (d : Fin (2*p)) : countFin p (fun i => decide (R i = d.val+1)) +
      countFin p (fun i => decide (S i = d.val+1)) = 1 := by
    have h := hw ⟨d.val+1, by omega⟩
    simp only [] at h
    rw [ite_eq_left (by omega)] at h
    rw [countFin_split_bool p r, countFin_split_bool p s (fun i => decide (S i = d.val+1))]
    omega
  have hs := sumNat_congr he
  rw [sumNat_add, sumNat_const, Nat.mul_one] at hs
  have h0 : countFin p (fun i => !decide (1 ≤ S i ∧ S i ≤ 2*p)) = 0 := by
    have hr := census R
    have ht := census S
    omega
  have hpos (i : Fin p) : 1 ≤ S i ∧ S i ≤ 2*p := by
    simpa using (countFin_eq_zero_iff _).mp h0 i
  refine ⟨?_, fun i => Nat.ne_of_gt (hpos i).1⟩
  intro i j hij
  have hi := hpos i
  have e := he ⟨S i - 1, by omega⟩
  simp only [show S i - 1 + 1 = S i by omega] at e
  have h1 := countFin_pos_of_witness (fun k => decide (S k = S i)) i (by simp)
  obtain ⟨k, _, hu⟩ := (countFin_eq_one_iff (fun k => decide (S k = S i))).mp (by omega)
  exact (hu i (by simp)).trans (hu j (by simp [hij])).symm
end Packed

theorem SingleTemplate.fromWheel {p} (T : SingleTemplate p)
    (hw : ∀ d : Fin (2*p+1), T.cntF d.val + T.cntM d.val =
      if 1 ≤ d.val ∧ d.val ≤ 2*p then 1 else 0) :
    (∀ i j, T.base i = T.base j → i = j) ∧ ∀ i, T.base i ≠ T.a := by
  obtain ⟨hi,h0⟩ := Packed.wheel_inj (fun i => natAbsDiff (T.base i) (T.base (nextIdx i)))
    (fun i => natAbsDiff (T.base i) T.a) T.isMovingRim T.isHigh hw
  exact ⟨fun _ _ e => hi (congrArg (fun x => natAbsDiff x T.a) e),
    fun i e => h0 i (by simp [natAbsDiff, e])⟩

theorem PairedTemplate.fromWheel {p} (T : PairedTemplate p)
    (hw : ∀ d : Fin (2*p+1), T.cntF d.val + T.cntR d.val =
      if 1 ≤ d.val ∧ d.val ≤ 2*p then 1 else 0) :
    (∀ i j, T.base i = T.base j → i = j) ∧ ∀ i, T.base i ≠ 0 := by
  obtain ⟨hi,h0⟩ := Packed.wheel_inj (fun i => natAbsDiff (T.base i) (T.base (nextIdx i)))
    T.base T.isMovingRim T.isHigh hw
  exact ⟨fun _ _ e => hi e,h0⟩

end ConeGraceful
