module

public import ConeGraceful.Defs

@[expose] public section

/-!
# Theorem A: Rosa Parity Obstruction for Generalized Cone Graphs

Proves in pure Lean 4.36.0 (zero Mathlib):
  `theorem not_graceful_of_mod4_eq2_even (p q : Nat) (hp : p >= 3) (hq : q >= 1)`
  `  (hp2 : p % 4 = 2) (hq2 : q % 2 = 0) : ¬ IsGraceful p q`
-/

namespace ConeGraceful

/-- Sum of `g i` for `i : Fin n`. -/
def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, g => sumNat n (fun i => g i.castSucc) + g (Fin.last n)

theorem sumNat_congr {n : Nat} {g h : Fin n → Nat} (hgh : ∀ i, g i = h i) :
    sumNat n g = sumNat n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i => hgh i.castSucc), hgh (Fin.last n)]

theorem sumNat_add (n : Nat) (g h : Fin n → Nat) :
    sumNat n (fun i => g i + h i) = sumNat n g + sumNat n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih]
    omega

theorem sumNat_const (n c : Nat) :
    sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, ih]
    rw [Nat.succ_mul]

theorem sumNat_mod (n m : Nat) (g h : Fin n → Nat) (hmod : ∀ i, g i % m = h i % m) :
    sumNat n g % m = sumNat n h % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i => g i.castSucc) (fun i => h i.castSucc) (fun i => hmod i.castSucc)
    have h2 := hmod (Fin.last n)
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

/-- Splitting `sumNat (a + b) g` into `[0, a)` and `[a, a + b)`. -/
theorem sumNat_add_split (a b : Nat) (g : Fin (a + b) → Nat) :
    sumNat (a + b) g =
      sumNat a (fun i => g ⟨i.val, by omega⟩) +
      sumNat b (fun j => g ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumNat]
    exact sumNat_congr (fun i => rfl)
  | succ b ih =>
    have hstep : sumNat (a + (b + 1)) g =
        sumNat (a + b) (fun i => g ⟨i.val, by omega⟩) + g ⟨a + b, by omega⟩ := rfl
    rw [hstep, ih]
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    omega

theorem rimIdx_lt {p q : Nat} (i : Fin p) : i.val < p * (q + 1) := by
  have hi := i.isLt
  have h1 : p ≤ p * (q + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q)
  omega

theorem spokeIdx_lt {p q : Nat} (i : Fin p) (j : Fin q) :
    (j.val + 1) * p + i.val < p * (q + 1) := by
  have hi := i.isLt
  have hj := j.isLt
  have hle : (j.val + 1) * p + p ≤ p * (q + 1) := by
    calc (j.val + 1) * p + p = (j.val + 1 + 1) * p := (Nat.succ_mul (j.val + 1) p).symm
      _ = p * (j.val + 2) := Nat.mul_comm _ _
      _ ≤ p * (q + 1) := Nat.mul_le_mul_left p (by omega)
  omega

theorem sumNat_cast_eq {n m : Nat} (h : n = m) (g : Fin n → Nat) :
    sumNat n g = sumNat m (fun i => g ⟨i.val, by omega⟩) := by
  subst h
  exact sumNat_congr (fun i => rfl)

/-- Splitting `sumNat (p * (q + 1))` into the `p` rim terms and `q` blocks of `p` spoke terms. -/
theorem sumNat_mul_succ (p q : Nat) (g : Fin (p * (q + 1)) → Nat) :
    sumNat (p * (q + 1)) g =
      sumNat p (fun i => g ⟨i.val, rimIdx_lt i⟩) +
      sumNat q (fun j => sumNat p (fun i => g ⟨(j.val + 1) * p + i.val, spokeIdx_lt i j⟩)) := by
  induction q with
  | zero =>
    rw [sumNat_cast_eq (Nat.mul_one p) g]
    simp only [sumNat, Nat.add_zero]
  | succ q ih =>
    have hms : p * (q + 1 + 1) = p * (q + 1) + p := Nat.mul_succ p (q + 1)
    rw [sumNat_cast_eq hms g, sumNat_add_split]
    rw [ih (fun k => g ⟨k.val, by omega⟩)]
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    have hlast : sumNat p (fun i => g ⟨p * (q + 1) + i.val, by omega⟩) =
        sumNat p (fun i => g ⟨(q + 1) * p + i.val, spokeIdx_lt i (Fin.last q)⟩) := by
      apply sumNat_congr
      intro i
      congr 1
      apply Fin.ext
      simp [Nat.mul_comm]
    rw [hlast]
    omega

/-- Point-update lemma for `sumNat`: changing one entry at index `k` shifts the sum. -/
theorem sumNat_update {n : Nat} (g : Fin n → Nat) (k : Fin n) (v : Nat) :
    sumNat n (fun i => if i = k then v else g i) + g k = sumNat n g + v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumNat]
    by_cases hk : k = Fin.last n
    · subst hk
      have hne : ∀ i : Fin n, i.castSucc ≠ Fin.last n := fun i h => by
        have := congrArg Fin.val h
        simp [Fin.last] at this
        omega
      have hcongr : sumNat n (fun i => if i.castSucc = Fin.last n then v else g i.castSucc) =
          sumNat n (fun i => g i.castSucc) :=
        sumNat_congr (fun i => by simp [hne i])
      rw [hcongr]
      simp
      omega
    · have hklt : k.val < n := by
        have := k.isLt
        have hne : k.val ≠ n := fun h => hk (Fin.ext h)
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hif : ∀ i : Fin n, (if i.castSucc = k then v else g i.castSucc) =
          (if i = k' then v else g i.castSucc) := by
        intro i
        have hiff : (i.castSucc = k) ↔ (i = k') := by
          constructor
          · intro h
            have hv : i.val = k.val := congrArg Fin.val h
            exact Fin.ext hv
          · intro h
            rw [h, hcast]
        by_cases hi : i = k'
        · subst hi
          simp [hcast]
        · have hni : ¬ (i.castSucc = k) := fun h => hi (hiff.mp h)
          simp [hni, hi]
      rw [sumNat_congr hif]
      have hneLast : Fin.last n ≠ k := fun h => hk h.symm
      simp only [hneLast, ↓reduceIte]
      have hih := ih (fun i => g i.castSucc) k'
      have hgk : g k'.castSucc = g k := congrArg g hcast
      rw [hgk] at hih
      omega

/-- Swapping two indices `a` and `b` in `Fin n` preserves `sumNat`. -/
def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem finSwap_self {n : Nat} (a i : Fin n) : finSwap a a i = i := by
  unfold finSwap
  split <;> simp_all

theorem finSwap_invol {n : Nat} (a b i : Fin n) : finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases ha : i = a
  · subst ha; by_cases hab : b = i <;> simp [hab]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem sumNat_swap {n : Nat} (g : Fin n → Nat) (a b : Fin n) :
    sumNat n (fun i => g (finSwap a b i)) = sumNat n g := by
  by_cases hab : a = b
  · subst hab
    exact sumNat_congr (fun i => by rw [finSwap_self])
  · let g1 : Fin n → Nat := fun i => if i = a then g b else g i
    have h1 : sumNat n g1 + g a = sumNat n g + g b := sumNat_update g a (g b)
    have h2 : sumNat n (fun i => if i = b then g a else g1 i) + g1 b = sumNat n g1 + g a :=
      sumNat_update g1 b (g a)
    have hg1b : g1 b = g b := by
      dsimp [g1]
      have hba : b ≠ a := Ne.symm hab
      simp [hba]
    have hEq : ∀ i : Fin n, (if i = b then g a else g1 i) = g (finSwap a b i) := by
      intro i
      unfold finSwap
      by_cases hi : i = a
      · subst hi; simp [g1, hab]
      · by_cases hib : i = b
        · subst hib; simp [g1, hi]
        · simp [g1, hi, hib]
    rw [sumNat_congr hEq, hg1b] at h2
    omega

/-- Any bijection `φ : Fin n → Fin n` preserves `sumNat`. -/
theorem sumNat_bij {n : Nat} (φ : Fin n → Fin n) (hbij : Bijective φ) (g : Fin n → Nat) :
    sumNat n (fun i => g (φ i)) = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hinj, hsurj⟩ := hbij
    obtain ⟨k, hk⟩ := hsurj (Fin.last n)
    let ψ : Fin (n + 1) → Fin (n + 1) := fun i => φ (finSwap k (Fin.last n) i)
    have hswap : sumNat (n + 1) (fun i => g (ψ i)) = sumNat (n + 1) (fun i => g (φ i)) :=
      sumNat_swap (fun i => g (φ i)) k (Fin.last n)
    rw [← hswap]
    have hψlast : ψ (Fin.last n) = Fin.last n := by
      dsimp [ψ, finSwap]
      by_cases hkl : Fin.last n = k
      · subst hkl; simp [hk]
      · simp [hkl, hk]
    have hψinj : Function.Injective ψ := by
      intro x y hxy
      have h1 := hinj hxy
      have h2 := congrArg (finSwap k (Fin.last n)) h1
      rw [finSwap_invol, finSwap_invol] at h2
      exact h2
    have hψsurj : Function.Surjective ψ := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨finSwap k (Fin.last n) x, by dsimp [ψ]; rw [finSwap_invol]⟩
    have hψlt : ∀ i : Fin n, (ψ i.castSucc).val < n := by
      intro i
      have hne : ψ i.castSucc ≠ Fin.last n := by
        intro heq
        have := hψinj (heq.trans hψlast.symm)
        have hval := congrArg Fin.val this
        simp [Fin.last] at hval
        omega
      have hlt := (ψ i.castSucc).isLt
      have hneVal : (ψ i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
      omega
    let ψ' : Fin n → Fin n := fun i => ⟨(ψ i.castSucc).val, hψlt i⟩
    have hψ'bij : Bijective ψ' := by
      constructor
      · intro x y hxy
        have hval : (ψ' x).val = (ψ' y).val := congrArg Fin.val hxy
        have h1 : x.castSucc = y.castSucc := hψinj (Fin.ext hval)
        have h2 : x.castSucc.val = y.castSucc.val := congrArg Fin.val h1
        exact Fin.ext h2
      · intro y
        obtain ⟨x, hx⟩ := hψsurj y.castSucc
        have hxne : x ≠ Fin.last n := by
          intro hxl
          rw [hxl, hψlast] at hx
          have hval := congrArg Fin.val hx
          simp [Fin.last] at hval
          omega
        have hxlt : x.val < n := by
          have := x.isLt
          have hnv : x.val ≠ n := fun h => hxne (Fin.ext h)
          omega
        refine ⟨⟨x.val, hxlt⟩, Fin.ext ?_⟩
        have hxc : (⟨x.val, hxlt⟩ : Fin n).castSucc = x := Fin.ext rfl
        change (ψ (⟨x.val, hxlt⟩ : Fin n).castSucc).val = y.val
        rw [hxc, hx]
        rfl
    simp only [sumNat, hψlast]
    have hcongr : sumNat n (fun i => g (ψ i.castSucc)) = sumNat n (fun i => g (ψ' i).castSucc) :=
      sumNat_congr (fun i => congrArg g (Fin.ext rfl))
    rw [hcongr, ih ψ' hψ'bij (fun i => g i.castSucc)]

/-- Cyclic shift `(i + 1) % p` is a bijection on `Fin p`. -/
theorem cyclicShift_bijective (p : Nat) (hp : p > 0) :
    Bijective (fun i : Fin p => (⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p)) := by
  constructor
  · intro x y h
    have hx := x.isLt
    have hy := y.isLt
    have hval : (x.val + 1) % p = (y.val + 1) % p := congrArg Fin.val h
    rw [succ_mod_eq hx, succ_mod_eq hy] at hval
    split at hval <;> split at hval <;> exact Fin.ext (by omega)
  · intro y
    have hy := y.isLt
    by_cases hy0 : y.val = 0
    · refine ⟨⟨p - 1, by omega⟩, Fin.ext ?_⟩
      simp only []
      have h1 : p - 1 + 1 = p := by omega
      rw [h1, Nat.mod_self, hy0]
    · refine ⟨⟨y.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only []
      have h1 : y.val - 1 + 1 = y.val := by omega
      rw [h1, Nat.mod_eq_of_lt hy]

/-- Gauss's sum identity `2 * ∑_{d=1}^m d = m * (m + 1)`. -/
theorem two_mul_sumNat_one_to (m : Nat) :
    2 * sumNat m (fun d => d.val + 1) = m * (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, Fin.last, Fin.val_castSucc]
    rw [Nat.mul_add, ih]
    have h2 : m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := (Nat.add_mul m 2 (m + 1)).symm
    rw [h2, Nat.mul_comm]

/-- If `m % 4 = 2`, then `(∑_{d=1}^m d) % 2 = 1`. -/
theorem sumNat_one_to_mod2_of_mod4_eq2 {m : Nat} (hm : m % 4 = 2) :
    sumNat m (fun d => d.val + 1) % 2 = 1 := by
  have hgauss := two_mul_sumNat_one_to m
  have hmul : (m * (m + 1)) % 4 = 2 := by
    rw [Nat.mul_mod, hm, Nat.add_mod, hm]
  omega

/-- **Theorem A (Rosa Parity Obstruction):**
    If `p >= 3`, `q >= 1`, `p % 4 = 2`, and `q % 2 = 0`, then `G(p, q)` is NOT graceful. -/
theorem not_graceful_of_mod4_eq2_even (p q : Nat) (hp : p ≥ 3) (_hq : q ≥ 1)
    (hp2 : p % 4 = 2) (hq2 : q % 2 = 0) : ¬ IsGraceful p q := by
  rintro ⟨f, hf⟩
  have hp0 : p > 0 := by omega
  let m := p * (q + 1)
  -- Build the weight bijection φ : Fin m → Fin m mapping index k to edgeWeight f (ofFin k) - 1
  let φ : Fin m → Fin m := fun k =>
    let w := edgeWeight f (Edge.ofFin hp0 k)
    have hrange := hf.weight_range (Edge.ofFin hp0 k)
    ⟨w - 1, by omega⟩
  have hφbij : Bijective φ := by
    constructor
    · intro k1 k2 h
      have hval : (φ k1).val = (φ k2).val := congrArg Fin.val h
      have hr1 := hf.weight_range (Edge.ofFin hp0 k1)
      have hr2 := hf.weight_range (Edge.ofFin hp0 k2)
      have hw : edgeWeight f (Edge.ofFin hp0 k1) = edgeWeight f (Edge.ofFin hp0 k2) := by
        dsimp [φ] at hval; omega
      obtain ⟨e, _, huniq⟩ := hf.weight_bij (edgeWeight f (Edge.ofFin hp0 k1)) hr1.1 hr1.2
      have he1 : Edge.ofFin hp0 k1 = e := huniq _ rfl
      have he2 : Edge.ofFin hp0 k2 = e := huniq _ hw.symm
      have heq : Edge.ofFin hp0 k1 = Edge.ofFin hp0 k2 := he1.trans he2.symm
      have hto := congrArg Edge.toFin heq
      rw [Edge.toFin_ofFin hp0 k1, Edge.toFin_ofFin hp0 k2] at hto
      exact hto
    · intro d
      obtain ⟨e, he, _⟩ := hf.weight_bij (d.val + 1) (by omega) (by omega)
      refine ⟨Edge.toFin e, Fin.ext ?_⟩
      dsimp [φ]
      rw [Edge.ofFin_toFin hp0 e, he]
      omega
  -- Sum of all edge weights equals ∑_{d=1}^m d
  have hsum_eq : sumNat m (fun k => edgeWeight f (Edge.ofFin hp0 k)) =
      sumNat m (fun d => d.val + 1) := by
    have h1 : sumNat m (fun k => edgeWeight f (Edge.ofFin hp0 k)) =
        sumNat m (fun k => (φ k).val + 1) := by
      apply sumNat_congr
      intro k
      have hr := hf.weight_range (Edge.ofFin hp0 k)
      dsimp [φ]
      omega
    rw [h1]
    exact sumNat_bij φ hφbij (fun d => d.val + 1)
  -- RHS mod 2 is 1 since m = p * (q + 1) ≡ 2 (mod 4)
  have hm4 : m % 4 = 2 := by
    dsimp [m]
    rw [Nat.mul_mod, hp2]
    have hq1 : (q + 1) % 4 = 1 ∨ (q + 1) % 4 = 3 := by omega
    rcases hq1 with h | h <;> rw [h]
  have hrhs_odd : sumNat m (fun d => d.val + 1) % 2 = 1 :=
    sumNat_one_to_mod2_of_mod4_eq2 hm4
  -- LHS mod 2 is 0 because every vertex has even degree (q + 2 on rim, p on apices)
  have hlhs_split := sumNat_mul_succ p q (fun k => edgeWeight f (Edge.ofFin hp0 k))
  have hrim_id : ∀ i : Fin p,
      Edge.ofFin (q := q) hp0 ⟨i.val, rimIdx_lt i⟩ = Edge.rim i := by
    intro i
    simp [Edge.ofFin, i.isLt]
  have hspoke_id : ∀ (j : Fin q) (i : Fin p),
      Edge.ofFin (q := q) hp0 ⟨(j.val + 1) * p + i.val, spokeIdx_lt i j⟩ = Edge.spoke i j :=
    fun j i => Edge.ofFin_toFin hp0 (Edge.spoke i j)
  let Srim := sumNat p (fun i => f (.rim i))
  -- Rim sum mod 2 = (Srim + Srim) % 2 = 0
  have hrim_even :
      sumNat p (fun i => edgeWeight f (Edge.ofFin hp0 ⟨i.val, rimIdx_lt i⟩)) % 2 = 0 := by
    rw [sumNat_congr (fun i => by rw [hrim_id i])]
    have hmod := sumNat_mod p 2
      (fun i => edgeWeight f (.rim i))
      (fun i => f (.rim i) + f (.rim ⟨(i.val + 1) % p, Nat.mod_lt _ hp0⟩))
      (fun i => natAbsDiff_mod2 _ _)
    rw [hmod, sumNat_add]
    have hshift : sumNat p (fun i => f (.rim ⟨(i.val + 1) % p, Nat.mod_lt _ hp0⟩)) = Srim :=
      sumNat_bij (fun i : Fin p => ⟨(i.val + 1) % p, Nat.mod_lt _ hp0⟩)
        (cyclicShift_bijective p hp0) (fun i => f (.rim i))
    rw [hshift]
    omega
  -- Spoke sum mod 2 = (q * Srim + p * Sapex) % 2 = 0
  have hspoke_even :
      sumNat q (fun j => sumNat p (fun i =>
        edgeWeight f (Edge.ofFin hp0 ⟨(j.val + 1) * p + i.val, spokeIdx_lt i j⟩))) % 2 = 0 := by
    have hcongr1 : ∀ j : Fin q,
        sumNat p (fun i =>
          edgeWeight f (Edge.ofFin hp0 ⟨(j.val + 1) * p + i.val, spokeIdx_lt i j⟩)) % 2 =
        (Srim + p * f (.apex j)) % 2 := by
      intro j
      rw [sumNat_congr (fun i => by rw [hspoke_id j i])]
      have hmod := sumNat_mod p 2
        (fun i => edgeWeight f (.spoke i j))
        (fun i => f (.rim i) + f (.apex j))
        (fun i => natAbsDiff_mod2 _ _)
      rw [hmod, sumNat_add, sumNat_const]
    have hmod_outer := sumNat_mod q 2 _ (fun j => Srim + p * f (.apex j)) hcongr1
    rw [hmod_outer, sumNat_add, sumNat_const]
    have hp_even : p % 2 = 0 := by omega
    have hpmul : ∀ j : Fin q, (p * f (.apex j)) % 2 = 0 % 2 := by
      intro j; rw [Nat.mul_mod, hp_even]; simp
    have hsum_p : sumNat q (fun j => p * f (.apex j)) % 2 = 0 := by
      rw [sumNat_mod q 2 _ (fun _ => 0) hpmul, sumNat_const]
      simp
    rw [Nat.add_mod, hsum_p, Nat.mul_mod, hq2]
    simp
  have hlhs_even : sumNat m (fun k => edgeWeight f (Edge.ofFin hp0 k)) % 2 = 0 := by
    rw [hlhs_split, Nat.add_mod, hrim_even, hspoke_even]
  rw [hsum_eq, hrhs_odd] at hlhs_even
  omega

end ConeGraceful
