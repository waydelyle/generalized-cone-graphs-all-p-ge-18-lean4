module

public import ConeGraceful.Lifting

@[expose] public section

namespace ConeGraceful
namespace Packed
def sumUp (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumUp f n + f n

theorem sumUp_eq (f : Nat → Nat) (n : Nat) :
    sumUp f n = sumNat n (fun i => f i.val) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumUp, ih, sumNat]; rfl

def hist (p : Nat) (flag : Fin p → Bool) (val : Fin p → Nat) (off : Nat) :=
  sumUp (fun j => if h : j < p then
    if flag ⟨j,h⟩ then 256 ^ (val ⟨j,h⟩ + off) else 0 else 0) p

def band (a len : Nat) := hist len (fun _ => true) Fin.val a
end Packed
open Packed

def SingleTemplate.mov {p} (T : SingleTemplate p) (k : Nat) :=
  hist p T.isMovingRim (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) k +
  hist p T.isHigh (fun i => natAbsDiff (T.base i) T.a) k

def SingleTemplate.fixH {p} (T : SingleTemplate p) :=
  hist p (fun i => !T.isMovingRim i) (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) 0 +
  hist p (fun i => !T.isHigh i) (fun i => natAbsDiff (T.base i) T.a) 0

def PairedTemplate.mov {p} (T : PairedTemplate p) :=
  hist p T.isMovingRim (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) 0 +
  hist p T.isHigh T.base 0

def PairedTemplate.fixH {p} (T : PairedTemplate p) (k : Nat) :=
  hist p (fun i => !T.isMovingRim i) (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) k +
  hist p (fun i => !T.isHigh i) T.base k

def checkSingleFast {p} (T : SingleTemplate p) : Bool :=
  decide (4*p < 256 ∧ T.a < p ∧ T.b < p ∧
    (∀ i, -(p : Int) ≤ T.tok i ∧ T.tok i < (p : Int)) ∧
    T.fixH + T.mov 0 = band 1 (2*p) ∧
    hist p (fun _ => true) T.seed 0 + T.mov p = T.mov 0 + band (2*p+1) p)

def checkPairedFast {p} (T : PairedTemplate p) : Bool :=
  decide (4*p < 256 ∧ 0 < T.b ∧ T.b < T.c ∧ T.c < 2*p ∧
    (∀ i, T.isHigh i = false → 0 < T.base i ∧ T.base i < T.b) ∧
    (∀ i, T.isHigh i = true → 1 ≤ T.base i ∧ T.base i ≤ 2*p ∧ T.c < 2*p + T.base i) ∧
    (∀ i, (T.isHigh i = false ∧ T.isHigh (PairedTemplate.nextIdx i) = true →
            T.base i < T.base (PairedTemplate.nextIdx i)) ∧
          (T.isHigh i = true ∧ T.isHigh (PairedTemplate.nextIdx i) = false →
            T.base (PairedTemplate.nextIdx i) < T.base i)) ∧
    T.fixH 0 + T.mov = band 1 (2*p) ∧
    hist p (fun _ => true) T.seedB 0 + hist p (fun _ => true) T.seedC 0 = T.mov + T.fixH (2*p))

namespace Packed

/-- A carry bound on every base-256 digit, including all lower digits together. -/
def Digit (d n x k : Nat) : Prop :=
  k ≤ n ∧ ∃ l h : Nat, 256*l ≤ n * 256^d ∧ x = l + 256^d * (256*h + k)

theorem Digit.zero (d n : Nat) : Digit d n 0 0 :=
  ⟨Nat.zero_le _, 0, 0, by simp, by simp⟩

theorem Digit.add {d m n x y a b} (u : Digit d m x a) (v : Digit d n y b) :
    Digit d (m+n) (x+y) (a+b) := by
  obtain ⟨ha,l,h,hl,rfl⟩ := u
  obtain ⟨hb,r,s,hr,rfl⟩ := v
  refine ⟨by omega, l+r, h+s, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.add_mul]; omega
  · simp only [Nat.mul_add]; omega

theorem Digit.read {d n x k} (u : Digit d n x k) (hn : n < 256) :
    x / 256^d % 256 = k := by
  obtain ⟨hk,l,h,hl,rfl⟩ := u
  have hpos : 0 < 256^d := Nat.pow_pos (by decide)
  have hlt : l < 256^d := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_right hn hpos))
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k < 256)]

theorem Digit.eq {d m n x y a b} (u : Digit d m x a) (v : Digit d n y b)
    (hm : m < 256) (hn : n < 256) (e : x = y) : a = b := by
  rw [← u.read hm, ← v.read hn, e]

theorem atom (d i : Nat) : Digit d 1 (256^i) (if i = d then 1 else 0) := by
  split
  · next h => subst i; exact ⟨by decide, 0, 0, by simp, by simp⟩
  · next h =>
    by_cases hlt : i < d
    · refine ⟨by decide, 256^i, 0, ?_, by simp⟩
      rw [Nat.one_mul, Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) hlt
    · refine ⟨by decide, 0, 256^(i-(d+1)), by simp, ?_⟩
      rw [Nat.zero_add, Nat.add_zero, ← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
          show d.succ + (i - (d+1)) = i by omega]

theorem digitSum (d n : Nat) (f g : Fin n → Nat) (h : ∀ i, Digit d 1 (f i) (g i)) :
    Digit d n (sumNat n f) (sumNat n g) := by
  induction n with
  | zero => exact Digit.zero d 0
  | succ n ih =>
    rw [sumNat, sumNat]
    exact (ih _ _ (fun i => h i.castSucc)).add (h (Fin.last n))

theorem histDigit (p : Nat) (flag : Fin p → Bool) (val : Fin p → Nat) (off d : Nat) :
    Digit d p (hist p flag val off)
      (if d ≥ off then countFin p (fun i => flag i && decide (val i = d-off)) else 0) := by
  unfold hist
  rw [sumUp_eq]
  have he : (if d ≥ off then countFin p (fun i => flag i && decide (val i = d-off)) else 0) =
      countFin p (fun i => flag i && decide (val i + off = d)) := by
    split
    · apply countFin_congr
      intro i
      rw [decide_eq_decide (show val i = d-off ↔ val i + off = d by omega)]
    · symm
      apply (countFin_eq_zero_iff _).mpr
      intro i
      simp [show val i + off ≠ d by omega]
  rw [he]
  apply digitSum
  intro i
  simp only [i.isLt, ↓reduceDIte, Fin.eta]
  by_cases e : flag i = true
  · simpa [e] using atom d (val i + off)
  · simp [e]; exact Digit.zero _ _

theorem bandDigit (a n d : Nat) :
    Digit d n (band a n) (if a ≤ d ∧ d < a+n then 1 else 0) := by
  have h := histDigit n (fun _ => true) Fin.val a d
  simp only [Bool.true_and] at h
  unfold band
  split
  · next hle =>
    have hc : countFin n (fun i => decide (i.val = d-a)) = 1 := by
      apply (countFin_eq_one_iff _).mpr
      exact ⟨⟨d-a,by omega⟩, by simp, fun i hi => Fin.ext (of_decide_eq_true hi)⟩
    simpa only [show d ≥ a by omega, ↓reduceIte, hc] using h
  · next hle =>
    have hc : (if d ≥ a then countFin n (fun i => decide (i.val = d-a)) else 0) = 0 := by
      split
      · apply (countFin_eq_zero_iff _).mpr
        intro i
        simp [show i.val ≠ d-a by omega]
      · rfl
    rw [hc] at h
    exact h

end Packed

theorem SingleTemplate.movDigit {p} (T : SingleTemplate p) (k d : Nat) :
    Digit d (p+p) (T.mov k) (if d ≥ k then T.cntM (d-k) else 0) := by
  have h := (histDigit p T.isMovingRim
    (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) k d).add
    (histDigit p T.isHigh (fun i => natAbsDiff (T.base i) T.a) k d)
  by_cases e : d ≥ k <;> simpa [e, mov, cntM] using h

theorem PairedTemplate.fixDigit {p} (T : PairedTemplate p) (k d : Nat) :
    Digit d (p+p) (T.fixH k) (if d ≥ k then T.cntF (d-k) else 0) := by
  have h := (histDigit p (fun i => !T.isMovingRim i)
    (fun i => natAbsDiff (T.base i) (T.base (nextIdx i))) k d).add
    (histDigit p (fun i => !T.isHigh i) T.base k d)
  by_cases e : d ≥ k <;> simpa [e, fixH, cntF] using h

theorem checkSingleFast_sound {p} (T : SingleTemplate p) (hp : p ≥ 3)
    (h : checkSingleFast T = true) : T.Valid hp := by
  unfold checkSingleFast at h
  obtain ⟨hn,ha,hb,ht,hw,hd⟩ := of_decide_eq_true h
  have mov (d) : Digit d (p+p) (T.mov 0) (T.cntM d) := by
    simpa using T.movDigit 0 d
  have wheel (d : Fin (2*p+1)) : T.cntF d.val + T.cntM d.val =
      if 1 ≤ d.val ∧ d.val ≤ 2*p then 1 else 0 := by
    have fixed : Digit d.val (p+p) T.fixH (T.cntF d.val) := by
      simpa [SingleTemplate.fixH, SingleTemplate.cntF] using
        (histDigit p (fun i => !T.isMovingRim i)
          (fun i => natAbsDiff (T.base i) (T.base (SingleTemplate.nextIdx i))) 0 d.val).add
          (histDigit p (fun i => !T.isHigh i) (fun i => natAbsDiff (T.base i) T.a) 0 d.val)
    have e := (fixed.add (mov d.val)).eq (bandDigit 1 (2*p) d.val) (by omega) (by omega) hw
    rw [e]; split <;> split <;> omega
  obtain ⟨hinj,hne⟩ := T.fromWheel wheel
  refine ⟨ha,hb,ht,hinj,hne,wheel,?_⟩
  intro d
  have seed : Digit d.val p (hist p (fun _ => true) T.seed 0) (T.cntB d.val) := by
    simpa [SingleTemplate.cntB] using histDigit p (fun _ => true) T.seed 0 d.val
  have e := (seed.add (T.movDigit p d.val)).eq ((mov d.val).add (bandDigit (2*p+1) p d.val))
    (by omega) (by omega) hd
  rw [e]; congr 1; split <;> split <;> omega

theorem checkPairedFast_sound {p} (T : PairedTemplate p) (hp : p ≥ 6) (hp2 : p % 4 = 2)
    (h : checkPairedFast T = true) : T.Valid hp hp2 := by
  unfold checkPairedFast at h
  obtain ⟨hn,hb,hbc,hc,hl,hh,hm,hw,hs⟩ := of_decide_eq_true h
  have mov (d) : Digit d (p+p) T.mov (T.cntR d) := by
    simpa [PairedTemplate.mov, PairedTemplate.cntR] using
      (histDigit p T.isMovingRim
        (fun i => natAbsDiff (T.base i) (T.base (PairedTemplate.nextIdx i))) 0 d).add
        (histDigit p T.isHigh T.base 0 d)
  have wheel (d : Fin (2*p+1)) : T.cntF d.val + T.cntR d.val =
      if 1 ≤ d.val ∧ d.val ≤ 2*p then 1 else 0 := by
    have fixed : Digit d.val (p+p) (T.fixH 0) (T.cntF d.val) := by
      simpa using T.fixDigit 0 d.val
    have e := (fixed.add (mov d.val)).eq (bandDigit 1 (2*p) d.val) (by omega) (by omega) hw
    rw [e]; split <;> split <;> omega
  refine ⟨hb,hbc,hc,hl,hh,(T.fromWheel wheel).1,hm,wheel,?_⟩
  intro d
  have seed : Digit d.val (p+p)
      (hist p (fun _ => true) T.seedB 0 + hist p (fun _ => true) T.seedC 0) (T.cntSeeds d.val) := by
    simpa [PairedTemplate.cntSeeds] using
      (histDigit p (fun _ => true) T.seedB 0 d.val).add (histDigit p (fun _ => true) T.seedC 0 d.val)
  exact seed.eq ((mov d.val).add (T.fixDigit (2*p) d.val)) (by omega) (by omega) hs

end ConeGraceful
