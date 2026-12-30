module

public import ConeGraceful.Fast

@[expose] public section

namespace ConeGraceful.Small
def pack : List Int → Nat
  | [] => 0
  | x::xs => (x+128).toNat + 256 * pack xs

def unpack {p : Nat} (bytes : Nat) (i : Fin p) : Int :=
  Int.ofNat ((bytes / 256 ^ i.val) % 256) - 128
def t3 : SingleTemplate 3 := ⟨1, 1, unpack (pack [0, -3, -1])⟩
theorem ok3 : t3.Valid (by decide) := by
  exact checkSingleFast_sound t3 (by decide) (by decide +kernel)
def t4 : SingleTemplate 4 := ⟨0, 2, unpack (pack [-1, 1, -4, 2])⟩
theorem ok4 : t4.Valid (by decide) := by
  exact checkSingleFast_sound t4 (by decide) (by decide +kernel)
def t5 : SingleTemplate 5 := ⟨1, 2, unpack (pack [0, -3, 3, -4, -1])⟩
theorem ok5 : t5.Valid (by decide) := by
  exact checkSingleFast_sound t5 (by decide) (by decide +kernel)
def t7 : SingleTemplate 7 := ⟨2, 4, unpack (pack [0, -2, -3, 5, -4, 6, -1])⟩
theorem ok7 : t7.Valid (by decide) := by
  exact checkSingleFast_sound t7 (by decide) (by decide +kernel)
def t8 : SingleTemplate 8 := ⟨6, 2, unpack (pack [0, -1, 1, -4, -2, 2, 3, -3])⟩
theorem ok8 : t8.Valid (by decide) := by
  exact checkSingleFast_sound t8 (by decide) (by decide +kernel)
def t9 : SingleTemplate 9 := ⟨1, 4, unpack (pack [0, -3, 4, -4, -9, 3, -8, 5, -1])⟩
theorem ok9 : t9.Valid (by decide) := by
  exact checkSingleFast_sound t9 (by decide) (by decide +kernel)
def t11 : SingleTemplate 11 := ⟨2, 4, unpack (pack [0, -2, -5, 7, -6, 3, -3, -9, 6, -8, -1])⟩
theorem ok11 : t11.Valid (by decide) := by
  exact checkSingleFast_sound t11 (by decide) (by decide +kernel)
def t12 : SingleTemplate 12 := ⟨1, 4, unpack (pack [0, -3, 9, -9, 7, -8, 6, -7, -4, -6, 5, -1])⟩
theorem ok12 : t12.Valid (by decide) := by
  exact checkSingleFast_sound t12 (by decide) (by decide +kernel)
def t13 : SingleTemplate 13 := ⟨1, 4, unpack (pack [0, -4, -2, 5, -7, 6, -8, -5, 10, -10, 7, -9, -1])⟩
theorem ok13 : t13.Valid (by decide) := by
  exact checkSingleFast_sound t13 (by decide) (by decide +kernel)
def t15 : SingleTemplate 15 := ⟨2, 4, unpack (pack [0, -1, 1, -5, -12, -2, 13, -10, 7, -3, 5, -14, 11, -7, -11])⟩
theorem ok15 : t15.Valid (by decide) := by
  exact checkSingleFast_sound t15 (by decide) (by decide +kernel)
def t16 : SingleTemplate 16 := ⟨2, 4, unpack (pack [0, -2, 6, -3, -11, 3, -8, -5, 14, -4, -14, 13, -13, 7, -10, -1])⟩
theorem ok16 : t16.Valid (by decide) := by
  exact checkSingleFast_sound t16 (by decide) (by decide +kernel)
def t17 : SingleTemplate 17 := ⟨1, 4, unpack (pack [0, -1, 7, -8, 3, -11, -3, -15, 4, -16, 12, -9, -4, 14, -12, -2, -6])⟩
theorem ok17 : t17.Valid (by decide) := by
  exact checkSingleFast_sound t17 (by decide) (by decide +kernel)
def t18 : PairedTemplate 18 := ⟨23, 32, unpack (pack [-1, -13, -2, -7, 8, -3, 1, -21, -23, -20, 7, -9, -5, 13, -6, 6, -8, 9])⟩
theorem ok18 : t18.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t18 (by decide) (by decide) (by decide +kernel)
def t19 : SingleTemplate 19 := ⟨2, 4, unpack (pack [0, -1, 1, -3, -15, -6, -11, 9, -14, 5, -9, 6, -4, -19, 12, -16, -10, 15, -7])⟩
theorem ok19 : t19.Valid (by decide) := by
  exact checkSingleFast_sound t19 (by decide) (by decide +kernel)
def t20 : SingleTemplate 20 := ⟨2, 4, unpack (pack [0, -2, 16, -5, -20, 11, -12, 3, -10, 14, -14, 6, -3, -8, -15, 18, -17, -6, 5, -1])⟩
theorem ok20 : t20.Valid (by decide) := by
  exact checkSingleFast_sound t20 (by decide) (by decide +kernel)
def t21 : SingleTemplate 21 := ⟨1, 4, unpack (pack [0, -3, 3, -7, 18, -16, -21, 9, -10, 5, -15, 12, -6, -12, 11, -13, 16, -20, -8, 4, -1])⟩
theorem ok21 : t21.Valid (by decide) := by
  exact checkSingleFast_sound t21 (by decide) (by decide +kernel)
def t22 : PairedTemplate 22 := ⟨26, 37, unpack (pack [-1, 16, -2, 2, -10, 3, -6, -23, -22, -15, -20, 11, -24, 6, -8, 18, -3, -16, -25, 12, -7, 4])⟩
theorem ok22 : t22.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t22 (by decide) (by decide) (by decide +kernel)
def t23 : SingleTemplate 23 := ⟨2, 4, unpack (pack [0, -1, 1, -3, 15, -11, -19, 16, -15, 21, -20, 17, -12, 11, -13, 6, -5, 5, -7, 9, -18, -23, -6])⟩
theorem ok23 : t23.Valid (by decide) := by
  exact checkSingleFast_sound t23 (by decide) (by decide +kernel)
def t24 : SingleTemplate 24 := ⟨2, 4, unpack (pack [0, -2, -19, 6, -16, 3, -6, -12, -3, -18, -5, -24, -4, -15, 20, -21, 18, -9, -14, 14, -10, 5, -8, -1])⟩
theorem ok24 : t24.Valid (by decide) := by
  exact checkSingleFast_sound t24 (by decide) (by decide +kernel)
def t25 : SingleTemplate 25 := ⟨1, 4, unpack (pack [0, -3, 3, -16, 11, -20, -6, -19, -14, -8, 20, -24, -9, 5, -17, 22, -11, 12, -12, 17, -25, 9, -7, 4, -1])⟩
theorem ok25 : t25.Valid (by decide) := by
  exact checkSingleFast_sound t25 (by decide) (by decide +kernel)
def t26 : PairedTemplate 26 := ⟨29, 42, unpack (pack [-1, 4, -9, -32, -26, 3, -21, -28, -42, -27, 10, -12, -17, 2, -2, 1, -7, 18, -16, -33, -11, 9, -6, -18, -10, 13])⟩
theorem ok26 : t26.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t26 (by decide) (by decide) (by decide +kernel)
def t27 : SingleTemplate 27 := ⟨2, 4, unpack (pack [0, -1, -19, -13, 17, -14, 24, -24, 18, -23, -3, -22, 6, -6, 7, -16, -5, -15, 14, -8, 1, -18, -9, -12, -4, -25, -2])⟩
theorem ok27 : t27.Valid (by decide) := by
  exact checkSingleFast_sound t27 (by decide) (by decide +kernel)
def t28 : SingleTemplate 28 := ⟨2, 4, unpack (pack [0, -1, 1, -7, -13, 18, -16, 7, -23, -5, 9, -10, -25, 22, -27, -3, -24, 19, -9, -18, -14, 24, -20, -8, 5, -19, 13, -4])⟩
theorem ok28 : t28.Valid (by decide) := by
  exact checkSingleFast_sound t28 (by decide) (by decide +kernel)
def t29 : SingleTemplate 29 := ⟨1, 4, unpack (pack [0, -3, -21, 12, -11, -18, 14, -13, 4, -4, -29, 21, -19, 9, -20, -6, -23, 24, -25, 6, -12, 23, -15, -9, -24, -8, -10, 5, -1])⟩
theorem ok29 : t29.Valid (by decide) := by
  exact checkSingleFast_sound t29 (by decide) (by decide +kernel)
def t30 : PairedTemplate 30 := ⟨35, 50, unpack (pack [-1, 5, -5, 12, -7, 19, -11, -21, 7, -13, -35, 9, -32, 15, -8, 21, -24, -18, -31, -34, -38, -14, -25, -27, -2, 1, -15, 18, -4, 8])⟩
theorem ok30 : t30.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t30 (by decide) (by decide) (by decide +kernel)
def t31 : SingleTemplate 31 := ⟨2, 4, unpack (pack [0, -1, -27, 18, -31, -7, 6, -6, 10, -17, 29, -28, 25, -13, 21, -5, 5, -19, 1, -4, -26, 17, -15, -20, 15, -16, -9, -21, -12, -23, -2])⟩
theorem ok31 : t31.Valid (by decide) := by
  exact checkSingleFast_sound t31 (by decide) (by decide +kernel)
def t32 : SingleTemplate 32 := ⟨2, 4, unpack (pack [0, -1, 1, -17, -5, -13, 22, -11, -29, 29, -23, 13, -19, 5, -12, -18, -9, -4, -32, -7, 21, -21, 6, -10, -20, -3, -27, 23, -28, -2, -24, -8])⟩
theorem ok32 : t32.Valid (by decide) := by
  exact checkSingleFast_sound t32 (by decide) (by decide +kernel)
def t34 : PairedTemplate 34 := ⟨37, 54, unpack (pack [-1, 1, -10, -39, -16, -43, -25, -19, 13, -35, -21, 9, -17, 16, -29, -37, -15, 7, -5, 2, 12, -24, 17, -14, 4, -23, 11, -9, -28, -13, -44, 5, -3, 3])⟩
theorem ok34 : t34.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t34 (by decide) (by decide) (by decide +kernel)
def t37 : SingleTemplate 37 := ⟨1, 4, unpack (pack [0, -3, -29, -4, -18, 18, -33, -6, 5, -8, -28, -13, -26, 30, -34, 34, -31, 22, -19, 9, -16, -25, 6, -17, -14, 29, -9, 7, -5, -7, 17, -20, 19, -21, 31, -32, -1])⟩
theorem ok37 : t37.Valid (by decide) := by
  exact checkSingleFast_sound t37 (by decide) (by decide +kernel)
def t38 : PairedTemplate 38 := ⟨42, 61, unpack (pack [-1, 4, -7, 1, -2, 2, -10, 11, -9, -15, 13, -22, -25, 7, -19, -47, -37, -53, -27, -60, -40, -48, -14, 19, -31, 15, -39, -30, -16, 18, -23, -45, -24, 12, -17, 25, -13, 5])⟩
theorem ok38 : t38.Valid (by decide) (by decide) := by
  exact checkPairedFast_sound t38 (by decide) (by decide) (by decide +kernel)

end ConeGraceful.Small

namespace ConeGraceful.Small
open Packed

def direct {p q : Nat} (r : Fin p → Nat) (a : Fin q → Nat) : Vertex p q → Nat
  | .rim i => r i
  | .apex j => a j

theorem direct_sound {p q : Nat} (hp : p > 0) (r : Fin p → Nat) (a : Fin q → Nat)
    (h : p * (q+1) < 256 ∧
      (∀ i, r i ≤ p * (q+1)) ∧ (∀ j, a j ≤ p * (q+1)) ∧
      (∀ i j, r i = r j → i = j) ∧ (∀ i j, a i = a j → i = j) ∧
      (∀ i j, r i ≠ a j) ∧
      hist (p * (q+1)) (fun _ => true)
        (fun i => edgeWeight (direct r a) (Edge.ofFin hp i)) 0 = band 1 (p * (q+1))) :
    IsGraceful p q := by
  obtain ⟨hl,hr,ha,ir,ia,hd,he⟩ := h
  refine ⟨direct r a, isGraceful_of_countEdge hp _ ?_ ?_ ?_⟩
  · intro v
    cases v with
    | rim i => exact hr i
    | apex j => exact ha j
  · intro v w e
    cases v <;> cases w
    · exact congrArg _ (ir _ _ e)
    · exact False.elim (hd _ _ e)
    · exact False.elim (hd _ _ e.symm)
    · exact congrArg _ (ia _ _ e)
  · intro d
    rw [countEdge_eq_countFin hp]
    have hc := (histDigit _ (fun _ => true)
      (fun i => edgeWeight (direct r a) (Edge.ofFin hp i)) 0 d).eq
        (bandDigit 1 (p * (q+1)) d) hl hl he
    simp only [Bool.true_and, show d ≥ 0 by omega, ↓reduceIte, Nat.sub_zero] at hc
    rw [hc]
    split <;> split <;> omega

def labels (xs : List Nat) : Fin xs.length → Nat := xs.get

theorem direct6_1 : IsGraceful 6 1 := by
  exact direct_sound (by decide) (labels [12, 1, 10, 6, 8, 5])
    (labels [0]) (by decide +kernel)

theorem direct6_3 : IsGraceful 6 3 := by
  exact direct_sound (by decide) (labels [0, 14, 2, 7, 5, 20])
    (labels [13, 23, 24]) (by decide +kernel)

theorem direct10_1 : IsGraceful 10 1 := by
  exact direct_sound (by decide) (labels [20, 1, 18, 2, 15, 3, 10, 6, 14, 9])
    (labels [0]) (by decide +kernel)

theorem direct10_3 : IsGraceful 10 3 := by
  exact direct_sound (by decide) (labels [0, 40, 25, 3, 33, 13, 6, 29, 10, 21])
    (labels [37, 38, 39]) (by decide +kernel)

theorem direct10_5 : IsGraceful 10 5 := by
  exact direct_sound (by decide) (labels [0, 27, 1, 57, 14, 13, 2, 16, 3, 15])
    (labels [32, 23, 51, 55, 60]) (by decide +kernel)

theorem direct14_1 : IsGraceful 14 1 := by
  exact direct_sound (by decide) (labels [28, 1, 26, 2, 23, 3, 22, 6, 17, 5, 14, 18, 8, 15])
    (labels [0]) (by decide +kernel)

theorem direct14_3 : IsGraceful 14 3 := by
  exact direct_sound (by decide) (labels [0, 56, 6, 1, 28, 5, 2, 30, 34, 3, 33, 11, 22, 55])
    (labels [40, 47, 54]) (by decide +kernel)

theorem direct14_5 : IsGraceful 14 5 := by
  exact direct_sound (by decide) (labels [0, 84, 33, 17, 82, 34, 47, 54, 64, 68, 69, 32, 49, 83])
    (labels [14, 11, 8, 5, 2]) (by decide +kernel)

end ConeGraceful.Small
