module

public import ConeGraceful.Families
public import ConeGraceful.SmallCases

@[expose] public section

namespace ConeGraceful
open Affine Small

theorem parity_obstruction (p q : Nat) (hp : p ≥ 3) (hq : q ≥ 1)
    (hp2 : p % 4 = 2) (hq2 : q % 2 = 0) : ¬ IsGraceful p q :=
  not_graceful_of_mod4_eq2_even p q hp hq hp2 hq2

theorem lift_single_family {u : Family} (hc : checkFamily u = true) (hs : u.pair = false)
    (n : Nat) (hn : n ≥ 1) (q : Nat) (hq : q ≥ 1) : IsGraceful (u.size n) q :=
  single_step_lifting _ _ (single_sound hs hc n hn) q hq

theorem lift_paired_family {u : Family} (hc : checkFamily u = true) (hs : u.pair = true)
    (n : Nat) (hn : n ≥ 1) (t : Nat) : IsGraceful (u.size n) (2*t+1) :=
  paired_step_lifting _ _ _ (paired_sound hs hc n hn) t

theorem graceful_non_exceptional (p q : Nat) (hp : p ≥ 3) (hmod : p % 4 ≠ 2)
    (hq : q ≥ 1) : IsGraceful p q := by
  have hm : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
  have hr : p % 12 = 0 ∨ p % 12 = 1 ∨ p % 12 = 3 ∨ p % 12 = 4 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 8 ∨ p % 12 = 9 ∨ p % 12 = 11 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · have casesP : p = 12 ∨ p = 24 ∨ 36 ≤ p := by omega
    rcases casesP with rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok12 q hq
    · exact single_step_lifting _ _ ok24 q hq
    · have he : p = f12r0.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 24
        omega
      rw [he]
      exact lift_single_family f12r0_ok rfl _ (by omega) q hq
  · have casesP : p = 13 ∨ p = 25 ∨ p = 37 ∨ 49 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok13 q hq
    · exact single_step_lifting _ _ ok25 q hq
    · exact single_step_lifting _ _ ok37 q hq
    · have he : p = f12r1.size (p / 12 - 3) := by
        change p = 12 * (p / 12 - 3) + 37
        omega
      rw [he]
      exact lift_single_family f12r1_ok rfl _ (by omega) q hq
  · have casesP : p = 3 ∨ p = 15 ∨ p = 27 ∨ 39 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok3 q hq
    · exact single_step_lifting _ _ ok15 q hq
    · exact single_step_lifting _ _ ok27 q hq
    · have he : p = f12r3.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 27
        omega
      rw [he]
      exact lift_single_family f12r3_ok rfl _ (by omega) q hq
  · have casesP : p = 4 ∨ p = 16 ∨ p = 28 ∨ 40 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok4 q hq
    · exact single_step_lifting _ _ ok16 q hq
    · exact single_step_lifting _ _ ok28 q hq
    · have he : p = f12r4.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 28
        omega
      rw [he]
      exact lift_single_family f12r4_ok rfl _ (by omega) q hq
  · have casesP : p = 5 ∨ p = 17 ∨ p = 29 ∨ 41 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok5 q hq
    · exact single_step_lifting _ _ ok17 q hq
    · exact single_step_lifting _ _ ok29 q hq
    · have he : p = f12r5.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 29
        omega
      rw [he]
      exact lift_single_family f12r5_ok rfl _ (by omega) q hq
  · have casesP : p = 7 ∨ p = 19 ∨ p = 31 ∨ 43 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok7 q hq
    · exact single_step_lifting _ _ ok19 q hq
    · exact single_step_lifting _ _ ok31 q hq
    · have he : p = f12r7.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 31
        omega
      rw [he]
      exact lift_single_family f12r7_ok rfl _ (by omega) q hq
  · have casesP : p = 8 ∨ p = 20 ∨ p = 32 ∨ 44 ≤ p := by omega
    rcases casesP with rfl | rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok8 q hq
    · exact single_step_lifting _ _ ok20 q hq
    · exact single_step_lifting _ _ ok32 q hq
    · have he : p = f12r8.size (p / 12 - 2) := by
        change p = 12 * (p / 12 - 2) + 32
        omega
      rw [he]
      exact lift_single_family f12r8_ok rfl _ (by omega) q hq
  · have casesP : p = 9 ∨ p = 21 ∨ 33 ≤ p := by omega
    rcases casesP with rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok9 q hq
    · exact single_step_lifting _ _ ok21 q hq
    · have he : p = f12r9.size (p / 12 - 1) := by
        change p = 12 * (p / 12 - 1) + 21
        omega
      rw [he]
      exact lift_single_family f12r9_ok rfl _ (by omega) q hq
  · have casesP : p = 11 ∨ p = 23 ∨ 35 ≤ p := by omega
    rcases casesP with rfl | rfl | hlarge
    · exact single_step_lifting _ _ ok11 q hq
    · exact single_step_lifting _ _ ok23 q hq
    · have he : p = f12r11.size (p / 12 - 1) := by
        change p = 12 * (p / 12 - 1) + 23
        omega
      rw [he]
      exact lift_single_family f12r11_ok rfl _ (by omega) q hq

theorem graceful_exceptional_odd (p q : Nat) (hp : p ≥ 18) (hmod : p % 4 = 2)
    (hq : q ≥ 1) (hodd : q % 2 = 1) : IsGraceful p q := by
  obtain ⟨t,rfl⟩ : ∃ t, q = 2*t+1 := ⟨q/2, by omega⟩
  have hm : p % 16 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
  have hr : p % 16 = 2 ∨ p % 16 = 6 ∨ p % 16 = 10 ∨ p % 16 = 14 := by omega
  rcases hr with hr | hr | hr | hr
  · have casesP : p = 18 ∨ p = 34 ∨ 50 ≤ p := by omega
    rcases casesP with rfl | rfl | hlarge
    · exact paired_step_lifting _ _ _ ok18 t
    · exact paired_step_lifting _ _ _ ok34 t
    · have he : p = f16r2.size (p / 16 - 2) := by
        change p = 16 * (p / 16 - 2) + 34
        omega
      rw [he]
      exact lift_paired_family f16r2_ok rfl _ (by omega) t
  · have casesP : p = 22 ∨ p = 38 ∨ 54 ≤ p := by omega
    rcases casesP with rfl | rfl | hlarge
    · exact paired_step_lifting _ _ _ ok22 t
    · exact paired_step_lifting _ _ _ ok38 t
    · have he : p = f16r6.size (p / 16 - 2) := by
        change p = 16 * (p / 16 - 2) + 38
        omega
      rw [he]
      exact lift_paired_family f16r6_ok rfl _ (by omega) t
  · have casesP : p = 26 ∨ 42 ≤ p := by omega
    rcases casesP with rfl | hlarge
    · exact paired_step_lifting _ _ _ ok26 t
    · have he : p = f16r10.size (p / 16 - 1) := by
        change p = 16 * (p / 16 - 1) + 26
        omega
      rw [he]
      exact lift_paired_family f16r10_ok rfl _ (by omega) t
  · have casesP : p = 30 ∨ 46 ≤ p := by omega
    rcases casesP with rfl | hlarge
    · exact paired_step_lifting _ _ _ ok30 t
    · have he : p = f16r14.size (p / 16 - 1) := by
        change p = 16 * (p / 16 - 1) + 30
        omega
      rw [he]
      exact lift_paired_family f16r14_ok rfl _ (by omega) t

theorem main_classification_all_ge_18 (p q : Nat) (hp : p ≥ 18) (hq : q ≥ 1) :
    IsGraceful p q ↔ ¬ (p % 4 = 2 ∧ q % 2 = 0) := by
  constructor
  · exact fun h e => parity_obstruction p q (by omega) hq e.1 e.2 h
  · intro h
    by_cases hm : p % 4 = 2
    · exact graceful_exceptional_odd p q hp hm hq (by omega)
    · exact graceful_non_exceptional p q (by omega) hm hq

theorem main_classification_unordered_ge_18 (p q : Nat) (hp : p ≥ 18) (hq : q ≥ 1) :
    IsGracefulUnordered p q ↔ ¬ (p % 4 = 2 ∧ q % 2 = 0) :=
  (graceful_iff_unordered (by omega : p ≥ 3)).symm.trans
    (main_classification_all_ge_18 p q hp hq)

theorem graceful_small_exceptional_known :
    IsGraceful 6 1 ∧ IsGraceful 6 3 ∧ IsGraceful 10 1 ∧ IsGraceful 10 3 ∧
    IsGraceful 10 5 ∧ IsGraceful 14 1 ∧ IsGraceful 14 3 ∧ IsGraceful 14 5 :=
  ⟨direct6_1,direct6_3,direct10_1,direct10_3,direct10_5,direct14_1,direct14_3,direct14_5⟩

end ConeGraceful
