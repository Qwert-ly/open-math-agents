import OMAReductions.R_oeis_a270026_R1
import Mathlib

-- Reduction oeis-a270026.R1.H1.R1 of step oeis-a270026.R1.H1
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a270026_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≠ 0 → k ≠ 2 → 0 ∈ Nat.digits 3 (2 ^ (6 * k + 3) - 1)

def H2 : Prop :=
  ∀ k : ℕ, 0 ∈ Nat.digits 3 (2 ^ (6 * k + 5) - 1)

open OMA.S_oeis_a270026

private theorem exists_base_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b n := by
  refine ⟨n, hn, ?_⟩
  rw [Nat.digits_def' (show 1 < n from hn) (by omega), Nat.mod_self]
  simp

private theorem not_zero_mem_digits_two_and_three {n : ℕ} (hn : 2 ≤ n)
    (ha2 : a n ≠ 2) (ha3 : a n ≠ 3) :
    0 ∉ Nat.digits 2 n ∧ 0 ∉ Nat.digits 3 n := by
  classical
  have h := exists_base_zero hn
  have ha : a n = Nat.find h := by
    unfold a
    rw [dif_pos h]
  have lo : 2 ≤ a n := by
    rw [ha]
    exact (Nat.find_spec h).1
  have bound (b : ℕ) (hb : 2 ≤ b) (hz : 0 ∈ Nat.digits b n) : a n ≤ b := by
    rw [ha]
    exact Nat.find_min' h ⟨hb, hz⟩
  constructor
  · intro hz
    have := bound 2 (by decide) hz
    omega
  · intro hz
    have := bound 3 (by decide) hz
    omega

-- Removing the low bit preserves the absence of zero digits.
private theorem eq_two_pow_sub_one_of_not_zero_mem_digits_two {n : ℕ}
    (hn : 0 < n) (h0 : 0 ∉ Nat.digits 2 n) :
    ∃ e : ℕ, 1 ≤ e ∧ n = 2 ^ e - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.digits_def' (by decide : 1 < 2) hn, List.mem_cons, not_or] at h0
    obtain ⟨hbit, htail⟩ := h0
    have oddBit : n % 2 = 1 := by omega
    by_cases hq : n / 2 = 0
    · refine ⟨1, le_rfl, ?_⟩
      rw [pow_one]
      omega
    obtain ⟨e, _, he⟩ := ih (n / 2) (by omega) (by omega) htail
    refine ⟨e + 1, by omega, ?_⟩
    rw [pow_succ]
    omega

private theorem zero_of_mod_three {n : ℕ} (hn : 0 < n) (hr : n % 3 = 0) :
    0 ∈ Nat.digits 3 n := by
  rw [Nat.digits_def' (by decide : 1 < 3) hn, hr]
  simp

private theorem even_power_mod_three (m : ℕ) : 2 ^ (2 * m) % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private theorem power_mod_nine (m : ℕ) : 2 ^ (6 * m + 1) % 9 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 6 * (m + 1) + 1 = (6 * m + 1) + 6 by omega]
    rw [pow_add, Nat.mul_mod, ih]
    decide

-- A positive multiple of three in the quotient gives a zero in the second place.
private theorem zero_of_mod_nine {n : ℕ} (hn : 2 ≤ n) (hr : n % 9 = 1) :
    0 ∈ Nat.digits 3 n := by
  have hq : 0 < n / 3 := by omega
  have hmod : (n / 3) % 3 = 0 := by omega
  rw [Nat.digits_def' (by decide : 1 < 3) (show 0 < n by omega)]
  exact List.mem_cons_of_mem _ (zero_of_mod_three hq hmod)

private theorem exponent_residues {n e : ℕ} (hn : 2 ≤ n)
    (he : n = 2 ^ e - 1) (h3 : 0 ∉ Nat.digits 3 n) :
    e % 6 = 3 ∨ e % 6 = 5 := by
  have oddExp : e % 2 ≠ 0 := by
    intro h
    have hp : 2 ^ e % 3 = 1 := by
      rw [show e = 2 * (e / 2) by omega]
      exact even_power_mod_three _
    exact h3 (zero_of_mod_three (by omega) (by omega))
  have neOne : e % 6 ≠ 1 := by
    intro h
    have hp : 2 ^ e % 9 = 2 := by
      rw [show e = 6 * (e / 6) + 1 by omega]
      exact power_mod_nine _
    exact h3 (zero_of_mod_nine hn (by omega))
  omega

theorem main : H1 → H2 → OMA.R_oeis_a270026_R1.H1 := by
  intro h1 h2 n hn ha2 ha3
  obtain ⟨hb, ht⟩ := not_zero_mem_digits_two_and_three hn ha2 ha3
  obtain ⟨e, _, he⟩ :=
    eq_two_pow_sub_one_of_not_zero_mem_digits_two (by omega : 0 < n) hb
  rcases exponent_residues hn he ht with h | h
  · have hn3 : n = 2 ^ (6 * (e / 6) + 3) - 1 := by
      rw [← show e = 6 * (e / 6) + 3 by omega]
      exact he
    by_cases hk0 : e / 6 = 0
    · left
      rw [hn3, hk0]
      decide
    by_cases hk2 : e / 6 = 2
    · right
      rw [hn3, hk2]
      decide
    rw [hn3] at ht
    exact (ht (h1 _ hk0 hk2)).elim
  · rw [he, show e = 6 * (e / 6) + 5 by omega] at ht
    exact (ht (h2 _)).elim

end OMA.R_oeis_a270026_R1_H1_R1
