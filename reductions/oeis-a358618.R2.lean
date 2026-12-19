import OMAStatements.S_oeis_a358618
import Mathlib

-- Reduction oeis-a358618.R2 of A358618: First differences of A258036.
-- Credit: @Qwert-ly
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a358618_R2

open OMA.S_oeis_a358618

private noncomputable def halfGap (j : ℕ) : ℤ :=
  ((Nat.nth Nat.Prime (j + 1) : ℤ) - (Nat.nth Nat.Prime j : ℤ)) / 2

private noncomputable def T (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) * halfGap j

private def Q (r : ℕ) : Prop := ((r % 2 : ℕ) : ℤ) ≤ T r

private lemma tail_mod (j : ℕ) (hj : 0 < j) :
    (Nat.nth Nat.Prime j : ℤ) % 2 = 1 := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
  rw [Nat.nth_prime_zero_eq_two] at h
  have hp : Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hm := hp.eq_two_or_odd.resolve_left h.ne'
  exact_mod_cast hm

-- Integer division discards precisely the initial unit gap.
private lemma gap_eq (j : ℕ) :
    (Nat.nth Nat.Prime (j + 1) : ℤ) - (Nat.nth Nat.Prime j : ℤ) =
      2 * halfGap j + (if j = 0 then 1 else 0) := by
  unfold halfGap
  by_cases hj : j = 0
  · subst j
    norm_num [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  rw [if_neg hj]
  have h₀ := tail_mod j (Nat.pos_of_ne_zero hj)
  have h₁ := tail_mod (j + 1) (Nat.succ_pos j)
  omega

-- Expanding the same iterate before and after peeling off one difference
-- gives the Pascal identity for these alternating binomial sums.
private lemma gap_sum (r : ℕ) :
    primeForwardDiff (r + 2) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - j) * (Nat.choose r j : ℤ) *
          ((Nat.nth Nat.Prime (j + 1) : ℤ) - (Nat.nth Nat.Prime j : ℤ)) := by
  let p : ℕ → ℤ := fun j => Nat.nth Nat.Prime j
  calc
    primeForwardDiff (r + 2) = (fwdDiff (1 : ℕ))^[r + 1] p 0 := by
      simp [primeForwardDiff, p, fwdDiff_iter_eq_sum_shift]
    _ = (fwdDiff (1 : ℕ))^[r] (fwdDiff 1 p) 0 := by
      rw [Function.iterate_succ_apply]
    _ = _ := by
      rw [fwdDiff_iter_eq_sum_shift]
      simp [fwdDiff, p]

private lemma transform_eq (r : ℕ) :
    primeForwardDiff (r + 2) = 2 * T r + (-1 : ℤ) ^ r := by
  rw [gap_sum]
  simp only [gap_eq, mul_add, Finset.sum_add_distrib]
  congr 1
  · unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos r))]
    · simp
    · intro j _ hj
      simp [hj]

private lemma sign_term (r : ℕ) :
    (-1 : ℤ) ^ r = 1 - 2 * ((r % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd r with he | ho
  · rw [he.neg_one_pow, Nat.even_iff.mp he]
    norm_num
  · rw [ho.neg_one_pow, Nat.odd_iff.mp ho]
    norm_num

private lemma diff_ne_zero (r : ℕ) : primeForwardDiff (r + 2) ≠ 0 := by
  rw [transform_eq, sign_term]
  omega

private lemma positive_iff (r : ℕ) : 0 < primeForwardDiff (r + 2) ↔ Q r := by
  rw [transform_eq, sign_term]
  unfold Q
  omega

private lemma member_iff (r : ℕ) : InA258036 (r + 2) ↔ ¬ Q r := by
  rw [InA258036, ← positive_iff]
  have hn := diff_ne_zero r
  omega

private lemma lower_bound {k : ℕ} (hk : InA258036 k) : 4 ≤ k := by
  have h₁ : primeForwardDiff 1 = 2 := by
    norm_num [primeForwardDiff, Nat.nth_prime_zero_eq_two]
  have h₂ : primeForwardDiff 2 = 1 := by
    norm_num [primeForwardDiff, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three]
  have h₃ : primeForwardDiff 3 = 1 := by
    norm_num [primeForwardDiff, Finset.sum_range_succ, Nat.choose, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  obtain ⟨hpos, hneg⟩ := hk
  by_contra h
  have hu : k ≤ 3 := by omega
  interval_cases k <;> omega

-- The two windows have thresholds (0, 1, 0) and (1, 0, 1), respectively.
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Even r → ¬ (Q r ∧ Q (r + 1) ∧ Q (r + 2))

def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → Odd r → ¬ (Q r ∧ Q (r + 1) ∧ Q (r + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358618.main := by
  intro h₁ h₂ k hk
  have h := lower_bound hk
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 3 ≤ r := by omega
  have excluded : ¬ (Q r ∧ Q (r + 1) ∧ Q (r + 2)) := by
    rcases Nat.even_or_odd r with he | ho
    · exact h₁ r hr he
    · exact h₂ r hr ho
  change InA258036 (r + 2) ∨ InA258036 (r + 1 + 2) ∨ InA258036 (r + 2 + 2)
  rw [member_iff r, member_iff (r + 1), member_iff (r + 2)]
  tauto

end OMA.R_oeis_a358618_R2
