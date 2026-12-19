import OMAReductions.R_oeis_a306761_R1
import Mathlib

-- Reduction oeis-a306761.R1.H1.R1 of step oeis-a306761.R1.H1
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a306761_R1_H1_R1

open OMA.S_oeis_a306761

private lemma quotient_congr {n k p : ℕ} (hk : k ∈ S n) (hp : p ∈ k.primeFactors) :
    k ≡ k / p [MOD 9] := by
  have h := Nat.modEq_nine_digits_sum (k / p)
  rw [hk.2 p hp] at h
  exact (Nat.modEq_nine_digits_sum k).trans h.symm

private lemma twenty_seven_dvd {n k : ℕ} (hk : k ∈ S n) (hk0 : k ≠ 0)
    (h3 : 3 ∣ k) : 27 ∣ k := by
  have hp : 3 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hk0⟩
  have h := quotient_congr hk hp
  change k % 9 = (k / 3) % 9 at h
  have heq := Nat.mul_div_cancel' h3
  omega

private lemma factor_mod_nine {n k p : ℕ} (hk : k ∈ S n) (h3 : ¬ 3 ∣ k)
    (hp : p ∈ k.primeFactors) : p % 9 = 1 := by
  have heq : p * (k / p) = k :=
    Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hp).2.1
  have hq : ¬ 3 ∣ k / p := by
    intro hd
    apply h3
    rw [← heq]
    exact dvd_mul_of_dvd_right hd p
  have hc : Nat.Coprime 3 (k / p) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr hq
  have hc9 : Nat.Coprime 9 (k / p) := (hc.symm.pow_right 2).symm
  have h : p * (k / p) ≡ 1 * (k / p) [MOD 9] := by
    rw [heq, one_mul]
    exact quotient_congr hk hp
  have hr : p ≡ 1 [MOD 9] := Nat.ModEq.cancel_right_of_coprime hc9 h
  exact hr

def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → k ∈ S n → Odd k → (∀ p ∈ k.primeFactors, p % 9 = 1) → ∃ t ∈ S n, t < k

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → k ∈ S n → Odd k → 27 ∣ k → ∃ t ∈ S n, t < k

theorem main : H1 → H2 → OMA.R_oeis_a306761_R1.H1 := by
  intro h1 h2 n k hn hk hodd
  by_cases h3 : 3 ∣ k
  · have hk0 : k ≠ 0 := by
      intro hz
      have hcard := hk.1
      rw [hz] at hcard
      simp at hcard
      omega
    exact h2 n k hn hk hodd (twenty_seven_dvd hk hk0 h3)
  · exact h1 n k hn hk hodd fun _ hp => factor_mod_nine hk h3 hp

end OMA.R_oeis_a306761_R1_H1_R1
