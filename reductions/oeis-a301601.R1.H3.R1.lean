import OMAReductions.R_oeis_a301601_R1
import Mathlib

-- Reduction oeis-a301601.R1.H3.R1 of step oeis-a301601.R1.H3
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a301601_R1_H3_R1

private lemma isTerm_mul {d r : ℕ} (hd : OMA.S_oeis_a301601.IsTerm d) (hr : 0 < r) :
    OMA.S_oeis_a301601.IsTerm (d * r) := by
  obtain ⟨x, hx, hsum⟩ := hd
  refine ⟨fun i => x i * r, fun i => Nat.mul_pos (hx i) hr, ?_⟩
  calc
    ∑ i, (x i * r) ^ 6 = ∑ i, x i ^ 6 * r ^ 6 := by simp only [mul_pow]
    _ = (∑ i, x i ^ 6) * r ^ 6 := (Finset.sum_mul ..).symm
    _ = (d * r) ^ 6 := by rw [hsum, mul_pow]

def H1 : Prop :=
  ∀ p : ℕ, 82 < p → p.Prime → OMA.S_oeis_a301601.IsTerm p

def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a ≤ b → b ≤ 82 → 82 < a * b → OMA.S_oeis_a301601.IsTerm (a * b)

theorem main : H1 → H2 → OMA.R_oeis_a301601_R1.H3 := by
  intro h1 h2 k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hp : k.Prime
    · exact h1 k hk hp

    -- The least prime factor already puts the two factors in increasing order.
    let a := k.minFac
    let b := k / a
    have hkpos : 0 < k := by omega
    have ha : 2 ≤ a := (Nat.minFac_prime (n := k) (by omega)).two_le
    have hab : a ≤ b := Nat.minFac_le_div hkpos hp
    have hprod : a * b = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
    have ha_lt : a < k :=
      (Nat.not_prime_iff_minFac_lt (n := k) (by omega)).mp hp
    have hb_lt : b < k := Nat.div_lt_self hkpos (show 1 < a from ha)

    rw [← hprod]
    by_cases hlarge : 82 < a
    · exact isTerm_mul (ih a ha_lt hlarge) (by omega)
    by_cases hb : 82 < b
    · rw [Nat.mul_comm]
      exact isTerm_mul (ih b hb_lt hb) (by omega)
    exact h2 a b ha hab (le_of_not_gt hb) (by rwa [hprod])

end OMA.R_oeis_a301601_R1_H3_R1
