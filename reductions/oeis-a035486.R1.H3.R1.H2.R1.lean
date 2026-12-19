import OMAReductions.R_oeis_a035486_R1_H3_R1
import Mathlib

-- Reduction oeis-a035486.R1.H3.R1.H2.R1 of step oeis-a035486.R1.H3.R1.H2
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a035486_R1_H3_R1_H2_R1

open OMA.S_oeis_a035486

-- Columns are one-based. Only steps away from the diagonal are used.
private def stepCol (i j : ℕ) : ℕ :=
  if j < i then 2 * (i - j)
  else if j < 2 * i then 2 * (j - i) - 1
  else j - 1

private lemma step_pos (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : j ≠ i) :
    1 ≤ stepCol i j := by
  unfold stepCol
  split_ifs <;> omega

-- The new column selects the old entry, for any previous row f.
private lemma step_entry (i j : ℕ) (f : ℕ → ℕ)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : j ≠ i) :
    nextRow i f (stepCol i j - 1) = f (j - 1) := by
  have hp := step_pos i j hi hj hne
  simp only [nextRow, Nat.sub_add_cancel hp]
  by_cases hl : j < i
  · rw [stepCol, if_pos hl]
    have hb : 2 * (i - j) ≤ 2 * i - 2 := by omega
    have he : 2 * (i - j) % 2 ≠ 1 := by omega
    rw [if_pos hb, if_neg he]
    congr 1
    omega
  · rw [stepCol, if_neg hl]
    by_cases hr : j < 2 * i
    · rw [if_pos hr]
      have hb : 2 * (j - i) - 1 ≤ 2 * i - 2 := by omega
      have ho : (2 * (j - i) - 1) % 2 = 1 := by omega
      rw [if_pos hb, if_pos ho]
      congr 1
      omega
    · rw [if_neg hr]
      have hb : ¬ j - 1 ≤ 2 * i - 2 := by omega
      rw [if_neg hb, Nat.add_sub_cancel]

private def orbitCol (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => stepCol (t + 1) (orbitCol n t)

-- At time t the value n is still present if all earlier steps missed.
private lemma orbit_invariant (n t : ℕ) (hn : 1 ≤ n)
    (hno : ∀ s < t, orbitCol n s ≠ s + 1) :
    1 ≤ orbitCol n t ∧ row (t + 1) (orbitCol n t - 1) = n := by
  induction t with
  | zero =>
    exact ⟨hn, show n - 1 + 1 = n from Nat.sub_add_cancel hn⟩
  | succ t ih =>
    obtain ⟨hj, hentry⟩ := ih fun s hs => hno s (Nat.lt_succ_of_lt hs)
    have hi : 1 ≤ t + 1 := Nat.succ_pos t
    have hne := hno t (Nat.lt_succ_self t)
    refine ⟨step_pos _ _ hi hj hne, ?_⟩
    rw [row, orbitCol, step_entry _ _ (row (t + 1)) hi hj hne]
    exact hentry

private lemma first_hit (n : ℕ) (hn : 1 ≤ n)
    (hit : ∃ t : ℕ, orbitCol n t = t + 1) :
    ∃ i : ℕ, 1 ≤ i ∧ diag i = n := by
  have hno : ∀ s < Nat.find hit, orbitCol n s ≠ s + 1 :=
    fun _ hs => Nat.find_min hit hs
  have hentry := (orbit_invariant n (Nat.find hit) hn hno).2
  rw [Nat.find_spec hit] at hentry
  exact ⟨Nat.find hit + 1, Nat.succ_pos _, hentry⟩

def H1 : Prop :=
  ∀ n : ℕ, 18 < n → Even n → ∃ t : ℕ, orbitCol n t = t + 1

def H2 : Prop :=
  ∀ n : ℕ, 18 < n → Odd n → ∃ t : ℕ, orbitCol n t = t + 1

theorem main : H1 → H2 → OMA.R_oeis_a035486_R1_H3_R1.H2 := by
  intro he ho n hn
  apply first_hit n (by omega)
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a035486_R1_H3_R1_H2_R1
