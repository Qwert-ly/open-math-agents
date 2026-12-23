import OMAReductions.R_oeis_a399995_R2

-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399995.R2.lean
-- R2 uses the shift of @Cameron-Lyons (desk note #2925223).
-- Keep the first two copies of each value separate from all later arrivals.

namespace OMA.R_oeis_a399995_R2_H1_R1
open OMA.S_oeis_a399995 Finset

/-- Losses visible after retaining at most two copies at every value. -/
def H1 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k x : ℕ, 54 < x → (∀ j ≤ k, t j < x) → x ≤ t (k+1) →
    let h := fun i : ℕ => (lists k).count i
    let z := fun i : ℕ => min (h i) 2 - h (i + (x - t k))
    2 * (∑ i ∈ range (t k + 1), z i) ≤ t (k+1) + 4

/-- All copies beyond the second. No shift or newly crossed threshold occurs. -/
def H2 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k : ℕ, 54 < t (k+1) → (∀ j ≤ k, t j < t (k+1)) →
    4 * (∑ i ∈ range (t k + 1), ((lists k).count i - 2)) + 8 ≤ t (k+1)

theorem main : H1 → H2 → OMA.R_oeis_a399995_R2.H1 := by
  intro small tail
  unfold OMA.R_oeis_a399995_R2.H1
  intro t k x hx old new b
  let h := fun i : ℕ => (lists k).count i
  let z := fun i : ℕ => min (h i) 2 - h (i + (x - t k))
  let e := fun i : ℕ => h i - 2
  let I := range (t k + 1)
  have hs : 2 * (∑ i ∈ I, z i) ≤ t (k+1) + 4 := small k x hx old new
  have ht : 4 * (∑ i ∈ I, e i) + 8 ≤ t (k+1) :=
    tail k (hx.trans_le new) (fun j hj => (old j hj).trans_le new)
  have hl : (∑ i ∈ I, b i) ≤ ∑ i ∈ I, (z i + e i) := by
    apply sum_le_sum
    intro i _
    dsimp only [b,z,e,h]
    omega
  rw [sum_add_distrib] at hl
  change 4 * (∑ i ∈ I, b i) ≤ 3 * t (k+1)
  omega

end OMA.R_oeis_a399995_R2_H1_R1
