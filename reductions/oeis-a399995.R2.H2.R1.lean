import OMAReductions.R_oeis_a399995_R2

-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a399995.R2.lean
-- R2 uses the shift of @Cameron-Lyons (desk note #2925223).
-- Keep the first two copies of each value separate from all later arrivals.

namespace OMA.R_oeis_a399995_R2_H2_R1
open OMA.S_oeis_a399995 Finset

/-- In the capped histogram let K be the number of two-copy losses, A
the number of one-copy losses. Equivalently K + 8 ≤ 2*A. -/
def H1 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k x : ℕ, 54 < x → (∀ j ≤ k, t j < x) → x ≤ t (k+1) →
    let h := fun i : ℕ => (lists k).count i
    let z := fun i : ℕ => min (h i) 2 - h (i + (x - t k))
    5 * (∑ i ∈ range (t k + 1), if z i = 2 then 1 else 0) + 8 ≤
      2 * (∑ i ∈ range (t k + 1), z i)

/-- Charge each tail copy against the other tail copies and twice
against the unmatched first two copies. The cap contributes at most
two ordered collisions per double loss. -/
def H2 : Prop :=
  let t := fun k : ℕ => (lists k).getLast?.getD 0
  ∀ k x : ℕ, 54 < x → (∀ j ≤ k, t j < x) → x ≤ t (k+1) →
    let h := fun i : ℕ => (lists k).count i
    let z := fun i : ℕ => min (h i) 2 - h (i + (x - t k))
    let e := fun i : ℕ => h i - 2
    let s := ∑ i ∈ range (t k + 1), z i
    let j := ∑ i ∈ range (t k + 1), (e i * (e i - 1) + 2 * e i * z i)
    4 * (j + 2 * ((2 * s - 8) / 5) + 36) < 5 * t (k+1)

theorem charge (b z e : ℕ) (hz : z ≤ 2) (hb : b ≤ z + e) :
    b * (b-1) ≤ (e * (e-1) + 2 * e * z) + 2 * (if z = 2 then 1 else 0) := by
  have eq (m : ℕ) : m * (m-1) + m = m^2 := by
    cases m with
    | zero => rfl
    | succ m => rw [Nat.succ_sub_one]; ring
  have hc : z * (z-1) = 2 * (if z = 2 then 1 else 0) := by
    interval_cases z <;> decide
  calc
    _ ≤ (z+e) * (z+e-1) := Nat.mul_le_mul hb (Nat.sub_le_sub_right hb 1)
    _ = _ := by rw [← hc]; linarith only [eq (z+e),eq e,eq z]

theorem main : H1 → H2 → OMA.R_oeis_a399995_R2.H2 := by
  intro low high
  unfold OMA.R_oeis_a399995_R2.H2
  intro t k x hx old new b
  let h := fun i : ℕ => (lists k).count i
  let z := fun i : ℕ => min (h i) 2 - h (i + (x - t k))
  let e := fun i : ℕ => h i - 2
  let I := range (t k + 1)
  let K := ∑ i ∈ I, if z i = 2 then 1 else 0
  let S := ∑ i ∈ I, z i
  let J := ∑ i ∈ I, (e i * (e i - 1) + 2 * e i * z i)
  have hs : 5 * K + 8 ≤ 2 * S := low k x hx old new
  have ht : 4 * (J + 2 * ((2*S-8)/5) + 36) < 5 * t (k+1) := high k x hx old new
  have hl : (∑ i ∈ I, b i * (b i - 1)) ≤ ∑ i ∈ I,
      ((e i * (e i - 1) + 2 * e i * z i) + 2 * (if z i = 2 then 1 else 0)) := by
    apply sum_le_sum
    intro i _
    apply charge
    · dsimp only [z]; omega
    · dsimp only [b,z,e,h]; omega
  rw [sum_add_distrib, ← mul_sum] at hl
  change (∑ i ∈ I, b i * (b i - 1)) ≤ J + 2 * K at hl
  change 4 * ((∑ i ∈ I, b i * (b i - 1)) + 36) < 5 * t (k+1)
  omega

end OMA.R_oeis_a399995_R2_H2_R1
