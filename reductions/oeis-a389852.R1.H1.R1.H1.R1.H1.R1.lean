import OMAReductions.R_oeis_a389852_R1_H1_R1_H1_R1

-- Reduction oeis-a389852.R1.H1.R1.H1.R1.H1.R1 of step oeis-a389852.R1.H1.R1.H1.R1.H1
-- Credit: @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/146923
-- Parent reduction and initial exclusions by @AndreaCicca.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/312767
-- Some of my progression identities and the (3,4,5,-6) lattice also appear there.
-- Uses: #2923845, #2924219, #2924900, #2925631, #2926090.

namespace OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H1_R1

/-!
The 48t+6 and 216t+90 identities leave two progressions. On each
progression three additional tests are available besides the explicit
cubic and quartic identities below.

* A congruence from a positive definite binary quadratic form. Each
  admissible (u,v) covers a whole progression above a threshold.
* A divisor of a fixed cubic in n gives a variable square gap d-z.
* A rational two-cube representation in a specified interval, together
  with a nonsquare condition, produces unbounded d by Pell's equation.

No estimates of density, bounds on ranks, or assertions about the
existence of rational points enter the reduction.
-/

/-- Remaining numbers congruent to 36 modulo 216. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 216 = 36 →
    n % 234 ≠ 0 → n % 750 ≠ 186 → n % 750 ≠ 564 → n % 798 ≠ 702 →
    n % 798 ≠ 96 → n % 666 ≠ 126 → n % 666 ≠ 324 → n % 666 ≠ 342 →
    n % 1758 ≠ 552 → n % 2142 ≠ 414 → n % 2478 ≠ 630 → n % 2934 ≠ 594 →
    n % 2934 ≠ 2340 → n % 3438 ≠ 1368 → n % 30 ≠ 24 → n % 210 ≠ 168 →
    n % 378 ≠ 252 → n % 420 ≠ 0 → n % 420 ≠ 252 → n % 630 ≠ 558 →
    n % 1050 ≠ 462 → n % 7782 ≠ 3846 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ u v : ℤ, 0 < 2*u^2+5*v^2 →
      18*(2*u^2+5*v^2) ∣ (n:ℤ) - ((u+3*v)^3-v^3) →
      (n:ℤ) ≤ (u+3*v)^3-v^3 + 18*(2*u^2+5*v^2)*(|u| + 3*|v|)) →
    (∀ r : ℕ, r.Coprime 30 → 4*n+r^6 ≡ 625 [MOD 3000] →
      ¬ ((4*n)^3 + 7125*(4*n)^2 + 20671875*(4*n) ≡ 5822265625 [MOD r])) →
    (∀ P Q B : ℤ, 0 < B → B ≤ P → 0 < Q → 2*Q ≤ B →
      (P + (((n/6 : ℕ) : ℤ)-1)*B)^3 + (Q - ((n/6 : ℕ) : ℤ)*B)^3 = (n:ℤ)*B^3 →
      IsSquare (12*B^3*(4*(P^3+Q^3)-B^3))) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Remaining numbers congruent to 414 modulo 432. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 432 = 414 →
    n % 234 ≠ 0 → n % 468 ≠ 342 → n % 750 ≠ 186 → n % 750 ≠ 564 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 666 ≠ 126 → n % 666 ≠ 324 →
    n % 666 ≠ 342 → n % 1008 ≠ 126 → n % 1644 ≠ 1350 → n % 1758 ≠ 552 →
    n % 2142 ≠ 414 → n % 2478 ≠ 630 → n % 2604 ≠ 930 → n % 2934 ≠ 594 →
    n % 2934 ≠ 2340 → n % 3438 ≠ 1368 → n % 30 ≠ 24 → n % 210 ≠ 168 →
    n % 378 ≠ 252 → n % 630 ≠ 558 → n % 1050 ≠ 462 → n % 7782 ≠ 3846 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ u v : ℤ, 0 < 2*u^2+5*v^2 →
      18*(2*u^2+5*v^2) ∣ (n:ℤ) - ((u+3*v)^3-v^3) →
      (n:ℤ) ≤ (u+3*v)^3-v^3 + 18*(2*u^2+5*v^2)*(|u| + 3*|v|)) →
    (∀ r : ℕ, r.Coprime 30 → 4*n+r^6 ≡ 625 [MOD 3000] →
      ¬ ((4*n)^3 + 7125*(4*n)^2 + 20671875*(4*n) ≡ 5822265625 [MOD r])) →
    (∀ P Q B : ℤ, 0 < B → B ≤ P → 0 < Q → 2*Q ≤ B →
      (P + (((n/6 : ℕ) : ℤ)-1)*B)^3 + (Q - ((n/6 : ℕ) : ℤ)*B)^3 = (n:ℤ)*B^3 →
      IsSquare (12*B^3*(4*(P^3+Q^3)-B^3))) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

lemma class_30_24 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    30 * t + 24 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨60 * t ^ 3 + 360 * t ^ 2 + 721 * t + 484,
    30 * t ^ 2 + 115 * t + 110,
    30 * t ^ 2 + 125 * t + 129,
    60 * t ^ 3 + 360 * t ^ 2 + 721 * t + 479,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_210_168 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    210 * t + 168 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨3 * t ^ 3 + 15 * t ^ 2 + 20 * t + 13,
    5 * t + 8,
    3 * t ^ 2 + 10 * t + 5,
    3 * t ^ 3 + 15 * t ^ 2 + 20 * t + 12,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_378_252 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    378 * t + 252 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨588 * t ^ 3 + 1848 * t ^ 2 + 1953 * t + 698,
    42 * t ^ 2 + 63 * t + 20,
    210 * t ^ 2 + 441 * t + 235,
    588 * t ^ 3 + 1848 * t ^ 2 + 1953 * t + 689,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_420_0 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    420 * t + 0 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨988251600 * t ^ 3 + 607151160 * t ^ 2 + 124338185 * t + 8487715,
    144060 * t ^ 2 + 59365 * t + 6115,
    2737140 * t ^ 2 + 1121075 * t + 114792,
    988251600 * t ^ 3 + 607151160 * t ^ 2 + 124338185 * t + 8487708,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_420_252 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    420 * t + 252 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨48 * t ^ 3 + 168 * t ^ 2 + 191 * t + 73,
    12 * t ^ 2 + 37 * t + 22,
    36 * t ^ 2 + 83 * t + 45,
    48 * t ^ 3 + 168 * t ^ 2 + 191 * t + 66,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_630_558 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    630 * t + 558 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨196 * t ^ 3 + 644 * t ^ 2 + 707 * t + 260,
    14 * t ^ 2 + 39 * t + 21,
    70 * t ^ 2 + 153 * t + 84,
    196 * t ^ 3 + 644 * t ^ 2 + 707 * t + 257,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_1050_462 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    1050 * t + 462 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨75 * t ^ 3 + 975 * t ^ 2 + 4220 * t + 6095,
    25 * t + 108,
    75 * t ^ 2 + 650 * t + 1405,
    75 * t ^ 3 + 975 * t ^ 2 + 4220 * t + 6070,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

/-- A degree (2,3,4,4) identity. After the first term the gap d-z is 48t+25. -/
lemma class_7782_3846 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    7782 * t + 3846 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  match t with
  | 0 => exact ⟨35, 1, 4, 36, by decide⟩
  | t + 1 =>
    refine ⟨144 * t ^ 4 + 795 * t ^ 3 + 1692 * t ^ 2 + 1655 * t + 637,
      48 * t ^ 2 + 145 * t + 121,
      144 * t ^ 3 + 603 * t ^ 2 + 872 * t + 426,
      144 * t ^ 4 + 795 * t ^ 3 + 1692 * t ^ 2 + 1607 * t + 564,
      by positivity, by positivity, by positivity, by positivity, ?_⟩
    ring

lemma class_48_6 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    48 * t + 6 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  match t with
  | 0 => exact ⟨7, 5, 6, 2, by decide⟩
  | t + 1 =>
    refine ⟨6 * t ^ 3 + 30 * t ^ 2 + 46 * t + 23,
      4 * t + 6,
      6 * t ^ 2 + 20 * t + 14,
      6 * t ^ 3 + 30 * t ^ 2 + 46 * t + 21,
      by positivity, by positivity, by positivity, by positivity, ?_⟩
    ring

-- The same leading direction (3,4,5,-6) with a different tangent.
lemma class_216_90 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    216 * t + 90 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨1014 * t ^ 2 + 983 * t + 238,
    507 * t ^ 2 + 485 * t + 115,
    676 * t ^ 2 + 703 * t + 180,
    845 * t ^ 2 + 791 * t + 183,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma avoid {n m r : ℕ} (bad : ¬ (∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3))
    (family : ∀ t : ℕ, ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      m * t + r + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    n % m ≠ r := by
  intro h
  apply bad
  have hj : m * (n/m) + r = n := by rw [← h,add_comm,Nat.mod_add_div]
  exact hj ▸ family (n/m)

lemma remaining (n : ℕ) (h : n % 54 = 36) (h8 : n % 8 ≠ 0) (h48 : n % 48 ≠ 6)
    (h216 : n % 216 ≠ 90) : n % 216 = 36 ∨ n % 432 = 414 := by
  have hm : n / 54 % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases hq : n / 54 % 8 <;> omega

lemma of_signed {n : ℕ} (x y z d : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hd : 0 < d)
    (h : (n:ℤ) = x^3+y^3+z^3-d^3) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨d.toNat,x.toNat,y.toNat,z.toNat,by omega,by omega,by omega,by omega,?_⟩
  have he : (n:ℤ)+(d.toNat:ℤ)^3=(x.toNat:ℤ)^3+(y.toNat:ℤ)^3+(z.toNat:ℤ)^3 := by
    rw [Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg hx.le,
      Int.toNat_of_nonneg hy.le,Int.toNat_of_nonneg hz.le]
    linear_combination h
  exact_mod_cast he

lemma lattice_obstruction {n : ℕ} (hn : ¬ (∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3)) :
    ∀ u v : ℤ, 0 < 2*u^2+5*v^2 →
      18*(2*u^2+5*v^2) ∣ (n:ℤ) - ((u+3*v)^3-v^3) →
      (n:ℤ) ≤ (u+3*v)^3-v^3 + 18*(2*u^2+5*v^2)*(|u| + 3*|v|) := by
  intro u v hp h
  by_contra! hgt
  obtain ⟨t, he⟩ := h
  have ht : |u| + 3*|v| < t := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 18*(2*u^2+5*v^2) by positivity)
    omega
  have := le_abs_self u
  have := neg_le_abs u
  have := le_abs_self v
  have := neg_le_abs v
  apply hn
  apply of_signed (3*t+u+3*v) (4*t+u-v) (5*t-u+v) (6*t+v)
    (by omega) (by omega) (by omega) (by omega)
  linear_combination he

/-- Change the gap d-z to r² while dividing d+z by r. The first
hypothesis shifts the parameter in the cubic identity, and the second
ensures that the two new bases are integral. -/
lemma square_gap {n b r : ℕ} (hn : 1000 < n)
    (h : 4 * n + r ^ 6 = 3000 * b + 625)
    (hr : r ∣ 24 * b ^ 3 + 72 * b ^ 2 + 82 * b + 9) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  obtain ⟨w, hw⟩ := hr
  have hb : 0 < b := by omega
  have hg : r ^ 2 < w := by
    by_contra! hw'
    have ha : 82 * b ≤ r * r ^ 2 := by
      have hmul := Nat.mul_le_mul_left r hw'
      omega
    have hsq := Nat.pow_le_pow_left ha 2
    nlinarith only [hsq, h, Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) b,
      hb, Nat.zero_le n]
  have hodd : r * w % 2 = 1 := by omega
  rw [Nat.mul_mod] at hodd
  have hr1 : r % 2 = 1 := by
    by_contra! h0
    rw [show r % 2 = 0 by omega] at hodd
    simp at hodd
  rw [hr1, one_mul, Nat.mod_mod] at hodd
  have hr2 : r ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hr1]
  obtain ⟨z, hz, hzw⟩ : ∃ z : ℕ, 0 < z ∧ w = 2 * z + r ^ 2 :=
    ⟨(w - r ^ 2) / 2, by omega, by omega⟩
  subst w
  refine ⟨z + r ^ 2, 6*b^2 + 7*b + 1, 6*b^2 + 17*b + 6, z,
    by positivity, by positivity, by positivity, hz, ?_⟩
  have hh : 4 * n + 4 * (z + r ^ 2) ^ 3 =
      4 * ((6*b^2 + 7*b + 1) ^ 3 + (6*b^2 + 17*b + 6) ^ 3 + z ^ 3) := by
    have hs := congrArg (fun j : ℕ => 3 * j ^ 2) hw
    linarith only [h, hs]
  omega

/-- A finite divisor test. Search only divisors r of the cubic
(4n)³ + 7125(4n)² + 20671875(4n) − 5822265625, checking one
sixth-power residue. In the following congruences no subtraction
or bound on the four unknown bases is needed. -/
theorem gap_divisor {n r : ℕ} (hn : 1000 < n) (hco : r.Coprime 30)
    (hm : 4 * n + r ^ 6 ≡ 625 [MOD 3000])
    (hd : (4*n)^3 + 7125*(4*n)^2 + 20671875*(4*n) ≡ 5822265625 [MOD r]) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  let b := (4*n + r^6) / 3000
  have h : 4 * n + r ^ 6 = 3000 * b + 625 := by
    have h' := Nat.mod_add_div (4*n + r^6) 3000
    rw [show (4*n + r^6) % 3000 = 625 from hm] at h'
    exact h'.symm.trans (add_comm ..)
  apply square_gap hn h
  have hv : 3000*b+625 ≡ 4*n [MOD r] := by
    rw [← h]
    simp
  have hco' : r.Coprime 1125000000 :=
    Nat.Coprime.of_dvd_right (by decide : 1125000000 ∣ 30 ^ 10) (hco.pow_right 10)
  apply hco'.dvd_of_dvd_mul_left
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' 5822265625
  rw [zero_add, show 1125000000 * (24 * b ^ 3 + 72 * b ^ 2 + 82 * b + 9) + 5822265625 =
    (3000*b+625)^3 + 7125*(3000*b+625)^2 + 20671875*(3000*b+625) by ring]
  exact (((hv.pow 3).add ((hv.pow 2).mul_left 7125)).add (hv.mul_left 20671875)).trans hd

private lemma large_pell {a : ℤ} (ha : 0 < a) (hns : ¬ IsSquare a) (N : ℕ) :
    ∃ x y : ℤ, 1 < x ∧ (N : ℤ) < y ∧ x ^ 2 - a * y ^ 2 = 1 := by
  induction N with
  | zero =>
    obtain ⟨p, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare ha hns
    exact ⟨p.x, p.y, hx, by simpa using hy, p.prop⟩
  | succ N ih =>
    obtain ⟨x, y, hx, hy, h⟩ := ih
    have hy' : 0 < y := by omega
    refine ⟨1 + 2 * a * y ^ 2, 2 * x * y, ?_, ?_, ?_⟩
    · exact lt_add_of_pos_right _ (by positivity)
    · push_cast
      have hxy := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ x by omega) hy'.le
      rw [mul_assoc]
      omega
    · linear_combination (-4 * a * y ^ 2) * h

/-- Square a Pell unit before acting on the point (0,c).
This avoids division by a and preserves the parity of the second coordinate. -/
lemma integral_conic {a b c m : ℤ} (hm : 0 < m) (ha : m ^ 2 < a)
    (hb : 0 ≤ b) (hc : 0 < c) (hns : ¬ IsSquare a) (N : ℕ) :
    ∃ k j : ℤ, (N : ℤ) < k ∧ 0 ≤ j ∧ m * k < c + 2 * j ∧
      (c + 2 * j) ^ 2 = a * k ^ 2 + 2 * b * k + c ^ 2 := by
  have ha' := lt_trans (sq_pos_of_pos hm) ha
  obtain ⟨x, y, hx, hy, h⟩ := large_pell ha' hns N
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  let k := 2 * y * (b * y + c * x)
  let j := a * y ^ 2 * c + x * y * b
  have hk : (N : ℤ) < k := by
    have h0 : 0 < b * y + c * x := by positivity
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ b * y + c * x by omega)
      (show 0 ≤ 2 * y by positivity)
    dsimp [k]
    omega
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have he : (c + 2 * j) ^ 2 = a * k ^ 2 + 2 * b * k + c ^ 2 := by
    dsimp [k, j]
    linear_combination 4 * y ^ 2 * (b ^ 2 - a * c ^ 2) * h
  refine ⟨k, j, hk, hj, ?_, he⟩
  have hk' : 0 < k := by omega
  by_contra! hh
  have hs := mul_self_le_mul_self (show 0 ≤ c + 2 * j by omega) hh
  have hl := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hk')
  have hn : 0 ≤ 2 * b * k + c ^ 2 := by positivity
  nlinarith only [hs, hl, hn, he]

private lemma cubic_identity (t P Q B j k : ℤ)
    (hsum : (P + (t - 1) * B) ^ 3 + (Q - t * B) ^ 3 = 6 * t * B ^ 3)
    (hc : (2 * t + 1 + 2 * j) ^ 2 =
      12 * B ^ 3 * (4 * (P ^ 3 + Q ^ 3) - B ^ 3) * k ^ 2 +
      2 * (4 * (P ^ 3 + Q ^ 3) + 2 * B ^ 3 +
        12 * B * ((t - 1) * P ^ 2 - t * Q ^ 2)) * k + (2 * t + 1) ^ 2) :
    6 * t + (t + j + 3 * B ^ 3 * k) ^ 3 =
      (t + 1 + j - 3 * B ^ 3 * k) ^ 3 + (t - 1 + 6 * B ^ 2 * P * k) ^ 3 +
      (-t + 6 * B ^ 2 * Q * k) ^ 3 := by
  have he : 4 * ((t + 1 + j - 3 * B ^ 3 * k) ^ 3 + (t - 1 + 6 * B ^ 2 * P * k) ^ 3 +
      (-t + 6 * B ^ 2 * Q * k) ^ 3 - 6 * t - (t + j + 3 * B ^ 3 * k) ^ 3) = 0 := by
    linear_combination 24 * k * hsum + 3 * (1 - 6 * B ^ 3 * k) * hc
  linarith only [he]

/-- Suppose 6t is the sum of two rational cubes, the first base at least t
and the second base in (-t, -t+1/2]. P, Q measure the deviations from
t-1 and -t in units of 1/B. The indicated nonsquare condition suffices. -/
theorem pell_of_nearby_sum (t : ℕ) (ht : 2 ≤ t) (P Q B : ℤ)
    (hB : 0 < B) (hP : B ≤ P) (hQ : 0 < Q) (hq : 2 * Q ≤ B)
    (hsum : (P + ((t : ℤ) - 1) * B) ^ 3 + (Q - t * B) ^ 3 = 6 * t * B ^ 3)
    (hns : ¬ IsSquare (12 * B ^ 3 * (4 * (P ^ 3 + Q ^ 3) - B ^ 3))) (N : ℕ) :
    ∃ d x y z : ℕ, N < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      6 * t + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  have hP' : 0 < P := by omega
  have ht' : 2 ≤ (t : ℤ) := by omega
  let a := 12 * B ^ 3 * (4 * (P ^ 3 + Q ^ 3) - B ^ 3)
  let b := 4 * (P ^ 3 + Q ^ 3) + 2 * B ^ 3 +
    12 * B * (((t : ℤ) - 1) * P ^ 2 - t * Q ^ 2)
  have ha : (6 * B ^ 3) ^ 2 < a := by
    have h := pow_le_pow_left₀ hB.le hP 3
    have h1 : 0 < P ^ 3 + Q ^ 3 - B ^ 3 := by
      have : 0 < Q ^ 3 := by positivity
      omega
    dsimp [a]
    nlinarith only [mul_pos (show 0 < 48 * B ^ 3 by positivity) h1]
  have hb : 0 ≤ b := by
    have h1 := pow_le_pow_left₀ (by omega : 0 ≤ 2 * Q) (by omega : 2 * Q ≤ P) 2
    have h2 : 0 ≤ ((t : ℤ) - 1) * P ^ 2 - t * Q ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ (t : ℤ) - 1),
        mul_nonneg (by omega : 0 ≤ 3 * (t : ℤ) - 4) (sq_nonneg Q)]
    dsimp [b]
    positivity
  obtain ⟨k, j, hk, hj, hbig, he⟩ := integral_conic (by positivity : 0 < 6 * B ^ 3)
    ha hb (by omega : 0 < 2 * (t : ℤ) + 1) hns (N + t)
  have hk' : 0 < k := by omega
  let d : ℤ := t + j + 3 * B ^ 3 * k
  let x : ℤ := t + 1 + j - 3 * B ^ 3 * k
  let y : ℤ := (t : ℤ) - 1 + 6 * B ^ 2 * P * k
  let z : ℤ := -(t : ℤ) + 6 * B ^ 2 * Q * k
  have hd : (N : ℤ) < d := by
    have hm : 0 < 3 * B ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 3 * B ^ 3 by omega) hk'.le
    dsimp [d]
    omega
  have hx : 0 < x := by dsimp [x]; linarith only [hbig]
  have hy : 0 < y := by
    dsimp [y]
    have : 0 < 6 * B ^ 2 * P * k := by positivity
    omega
  have hz : 0 < z := by
    have hm : 0 < 6 * B ^ 2 * Q := by positivity
    have := mul_le_mul_of_nonneg_right (show 1 ≤ 6 * B ^ 2 * Q by omega) hk'.le
    dsimp [z]
    omega
  refine ⟨d.toNat, x.toNat, y.toNat, z.toNat, by omega, by omega, by omega, by omega, ?_⟩
  have h : 6 * (t : ℤ) + (d.toNat : ℤ) ^ 3 =
      (x.toNat : ℤ) ^ 3 + (y.toNat : ℤ) ^ 3 + (z.toNat : ℤ) ^ 3 := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ d), Int.toNat_of_nonneg hx.le,
      Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg hz.le]
    exact cubic_identity t P Q B j k hsum he
  exact_mod_cast h

lemma pell_obstruction {n : ℕ} (hn : 1000 < n) (h6 : n%6 = 0)
    (bad : ¬ (∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3)) :
    ∀ P Q B : ℤ, 0 < B → B ≤ P → 0 < Q → 2*Q ≤ B →
      (P + (((n/6 : ℕ) : ℤ)-1)*B)^3 + (Q - ((n/6 : ℕ) : ℤ)*B)^3 = (n:ℤ)*B^3 →
      IsSquare (12*B^3*(4*(P^3+Q^3)-B^3)) := by
  intro P Q B hB hP hQ hq hsum
  by_contra hns
  apply bad
  have ht : 6 * (n/6) = n := by omega
  have ht' : 6 * ((n/6 : ℕ) : ℤ) = (n:ℤ) := by exact_mod_cast ht
  rw [← ht'] at hsum
  exact ht ▸ pell_of_nearby_sum (n/6) (by omega) P Q B hB hP hQ hq hsum hns 0

theorem main : H1 → H2 → OMA.R_oeis_a389852_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn hfree hn54 h8
    h234_0 h468_342 h750_186 h750_564 h798_702 h798_96 h666_126
    h666_324 h666_342 h1008_126 h1008_882 h1644_1350 h1758_552 h2142_414
    h2478_630 h2604_930 h2934_594 h2934_2340 h3438_1368 hlocal
  by_contra bad
  apply bad
  have h30_24 := avoid bad class_30_24
  have h210_168 := avoid bad class_210_168
  have h378_252 := avoid bad class_378_252
  have h420_0 := avoid bad class_420_0
  have h420_252 := avoid bad class_420_252
  have h630_558 := avoid bad class_630_558
  have h1050_462 := avoid bad class_1050_462
  have h7782_3846 := avoid bad class_7782_3846
  have ha := lattice_obstruction bad
  have hg : ∀ r : ℕ, r.Coprime 30 → 4*n+r^6 ≡ 625 [MOD 3000] →
      ¬ ((4*n)^3 + 7125*(4*n)^2 + 20671875*(4*n) ≡ 5822265625 [MOD r]) :=
    fun r hco hm hd => bad (gap_divisor hn hco hm hd)
  have hp := pell_obstruction hn (by omega) bad
  rcases remaining n hn54 h8 (avoid bad class_48_6) (avoid bad class_216_90) with hc|hc
  · exact h1 n hn hfree hc
      h234_0 h750_186 h750_564 h798_702 h798_96 h666_126 h666_324
      h666_342 h1758_552 h2142_414 h2478_630 h2934_594 h2934_2340 h3438_1368
      h30_24 h210_168 h378_252 h420_0 h420_252 h630_558 h1050_462
      h7782_3846 hlocal ha hg hp
  · exact h2 n hn hfree hc
      h234_0 h468_342 h750_186 h750_564 h798_702 h798_96 h666_126
      h666_324 h666_342 h1008_126 h1644_1350 h1758_552 h2142_414 h2478_630
      h2604_930 h2934_594 h2934_2340 h3438_1368 h30_24 h210_168 h378_252
      h630_558 h1050_462 h7782_3846 hlocal ha hg hp

end OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H1_R1
