import OMAReductions.R_oeis_a389852_R1_H1_R1_H1_R1

-- Reduction oeis-a389852.R1.H1.R1.H1.R1.H2.R1 of step oeis-a389852.R1.H1.R1.H1.R1.H2
-- Credit: @Qwert-ly
-- Parent and initial exclusions by @AndreaCicca
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/146923
-- Earlier progressions and affine family by @Qwert-ly
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/312767
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/327532
-- Uses: #2927615 and #2930108 (quartic families on the H2 branch).

namespace OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1

/-- Residual class 132 modulo 360, with the applicable exclusions. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 360 = 132 →
    n % 420 ≠ 252 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 1758 ≠ 552 → n % 2478 ≠ 630 →
    n % 7782 ≠ 3846 → n % 44376 ≠ 16548 → n % 44376 ≠ 27828 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) →
    (∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2)) →
    (∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3)) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Residual class 276 modulo 360, with the applicable exclusions. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 360 = 276 →
    n % 750 ≠ 186 → n % 750 ≠ 156 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 1758 ≠ 552 → n % 2478 ≠ 630 →
    n % 7782 ≠ 3846 → n % 44376 ≠ 16548 → n % 44376 ≠ 27828 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) →
    (∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2)) →
    (∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3)) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- Residual class 348 modulo 360, with the applicable exclusions. -/
def H3 : Prop := ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 2 ≤ k → ¬ k ^ 3 ∣ n) → n % 360 = 348 →
    n % 210 ≠ 168 →
    n % 798 ≠ 702 → n % 798 ≠ 96 → n % 1758 ≠ 552 → n % 2478 ≠ 630 →
    n % 7782 ≠ 3846 → n % 44376 ≠ 16548 → n % 44376 ≠ 27828 →
    (∀ m : ℕ, 0 < m → ∃ d x y z : ℕ, 0 < d ∧ d ≤ m ∧ 0 < x ∧ x ≤ m ∧
      0 < y ∧ y ≤ m ∧ 0 < z ∧ z ≤ m ∧ n + d^3 ≡ x^3 + y^3 + z^3 [MOD m]) →
    (∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) →
    (∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2)) →
    (∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3)) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

/-- A variable multiple of two consecutive integers. The gap is the odd factor r. -/
lemma consecutive (k l : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      3 * (2 * (k + l + 1) + 1) * k * (k + 1) + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  let a := k + l + 1
  let w := a * (a + 1) + 3 * k * (k + 1)
  let z := 3 * w ^ 2 + 3 * a ^ 2 + 2 * a + 9 * k * (k + 1)
  refine ⟨z + 2 * a + 1, (a + k + 1) * (3 * w + 1), (l + 1) * (3 * w + 1),
    z, by positivity, by positivity, by positivity, ?_, ?_⟩
  · unfold z a
    positivity
  · unfold z w a
    ring

/-- A second family with the smaller base proportional to t − k.
Here k = i + 1, t = k + l + 1, and d − z = 4t. -/
lemma two_apart (i l : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2) + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  let k := i + 1
  let t := i + l + 2
  let b := 3 * (i + l)^2 + 12 * (i + l) + 10 + 9 * k^2
  let z := 6 * t^4 + (36 * i^2 + 72 * i + 29) * t^2 + (i + l)^2 +
    2 * (i + l) + 18 * k^2 * (3 * i^2 + 6 * i + 2) + 1
  refine ⟨z + 4 * t, 2 * (t + k) * b, 2 * (l + 1) * b, z, ?_, ?_, ?_, ?_, ?_⟩
  · unfold z
    positivity
  · unfold b t
    positivity
  · unfold b
    positivity
  · unfold z
    positivity
  · unfold z b t k
    ring

-- Here n = 12v, d - z = v and x + y = v(4563v² + 219040)/1849.
-- The two odd classes v = ±470 modulo 1849 clear the denominators.

lemma class_44376_16548 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      44376 * t + 16548 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨209289451927608 * t^4 + 312179723318736 * t^3 + 174621164529864 * t^2 + 43412032667305 * t + 4047232932352,
    62399955852 * t^3 + 69871953450 * t^2 + 26079755341 * t + 3244786946,
    62399955852 * t^3 + 69743307426 * t^2 + 25983810037 * t + 3226897287,
    209289451927608 * t^4 + 312179723318736 * t^3 + 174621164529864 * t^2 + 43412032663607 * t + 4047232930973,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_44376_27828 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      44376 * t + 27828 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨209289451927608 * t^4 + 524978084391696 * t^3 + 493818706139304 * t^2 + 206448934150345 * t + 32366093406102,
    62399955852 * t^3 + 117456560130 * t^2 + 73697062741 * t + 15413561176,
    62399955852 * t^3 + 117327914106 * t^2 + 73535715997 * t + 15362970797,
    209289451927608 * t^4 + 524978084391696 * t^3 + 493818706139304 * t^2 + 206448934146647 * t + 32366093403783,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

-- The following earlier families are included here so this file needs only the parent.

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

lemma class_420_252 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    420 * t + 252 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨48 * t ^ 3 + 168 * t ^ 2 + 191 * t + 73,
    12 * t ^ 2 + 37 * t + 22,
    36 * t ^ 2 + 83 * t + 45,
    48 * t ^ 3 + 168 * t ^ 2 + 191 * t + 66,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

lemma class_750_156 (t : ℕ) : ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    750 * t + 156 + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  refine ⟨12 * t ^ 3 + 36 * t ^ 2 + 41 * t + 5,
    6 * t ^ 2 + 7 * t + 1,
    6 * t ^ 2 + 17 * t + 6,
    12 * t ^ 3 + 36 * t ^ 2 + 41 * t + 4,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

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

lemma avoid {n m r : ℕ} (bad : ¬ (∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3))
    (family : ∀ t : ℕ, ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      m * t + r + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3) :
    n % m ≠ r := by
  intro h
  apply bad
  have hj : m * (n/m) + r = n := by rw [← h,add_comm,Nat.mod_add_div]
  exact hj ▸ family (n/m)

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

lemma first_lattice (n : ℕ) (hn : ¬ (∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3)) :
    ∀ t u v : ℤ, 0 < 4*t-10*u-5*v → 0 < 17*t-12*u →
      0 < 22*t-8*u-5*v → 0 < 25*t-12*u-4*v →
      (n:ℤ) ≠ 6*((328*u^2-120*u*v+125*v^2)*t-252*u^3-122*u^2*v-129*u*v^2-31*v^3) := by
  intro t u v hx hy hz hd he
  apply hn
  apply of_signed _ _ _ _ hx hy hz hd
  rw [he]
  ring

/-- The cases k = 1 and k = 4 of the consecutive product formula
remove 6 modulo 12 and 60 modulo 120, respectively. -/
lemma remaining (n : ℕ) (hn : 1000 < n) (h18 : n % 18 = 6) (h8 : n % 8 ≠ 0)
    (h30 : n % 30 ≠ 24)
    (hc : ∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1)) :
    n % 360 = 132 ∨ n % 360 = 276 ∨ n % 360 = 348 := by
  have h12 : n % 12 ≠ 6 := by
    intro h
    apply hc 1 (n / 12 - 2)
    omega
  have h120 : n % 120 ≠ 60 := by
    intro h
    apply hc 4 (n / 120 - 5)
    omega
  have h72 : n % 72 = 60 := by
    have hm : n / 18 % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases hq : n / 18 % 4 <;> omega
  have hm : n / 72 % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases hq : n / 72 % 5 <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a389852_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn free h18 h8 h186 _ h702 h96 _ h552 h630 _ hlocal
  by_contra bad
  have hc : ∀ k l : ℕ, n ≠ 3 * (2 * (k + l + 1) + 1) * k * (k + 1) := by
    intro k l he
    apply bad
    rw [he]
    exact consecutive k l
  have ht : ∀ i l : ℕ, n ≠ 12 * (2 * i + 1) * (2 * i + 3) * (i + l + 2) := by
    intro i l he
    apply bad
    rw [he]
    exact two_apart i l
  have ha := first_lattice n bad
  have h3846 := avoid bad class_7782_3846
  have h16548 := avoid bad class_44376_16548
  have h27828 := avoid bad class_44376_27828
  apply bad
  rcases remaining n hn h18 h8 (avoid bad class_30_24) hc with h|h|h
  · exact h1 n hn free h (avoid bad class_420_252)
      h702 h96 h552 h630 h3846 h16548 h27828 hlocal hc ht ha
  · exact h2 n hn free h h186 (avoid bad class_750_156)
      h702 h96 h552 h630 h3846 h16548 h27828 hlocal hc ht ha
  · exact h3 n hn free h (avoid bad class_210_168)
      h702 h96 h552 h630 h3846 h16548 h27828 hlocal hc ht ha

end OMA.R_oeis_a389852_R1_H1_R1_H1_R1_H2_R1
