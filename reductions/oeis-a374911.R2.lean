import OMAStatements.S_oeis_a374911

-- Reduction oeis-a374911.R2 of A374911: a(n) = a(2^n mod n) + a(3^n mod n), with a(0) = 1.
-- Credit: @Qwert-ly

/- Separate the construction of primitive affine progressions from prime production.
Only primes at most d+2 have to be tested for simultaneous local obstructions.
H2 is Dickson's conjecture for positive affine forms, still open.
The forms indexed by 0,...,d give the successive P's, and d+1 gives Q.
-/
namespace OMA.R_oeis_a374911_R2
open OMA.S_oeis_a374911

/-- Local certificates for the three terminal multipliers. No simultaneous primes required. -/
def H1 : Prop := ∀ d t c : ℕ, (t = 4 ∧ c = 1) ∨ (t = 5 ∧ c = 4) ∨ (t = 6 ∧ c = 3) →
  ∃ m A B : ℕ → ℕ,
    (∀ i < d + 2, 0 < A i ∧ Nat.Coprime (A i) (B i)) ∧
    (∀ p : ℕ, p.Prime → p ≤ d + 2 → ∃ x : ℕ, ∀ i < d + 2, ¬ p ∣ A i * x + B i) ∧
    ∀ x : ℕ, let P := fun i => A i * x + B i
             (∀ j ≤ d, (m j).Prime ∧ m j % 24 = 17 ∧ 3 ^ m j < P j ∧
               P j % (m j - 1) = (m j - 1) / 2 + 1) ∧
             (∀ j < d, (2 * P j + 6) % m j = 0 ∧ 3 ^ m j + 2 * P j = m (j+1) * P (j+1)) ∧
             (t * P d + 6) % m d = 0 ∧ 3 ^ m d + t * P d = c * P (d+1)

def H2 : Prop := ∀ (k : ℕ) (A B : ℕ → ℕ), (∀ i < k, 0 < A i) →
  (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ i < k, ¬ p ∣ A i * x + B i) →
  ∃ x : ℕ, ∀ i < k, (A i * x + B i).Prime

/-- Each primitive form rules out at most one residue, including when its slope vanishes. -/
theorem avoid {k p : ℕ} {A B : ℕ → ℕ} (hp : p.Prime) (hk : k < p)
    (h : ∀ i < k, 0 < A i ∧ Nat.Coprime (A i) (B i)) :
    ∃ x : ℕ, ∀ i < k, ¬ p ∣ A i * x + B i := by
  letI : Fact p.Prime := ⟨hp⟩
  let r := fun i => -(B i : ZMod p) / (A i : ZMod p)
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ (Finset.range k).image r := by
    by_contra! hall
    have e : (Finset.range k).image r = Finset.univ := Finset.eq_univ_of_forall hall
    have hc := Finset.card_image_le (s := Finset.range k) (f := r)
    rw [e, Finset.card_univ, ZMod.card, Finset.card_range] at hc
    omega
  refine ⟨z.val, fun i hi hd => ?_⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).2 hd
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at he
  by_cases ha : (A i : ZMod p) = 0
  · rw [ha, zero_mul, zero_add] at he
    have H := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ p).1 ha) ((ZMod.natCast_eq_zero_iff _ p).1 he)
    rw [(h i hi).2.gcd_eq_one] at H
    exact hp.not_dvd_one H
  apply hz
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  exact (div_eq_iff ha).2 (by linear_combination -he)

theorem produce (localCert : H1) (dickson : H2) (d t c : ℕ)
    (ht : (t = 4 ∧ c = 1) ∨ (t = 5 ∧ c = 4) ∨ (t = 6 ∧ c = 3)) :
    ∃ m P : ℕ → ℕ, ∃ Q : ℕ,
  (∀ j ≤ d, (m j).Prime ∧ m j % 24 = 17 ∧ (P j).Prime ∧ 3 ^ m j < P j ∧
    P j % (m j - 1) = (m j - 1) / 2 + 1) ∧
  (∀ j < d, (2 * P j + 6) % m j = 0 ∧ 3 ^ m j + 2 * P j = m (j + 1) * P (j + 1)) ∧
  (t * P d + 6) % m d = 0 ∧ Q.Prime ∧ 3 ^ m d + t * P d = c * Q := by
  obtain ⟨m,A,B,h,small,chainData⟩ := localCert d t c ht
  obtain ⟨x,hx⟩ := dickson (d+2) A B (fun i hi => (h i hi).1) (by
    intro p hp
    by_cases hle : p ≤ d + 2
    · exact small p hp hle
    · exact avoid hp (by omega) h)
  obtain ⟨hn,hc,he,hq⟩ := chainData x
  refine ⟨m,fun i => A i * x + B i,_,?_,hc,he,hx (d+1) (by omega),hq⟩
  intro i hi
  obtain ⟨hm,hr,hl,hp⟩ := hn i hi
  exact ⟨hm,hr,hx i (by omega),hl,hp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8723665fb356d029dd6d697d77f11204caf5a46/reductions/oeis-a374911.R1.H2.R1.lean
-- Chain evaluation by @nunukim, adapted to the affine certificates above.
theorem a0 : a 0 = 1 := by rw [a.eq_def]; simp

theorem st {n x y u v : ℕ} (hn : n ≠ 0) (h2 : 2 ^ n % n = x) (h3 : 3 ^ n % n = y)
    (hx : a x = u) (hy : a y = v) : a n = u + v := by
  rw [a.eq_def, dif_neg hn, h2, h3, hx, hy]

theorem a1 : a 1 = 2 := st (x := 0) (y := 0) (by decide) (by decide) (by decide) a0 a0

theorem p3 (k : ℕ) : ∃ c, 3 ^ 2 ^ k = 1 + 2 ^ (k + 1) * c := by
  induction k with
  | zero => exact ⟨1, by norm_num⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + 2 ^ k * c ^ 2, by rw [pow_succ 2 k, pow_mul, hc]; ring⟩

/-- `a (2 ^ k) = 3` for `k ≥ 1`. -/
theorem ap {k : ℕ} (hk : k ≠ 0) : a (2 ^ k) = 3 := by
  have h1 : 1 < 2 ^ k := Nat.one_lt_two_pow hk
  obtain ⟨c, hc⟩ := p3 k
  refine st (x := 0) (y := 1) (by omega)
    (Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 Nat.lt_two_pow_self.le)) ?_ a0 a1
  rw [hc, pow_succ, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]

/-- Fermat: `x ^ p ≡ x` modulo a prime `p`. -/
theorem fer {p : ℕ} (hp : p.Prime) (x : ℕ) : x ^ p ≡ x [MOD p] := by
  have := Fact.mk hp
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact ZMod.pow_card _)

/-- Both residues of a product of two coprime numbers, from the residues modulo the factors. -/
theorem crt {m P X y : ℕ} (hc : m.Coprime P) (hm : X ≡ y [MOD m]) (hP : X ≡ y [MOD P])
    (hy : y < m * P) : X % (m * P) = y :=
  Eq.trans ((Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hm, hP⟩) (Nat.mod_eq_of_lt hy)

theorem ns3 : ¬ IsSquare (2 : ZMod 3) := by decide

theorem node {m P t : ℕ} (hm : m.Prime) (h24 : m % 24 = 17) (hP : P.Prime) (hl : 3 ^ m < P)
    (hr : P % (m - 1) = (m - 1) / 2 + 1) (ht : (t * P + 6) % m = 0) (t6 : t ≤ 6) :
    a (m * P) = 3 + a (3 ^ m + t * P) := by
  have := Fact.mk hm
  have m17 : 17 ≤ m := by omega
  have mP : m < P := (Nat.lt_pow_self (by norm_num : 1 < 3)).trans hl
  have hc : m.Coprime P := (Nat.coprime_primes hm hP).2 (by omega)
  have two : (2 : ZMod m) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 m).1 (by exact_mod_cast h))
    omega
  have three : (3 : ZMod m) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 m).1 (by exact_mod_cast h))
    omega
  have e2 : (2 : ZMod m) ^ (m / 2) = 1 :=
    (ZMod.euler_criterion m two).1 ((ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inl (by omega)))
  have e3 : (3 : ZMod m) ^ (m / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one m three with h | h
    · exfalso
      have sq : IsSquare ((3 : ℕ) : ZMod m) := by
        simpa using (ZMod.euler_criterion m three).2 h
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have s3 := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := m) (q := 3) (by omega)
        (by decide)).1 sq
      have e : ((m : ℕ) : ZMod 3) = 2 := by
        rw [← ZMod.natCast_mod m 3, show m % 3 = 2 by omega]; rfl
      rw [e] at s3
      exact ns3 s3
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, P = (m - 1) * k + m / 2 + 1 :=
    ⟨P / (m - 1), by have := Nat.div_add_mod P (m - 1); omega⟩
  have ex (x : ZMod m) (hx : x ≠ 0) : x ^ (m * P) = x ^ (m / 2) * x := by
    rw [pow_mul, ZMod.pow_card, hk, pow_succ, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx,
      one_pow, one_mul]
  have tp : ((t * P : ℕ) : ZMod m) = -6 := by
    have := (ZMod.natCast_eq_zero_iff (t * P + 6) m).2 (Nat.dvd_of_mod_eq_zero ht)
    push_cast at this ⊢
    linear_combination this
  have y2 : 2 ^ (m * P) % (m * P) = 2 ^ m := by
    refine crt hc ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) ?_ ?_
    · push_cast
      rw [ex 2 two, e2, one_mul, ZMod.pow_card]
    · rw [mul_comm, pow_mul]
      exact (fer hP 2).pow m
    · have := Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) m
      have := Nat.le_mul_of_pos_left P hm.pos
      omega
  have y3 : 3 ^ (m * P) % (m * P) = 3 ^ m + t * P := by
    refine crt hc ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) ?_ ?_
    · rw [Nat.cast_add, tp]
      push_cast
      rw [ex 3 three, e3, ZMod.pow_card]
      ring
    · rw [mul_comm m P, pow_mul]
      exact ((fer hP 3).pow m).trans (by simp [Nat.ModEq])
    · have := Nat.mul_le_mul_right P t6
      have := Nat.mul_le_mul_right P (by omega : 7 ≤ m)
      omega
  rw [st (Nat.mul_ne_zero hm.ne_zero hP.ne_zero) y2 y3 (ap hm.ne_zero) rfl]

theorem a2 : a 2 = 3 := ap (k := 1) (by decide)
theorem a3 : a 3 = 4 := st (x := 2) (y := 0) (by decide) (by decide) (by decide) a2 a0
theorem a4 : a 4 = 3 := ap (k := 2) (by decide)
theorem a8 : a 8 = 3 := ap (k := 3) (by decide)
theorem a9 : a 9 = 4 := st (x := 8) (y := 0) (by decide) (by decide) (by decide) a8 a0
theorem a16 : a 16 = 3 := ap (k := 4) (by decide)
theorem a26 : a 26 = 7 := st (x := 4) (y := 9) (by decide) (by decide) (by decide) a4 a9
theorem a27 : a 27 = 8 := st (x := 26) (y := 0) (by decide) (by decide) (by decide) a26 a0
theorem a80 : a 80 = 5 := st (x := 16) (y := 1) (by decide) (by decide) (by decide) a16 a1
theorem a81 : a 81 = 6 := st (x := 80) (y := 0) (by decide) (by decide) (by decide) a80 a0

/-- `a Q = 7` for a prime `Q > 3`. -/
theorem aQ {Q : ℕ} (hQ : Q.Prime) (h : 3 < Q) : a Q = 7 :=
  st hQ.ne_zero (Eq.trans (fer hQ 2) (Nat.mod_eq_of_lt (by omega)))
    (Eq.trans (fer hQ 3) (Nat.mod_eq_of_lt h)) a2 a3

/-- `a (4 * Q) = 9` for a prime `Q > 81`. -/
theorem a4Q {Q : ℕ} (hQ : Q.Prime) (h : 81 < Q) : a (4 * Q) = 9 := by
  have hc : Nat.Coprime 4 Q :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hQ).2 (by omega))
  refine st (by omega) (crt hc ?_ ?_ (by omega)) (crt hc ?_ ?_ (by omega)) a16 a81
  · exact (Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (by omega : 2 ≤ 4 * Q))).trans (by decide)
  · rw [mul_comm, pow_mul]
    exact (fer hQ 2).pow 4
  · rw [pow_mul]
    exact ((show 3 ^ 4 ≡ 1 [MOD 4] by decide).pow Q).trans (by simp [Nat.ModEq])
  · rw [mul_comm, pow_mul]
    exact (fer hQ 3).pow 4

/-- `a (3 * Q) = 11` for a prime `Q > 27`. -/
theorem a3Q {Q : ℕ} (hQ : Q.Prime) (h : 27 < Q) : a (3 * Q) = 11 := by
  have hc : Nat.Coprime 3 Q := (Nat.coprime_primes Nat.prime_three hQ).2 (by omega)
  obtain ⟨j, hj⟩ := hQ.odd_of_ne_two (by omega)
  refine st (by omega) (crt hc ?_ ?_ (by omega)) (crt hc ?_ ?_ (by omega)) a8 a27
  · rw [pow_mul, hj, pow_succ, pow_mul]
    exact (((show (2 ^ 3) ^ 2 ≡ 1 [MOD 3] by decide).pow j).mul_right (2 ^ 3)).trans (by simp [Nat.ModEq])
  · rw [mul_comm, pow_mul]
    exact (fer hQ 2).pow 3
  · exact (Nat.modEq_zero_iff_dvd.2 (dvd_pow_self 3 (by omega))).trans (by decide)
  · rw [mul_comm, pow_mul]
    exact (fer hQ 3).pow 3

/-- Every level of a chain adds 3 to the value at its last level. -/
theorem chain {d b : ℕ} {m P : ℕ → ℕ}
    (hn : ∀ j ≤ d, (m j).Prime ∧ m j % 24 = 17 ∧ (P j).Prime ∧ 3 ^ m j < P j ∧
      P j % (m j - 1) = (m j - 1) / 2 + 1)
    (hc : ∀ j < d, (2 * P j + 6) % m j = 0 ∧ 3 ^ m j + 2 * P j = m (j + 1) * P (j + 1))
    (hb : a (m d * P d) = b) : ∀ i ≤ d, a (m (d - i) * P (d - i)) = b + 3 * i := by
  intro i
  induction i with
  | zero => exact fun _ => hb
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hn (d - (i + 1)) (by omega)
    obtain ⟨h6, h7⟩ := hc (d - (i + 1)) (by omega)
    rw [node h1 h2 h3 h4 h5 h6 (by norm_num), h7, show d - (i + 1) + 1 = d - i by omega,
      ih (by omega)]
    omega

/-- The value at the top of a chain. -/
theorem top {d b v : ℕ} {m P : ℕ → ℕ}
    (hn : ∀ j ≤ d, (m j).Prime ∧ m j % 24 = 17 ∧ (P j).Prime ∧ 3 ^ m j < P j ∧
      P j % (m j - 1) = (m j - 1) / 2 + 1)
    (hc : ∀ j < d, (2 * P j + 6) % m j = 0 ∧ 3 ^ m j + 2 * P j = m (j + 1) * P (j + 1))
    (hv : v = b + 3 * d) (hb : a (m d * P d) = b) : ∃ n, a n = v :=
  ⟨m (d - d) * P (d - d), (chain hn hc hb d le_rfl).trans hv.symm⟩

/-- Under the three hypotheses every integer from 12 on is a value. -/
theorem big (h1 : H1) (h2 : H2) (v : ℕ) (hv : 12 ≤ v) : ∃ n, a n = v := by
  have m17 {m : ℕ} (h : m % 24 = 17) : 3 ^ 17 ≤ 3 ^ m :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : v % 3 = 1 ∨ v % 3 = 0 ∨ v % 3 = 2 := by omega
  rcases key with k | k | k
  · obtain ⟨m, P, Q, hn, hc, ht, hQ, hz⟩ := produce h1 h2 ((v - 10) / 3) 4 1 (by decide)
    rw [one_mul] at hz
    obtain ⟨g1, g2, g3, g4, g5⟩ := hn ((v - 10) / 3) le_rfl
    have := m17 g2
    refine top hn hc (b := 10) (by omega) ?_
    rw [node g1 g2 g3 g4 g5 ht (by norm_num), hz, aQ hQ (by omega)]
  · obtain ⟨m, P, Q, hn, hc, ht, hQ, hz⟩ := produce h1 h2 ((v - 12) / 3) 5 4 (by decide)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hn ((v - 12) / 3) le_rfl
    have := m17 g2
    refine top hn hc (b := 12) (by omega) ?_
    rw [node g1 g2 g3 g4 g5 ht (by norm_num), hz, a4Q hQ (by omega)]
  · obtain ⟨m, P, Q, hn, hc, ht, hQ, hz⟩ := produce h1 h2 ((v - 14) / 3) 6 3 (by decide)
    obtain ⟨g1, g2, g3, g4, g5⟩ := hn ((v - 14) / 3) le_rfl
    have := m17 g2
    refine top hn hc (b := 14) (by omega) ?_
    rw [node g1 g2 g3 g4 g5 ht (by norm_num), hz, a3Q hQ (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374911.main := by
  intro h1 h2 v hv
  by_cases h : 12 ≤ v
  · exact big h1 h2 v h
  have a5 := aQ (Q := 5) (by decide) (by decide)
  have a6 : a 6 = 7 := st (by decide) (by decide) (by decide) a4 a3
  have a15 : a 15 = 10 := st (by decide) (by decide) (by decide) a8 (show a 12 = 7 from
    st (by decide) (by decide) (by decide) a4 a9)
  interval_cases v
  · exact ⟨0,a0⟩
  · exact ⟨1,a1⟩
  · exact ⟨2,a2⟩
  · exact ⟨3,a3⟩
  · exact ⟨80,a80⟩
  · exact ⟨81,a81⟩
  · exact ⟨5,a5⟩
  · exact ⟨27,a27⟩
  · exact ⟨4*83,a4Q (by decide) (by decide)⟩
  · exact ⟨15,a15⟩
  · exact ⟨3*29,a3Q (by decide) (by decide)⟩

end OMA.R_oeis_a374911_R2
