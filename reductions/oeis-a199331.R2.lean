import OMAStatements.S_oeis_a199331

-- Credit: @Qwert-ly
namespace OMA.R_oeis_a199331_R2
open OMA.S_oeis_a199331

/-- Binary Goldbach. -/
def H1 : Prop := ∀ m : ℕ, 4 ≤ m → 2 ∣ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- The residual even class, with fixed weights 3 and 5. -/
def H2 : Prop := ∀ n : ℕ, 34 ≤ n → n % 4 = 2 → ¬ 3 ∣ n → ¬ 5 ∣ n →
  n ≠ 38 → n ≠ 62 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p + 5*q = n

/-- Odd inputs use the least odd prime not dividing the input. -/
def H3 : Prop := ∀ n r : ℕ, 34 ≤ n → n % 2 = 1 → n ≠ 105 →
  r.Prime → 3 ≤ r → ¬ r ∣ n → (∀ s : ℕ, s.Prime → 3 ≤ s → s < r → s ∣ n) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*p + r*q = n

lemma weighted {n r s p q : ℕ} (hr : r.Prime) (hs : s.Prime) (hp : p.Prime)
    (hq : q.Prime) (e : r*p + s*q = n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a+b = n :=
  ⟨_,_,⟨r,p,hr,hp,rfl⟩,⟨s,q,hs,hq,rfl⟩,e⟩

lemma scaled (g : H1) {n r : ℕ} (hr : r.Prime) (h : 4*r ≤ n) (hd : 2*r ∣ n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a+b = n := by
  obtain ⟨k,rfl⟩ := hd
  have eq : 2*r*k = (2*k)*r := by ring
  rw [eq] at h
  obtain ⟨p,q,hp,hq,e⟩ := g (2*k) (le_of_mul_le_mul_right h hr.pos) (dvd_mul_right _ _)
  exact weighted hr hr hp hq (by rw [← mul_add, e]; ring)

lemma large (g : H1) (u : H2) (v : H3) (n : ℕ) (hn : 34 ≤ n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a+b = n := by
  by_cases h : n = 38
  · subst n; exact weighted (r:=2) (s:=2) (p:=2) (q:=17) (by decide) (by decide) (by decide) (by decide) rfl
  by_cases j : n = 62
  · subst n; exact weighted (r:=2) (s:=2) (p:=2) (q:=29) (by decide) (by decide) (by decide) (by decide) rfl
  by_cases l : n = 105
  · subst n; exact weighted (r:=5) (s:=5) (p:=2) (q:=19) (by decide) (by decide) (by decide) (by decide) rfl
  by_cases ev : 2 ∣ n
  · by_cases a : 4 ∣ n
    · exact scaled g Nat.prime_two (by omega) a
    by_cases b : 3 ∣ n
    · exact scaled g Nat.prime_three (by omega) (by norm_num; omega)
    by_cases c : 5 ∣ n
    · exact scaled g (r:=5) (by decide) (by omega) (by norm_num; omega)
    obtain ⟨p,q,hp,hq,e⟩ := u n hn (by omega) b c h j
    exact weighted Nat.prime_three (by decide : Nat.Prime 5) hp hq e
  have ex : ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ ¬ r ∣ n := by
    obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨r,hp,by omega,fun hd => by have := Nat.le_of_dvd (by omega : 0 < n) hd; omega⟩
  obtain ⟨hr,hl,hd⟩ := Nat.find_spec ex
  obtain ⟨p,q,hp,hq,e⟩ := v n (Nat.find ex) hn (by omega) l hr hl hd (by
    intro s hs h3 hlt
    by_contra hnd
    exact (Nat.find_min ex hlt) ⟨hs,h3,hnd⟩)
  exact weighted Nat.prime_two hr hp hq e

-- Finite list method adapted from the accepted finite step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8723665fb356d029dd6d697d77f11204caf5a46/proofs/oeis-a199331.R1.H1.lean
lemma small (n : ℕ) (hn : 1 ≤ n) (hu : n < 34) :
    ((¬ ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ a+b = n) ↔
      n ∈ ({1,2,3,4,5,6,7,9,11,17,22,33} : Finset ℕ)) := by
  let P : List ℕ := [2,3,5,7,11,13]
  let L : List ℕ := [4,6,9,10,14,15,21,22,25,26,33]
  have pm (p : ℕ) (hp : p.Prime) (h : p < 17) : p ∈ P := by
    interval_cases p <;> first | decide | (exfalso; revert hp; norm_num)
  have f : ∀ p ∈ P, ∀ q ∈ P, p*q < 34 → p*q ∈ L := by decide +kernel
  have b : ∀ a ∈ L, ∃ p ∈ P, ∃ q ∈ P, p*q = a := by decide +kernel
  have pr : ∀ p ∈ P, Nat.Prime p := by decide +kernel
  have mem (a : ℕ) (ha : a < 34) : IsSemiprime a ↔ a ∈ L := by
    constructor
    · rintro ⟨p,q,hp,hq,rfl⟩
      have := hp.two_le
      have := hq.two_le
      exact f p (pm p hp (by nlinarith)) q (pm q hq (by nlinarith)) ha
    · intro h
      obtain ⟨p,hp,q,hq,e⟩ := b a h
      exact ⟨p,q,pr p hp,pr q hq,e⟩
  have chk : ∀ m < 34, 1 ≤ m → ((¬ ∃ a ∈ L, ∃ b ∈ L, a+b = m) ↔
      m ∈ ({1,2,3,4,5,6,7,9,11,17,22,33} : Finset ℕ)) := by decide +kernel
  rw [← chk n hu hn]
  apply not_congr
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    exact ⟨a,(mem a (by omega)).mp ha,b,(mem b (by omega)).mp hb,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨a,b,(mem a (by omega)).mpr ha,(mem b (by omega)).mpr hb,e⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a199331.main := by
  intro g u v n hn
  by_cases h : n < 34
  · exact small n hn h
  have e := large g u v n (by omega)
  constructor
  · exact fun bad => (bad e).elim
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega

end OMA.R_oeis_a199331_R2
