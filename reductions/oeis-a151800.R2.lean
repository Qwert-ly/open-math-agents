import OMAStatements.S_oeis_a151800

-- Credit: @Qwert-ly
namespace OMA.R_oeis_a151800_R2
open OMA.S_oeis_a151800

/-- Firoozbakht's inequality in integer powers at primes from 17 onwards. -/
def H1 : Prop := ∀ p : ℕ, 17 ≤ p → p.Prime →
  let k := ((Finset.Icc 2 p).filter Nat.Prime).card
  a p ^ k < p ^ (k + 1)

/-- The classical Rosser–Schoenfeld lower bound on the prime count, in weak form. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n →
  (n : ℝ) ≤ (((Finset.Icc 2 n).filter Nat.Prime).card : ℝ) * Real.log n

lemma bridge {n q k : ℕ} (hn : 3 < n) (hk : 0 < k) (hq : q ^ k < n ^ (k+1))
    (he : ((k : ℝ) + 1) / k ≤ (n : ℝ) ^ (1 / (n : ℝ))) :
    (q : ℝ) < (n : ℝ) ^ ((n : ℝ) ^ (1 / (n : ℝ))) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have k0 : (0 : ℝ) < k := by positivity
  apply lt_of_lt_of_le _ (Real.rpow_le_rpow_of_exponent_le hn1.le he)
  by_contra! h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) h k
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ k0.ne',
    ← Nat.cast_succ, Real.rpow_natCast] at hpow
  exact (not_lt_of_ge hpow) (by exact_mod_cast hq)

lemma small {n q k : ℕ} (hn : 3 < n) (h : n < q) (hp : q.Prime) (hk : 0 < k)
    (h1 : q ^ k < n ^ (k+1)) (h2 : (k+1)^n ≤ n * k^n) :
    (a n : ℝ) < (n : ℝ) ^ ((n : ℝ) ^ (1 / (n : ℝ))) := by
  have ha : a n ≤ q := Nat.find_min' (Nat.exists_infinite_primes (n+1)) ⟨h,hp⟩
  apply bridge hn hk ((Nat.pow_le_pow_left ha k).trans_lt h1)
  have n0 : (0 : ℝ) < n := by positivity
  have k0 : (0 : ℝ) < k := by positivity
  by_contra! he
  have ht := pow_lt_pow_left₀ he (Real.rpow_nonneg (Nat.cast_nonneg n) _) (show n ≠ 0 by omega)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), div_mul_cancel₀ _ n0.ne', Real.rpow_one,
      div_pow, lt_div_iff₀ (pow_pos k0 n)] at ht
  exact (not_lt_of_ge (show ((k : ℝ)+1)^n ≤ n * (k : ℝ)^n by exact_mod_cast h2)) ht

lemma initial (n : ℕ) (hn : 3 < n) (hu : n < 17) :
    (a n : ℝ) < (n : ℝ) ^ ((n : ℝ) ^ (1 / (n : ℝ))) := by
  interval_cases n
  · exact small hn (q := 5) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact small hn (q := 7) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact small hn (q := 7) (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  all_goals first
    | exact small hn (q := 11) (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact small hn (q := 13) (k := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact small hn (q := 17) (k := 6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a151800.main := by
  intro hF hR n hn
  by_cases hu : n < 17
  · exact initial n hn hu
  let S := (Finset.Icc 2 n).filter Nat.Prime
  have hs : 17 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
  have hne : S.Nonempty := ⟨17, hs⟩
  let p := S.max' hne
  have hp : 17 ≤ p := Finset.le_max' S 17 hs
  obtain ⟨hm,hprime⟩ := Finset.mem_filter.mp (Finset.max'_mem S hne)
  have hpn : p ≤ n := (Finset.mem_Icc.mp hm).2
  have eq : (Finset.Icc 2 p).filter Nat.Prime = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx').1,
        (Finset.mem_Icc.mp hx').2.trans hpn⟩,hx''⟩
    · intro hx
      obtain ⟨hx',hx''⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx').1,
        Finset.le_max' S x hx⟩,hx''⟩
  have hap : p < a p ∧ (a p).Prime := Nat.find_spec (Nat.exists_infinite_primes (p+1))
  have han : n < a p := by
    by_contra! h
    have hmem : a p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h⟩,hap.2⟩
    exact (not_le_of_gt hap.1) (Finset.le_max' S _ hmem)
  have ha : a n ≤ a p := Nat.find_min' (Nat.exists_infinite_primes (n+1)) ⟨han,hap.2⟩
  have hf := hF p hp hprime
  rw [eq] at hf
  have hk : 0 < S.card := Finset.card_pos.mpr hne
  apply bridge hn hk ((Nat.pow_le_pow_left ha _).trans_lt (lt_of_lt_of_le hf (Nat.pow_le_pow_left hpn _)))
  have hr : (n : ℝ) ≤ (S.card : ℝ) * Real.log n := hR n (by omega)
  have hn0 : (0 : ℝ) < n := by positivity
  have hk0 : (0 : ℝ) < S.card := by positivity
  rw [Real.rpow_def_of_pos hn0]
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_div, div_self hk0.ne', add_comm, add_le_add_iff_right]
  field_simp
  nlinarith

end OMA.R_oeis_a151800_R2
