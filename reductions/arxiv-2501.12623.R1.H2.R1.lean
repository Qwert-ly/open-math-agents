import OMAReductions.R_arxiv_2501_12623_R1

/-
Credit: @Qwert-ly

Reduction of the higher dimensional zeta bound of Wan and Zhang, Theorem 1.1.2.
H1 concerns rationality alone for the nonvanishing locus of one polynomial.
H2 bounds the size of an already existing reduced spectrum of a toric Cayley sum.
The two statements are independent of the auxiliary definitions below.

We sum first over the nonzero multiplier coordinates of the Cayley polynomial.
For one multiplier, orthogonality gives q^e - 1 when the equation holds and -1
otherwise. All sums used below are thus rational. Section 5.5 of arXiv:2501.12623
motivates the stratification by coordinate support. The proof uses a finite
binomial estimate on the lattice counts in place of an integral.
-/

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

private def latticeCount (a b d t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (t + 1), (k + b - 1).choose (b - 1) * (d * k + a).choose a

private theorem scaled_choose_le (d k a : ℕ) (hd : 0 < d) :
    (d * k + a).choose a ≤ d ^ a * (k + a).choose a := by
  induction a with
  | zero => simp
  | succ a ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    rw [Nat.add_succ (d * k) a, Nat.add_succ k a, ← Nat.add_one_mul_choose_eq,
      Nat.mul_assoc, ← Nat.add_one_mul_choose_eq]
    calc
      _ ≤ (d * (k + a + 1)) * (d ^ a * (k + a).choose a) := by
        exact Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [pow_succ]; ring

private theorem lattice_le (a b d t : ℕ) (hb : 0 < b) (hd : 0 < d) :
    latticeCount a b d t ≤
      (d ^ a * (a + b - 1).choose (b - 1)) * (t + (a + b)).choose (a + b) := by
  let m := a + b - 1
  have hm : m + 1 = a + b := by dsimp [m]; omega
  have hs : ∑ k ∈ Finset.range (t + 1), (k + m).choose m =
      (t + (a + b)).choose (a + b) := by
    rw [Nat.sum_range_add_choose, Nat.add_assoc, hm]
  rw [← hs, Finset.mul_sum]
  unfold latticeCount
  refine Finset.sum_le_sum fun k _ => ?_
  have h : (k + m).choose m * m.choose (b - 1) =
      (k + m).choose (b - 1) * (k + a).choose a := by
    rw [Nat.choose_mul (show b - 1 ≤ m by omega),
      show k + m - (b - 1) = k + a by omega, show m - (b - 1) = a by omega]
  calc
    _ ≤ (k + m).choose (b - 1) * (d ^ a * (k + a).choose a) :=
      Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (scaled_choose_le d k a hd)
    _ = d ^ a * ((k + m).choose (b - 1) * (k + a).choose a) := by ring
    _ = (d ^ a * m.choose (b - 1)) * (k + m).choose m := by rw [← h]; ring

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

noncomputable section

private abbrev K := AlgebraicClosure ℚ

private def factors (A : Multiset K) : Polynomial K :=
  (A.map (fun a => 1 - Polynomial.C a * Polynomial.X)).prod

private def powers (A : Multiset K) (m : ℕ) : K :=
  (A.map (fun a => a ^ (m + 1))).sum

private lemma factors_cons (a : K) (A : Multiset K) :
    factors (a ::ₘ A) = (1 - Polynomial.C a * Polynomial.X) * factors A := by
  simp [factors]

private lemma factors_zero (A : Multiset K) : (factors A).coeff 0 = 1 := by
  induction A using Multiset.induction_on with
  | empty => simp [factors]
  | @cons a A ih =>
    rw [Polynomial.coeff_zero_eq_eval_zero] at ih
    rw [factors_cons, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, ih]
    simp

private lemma factors_degree (A : Multiset K) : (factors A).natDegree ≤ A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [factors]
  | @cons a A ih =>
    rw [factors_cons, Multiset.card_cons, add_comm A.card]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ih)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, max_le_iff, zero_le, true_and]
    exact (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)

private lemma linear_log (a : K) :
    -((1 - Polynomial.C a * Polynomial.X).derivative : PowerSeries K) =
      ((1 - Polynomial.C a * Polynomial.X : Polynomial K) : PowerSeries K) *
        PowerSeries.mk fun m : ℕ => a ^ (m + 1) := by
  have hderiv : (1 - Polynomial.C a * Polynomial.X).derivative = -Polynomial.C a := by
    simp
  rw [hderiv, Polynomial.coe_neg, neg_neg, Polynomial.coe_C, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C]
  cases n with
  | zero =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
    simp
  | succ k =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [pow_succ']

private lemma factors_log (A : Multiset K) :
    -((factors A).derivative : PowerSeries K) =
      (factors A : PowerSeries K) * PowerSeries.mk (powers A) := by
  induction A using Multiset.induction_on with
  | empty =>
    have h : PowerSeries.mk (powers 0) = 0 := by
      ext m
      simp [powers]
    simp [h, factors]
  | @cons a A ih =>
    have h : PowerSeries.mk (powers (a ::ₘ A)) =
        (PowerSeries.mk fun m => a ^ (m + 1)) + PowerSeries.mk (powers A) := by
      ext m
      simp [powers]
    rw [h, factors_cons, Polynomial.derivative_mul, Polynomial.coe_add,
      Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      neg_add, ← neg_mul, ← mul_neg, linear_log, ih]
    ring

private lemma factors_map (A : Multiset K) (σ : K ≃ₐ[ℚ] K) :
    (factors A).map σ.toRingEquiv.toRingHom = factors (A.map σ) := by
  induction A using Multiset.induction_on with
  | empty => simp [factors]
  | @cons a A ih =>
    rw [factors_cons, Multiset.map_cons, factors_cons, Polynomial.map_mul, ih]
    simp

end

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

private def Rep (s : ℕ → ℚ) (b : ℕ) : Prop :=
  ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
    P.natDegree + Q.natDegree ≤ b ∧
    (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
      (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
        (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * PowerSeries.mk s

private lemma Rep.add {s t : ℕ → ℚ} {b c : ℕ} (h : Rep s b) (k : Rep t c) :
    Rep (fun m => s m + t m) (b + c) := by
  obtain ⟨P, Q, hP, hQ, hb, hs⟩ := h
  obtain ⟨R, S, hR, hS, hc, ht⟩ := k
  refine ⟨P * R, Q * S, by simp [Polynomial.mul_coeff_zero, hP, hR],
    by simp [Polynomial.mul_coeff_zero, hQ, hS], ?_, ?_⟩
  · refine (Nat.add_le_add Polynomial.natDegree_mul_le
      Polynomial.natDegree_mul_le).trans ?_
    rw [add_add_add_comm]
    exact Nat.add_le_add hb hc
  · have he : PowerSeries.mk (fun m => s m + t m) = PowerSeries.mk s + PowerSeries.mk t := by
      ext m
      simp
    rw [he]
    simp only [Polynomial.derivative_mul, Polynomial.coe_add, Polynomial.coe_mul]
    linear_combination (R : PowerSeries ℚ) * (S : PowerSeries ℚ) * hs +
      (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * ht

private lemma Rep.sum {ι : Type} [Fintype ι] (s : ι → ℕ → ℚ) (b : ι → ℕ)
    (h : ∀ i, Rep (s i) (b i)) : Rep (fun m => ∑ i, s i m) (∑ i, b i) := by
  classical
  suffices ∀ u : Finset ι, Rep (fun m => ∑ i ∈ u, s i m) (∑ i ∈ u, b i) from this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, by simp, by simp, by simp, ?_⟩
    ext m
    simp
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma Rep.reduce {s : ℕ → ℚ} {b : ℕ} (h : Rep s b) :
    ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
      P.natDegree + Q.natDegree ≤ b ∧
      (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
        (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
          (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * PowerSeries.mk s := by
  obtain ⟨P, Q, hP, hQ, hb, hs⟩ := h
  have hPn : P ≠ 0 := by intro he; simp [he] at hP
  have hQn : Q ≠ 0 := by intro he; simp [he] at hQ
  obtain ⟨A, B, D, hcop, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors P hPn Q
  rw [Polynomial.mul_coeff_zero] at hP hQ
  have hD : D.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hP
  have hU : IsUnit (Polynomial.C (D.coeff 0)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hD)
  refine ⟨Polynomial.C (D.coeff 0) * A, Polynomial.C (D.coeff 0) * B,
    by simpa only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero] using hP,
    by simpa only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero] using hQ,
    (isCoprime_mul_unit_left hU _ _).mpr hcop.isCoprime, ?_, ?_⟩
  · exact (Nat.add_le_add
      ((Polynomial.natDegree_C_mul_le _ A).trans
        (Polynomial.natDegree_le_of_dvd (dvd_mul_left A D) hPn))
      ((Polynomial.natDegree_C_mul_le _ B).trans
        (Polynomial.natDegree_le_of_dvd (dvd_mul_left B D) hQn))).trans hb
  · have hDs : (D : PowerSeries ℚ) ≠ 0 :=
      mt Polynomial.coe_eq_zero_iff.mp (left_ne_zero_of_mul hPn)
    apply mul_left_cancel₀ (pow_ne_zero 2 hDs)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.coe_add,
      Polynomial.coe_mul, zero_mul, zero_add] at hs ⊢
    linear_combination ((Polynomial.C (D.coeff 0) : Polynomial ℚ) : PowerSeries ℚ) ^ 2 * hs

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

noncomputable section

private def Presents (s : ℕ → ℚ) (A B : Multiset K) : Prop :=
  0 ∉ A ∧ 0 ∉ B ∧ ∀ m, algebraMap ℚ K (s m) = powers A m - powers B m

private def Spectral (s : ℕ → ℚ) : Prop := ∃ A B, Presents s A B

private lemma powers_add (A B : Multiset K) (m : ℕ) :
    powers (A + B) m = powers A m + powers B m := by
  simp [powers]

private lemma Spectral.reduce {s : ℕ → ℚ} (h : Spectral s) :
    ∃ A B, Presents s A B ∧ Disjoint A B := by
  classical
  obtain ⟨A, B, ha, hb, he⟩ := h
  refine ⟨A - B, B - A, ⟨fun h => ha (Multiset.mem_of_le (Multiset.sub_le_self ..) h),
    fun h => hb (Multiset.mem_of_le (Multiset.sub_le_self ..) h), fun m => ?_⟩, ?_⟩
  · have hu := powers_add (A - B) (A ∩ B) m
    have hv := powers_add (B - A) (B ∩ A) m
    rw [Multiset.sub_add_inter] at hu hv
    rw [Multiset.inter_comm] at hv
    rw [he, hu, hv, add_sub_add_right_eq_sub]
  · exact Multiset.disjoint_left.mpr fun hx hy =>
      (Multiset.mem_sub.mp hx).not_ge (Multiset.mem_sub.mp hy).le

private lemma Spectral.sub {s t : ℕ → ℚ} (hs : Spectral s) (ht : Spectral t) :
    Spectral (fun m => s m - t m) := by
  obtain ⟨A, B, ha, hb, he⟩ := hs
  obtain ⟨C, D, hc, hd, hf⟩ := ht
  refine ⟨A + D, B + C, by simp [ha, hd], by simp [hb, hc], fun m => ?_⟩
  rw [map_sub, he, hf, powers_add, powers_add]
  ring

private lemma Presents.twist {s : ℕ → ℚ} {A B : Multiset K} (h : Presents s A B)
    {c : ℚ} (hc : c ≠ 0) :
    Presents (fun m => c ^ (m+1) * s m)
      (A.map (fun a => algebraMap ℚ K c * a)) (B.map (fun a => algebraMap ℚ K c * a)) := by
  have hc' : algebraMap ℚ K c ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hc
  refine ⟨?_, ?_, fun m => ?_⟩
  · intro he
    obtain ⟨x, hx, ex⟩ := Multiset.mem_map.mp he
    exact h.1 ((mul_eq_zero.mp ex).resolve_left hc' ▸ hx)
  · intro he
    obtain ⟨x, hx, ex⟩ := Multiset.mem_map.mp he
    exact h.2.1 ((mul_eq_zero.mp ex).resolve_left hc' ▸ hx)
  · rw [map_mul, map_pow, h.2.2, mul_sub]
    simp only [powers, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left]

private lemma Spectral.twist {s : ℕ → ℚ} (hs : Spectral s) {c : ℚ} (hc : c ≠ 0) :
    Spectral (fun m => c ^ (m+1) * s m) := by
  obtain ⟨A, B, h⟩ := hs
  exact ⟨_, _, h.twist hc⟩

private lemma moment_zero (S : Finset K) (w : K → K)
    (h : ∀ m : ℕ, ∑ x ∈ S, w x * x ^ m = 0) :
    ∀ x ∈ S, w x = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a S ha ih =>
    have ht : ∀ m : ℕ, ∑ x ∈ S, (w x * (x-a)) * x ^ m = 0 := by
      intro m
      have eq : (∑ x ∈ S, (w x * (x-a)) * x ^ m) =
          (∑ x ∈ insert a S, w x * x ^ (m+1)) - a * (∑ x ∈ insert a S, w x * x ^ m) := by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ← sub_add_sub_comm,
          show w a * a ^ (m+1) - a * (w a * a ^ m) = 0 by ring, zero_add,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [eq, h, h, mul_zero, sub_zero]
    have hz : ∀ x ∈ S, w x = 0 := fun x hx => (mul_eq_zero.mp
      (ih (fun x => w x * (x-a)) ht x hx)).resolve_right
        (sub_ne_zero.mpr (by rintro rfl; contradiction))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · have hp := h 0
      simpa [Finset.sum_insert ha, Finset.sum_eq_zero hz] using hp
    · exact hz x hx

private lemma powers_unique {A B : Multiset K} (ha : 0 ∉ A) (hb : 0 ∉ B)
    (h : ∀ m, powers A m = powers B m) : A = B := by
  classical
  let S := A.toFinset ∪ B.toFinset
  have eq (C : Multiset K) (hc : C.toFinset ⊆ S) (m : ℕ) :
      powers C m = ∑ x ∈ S, (C.count x : K) * x ^ (m+1) := by
    unfold powers
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    exact Finset.sum_subset hc fun x _ hx => by
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hx), Nat.cast_zero, zero_mul]
  let w := fun x => ((A.count x : K) - (B.count x : K)) * x
  have hw : ∀ m : ℕ, ∑ x ∈ S, w x * x ^ m = 0 := by
    intro m
    have he := h m
    rw [eq A Finset.subset_union_left, eq B Finset.subset_union_right] at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at he
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) he
    dsimp [w]
    ring
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x ∈ S
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp [S, ha, hb] at hx
    have he := (mul_eq_zero.mp (moment_zero S w hw x hx)).resolve_right hx0
    exact_mod_cast sub_eq_zero.mp he
  · simp [S] at hx
    simp [hx.1, hx.2]

private lemma Presents.fixed {s : ℕ → ℚ} {A B : Multiset K} (h : Presents s A B)
    (hd : Disjoint A B) (σ : K ≃ₐ[ℚ] K) : A.map σ = A ∧ B.map σ = B := by
  classical
  have hu (C : Multiset K) (m : ℕ) : σ (powers C m) = powers (C.map σ) m := by
    induction C using Multiset.induction_on with
    | empty => simp [powers]
    | @cons a C ih =>
      simp only [powers, Multiset.map_cons, Multiset.sum_cons, map_add, map_pow] at ih ⊢
      rw [ih]
  have hn (C : Multiset K) (hc : 0 ∉ C) : 0 ∉ C.map σ := by
    simpa [Multiset.mem_map] using hc
  have he : A.map σ + B = A + B.map σ := by
    apply powers_unique (by simp [hn A h.1, h.2.1]) (by simp [h.1, hn B h.2.1])
    intro m
    have ht := congrArg σ (h.2.2 m)
    rw [σ.commutes, h.2.2, map_sub, hu, hu] at ht
    rw [powers_add, powers_add]
    linear_combination -ht
  have hd' : Disjoint (A.map σ) (B.map σ) := by
    refine Multiset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b, hb, e⟩ := Multiset.mem_map.mp hy
    exact Multiset.disjoint_left.mp hd ha (σ.injective e ▸ hb)
  have hc (x : K) : (A.map σ).count x = A.count x ∧ (B.map σ).count x = B.count x := by
    have hx := Multiset.ext.mp he x
    rw [Multiset.count_add, Multiset.count_add] at hx
    have aux (U V : Multiset K) (d : Disjoint U V) : U.count x = 0 ∨ V.count x = 0 := by
      by_cases hx : x ∈ U
      · exact Or.inr (Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp d hx))
      · exact Or.inl (Multiset.count_eq_zero_of_notMem hx)
    have h1 := aux _ _ hd
    have h2 := aux _ _ hd'
    omega
  exact ⟨Multiset.ext.mpr fun x => (hc x).1, Multiset.ext.mpr fun x => (hc x).2⟩

private lemma closure_galois (L : Type) [Field L] [CharZero L] :
    IsGalois L (AlgebraicClosure L) := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

private lemma descend {A : Multiset K} (h : ∀ σ : K ≃ₐ[ℚ] K, A.map σ = A) :
    ∃ P : Polynomial ℚ, P.map (algebraMap ℚ K) = factors A := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro n
  have : IsGalois ℚ K := closure_galois ℚ
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have he := factors_map A σ
  rw [h σ] at he
  exact (Polynomial.coeff_map _ _).symm.trans (congrArg (fun p : Polynomial K => p.coeff n) he)

private lemma Presents.rep {s : ℕ → ℚ} {A B : Multiset K} (h : Presents s A B)
    (hd : Disjoint A B) {b : ℕ} (hb : A.card + B.card ≤ b) : Rep s b := by
  obtain ⟨P, hp⟩ := descend fun σ => (h.fixed hd σ).2
  obtain ⟨Q, hq⟩ := descend fun σ => (h.fixed hd σ).1
  have hz (R : Polynomial ℚ) (C : Multiset K) (hr : R.map (algebraMap ℚ K) = factors C) :
      R.coeff 0 = 1 := by
    apply (algebraMap ℚ K).injective
    rw [← Polynomial.coeff_map, hr, factors_zero, map_one]
  refine ⟨P, Q, hz P B hp, hz Q A hq, ?_, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective P,
      ← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective Q, hp, hq, add_comm]
    exact (Nat.add_le_add (factors_degree A) (factors_degree B)).trans hb
  · have hs : PowerSeries.map (algebraMap ℚ K) (PowerSeries.mk s) =
        PowerSeries.mk (powers A) - PowerSeries.mk (powers B) := by
      ext m
      simp only [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_mk, h.2.2]
    apply PowerSeries.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    simp only [map_sub, map_mul, hs, ← Polynomial.polynomial_map_coe, ← Polynomial.derivative_map, hp, hq]
    linear_combination (factors B : PowerSeries K) * factors_log A -
      (factors A : PowerSeries K) * factors_log B

end

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

noncomputable section

open scoped Classical
open OMA.S_arxiv_2501_12623

variable (F : Type) [Field F] [Fintype F]

private def fixedPoly (m : ℕ) : Polynomial F :=
  Polynomial.X ^ (Fintype.card F ^ (m+1)) - Polynomial.X

private abbrev Root (m : ℕ) := ↥((fixedPoly F m).rootSet (AlgebraicClosure F))

private lemma fixed_degree (m : ℕ) :
    (fixedPoly F m).natDegree = Fintype.card F ^ (m+1) := by
  have hN : 1 < Fintype.card F ^ (m+1) := one_lt_pow₀ Fintype.one_lt_card (Nat.succ_ne_zero m)
  have hlt : (Polynomial.X : Polynomial F).natDegree <
      (Polynomial.X ^ (Fintype.card F ^ (m+1)) : Polynomial F).natDegree := by simp [hN]
  simpa [fixedPoly] using Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt

private lemma mem_fixed (m : ℕ) (x : AlgebraicClosure F) :
    x ∈ (fixedPoly F m).rootSet (AlgebraicClosure F) ↔ x ^ (Fintype.card F ^ (m+1)) = x := by
  have hn : fixedPoly F m ≠ 0 := by
    intro he
    have hd := fixed_degree F m
    rw [he, Polynomial.natDegree_zero] at hd
    exact (pow_ne_zero _ (Fintype.card_pos (α := F)).ne') hd.symm
  rw [Polynomial.mem_rootSet_of_ne hn]
  simp [fixedPoly, sub_eq_zero]

private lemma root_card (m : ℕ) : Fintype.card (Root F m) = Fintype.card F ^ (m+1) := by
  obtain ⟨p, hp, ⟨k, _, hq⟩⟩ := FiniteField.card' F
  have : CharP F p := hp
  have hdiv : p ∣ Fintype.card F ^ (m+1) :=
    dvd_pow (hq.symm ▸ dvd_pow_self p k.pos.ne') (Nat.succ_ne_zero m)
  have hz := (CharP.cast_eq_zero_iff F p _).mpr hdiv
  have hd : Polynomial.derivative (fixedPoly F m) = -1 := by
    rw [fixedPoly, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hz, map_zero, zero_mul, zero_sub]
  have hs : (fixedPoly F m).Separable := by
    rw [Polynomial.Separable, hd]
    exact ⟨0, -1, by ring⟩
  exact (Polynomial.card_rootSet_eq_natDegree hs (IsAlgClosed.splits _)).trans (fixed_degree F m)

variable {F} {n r : ℕ}

private def value {m : ℕ} (x : Fin n → Root F m) (p : MvPolynomial (Fin n) F) : AlgebraicClosure F :=
  MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p

private def supp {m : ℕ} (x : Fin n → Root F m) : Finset (Fin n) :=
  Finset.univ.filter fun i => (x i).val ≠ 0

private def openCount (p : MvPolynomial (Fin n) F) (m : ℕ) : ℚ :=
  ∑ x : Fin n → Root F m, if value x p ≠ 0 then 1 else 0

private def weight (f : Fin r → MvPolynomial (Fin n) F) {m : ℕ} (x : Fin n → Root F m) (j : Fin r) : ℚ :=
  (if value x (f j) = 0 then (Fintype.card F : ℚ) ^ (m+1) else 0) - 1

private def stratum (f : Fin r → MvPolynomial (Fin n) F) (I : Finset (Fin n)) (J : Finset (Fin r))
    (p : MvPolynomial (Fin n) F) (m : ℕ) : ℚ :=
  ∑ x : Fin n → Root F m,
    if supp x = I ∧ value x p ≠ 0 then ∏ j ∈ J, weight f x j else 0

private def blockSum (f : Fin r → MvPolynomial (Fin n) F) (J : Finset (Fin r)) (m : ℕ) : ℚ :=
  ∑ x : Fin n → Root F m, ∏ j ∈ J, weight f x j

private lemma count_as_sum (f : Fin r → MvPolynomial (Fin n) F) (m : ℕ) :
    (extensionPointCount f (m+1) : ℚ) =
      ∑ x : Fin n → Root F m, if ∀ j, value x (f j) = 0 then 1 else 0 := by
  unfold extensionPointCount
  let T := {x : Fin n → Root F m // ∀ j, value x (f j) = 0}
  let e : {x : Fin n → AlgebraicClosure F //
      (∀ i, x i ^ (Fintype.card F ^ (m+1)) = x i) ∧
      (∀ j, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (f j) = 0)} ≃ T :=
    { toFun := fun x => ⟨fun i => ⟨x.val i, (mem_fixed F m _).mpr (x.property.1 i)⟩,
        x.property.2⟩
      invFun := fun x => ⟨fun i => (x.val i).val,
        fun i => (mem_fixed F m _).mp (x.val i).property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Finset.sum_boole]
  exact congrArg (Nat.cast : ℕ → ℚ) (Fintype.card_subtype _)

private lemma block_split (f : Fin r → MvPolynomial (Fin n) F) (J : Finset (Fin r)) (m : ℕ) :
    blockSum f J m = ∑ I, stratum f I J 1 m := by
  unfold blockSum stratum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [value]

private lemma cayley (f : Fin r → MvPolynomial (Fin n) F) (m : ℕ) :
    (extensionPointCount f (m+1) : ℚ) =
      ∑ J, ((Fintype.card F : ℚ) ^ r)⁻¹ ^ (m+1) * blockSum f J m := by
  rw [count_as_sum]
  unfold blockSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  have hw := Finset.prod_add_one (f := weight f x) Finset.univ
  rw [Finset.powerset_univ] at hw
  rw [← hw]
  simp only [weight, sub_add_cancel, Fintype.prod_ite_zero, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rw [inv_pow, pow_right_comm, inv_mul_cancel₀]
    positivity
  · simp

end

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

noncomputable section

open scoped Classical

/-- The unbounded rationality problem for a single principal open subset of affine space.
The two multisets record reciprocal poles and reciprocal zeros, with multiplicities. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (p : MvPolynomial (Fin n) F),
    ∃ A B : Multiset (AlgebraicClosure ℚ), 0 ∉ A ∧ 0 ∉ B ∧ ∀ m : ℕ,
      let R := (Polynomial.X ^ (Fintype.card F ^ (m+1)) - Polynomial.X : Polynomial F)
      let N : ℚ := ∑ x : Fin n → ↥(R.rootSet (AlgebraicClosure F)),
        if MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) (fun i => (x i).val) p ≠ 0
        then 1 else 0
      algebraMap ℚ (AlgebraicClosure ℚ) N =
        (A.map (fun a => a ^ (m+1))).sum - (B.map (fun b => b ^ (m+1))).sum

/-- The toric estimate for a Cayley sum with an existing reduced spectrum.
The lattice point hypothesis bounds the normalized volume of the ambient Cayley polytope.
There is no rationality or existence assertion in this estimate. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), 0 < d →
    ∀ f : Fin r → MvPolynomial (Fin n) F, (∀ j, (f j).totalDegree ≤ d) →
      ∀ (I : Finset (Fin n)) (J : Finset (Fin r)), J.Nonempty →
        ∀ V : ℕ, (∀ t : ℕ,
          (∑ k ∈ Finset.range (t+1),
            (k + J.card - 1).choose (J.card - 1) * (d*k + I.card).choose I.card) ≤
          V * (t + (I.card + J.card)).choose (I.card + J.card)) →
        ∀ A B : Multiset (AlgebraicClosure ℚ), 0 ∉ A → 0 ∉ B → Disjoint A B →
          (∀ m : ℕ,
            let R := (Polynomial.X ^ (Fintype.card F ^ (m+1)) - Polynomial.X : Polynomial F)
            let S : ℚ := ∑ x : Fin n → ↥(R.rootSet (AlgebraicClosure F)),
              if (Finset.univ.filter fun i => (x i).val ≠ 0) = I then
                ∏ j ∈ J, ((if MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F))
                  (fun i => (x i).val) (f j) = 0 then (Fintype.card F : ℚ) ^ (m+1) else 0) - 1)
              else 0
            algebraMap ℚ (AlgebraicClosure ℚ) S =
              (A.map (fun a => a ^ (m+1))).sum - (B.map (fun b => b ^ (m+1))).sum) →
          A.card + B.card ≤ 2 ^ (I.card + J.card) * V

variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

private def onPlane (Z : Finset (Fin n)) (p : MvPolynomial (Fin n) F) (m : ℕ) : ℚ :=
  ∑ x : Fin n → Root F m,
    if (∀ i ∈ Z, (x i).val = 0) ∧ value x p ≠ 0 then 1 else 0

private lemma spectral_plane (h : H1) (Z : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    Spectral (onPlane Z p) := by
  induction Z using Finset.induction_on generalizing p with
  | empty =>
    have he : onPlane ∅ p = openCount p := by
      funext m
      simp [onPlane, openCount]
    rw [he]
    exact h F n p
  | @insert i Z _ ih =>
    have he : onPlane (insert i Z) p = fun m =>
        onPlane Z p m - onPlane Z (p * MvPolynomial.X i) m := by
      funext m
      unfold onPlane
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.forall_mem_insert]
      have hv : value x (p * MvPolynomial.X i) = value x p * (x i).val := by
        simp [value, MvPolynomial.eval₂_mul]
      simp only [hv, mul_ne_zero_iff]
      by_cases hx : (x i).val = 0 <;> simp [hx]
    rw [he]
    exact (ih p).sub (ih _)

private lemma spectral_base (h : H1) (f : Fin r → MvPolynomial (Fin n) F) (I : Finset (Fin n))
    (p : MvPolynomial (Fin n) F) : Spectral (stratum f I ∅ p) := by
  have he : stratum f I ∅ p = onPlane Iᶜ (p * ∏ i ∈ I, MvPolynomial.X i) := by
    funext m
    unfold stratum onPlane
    refine Finset.sum_congr rfl fun x _ => ?_
    have hv : value x (p * ∏ i ∈ I, MvPolynomial.X i) =
        value x p * ∏ i ∈ I, (x i).val := by
      simp [value, MvPolynomial.eval₂_mul]
    simp only [hv, Finset.prod_empty, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    have hx : supp x = I ↔ (∀ i ∈ Iᶜ, (x i).val = 0) ∧ (∀ i ∈ I, (x i).val ≠ 0) := by
      simp only [supp, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl]
      constructor
      · intro e
        exact ⟨fun i hi => Classical.byContradiction fun hn => hi ((e i).mp hn), fun i hi => (e i).mpr hi⟩
      · exact fun ⟨hn, hp⟩ i => ⟨fun hne => Classical.byContradiction fun hi => hne (hn i hi), hp i⟩
    simp only [hx, and_assoc, and_comm]
  rw [he]
  exact spectral_plane h _ _

private lemma spectral_stratum (h : H1) (f : Fin r → MvPolynomial (Fin n) F) (I : Finset (Fin n))
    (J : Finset (Fin r)) (p : MvPolynomial (Fin n) F) : Spectral (stratum f I J p) := by
  induction J using Finset.induction_on generalizing p with
  | empty => exact spectral_base h f I p
  | @insert j J hj ih =>
    have he : stratum f I (insert j J) p = fun m =>
        (Fintype.card F : ℚ) ^ (m+1) * (stratum f I J p m - stratum f I J (p * f j) m) -
          stratum f I J p m := by
      funext m
      unfold stratum
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hv : value x (p * f j) = value x p * value x (f j) := by
        simp [value, MvPolynomial.eval₂_mul]
      simp only [hv, mul_ne_zero_iff, Finset.prod_insert hj]
      rw [weight]
      by_cases e : value x (f j) = 0
      · by_cases hp : supp x = I ∧ value x p ≠ 0 <;> simp [e, hp, sub_mul]
      · simp [e]
        split <;> simp
    rw [he]
    exact (((ih p).sub (ih (p * f j))).twist
      (show (Fintype.card F : ℚ) ≠ 0 by positivity)).sub (ih p)

end

end OMA.R_arxiv_2501_12623_R1_H2_R1

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

noncomputable section

open scoped Classical
open OMA.S_arxiv_2501_12623

private lemma sum_pow_card (n x : ℕ) :
    ∑ I : Finset (Fin n), x ^ I.card = (x + 1) ^ n := by
  simpa using (Finset.prod_add_one (f := fun _ : Fin n => x) Finset.univ).symm

private lemma choose_le {a b n r : ℕ} (ha : a ≤ n) (hb : b ≤ r) (h : 0 < b) :
    (a+b-1).choose (b-1) ≤ (n+r-1).choose (r-1) := by
  calc
    _ ≤ (n+b-1).choose (b-1) := Nat.choose_le_choose _ (by omega)
    _ = (n+b-1).choose n := Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (n+r-1).choose n := Nat.choose_le_choose _ (by omega)
    _ = _ := Nat.choose_symm_of_eq_add (by omega)

private lemma Rep.mono {s : ℕ → ℚ} {a b : ℕ} (h : Rep s a) (hab : a ≤ b) : Rep s b := by
  obtain ⟨P, Q, hp, hq, hd, he⟩ := h
  exact ⟨P, Q, hp, hq, hd.trans hab, he⟩

private lemma Presents.rep_twist {s : ℕ → ℚ} {A B : Multiset K} (h : Presents s A B)
    (hd : Disjoint A B) {b : ℕ} (hb : A.card + B.card ≤ b) {c : ℚ} (hc : c ≠ 0) :
    Rep (fun m => c ^ (m+1) * s m) b := by
  apply (h.twist hc).rep
  · apply Multiset.disjoint_map_map.mpr
    intro a ha b hb he
    have hab := mul_left_cancel₀ ((map_ne_zero (algebraMap ℚ K)).mpr hc) he
    exact Multiset.disjoint_iff_ne.mp hd a ha b hb hab
  · simpa using hb

variable {F : Type} [Field F] [Fintype F] {n r d : ℕ}

private lemma stratum_bound (h1 : H1) (h2 : H2) (hd : 0 < d)
    (f : Fin r → MvPolynomial (Fin n) F) (hf : ∀ j, (f j).totalDegree ≤ d)
    (I : Finset (Fin n)) (J : Finset (Fin r)) (hj : J.Nonempty)
    {c : ℚ} (hc : c ≠ 0) :
    Rep (fun m => c ^ (m+1) * stratum f I J 1 m)
      (2 ^ J.card * (n+r-1).choose (r-1) * (2*d) ^ I.card) := by
  obtain ⟨A, B, hs, hab⟩ := (spectral_stratum h1 f I J 1).reduce
  have hj' := Finset.card_pos.mpr hj
  have htrace (m : ℕ) : algebraMap ℚ K
      (∑ x : Fin n → Root F m, if supp x = I then ∏ j ∈ J, weight f x j else 0) =
        powers A m - powers B m := by
    refine Eq.trans (congrArg (algebraMap ℚ K) ?_) (hs.2.2 m)
    unfold stratum
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [value]
  have ht := h2 F n r d hd f hf I J hj _
    (fun t => lattice_le I.card J.card d t hj' hd) A B hs.1 hs.2.1 hab htrace
  apply hs.rep_twist hab (ht.trans ?_) hc
  have hi : I.card ≤ n := by simpa using I.card_le_univ
  have hr : J.card ≤ r := by simpa using J.card_le_univ
  calc
    _ ≤ 2 ^ (I.card + J.card) * (d ^ I.card * (n+r-1).choose (r-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (choose_le hi hr hj'))
    _ = _ := by rw [pow_add, mul_pow]; ring

private lemma geometric_rep {a : ℚ} (ha : a ≠ 0) :
    Rep (fun m => a ^ (m+1)) 1 := by
  have hs : Presents (fun m => a ^ (m+1)) {algebraMap ℚ K a} 0 := by
    refine ⟨?_, by simp, fun m => ?_⟩
    · simpa [eq_comm] using (map_ne_zero (algebraMap ℚ K)).mpr ha
    · simp [powers]
  exact hs.rep (by simp) (by simp)

private lemma block_bound (h1 : H1) (h2 : H2) (hr : 0 < r) (hd : 0 < d)
    (f : Fin r → MvPolynomial (Fin n) F) (hf : ∀ j, (f j).totalDegree ≤ d)
    (J : Finset (Fin r)) {c : ℚ} (hc : c ≠ 0) :
    Rep (fun m => c ^ (m+1) * blockSum f J m)
      (2 ^ J.card * (n+r-1).choose (r-1) * (2*d+1) ^ n) := by
  by_cases hj : J.Nonempty
  · have h := Rep.sum (fun I m => c ^ (m+1) * stratum f I J 1 m)
      (fun I => 2 ^ J.card * (n+r-1).choose (r-1) * (2*d) ^ I.card)
      (fun I => stratum_bound h1 h2 hd f hf I J hj hc)
    simp only [← Finset.mul_sum, sum_pow_card] at h
    simpa only [block_split] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hj]
    have he : (fun m => c ^ (m+1) * blockSum f ∅ m) =
        (fun m => (c * (Fintype.card F : ℚ) ^ n) ^ (m+1)) := by
      funext m
      simp only [blockSum, Finset.prod_empty, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, Fintype.card_pi_const, root_card, Nat.cast_pow]
      rw [mul_pow, pow_right_comm (Fintype.card F : ℚ) n (m+1)]
    rw [he]
    apply (geometric_rep (mul_ne_zero hc (by positivity))).mono
    have hbin : 0 < (n+r-1).choose (r-1) := Nat.choose_pos (by omega)
    exact Nat.succ_le_of_lt (by positivity)

theorem main : H1 → H2 → OMA.R_arxiv_2501_12623_R1.H2 := by
  intro h1 h2 F _ _ n r d _ hr hd f hf
  let c : ℚ := ((Fintype.card F : ℚ) ^ r)⁻¹
  have hc : c ≠ 0 := by unfold c; positivity
  have h := Rep.sum (fun J m => c ^ (m+1) * blockSum f J m)
    (fun J => 2 ^ J.card * (n+r-1).choose (r-1) * (2*d+1) ^ n)
    (fun J => block_bound h1 h2 hr hd f hf J hc)
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_pow_card] at h
  have he : (fun m => ∑ J, c ^ (m+1) * blockSum f J m) =
      fun m => (extensionPointCount f (m+1) : ℚ) := funext fun m => (cayley f m).symm
  rw [he] at h
  exact h.reduce

end

end OMA.R_arxiv_2501_12623_R1_H2_R1
