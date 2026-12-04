import OMAReductions.R_oeis_a393131_R1

-- Step oeis-a393131.R1.H3: Solovay-Strassen subgroup index for semiprime p * q
-- Credit: @Qwert-ly

namespace BetaH3

private def legFactor (t r : ℕ) : ℤ :=
  if ((List.range t).any fun x => x * x % t == r % t) = true then 1 else -1

private lemma jacobi_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ) :
    OMA.S_oeis_a393131.jacobiOfUnit r (p * q) = legFactor p r * legFactor q r := by
  unfold OMA.S_oeis_a393131.jacobiOfUnit
  have hperm : (p * q).primeFactorsList.Perm [p, q] := by
    have h1 := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at h1
    exact h1
  rw [(hperm.map _).prod_eq]
  simp [legFactor]

private lemma cyclic_prime_units {t : ℕ} (ht : t.Prime) (ht2 : 2 < t) :
    let _ : Fact t.Prime := ⟨ht⟩
    ∃ g : (ZMod t)ˣ,
      orderOf g = t - 1 ∧
      (∀ u : (ZMod t)ˣ, ∃ k < t - 1, g ^ k = u) ∧
      (∀ k r : ℕ, (r : ZMod t) = ((g ^ k : (ZMod t)ˣ) : ZMod t) →
        legFactor t r = if k % 2 = 0 then 1 else -1) ∧
      (∀ k n : ℕ, (((g ^ k : (ZMod t)ˣ) : ZMod t) ^ n = 1 ↔ (t - 1) ∣ k * n)) ∧
      (∀ k n : ℕ, (((g ^ k : (ZMod t)ˣ) : ZMod t) ^ n = -1 ↔ (k * n) % (t - 1) = (t - 1) / 2)) := by
  let _ : Fact t.Prime := ⟨ht⟩
  have ht_odd : t % 2 = 1 := ht.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod t)ˣ)
  have hord : orderOf g = t - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime ht]
  have hinj : Function.Injective (fun i : Fin (t - 1) => g ^ (i : ℕ)) := by
    intro i j hij
    rw [pow_eq_pow_iff_modEq, hord] at hij
    ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hij
  have hbij : Function.Bijective (fun i : Fin (t - 1) => g ^ (i : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime ht]⟩
  have hsurj : ∀ u : (ZMod t)ˣ, ∃ k < t - 1, g ^ k = u := by
    intro u
    obtain ⟨i, hi⟩ := hbij.2 u
    exact ⟨i.val, i.isLt, hi⟩
  have hg_half : ((g ^ ((t - 1) / 2) : (ZMod t)ˣ) : ZMod t) = -1 := by
    let y : ZMod t := ((g ^ ((t - 1) / 2) : (ZMod t)ˣ) : ZMod t)
    have hy2 : y ^ 2 = 1 := by
      change (((g ^ ((t - 1) / 2)) ^ 2 : (ZMod t)ˣ) : ZMod t) = 1
      rw [← pow_mul, show (t - 1) / 2 * 2 = t - 1 by omega, ← hord, pow_orderOf_eq_one, Units.val_one]
    rcases sq_eq_one_iff.mp hy2 with hy1 | hyneg
    · exfalso
      have hu1 : g ^ ((t - 1) / 2) = 1 := Units.ext hy1
      have hdvd : orderOf g ∣ (t - 1) / 2 := orderOf_dvd_iff_pow_eq_one.mpr hu1
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact hyneg
  refine ⟨g, hord, hsurj, ?_, ?_, ?_⟩
  · intro k r hr
    have hsq : (((List.range t).any fun x => x * x % t == r % t) = true) ↔ k % 2 = 0 := by
      simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨x, _, hmod⟩
        have hcast : ((x * x : ℕ) : ZMod t) = (r : ZMod t) := (ZMod.natCast_eq_natCast_iff' _ _ t).mpr hmod
        rw [Nat.cast_mul, hr] at hcast
        have hx0 : (x : ZMod t) ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hcast
          exact (g ^ k).ne_zero hcast.symm
        obtain ⟨j, _, hj⟩ := hsurj (Units.mk0 (x : ZMod t) hx0)
        have hpow : g ^ (2 * j) = g ^ k := by
          apply Units.ext
          rw [two_mul, pow_add, Units.val_mul, hj, Units.val_mk0, hcast]
        rw [pow_eq_pow_iff_modEq, hord] at hpow
        have hd2 : 2 ∣ t - 1 := by omega
        have hm2 := congrArg (· % 2) hpow
        rw [Nat.mod_mod_of_dvd _ hd2, Nat.mod_mod_of_dvd _ hd2] at hm2
        omega
      · intro hk
        let w : ZMod t := ((g ^ (k / 2) : (ZMod t)ˣ) : ZMod t)
        refine ⟨w.val, ZMod.val_lt w, ?_⟩
        apply (ZMod.natCast_eq_natCast_iff' _ _ t).mp
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, hr]
        dsimp [w]
        rw [← pow_add, show k / 2 + k / 2 = k by omega]
    unfold legFactor
    by_cases hk : k % 2 = 0
    · rw [if_pos (hsq.mpr hk), if_pos hk]
    · have hfalse : ((List.range t).any fun x => x * x % t == r % t) = false :=
        Bool.eq_false_iff.mpr (mt hsq.mp hk)
      rw [hfalse]
      simp [hk]
  · intro k n
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one, hord]
  · intro k n
    have hg_half_u : g ^ ((t - 1) / 2) = -1 := Units.ext (by simpa using hg_half)
    have hstep1 : (((g ^ k : (ZMod t)ˣ) : ZMod t) ^ n = -1) ↔ g ^ (k * n) = g ^ ((t - 1) / 2) := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, hg_half_u]
      change ((g ^ (k * n) : (ZMod t)ˣ) : ZMod t) = ((-1 : (ZMod t)ˣ) : ZMod t) ↔ _
      exact Units.ext_iff.symm
    rw [hstep1, pow_eq_pow_iff_modEq, hord]
    simp [Nat.ModEq, Nat.mod_eq_of_lt (show (t - 1) / 2 < t - 1 by omega)]

private lemma units_and_passing_bij {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) :
    let m := p * q
    let n := (p * q - 1) / 2
    let units := (Finset.range m).filter (fun r => Nat.Coprime r m)
    let passing := units.filter (fun r =>
      (Int.ofNat r ^ n) % (m : ℤ) = OMA.S_oeis_a393131.jacobiOfUnit r m % (m : ℤ))
    let grid := Finset.range (p - 1) ×ˢ Finset.range (q - 1)
    units.card = (p - 1) * (q - 1) ∧
    passing.card = (grid.filter (fun ij =>
      ((ij.1 + ij.2) % 2 = 0 ∧ (p - 1) ∣ ij.1 * n ∧ (q - 1) ∣ ij.2 * n) ∨
      ((ij.1 + ij.2) % 2 = 1 ∧ (ij.1 * n) % (p - 1) = (p - 1) / 2 ∧
        (ij.2 * n) % (q - 1) = (q - 1) / 2))).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 < q := lt_trans hp2 hpq
  let m := p * q
  let n := (p * q - 1) / 2
  have hm_pos : 0 < m := Nat.mul_pos hp.pos hq.pos
  let _ : NeZero m := ⟨hm_pos.ne'⟩
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun h =>
    absurd (hq.eq_one_or_self_of_dvd p h) (by omega)
  obtain ⟨gp, hordp, hsurjp, hlegp, honep, hnegp⟩ := cyclic_prime_units hp hp2
  obtain ⟨gq, hordq, hsurjq, hlegq, honeq, hnegq⟩ := cyclic_prime_units hq hq2
  let crtRing : ZMod m ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  let crtU : (ZMod p)ˣ × (ZMod q)ˣ ≃* (ZMod m)ˣ :=
    MulEquiv.prodUnits.symm.trans (Units.mapEquiv crtRing.symm.toMulEquiv)
  let φ : ℕ × ℕ → ℕ := fun ij => ((crtU (gp ^ ij.1, gq ^ ij.2) : (ZMod m)ˣ) : ZMod m).val
  have hφ_mem : ∀ ij : ℕ × ℕ, φ ij ∈ (Finset.range m).filter (fun r => Nat.Coprime r m) := by
    intro ij
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime _⟩
  have hφ_proj : ∀ ij : ℕ × ℕ,
      ((φ ij : ZMod p) = ((gp ^ ij.1 : (ZMod p)ˣ) : ZMod p)) ∧
      ((φ ij : ZMod q) = ((gq ^ ij.2 : (ZMod q)ˣ) : ZMod q)) := by
    intro ij
    have hval : ((φ ij : ℕ) : ZMod m) = ((crtU (gp ^ ij.1, gq ^ ij.2) : (ZMod m)ˣ) : ZMod m) :=
      ZMod.natCast_zmod_val _
    have hmap := congrArg crtRing hval
    have h1 : crtRing ((φ ij : ℕ) : ZMod m) = ((φ ij : ZMod p), (φ ij : ZMod q)) := by
      rw [map_natCast]; rfl
    have h2 : crtRing ((crtU (gp ^ ij.1, gq ^ ij.2) : (ZMod m)ˣ) : ZMod m) =
        (((gp ^ ij.1 : (ZMod p)ˣ) : ZMod p), ((gq ^ ij.2 : (ZMod q)ˣ) : ZMod q)) := by
      change crtRing (crtRing.symm ((MulEquiv.prodUnits.symm (gp ^ ij.1, gq ^ ij.2) : (ZMod p × ZMod q)ˣ) : ZMod p × ZMod q)) = _
      rw [crtRing.apply_symm_apply]
      rfl
    rw [h1, h2] at hmap
    exact Prod.mk.inj hmap
  have hφ_inj : ∀ ij₁ ∈ Finset.range (p - 1) ×ˢ Finset.range (q - 1),
      ∀ ij₂ ∈ Finset.range (p - 1) ×ˢ Finset.range (q - 1), φ ij₁ = φ ij₂ → ij₁ = ij₂ := by
    intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    have hz : ((φ (i₁, j₁) : ℕ) : ZMod m) = ((φ (i₂, j₂) : ℕ) : ZMod m) := by rw [heq]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
    have hu := crtU.injective (Units.ext hz)
    obtain ⟨hgp, hgq⟩ := Prod.mk.inj hu
    rw [pow_eq_pow_iff_modEq, hordp] at hgp
    rw [pow_eq_pow_iff_modEq, hordq] at hgq
    ext
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt h₁.1, Nat.mod_eq_of_lt h₂.1] using hgp
    · simpa [Nat.ModEq, Nat.mod_eq_of_lt h₁.2, Nat.mod_eq_of_lt h₂.2] using hgq
  have hφ_surj : ∀ r ∈ (Finset.range m).filter (fun r => Nat.Coprime r m),
      ∃ ij, ij ∈ Finset.range (p - 1) ×ˢ Finset.range (q - 1) ∧ φ ij = r := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    let uz : (ZMod m)ˣ := ZMod.unitOfCoprime r hr.2
    obtain ⟨i, hi, hgi⟩ := hsurjp (crtU.symm uz).1
    obtain ⟨j, hj, hgj⟩ := hsurjq (crtU.symm uz).2
    refine ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, ?_⟩
    have hpair : (gp ^ i, gq ^ j) = crtU.symm uz := Prod.ext hgi hgj
    dsimp [φ]
    rw [hpair, crtU.apply_symm_apply]
    have hcoe : ((uz : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) := ZMod.coe_unitOfCoprime r hr.2
    rw [hcoe, ZMod.val_natCast_of_lt hr.1]
  have hcard_units : ((Finset.range m).filter (fun r => Nat.Coprime r m)).card = (p - 1) * (q - 1) := by
    symm
    rw [← Finset.card_range (p - 1), ← Finset.card_range (q - 1), ← Finset.card_product]
    exact Finset.card_bij (fun ij _ => φ ij) (fun ij _ => hφ_mem ij) hφ_inj
      (fun r hr => let ⟨ij, hij, heq⟩ := hφ_surj r hr; ⟨ij, hij, heq⟩)
  have hpass_iff : ∀ ij : ℕ × ℕ,
      ((Int.ofNat (φ ij) ^ n) % (m : ℤ) = OMA.S_oeis_a393131.jacobiOfUnit (φ ij) m % (m : ℤ)) ↔
      (((ij.1 + ij.2) % 2 = 0 ∧ (p - 1) ∣ ij.1 * n ∧ (q - 1) ∣ ij.2 * n) ∨
       ((ij.1 + ij.2) % 2 = 1 ∧ (ij.1 * n) % (p - 1) = (p - 1) / 2 ∧
         (ij.2 * n) % (q - 1) = (q - 1) / 2)) := by
    intro ij
    obtain ⟨hp_proj, hq_proj⟩ := hφ_proj ij
    have hjac : OMA.S_oeis_a393131.jacobiOfUnit (φ ij) m =
        if (ij.1 + ij.2) % 2 = 0 then 1 else -1 := by
      change OMA.S_oeis_a393131.jacobiOfUnit (φ ij) (p * q) = _
      rw [jacobi_semiprime hp hq, hlegp ij.1 (φ ij) hp_proj, hlegq ij.2 (φ ij) hq_proj]
      split_ifs <;> omega
    rw [← ZMod.intCast_eq_intCast_iff' _ _ m]
    have hring : ∀ (x y : ZMod m), x = y ↔ crtRing x = crtRing y :=
      fun x y => ⟨congrArg crtRing, fun h => crtRing.injective h⟩
    rw [hring]
    have hlhs : crtRing (((Int.ofNat (φ ij) ^ n : ℤ) : ZMod m)) =
        (((φ ij : ZMod p) ^ n), ((φ ij : ZMod q) ^ n)) := by
      change crtRing ((((φ ij : ℤ) ^ n : ℤ) : ZMod m)) = _
      push_cast
      ext <;> simp
    rw [hlhs, hp_proj, hq_proj, hjac]
    by_cases hpar : (ij.1 + ij.2) % 2 = 0
    · rw [if_pos hpar]
      have hrhs1 : crtRing ((1 : ℤ) : ZMod m) = (1, 1) := by rw [Int.cast_one, map_one]; rfl
      rw [hrhs1, Prod.mk.injEq, honep, honeq]
      simp [hpar]
    · have hpar1 : (ij.1 + ij.2) % 2 = 1 := by omega
      rw [if_neg hpar]
      have hrhs2 : crtRing ((-1 : ℤ) : ZMod m) = (-1, -1) := by
        rw [Int.cast_neg, Int.cast_one, map_neg, map_one]; rfl
      rw [hrhs2, Prod.mk.injEq, hnegp, hnegq]
      simp [hpar1]
  refine ⟨hcard_units, ?_⟩
  symm
  refine Finset.card_bij (fun ij _ => φ ij) ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨hφ_mem ij, (hpass_iff ij).mpr hij.2⟩
  · intro ij₁ h₁ ij₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    exact hφ_inj ij₁ h₁.1 ij₂ h₂.1 heq
  · intro r hr
    rw [Finset.mem_filter] at hr
    obtain ⟨ij, hij, rfl⟩ := hφ_surj r hr.1
    exact ⟨ij, Finset.mem_filter.mpr ⟨hij, (hpass_iff ij).mp hr.2⟩, rfl⟩

private def plusSet (a n par : ℕ) : Finset ℕ :=
  (Finset.range a).filter (fun i => a ∣ i * n ∧ i % 2 = par)

private def minusSet (a a' n par : ℕ) : Finset ℕ :=
  (Finset.range a).filter (fun i => (i * n) % a = a' ∧ i % 2 = par)

set_option maxHeartbeats 800000 in
private lemma one_dim_cards_aux {g' u v w : ℕ} (hg' : 0 < g') (hu_pos : 0 < u)
    (hcop_uv : Nat.Coprime u v) (hw_def : w = 2 * g' * u * v + u + v) :
    if (u + v) % 2 = 0 then
      (plusSet (2 * (g' * u)) (g' * w) 0).card = g' ∧
      (plusSet (2 * (g' * u)) (g' * w) 1).card = g' ∧
      (minusSet (2 * (g' * u)) (g' * u) (g' * w) 0).card = 0 ∧
      (minusSet (2 * (g' * u)) (g' * u) (g' * w) 1).card = 0
    else
      (plusSet (2 * (g' * u)) (g' * w) 0).card = g' ∧
      (plusSet (2 * (g' * u)) (g' * w) 1).card = 0 ∧
      (minusSet (2 * (g' * u)) (g' * u) (g' * w) 0).card = (if u % 2 = 0 then g' else 0) ∧
      (minusSet (2 * (g' * u)) (g' * u) (g' * w) 1).card = (if u % 2 = 1 then g' else 0) := by
  have hcop_wu : Nat.Coprime w u := by
    rw [Nat.Coprime, show w = v + (2 * g' * v + 1) * u by rw [hw_def]; ring,
      Nat.gcd_add_mul_right_left, Nat.gcd_comm]
    exact hcop_uv
  by_cases huv : (u + v) % 2 = 0
  · rw [if_pos huv]
    have hu_odd : u % 2 = 1 := by
      by_contra hu0
      have huv0 : u % 2 = 0 ∧ v % 2 = 0 := by omega
      have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero huv0.1
      have h2v : 2 ∣ v := Nat.dvd_of_mod_eq_zero huv0.2
      have h21 : 2 ∣ 1 := hcop_uv ▸ Nat.dvd_gcd h2u h2v
      omega
    have hw_even : w % 2 = 0 := by
      rw [hw_def, show 2 * g' * u * v + u + v = 2 * (g' * u * v) + (u + v) by ring]
      omega
    obtain ⟨w', hw_eq⟩ : ∃ w', w = 2 * w' := ⟨w / 2, by omega⟩
    have hcop_w'u : Nat.Coprime w' u := by
      rw [Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop_wu]
      have hdw : Nat.gcd w' u ∣ w := by
        rw [hw_eq]
        exact (Nat.gcd_dvd_left w' u).trans (Nat.dvd_mul_left w' 2)
      exact Nat.dvd_gcd hdw (Nat.gcd_dvd_right w' u)
    have hdvd_iff : ∀ i : ℕ, 2 * (g' * u) ∣ i * (g' * w) ↔ u ∣ i := by
      intro i
      rw [hw_eq]
      constructor
      · intro hd
        have h1 : (2 * g') * u ∣ (2 * g') * (i * w') := by
          convert hd using 1 <;> ring
        have h2 : u ∣ i * w' :=
          Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (by decide) hg') h1
        exact hcop_w'u.symm.dvd_of_dvd_mul_right h2
      · rintro ⟨k, rfl⟩
        exact ⟨k * w', by ring⟩
    have hc0 : (plusSet (2 * (g' * u)) (g' * w) 0).card = g' := by
      symm
      refine Eq.trans (Finset.card_range g').symm ?_
      refine Finset.card_bij (fun k _ => 2 * k * u) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff]
        have hpar : (2 * k * u) % 2 = 0 := by
          rw [show 2 * k * u = 2 * (k * u) by ring]
          omega
        exact ⟨by nlinarith, ⟨2 * k, by ring⟩, hpar⟩
      · intro k₁ _ k₂ _ heq
        nlinarith
      · intro i hi
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff] at hi
        obtain ⟨hia, ⟨m, rfl⟩, himod⟩ := hi
        have hm_even : m % 2 = 0 := by
          have hm := Nat.mul_mod u m 2
          rw [hu_odd] at hm
          omega
        refine ⟨m / 2, Finset.mem_range.mpr ?_, ?_⟩
        · have : 2 * (m / 2) * u < 2 * (g' * u) := by
            rw [show 2 * (m / 2) = m by omega, mul_comm m u]
            exact hia
          nlinarith
        · rw [show 2 * (m / 2) = m by omega, mul_comm]
    have hc1 : (plusSet (2 * (g' * u)) (g' * w) 1).card = g' := by
      symm
      refine Eq.trans (Finset.card_range g').symm ?_
      refine Finset.card_bij (fun k _ => (2 * k + 1) * u) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff]
        have hpar : ((2 * k + 1) * u) % 2 = 1 := by
          rw [Nat.mul_mod, hu_odd]
          omega
        exact ⟨by nlinarith, ⟨2 * k + 1, by ring⟩, hpar⟩
      · intro k₁ _ k₂ _ heq
        nlinarith
      · intro i hi
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff] at hi
        obtain ⟨hia, ⟨m, rfl⟩, himod⟩ := hi
        have hm_odd : m % 2 = 1 := by
          have hm := Nat.mul_mod u m 2
          rw [hu_odd] at hm
          omega
        refine ⟨m / 2, Finset.mem_range.mpr ?_, ?_⟩
        · have : (2 * (m / 2) + 1) * u < 2 * (g' * u) := by
            rw [show 2 * (m / 2) + 1 = m by omega, mul_comm m u]
            exact hia
          nlinarith
        · rw [show 2 * (m / 2) + 1 = m by omega, mul_comm]
    have hminus_empty : ∀ par : ℕ, (minusSet (2 * (g' * u)) (g' * u) (g' * w) par).card = 0 := by
      intro par
      rw [Finset.card_eq_zero, minusSet, Finset.filter_eq_empty_iff]
      intro i _ hbad
      have hmod := hbad.1
      rw [hw_eq] at hmod
      have h1 : (i * (g' * (2 * w'))) % (2 * (g' * u)) = (2 * g') * ((i * w') % u) := by
        rw [show i * (g' * (2 * w')) = (2 * g') * (i * w') by ring,
          show 2 * (g' * u) = (2 * g') * u by ring]
        exact Nat.mul_mod_mul_left (2 * g') (i * w') u
      rw [h1] at hmod
      have h2 : 2 * ((i * w') % u) = u := by nlinarith
      omega
    exact ⟨hc0, hc1, hminus_empty 0, hminus_empty 1⟩
  · rw [if_neg huv]
    have hw_odd : w % 2 = 1 := by
      rw [hw_def, show 2 * g' * u * v + u + v = 2 * (g' * u * v) + (u + v) by ring]
      omega
    have hcop_w2u : Nat.Coprime w (2 * u) :=
      Nat.Coprime.mul_right (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hw_odd)) hcop_wu
    have hdvd_iff : ∀ i : ℕ, 2 * (g' * u) ∣ i * (g' * w) ↔ 2 * u ∣ i := by
      intro i
      constructor
      · intro hd
        have h1 : g' * (2 * u) ∣ g' * (i * w) := by convert hd using 1 <;> ring
        exact hcop_w2u.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hg' h1)
      · rintro ⟨k, rfl⟩
        exact ⟨k * w, by ring⟩
    have hc0 : (plusSet (2 * (g' * u)) (g' * w) 0).card = g' := by
      symm
      refine Eq.trans (Finset.card_range g').symm ?_
      refine Finset.card_bij (fun k _ => k * (2 * u)) ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff]
        have hpar : (k * (2 * u)) % 2 = 0 := by
          rw [show k * (2 * u) = 2 * (k * u) by ring]
          omega
        exact ⟨by nlinarith, ⟨k, by ring⟩, hpar⟩
      · intro k₁ _ k₂ _ heq
        nlinarith
      · intro i hi
        rw [plusSet, Finset.mem_filter, Finset.mem_range, hdvd_iff] at hi
        obtain ⟨hia, ⟨k, rfl⟩, _⟩ := hi
        refine ⟨k, Finset.mem_range.mpr ?_, by ring⟩
        nlinarith
    have hc1 : (plusSet (2 * (g' * u)) (g' * w) 1).card = 0 := by
      rw [Finset.card_eq_zero, plusSet, Finset.filter_eq_empty_iff]
      intro i _ hbad
      obtain ⟨k, rfl⟩ := (hdvd_iff i).mp hbad.1
      have hodd := hbad.2
      rw [show 2 * u * k = 2 * (u * k) by ring] at hodd
      omega
    let fmod : Fin (2 * u) → Fin (2 * u) :=
      fun r => ⟨(r.val * w) % (2 * u), Nat.mod_lt _ (by positivity)⟩
    have hfinj : Function.Injective fmod := by
      intro r₁ r₂ heq
      have hm : (r₁.val * w) % (2 * u) = (r₂.val * w) % (2 * u) := congrArg Fin.val heq
      ext
      rcases le_total r₁.val r₂.val with hle | hle
      · have hd : 2 * u ∣ (r₂.val - r₁.val) * w := by
          have hsub : r₂.val * w - r₁.val * w = (r₂.val - r₁.val) * w :=
            (Nat.sub_mul r₂.val r₁.val w).symm
          rw [← hsub]
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right w hle)).mp hm
        have hd' : 2 * u ∣ r₂.val - r₁.val := hcop_w2u.symm.dvd_of_dvd_mul_right hd
        by_contra hne
        have hlt := Nat.le_of_dvd (by omega) hd'
        have := r₂.isLt
        omega
      · have hd : 2 * u ∣ (r₁.val - r₂.val) * w := by
          have hsub : r₁.val * w - r₂.val * w = (r₁.val - r₂.val) * w :=
            (Nat.sub_mul r₁.val r₂.val w).symm
          rw [← hsub]
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right w hle)).mp hm.symm
        have hd' : 2 * u ∣ r₁.val - r₂.val := hcop_w2u.symm.dvd_of_dvd_mul_right hd
        by_contra hne
        have hlt := Nat.le_of_dvd (by omega) hd'
        have := r₁.isLt
        omega
    have hfbij : Function.Bijective fmod :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj, rfl⟩
    obtain ⟨r₀, hr₀⟩ := hfbij.2 ⟨u, by omega⟩
    have hr₀_mod : (r₀.val * w) % (2 * u) = u := congrArg Fin.val hr₀
    have hr₀_par : r₀.val % 2 = u % 2 := by
      have hm2 := congrArg (· % 2) hr₀_mod
      rw [Nat.mod_mod_of_dvd _ ⟨u, by ring⟩, Nat.mul_mod, hw_odd] at hm2
      omega
    have hminus_iff : ∀ i : ℕ, (i * (g' * w)) % (2 * (g' * u)) = g' * u ↔ i % (2 * u) = r₀.val := by
      intro i
      rw [show 2 * (g' * u) = g' * (2 * u) by ring,
        show i * (g' * w) = g' * (i * w) by ring, Nat.mul_mod_mul_left]
      have hmul_eq : g' * ((i * w) % (2 * u)) = g' * u ↔ (i * w) % (2 * u) = u :=
        ⟨fun h => Nat.eq_of_mul_eq_mul_left hg' h, fun h => by rw [h]⟩
      rw [hmul_eq]
      let ri : Fin (2 * u) := ⟨i % (2 * u), Nat.mod_lt _ (by positivity)⟩
      have hf_ri : (fmod ri).val = (i * w) % (2 * u) := by
        dsimp [fmod, ri]
        rw [Nat.mod_mul_mod]
      constructor
      · intro h
        have hfeq : fmod ri = fmod r₀ := Fin.ext (hf_ri.trans (h.trans hr₀_mod.symm))
        exact congrArg Fin.val (hfinj hfeq)
      · intro h
        have hri : ri = r₀ := Fin.ext h
        exact hf_ri.symm.trans ((congrArg (fun x => (fmod x).val) hri).trans hr₀_mod)
    have hminus_card : ∀ par : ℕ, par < 2 →
        (minusSet (2 * (g' * u)) (g' * u) (g' * w) par).card = if u % 2 = par then g' else 0 := by
      intro par hpar2
      by_cases hup : u % 2 = par
      · rw [if_pos hup]
        symm
        refine Eq.trans (Finset.card_range g').symm ?_
        refine Finset.card_bij (fun k _ => k * (2 * u) + r₀.val) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [minusSet, Finset.mem_filter, Finset.mem_range, hminus_iff]
          have hlt_r : r₀.val < 2 * u := r₀.isLt
          have hmod_r : (k * (2 * u) + r₀.val) % (2 * u) = r₀.val := by
            rw [Nat.mul_comm k (2 * u), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_r]
          have hpar_r : (k * (2 * u) + r₀.val) % 2 = par := by
            rw [show k * (2 * u) = 2 * (k * u) by ring]
            omega
          exact ⟨by nlinarith only [hk, hlt_r, hu_pos], hmod_r, hpar_r⟩
        · intro k₁ _ k₂ _ heq
          nlinarith only [heq, hu_pos]
        · intro i hi
          rw [minusSet, Finset.mem_filter, Finset.mem_range, hminus_iff] at hi
          obtain ⟨hia, himod, _⟩ := hi
          refine ⟨i / (2 * u), Finset.mem_range.mpr ?_, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by rw [show 2 * u * g' = 2 * (g' * u) by ring]; exact hia)
          · have hdecomp := Nat.div_add_mod i (2 * u)
            rw [himod] at hdecomp
            linarith only [hdecomp]
      · rw [if_neg hup, Finset.card_eq_zero, minusSet, Finset.filter_eq_empty_iff]
        intro i _ hbad
        have himod := (hminus_iff i).mp hbad.1
        have hipar : i % 2 = r₀.val % 2 := by
          have hdecomp := Nat.div_add_mod i (2 * u)
          rw [himod, show 2 * u * (i / (2 * u)) = 2 * (u * (i / (2 * u))) by ring] at hdecomp
          omega
        omega
    exact ⟨hc0, hc1, hminus_card 0 (by decide), hminus_card 1 (by decide)⟩

set_option maxHeartbeats 800000 in
theorem prove_H3 : OMA.R_oeis_a393131_R1.H3 := by
  intro p q hp hq hp2 hpq
  have hq2 : 2 < q := lt_trans hp2 hpq
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨a', ha'p⟩ : ∃ a', p - 1 = 2 * a' := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨b', hb'q⟩ : ∃ b', q - 1 = 2 * b' := ⟨(q - 1) / 2, by omega⟩
  have ha' : 0 < a' := by omega
  have hb' : 0 < b' := by omega
  obtain ⟨g', hg'_def⟩ : ∃ g', Nat.gcd a' b' = g' := ⟨Nat.gcd a' b', rfl⟩
  have hg'_pos : 0 < g' := hg'_def ▸ Nat.gcd_pos_of_pos_left b' ha'
  obtain ⟨u, ha'_eq⟩ : ∃ u, a' = g' * u := by
    have hd : g' ∣ a' := hg'_def ▸ Nat.gcd_dvd_left a' b'
    exact ⟨a' / g', (Nat.mul_div_cancel' hd).symm⟩
  obtain ⟨v, hb'_eq⟩ : ∃ v, b' = g' * v := by
    have hd : g' ∣ b' := hg'_def ▸ Nat.gcd_dvd_right a' b'
    exact ⟨b' / g', (Nat.mul_div_cancel' hd).symm⟩
  have hu_pos : 0 < u := by nlinarith
  have hv_pos : 0 < v := by nlinarith
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.Coprime]
    have h := Nat.gcd_mul_left g' u v
    rw [← ha'_eq, ← hb'_eq, hg'_def] at h
    exact Nat.eq_of_mul_eq_mul_left hg'_pos (h.symm.trans (Nat.mul_one g').symm)
  obtain ⟨w, hw_def⟩ : ∃ w, w = 2 * g' * u * v + u + v := ⟨2 * g' * u * v + u + v, rfl⟩
  have hn_pq : 2 * ((p * q - 1) / 2) + 1 = p * q := by
    have hp_eq : p = 2 * a' + 1 := by omega
    have hq_eq : q = 2 * b' + 1 := by omega
    have hpq_eq : p * q = 2 * (2 * a' * b' + a' + b') + 1 := by rw [hp_eq, hq_eq]; ring
    omega
  have hn_gw : (p * q - 1) / 2 = g' * w := by
    have hp_eq : p = 2 * (g' * u) + 1 := by omega
    have hq_eq : q = 2 * (g' * v) + 1 := by omega
    have hpq_eq : p * q = 2 * (g' * w) + 1 := by rw [hp_eq, hq_eq, hw_def]; ring
    omega
  obtain ⟨hunits, hpassing⟩ := units_and_passing_bij hp hq hp2 hpq
  unfold OMA.S_oeis_a393131.a
  rw [hn_pq]
  change ((Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))).card /
    (((Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))).filter (fun r =>
      (Int.ofNat r ^ ((p * q - 1) / 2)) % ((p * q : ℕ) : ℤ) =
        OMA.S_oeis_a393131.jacobiOfUnit r (p * q) % ((p * q : ℕ) : ℤ))).card = _
  rw [hunits, hpassing]
  have hp1 : p - 1 = 2 * (g' * u) := by rw [ha'p, ha'_eq]
  have hq1 : q - 1 = 2 * (g' * v) := by rw [hb'q, hb'_eq]
  rw [hp1, hq1, hn_gw]
  have ha2 : 2 * (g' * u) / 2 = g' * u := by omega
  have hb2 : 2 * (g' * v) / 2 = g' * v := by omega
  rw [ha2, hb2]
  let a := 2 * (g' * u)
  let b := 2 * (g' * v)
  let n := g' * w
  let grid := Finset.range a ×ˢ Finset.range b
  let P_plus : ℕ × ℕ → Prop := fun ij => (ij.1 + ij.2) % 2 = 0 ∧ a ∣ ij.1 * n ∧ b ∣ ij.2 * n
  let P_minus : ℕ × ℕ → Prop := fun ij =>
    (ij.1 + ij.2) % 2 = 1 ∧ (ij.1 * n) % a = g' * u ∧ (ij.2 * n) % b = g' * v
  have hsplit : (grid.filter (fun ij => P_plus ij ∨ P_minus ij)).card =
      (grid.filter P_plus).card + (grid.filter P_minus).card := by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun ij _ h1 h2 => by dsimp [P_plus, P_minus] at h1 h2; omega
  have hplus_eq : grid.filter P_plus =
      (plusSet a n 0 ×ˢ plusSet b n 0) ∪ (plusSet a n 1 ×ˢ plusSet b n 1) := by
    ext ⟨i, j⟩
    simp only [grid, P_plus, plusSet, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hia, hjb⟩, hpar, hda, hdb⟩
      rcases (show (i % 2 = 0 ∧ j % 2 = 0) ∨ (i % 2 = 1 ∧ j % 2 = 1) by omega) with ⟨hi0, hj0⟩ | ⟨hi1, hj1⟩
      · exact Or.inl ⟨⟨hia, hda, hi0⟩, ⟨hjb, hdb, hj0⟩⟩
      · exact Or.inr ⟨⟨hia, hda, hi1⟩, ⟨hjb, hdb, hj1⟩⟩
    · rintro (⟨⟨hia, hda, hi0⟩, ⟨hjb, hdb, hj0⟩⟩ | ⟨⟨hia, hda, hi1⟩, ⟨hjb, hdb, hj1⟩⟩) <;>
        exact ⟨⟨hia, hjb⟩, by omega, hda, hdb⟩
  have hplus_card : (grid.filter P_plus).card =
      (plusSet a n 0).card * (plusSet b n 0).card + (plusSet a n 1).card * (plusSet b n 1).card := by
    rw [hplus_eq, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ h0 h1 => ?_
    simp only [plusSet, Finset.mem_product, Finset.mem_filter] at h0 h1
    omega
  have hminus_eq : grid.filter P_minus =
      (minusSet a (g' * u) n 0 ×ˢ minusSet b (g' * v) n 1) ∪
      (minusSet a (g' * u) n 1 ×ˢ minusSet b (g' * v) n 0) := by
    ext ⟨i, j⟩
    simp only [grid, P_minus, minusSet, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨hia, hjb⟩, hpar, hda, hdb⟩
      rcases (show (i % 2 = 0 ∧ j % 2 = 1) ∨ (i % 2 = 1 ∧ j % 2 = 0) by omega) with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · exact Or.inl ⟨⟨hia, hda, hi0⟩, ⟨hjb, hdb, hj1⟩⟩
      · exact Or.inr ⟨⟨hia, hda, hi1⟩, ⟨hjb, hdb, hj0⟩⟩
    · rintro (⟨⟨hia, hda, hi0⟩, ⟨hjb, hdb, hj1⟩⟩ | ⟨⟨hia, hda, hi1⟩, ⟨hjb, hdb, hj0⟩⟩) <;>
        exact ⟨⟨hia, hjb⟩, by omega, hda, hdb⟩
  have hminus_card : (grid.filter P_minus).card =
      (minusSet a (g' * u) n 0).card * (minusSet b (g' * v) n 1).card +
      (minusSet a (g' * u) n 1).card * (minusSet b (g' * v) n 0).card := by
    rw [hminus_eq, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
    refine Finset.disjoint_left.mpr fun ⟨i, j⟩ h0 h1 => ?_
    simp only [minusSet, Finset.mem_product, Finset.mem_filter] at h0 h1
    omega
  have hw_symm : w = 2 * g' * v * u + v + u := by rw [hw_def]; ring
  have hcA := one_dim_cards_aux hg'_pos hu_pos hcop_uv hw_def
  have hcB := one_dim_cards_aux hg'_pos hv_pos hcop_uv.symm hw_symm
  rw [add_comm v u] at hcB
  have hpass_val : (grid.filter (fun ij => P_plus ij ∨ P_minus ij)).card = 2 * g' ^ 2 := by
    rw [hsplit, hplus_card, hminus_card]
    dsimp [a, b, n]
    by_cases huv : (u + v) % 2 = 0
    · rw [if_pos huv] at hcA hcB
      rw [hcA.1, hcB.1, hcA.2.1, hcB.2.1, hcA.2.2.1, hcB.2.2.2, hcA.2.2.2, hcB.2.2.1]
      ring
    · rw [if_neg huv] at hcA hcB
      rw [hcA.1, hcB.1, hcA.2.1, hcB.2.1, hcA.2.2.1, hcB.2.2.2, hcA.2.2.2, hcB.2.2.1]
      rcases (show (u % 2 = 0 ∧ v % 2 = 1) ∨ (u % 2 = 1 ∧ v % 2 = 0) by omega) with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · simp [hu0, hv1]; ring
      · simp [hu1, hv0]; ring
  change a * b / (grid.filter (fun ij => P_plus ij ∨ P_minus ij)).card = 2 * a * b / (Nat.gcd a b) ^ 2
  rw [hpass_val]
  have hgcd_ab : Nat.gcd a b = 2 * g' := by
    dsimp [a, b]
    rw [← ha'_eq, ← hb'_eq, Nat.gcd_mul_left, hg'_def]
  rw [hgcd_ab]
  have hab1 : a * b = (2 * u * v) * (2 * g' ^ 2) := by dsimp [a, b]; ring
  have hab2 : 2 * a * b = (2 * u * v) * ((2 * g') ^ 2) := by dsimp [a, b]; ring
  rw [hab1, hab2, Nat.mul_div_cancel _ (by positivity : 0 < 2 * g' ^ 2),
    Nat.mul_div_cancel _ (by positivity : 0 < (2 * g') ^ 2)]

end BetaH3

theorem OMA.solution : OMA.R_oeis_a393131_R1.H3 := BetaH3.prove_H3
