import OMAReductions.R_oeis_a393131_R1

-- Step oeis-a393131.R1.H1: hypothesis H1 of reduction oeis-a393131.R1
-- Credit: @Qwert-ly

section

private lemma zmod_natCast_eq_zero_iff_dvd (r p : ℕ) :
    (r : ZMod p) = 0 ↔ p ∣ r := by
  have h := ZMod.natCast_eq_natCast_iff r 0 p
  rw [Nat.cast_zero] at h
  rw [h, Nat.ModEq, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]

private lemma natCast_zmod_ne_zero_of_coprime {r p : ℕ} (hp : p.Prime) (hrp : Nat.Coprime r p) :
    (r : ZMod p) ≠ 0 := by
  intro h0
  rw [zmod_natCast_eq_zero_iff_dvd] at h0
  exact hp.not_dvd_one (hrp.gcd_eq_one ▸ Nat.dvd_gcd h0 (dvd_refl p))

private lemma dvd_of_squarefree_of_prime_dvd {m k : ℕ} (hm : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) : m ∣ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · exact absurd hm not_squarefree_zero
    rcases eq_or_ne m 1 with rfl | hm1
    · exact one_dvd k
    obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hm1
    have hsq_q : Squarefree q := hm.squarefree_of_dvd (dvd_mul_left q p)
    have hpq : ¬ p ∣ q := by
      rintro ⟨r, rfl⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hm p ⟨r, (Nat.mul_assoc p p r).symm⟩))
    have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hpq
    have hq0 : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul hm0)
    exact hcop.mul_dvd_of_dvd_of_dvd (h p hp (dvd_mul_right p q))
      (ih q (lt_mul_of_one_lt_left hq0 hp.one_lt) hsq_q
        (fun r hr hrq => h r hr (dvd_mul_of_dvd_right hrq p)))

private lemma pow_mod_eq_one_of_special {n r : ℕ} (hn : 1 ≤ n)
    (hm_sq : Squarefree (2 * n + 1))
    (hDiv : ∀ p : ℕ, p.Prime → p ∣ 2 * n + 1 → p - 1 ∣ n)
    (hr : Nat.Coprime r (2 * n + 1)) :
    (Int.ofNat r ^ n) % ((2 * n + 1 : ℕ) : ℤ) = 1 := by
  set m := 2 * n + 1
  have hm_ge : 3 ≤ m := by omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0, Nat.coprime_zero_left] at hr; omega)
  have hpow_ge : 1 ≤ r ^ n := Nat.one_le_pow n r hr_pos
  have hdvd : m ∣ r ^ n - 1 := by
    refine dvd_of_squarefree_of_prime_dvd hm_sq (fun p hp hpm => ?_)
    have : Fact p.Prime := ⟨hp⟩
    have hr_ne : (r : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_coprime hp (hr.coprime_dvd_right hpm)
    obtain ⟨t, ht⟩ := hDiv p hp hpm
    have hpow1 : (r : ZMod p) ^ n = 1 := by
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hr_ne, one_pow]
    rw [← zmod_natCast_eq_zero_iff_dvd]
    have hcast : ((r ^ n - 1 : ℕ) : ZMod p) + 1 = ((r ^ n : ℕ) : ZMod p) := by
      have hsub : (r ^ n - 1) + 1 = r ^ n := Nat.sub_add_cancel hpow_ge
      simpa [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod p)) hsub
    rw [Nat.cast_pow, hpow1] at hcast
    exact add_right_cancel (hcast.trans (zero_add 1).symm)
  obtain ⟨k, hk⟩ := hdvd
  have hrn : r ^ n = 1 + m * k := by omega
  have hcast_z : Int.ofNat r ^ n = 1 + (m : ℤ) * (k : ℤ) := by
    have h1 : Int.ofNat r ^ n = ((r ^ n : ℕ) : ℤ) := by simp
    rw [h1, hrn, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  rw [hcast_z, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

private def legFactor (r p : ℕ) : ℤ :=
  if (List.range p).any (fun x => (x * x) % p == r % p) then 1 else -1

private lemma jacobiOfUnit_eq_prod (r m : ℕ) :
    OMA.S_oeis_a393131.jacobiOfUnit r m = (m.primeFactorsList.map (legFactor r)).prod := rfl

private lemma legFactor_eq_quadraticChar {r p : ℕ} [Fact p.Prime] (hrp : (r : ZMod p) ≠ 0) :
    legFactor r p = quadraticChar (ZMod p) (r : ZMod p) := by
  have hiff : ((List.range p).any (fun x => (x * x) % p == r % p)) = true ↔ IsSquare (r : ZMod p) := by
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨(x : ZMod p), ?_⟩
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact hx.symm
    · rintro ⟨z, hz⟩
      refine ⟨z.val, ZMod.val_lt z, ?_⟩
      have hzv : ((z.val * z.val : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, hz]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hzv
  unfold legFactor
  rw [quadraticChar_apply, quadraticCharFun, if_neg hrp]
  by_cases hsq : IsSquare (r : ZMod p)
  · rw [if_pos hsq, if_pos (hiff.mpr hsq)]
  · rw [if_neg hsq, if_neg (mt hiff.mp hsq)]

private lemma list_prod_pm_one {l : List ℕ} {f : ℕ → ℤ}
    (hf : ∀ x ∈ l, f x = 1 ∨ f x = -1) :
    (l.map f).prod = 1 ∨ (l.map f).prod = -1 := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases hf a List.mem_cons_self with ha | ha <;>
      rcases ih (fun x hx => hf x (List.mem_cons_of_mem a hx)) with ht | ht <;>
      simp [ha, ht]

private lemma jacobiOfUnit_dichotomy (r m : ℕ) :
    OMA.S_oeis_a393131.jacobiOfUnit r m = 1 ∨ OMA.S_oeis_a393131.jacobiOfUnit r m = -1 := by
  rw [jacobiOfUnit_eq_prod]
  refine list_prod_pm_one (fun p _ => ?_)
  unfold legFactor
  split_ifs <;> simp

private lemma list_prod_map_one {l : List ℕ} {f : ℕ → ℤ}
    (hf : ∀ x ∈ l, f x = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, hf a List.mem_cons_self,
      ih (fun x hx => hf x (List.mem_cons_of_mem a hx)), one_mul]

private lemma jacobiOfUnit_one (m : ℕ) : OMA.S_oeis_a393131.jacobiOfUnit 1 m = 1 := by
  rw [jacobiOfUnit_eq_prod]
  refine list_prod_map_one (fun p hp => ?_)
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  have : Fact p.Prime := ⟨hprime⟩
  rw [legFactor_eq_quadraticChar (by simp), Nat.cast_one, map_one]

private lemma list_prod_map_mul {l : List ℕ} {f g h : ℕ → ℤ}
    (hfg : ∀ x ∈ l, h x = f x * g x) :
    (l.map h).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, hfg a List.mem_cons_self,
      ih (fun x hx => hfg x (List.mem_cons_of_mem a hx))]
    exact mul_mul_mul_comm _ _ _ _

private lemma jacobiOfUnit_mul_mod {a b m : ℕ} (ha : Nat.Coprime a m) (hb : Nat.Coprime b m) :
    OMA.S_oeis_a393131.jacobiOfUnit ((a * b) % m) m =
      OMA.S_oeis_a393131.jacobiOfUnit a m * OMA.S_oeis_a393131.jacobiOfUnit b m := by
  rw [jacobiOfUnit_eq_prod, jacobiOfUnit_eq_prod, jacobiOfUnit_eq_prod]
  refine list_prod_map_mul (fun p hp_mem => ?_)
  have hp := Nat.prime_of_mem_primeFactorsList hp_mem
  have hpm := Nat.dvd_of_mem_primeFactorsList hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have hap : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_coprime hp (ha.coprime_dvd_right hpm)
  have hbp : (b : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_coprime hp (hb.coprime_dvd_right hpm)
  have hab_mod : (((a * b) % m : ℕ) : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
    have hmod : ((a * b) % m) ≡ a * b [MOD p] := Nat.mod_mod_of_dvd (a * b) hpm
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod, Nat.cast_mul]
  have habp : (((a * b) % m : ℕ) : ZMod p) ≠ 0 := by
    rw [hab_mod]
    exact mul_ne_zero hap hbp
  rw [legFactor_eq_quadraticChar habp, legFactor_eq_quadraticChar hap,
    legFactor_eq_quadraticChar hbp, hab_mod, map_mul]

private lemma list_prod_unique_neg_one {l : List ℕ} {f : ℕ → ℤ} {p₀ : ℕ}
    (hnodup : l.Nodup) (hmem : p₀ ∈ l) (hp₀ : f p₀ = -1)
    (hother : ∀ p ∈ l, p ≠ p₀ → f p = 1) :
    (l.map f).prod = -1 := by
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hmem with rfl | ht_mem
    · have h1 : (t.map f).prod = 1 := list_prod_map_one (fun p hp =>
        hother p (List.mem_cons_of_mem p₀ hp) (fun heq => hnodup.1 (heq ▸ hp)))
      rw [hp₀, h1, mul_one]
    · have hne : a ≠ p₀ := fun heq => hnodup.1 (heq ▸ ht_mem)
      rw [hother a List.mem_cons_self hne,
        ih hnodup.2 ht_mem (fun p hp => hother p (List.mem_cons_of_mem a hp)), one_mul]

private lemma exists_unit_jacobi_neg_one {m : ℕ} (hm_ge : 3 ≤ m) (hm_odd : m % 2 = 1)
    (hm_sq : Squarefree m) :
    ∃ g < m, Nat.Coprime g m ∧ OMA.S_oeis_a393131.jacobiOfUnit g m = -1 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  obtain ⟨p₀, hp₀, hp₀m⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨q, hmq⟩ := hp₀m
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hmq; exact hm0 hmq
  have hp₀_not_dvd_q : ¬ p₀ ∣ q := by
    rintro ⟨r, rfl⟩
    rw [← Nat.mul_assoc] at hmq
    exact hp₀.ne_one (Nat.isUnit_iff.mp (hm_sq p₀ ⟨r, hmq⟩))
  have hcop_pq : Nat.Coprime p₀ q := hp₀.coprime_iff_not_dvd.mpr hp₀_not_dvd_q
  have hp₀_ne2 : p₀ ≠ 2 := by
    rintro rfl
    omega
  have : Fact p₀.Prime := ⟨hp₀⟩
  have hchar : ringChar (ZMod p₀) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp₀_ne2
  obtain ⟨z, hz⟩ := quadraticChar_exists_neg_one (F := ZMod p₀) hchar
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [quadraticChar_zero] at hz
    omega
  have hzv_ne0 : (z.val : ZMod p₀) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
  have hap₀ : Nat.Coprime z.val p₀ := by
    rw [Nat.coprime_comm, hp₀.coprime_iff_not_dvd]
    rwa [← zmod_natCast_eq_zero_iff_dvd]
  let cr := Nat.chineseRemainder hcop_pq z.val 1
  refine ⟨cr.val, ?_, ?_, ?_⟩
  · rw [hmq]
    exact Nat.chineseRemainder_lt_mul hcop_pq z.val 1 hp₀.ne_zero hq0
  · rw [hmq]
    have hgp₀ : Nat.Coprime cr.val p₀ := by
      rw [Nat.Coprime, cr.prop.1.gcd_eq]
      exact hap₀
    have hgq : Nat.Coprime cr.val q := by
      rw [Nat.Coprime, cr.prop.2.gcd_eq, Nat.gcd_one_left]
    exact hgp₀.mul_right hgq
  · rw [jacobiOfUnit_eq_prod]
    refine list_prod_unique_neg_one hm_sq.nodup_primeFactorsList
      ((Nat.mem_primeFactorsList hm0).mpr ⟨hp₀, ⟨q, hmq⟩⟩) ?_ ?_
    · have hgz : (cr.val : ZMod p₀) = z := by
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr cr.prop.1, ZMod.natCast_zmod_val]
      have hg_ne0 : (cr.val : ZMod p₀) ≠ 0 := by rw [hgz]; exact hz0
      rw [legFactor_eq_quadraticChar hg_ne0, hgz, hz]
    · intro p hp_mem hne
      have hp := Nat.prime_of_mem_primeFactorsList hp_mem
      have hpm := Nat.dvd_of_mem_primeFactorsList hp_mem
      have : Fact p.Prime := ⟨hp⟩
      have hcop_pp₀ : Nat.Coprime p p₀ := (Nat.coprime_primes hp hp₀).mpr hne
      have hpq' : p ∣ q := hcop_pp₀.dvd_of_dvd_mul_left (hmq ▸ hpm)
      have hgp1 : cr.val ≡ 1 [MOD p] := cr.prop.2.of_dvd hpq'
      have hgz1 : (cr.val : ZMod p) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff cr.val 1 p).mpr hgp1
      have hg_ne0 : (cr.val : ZMod p) ≠ 0 := by rw [hgz1]; exact one_ne_zero
      rw [legFactor_eq_quadraticChar hg_ne0, hgz1, map_one]

end

theorem OMA.solution : OMA.R_oeis_a393131_R1.H1 := by
  intro n hn hm_sq _ hDiv
  unfold OMA.S_oeis_a393131.a
  dsimp only
  set m := 2 * n + 1
  have hm_ge : 3 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by omega
  have : NeZero m := ⟨by omega⟩
  set units := (Finset.range m).filter (fun r => Nat.Coprime r m)
  let P : ℕ → Prop := fun r =>
    (Int.ofNat r ^ n) % (m : ℤ) = OMA.S_oeis_a393131.jacobiOfUnit r m % (m : ℤ)
  set passing := units.filter P
  set nonpassing := units.filter (fun r => ¬ P r)
  have hdisj : Disjoint passing nonpassing :=
    Finset.disjoint_left.mpr (fun _ hp hnp =>
      (Finset.mem_filter.mp hnp).2 (Finset.mem_filter.mp hp).2)
  have hunion : passing ∪ nonpassing = units := by
    ext x
    simp only [Finset.mem_union, passing, nonpassing, Finset.mem_filter]
    by_cases hPx : P x <;> simp [hPx]
  have hpart : passing.card + nonpassing.card = units.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hP_iff : ∀ r ∈ units, P r ↔ OMA.S_oeis_a393131.jacobiOfUnit r m = 1 := by
    intro r hr
    have hcop : Nat.Coprime r m := (Finset.mem_filter.mp hr).2
    have hpow := pow_mod_eq_one_of_special hn hm_sq hDiv hcop
    dsimp only [P]
    rw [hpow]
    rcases jacobiOfUnit_dichotomy r m with hj1 | hjm1
    · rw [hj1, Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [hjm1]
      constructor
      · intro heq
        have hmod : ((-1 : ℤ) % (m : ℤ)) = (m : ℤ) - 1 := by
          have h1 : (-1 : ℤ) = ((m : ℤ) - 1) + (m : ℤ) * (-1) := by omega
          rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · intro h1; omega
  obtain ⟨g, _, hg_cop, hg_jac⟩ := exists_unit_jacobi_neg_one hm_ge hm_odd hm_sq
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime g hg_cop
  let g' : ℕ := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hgg' : (g * g') % m = 1 := by
    have hu : ((g : ZMod m) * (g' : ZMod m)) = 1 := by
      dsimp only [g']
      rw [ZMod.natCast_zmod_val]
      exact Units.mul_inv u
    have hmod : (g * g') % m = 1 % m :=
      (ZMod.natCast_eq_natCast_iff (g * g') 1 m).mp (by simpa [Nat.cast_mul] using hu)
    rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
  have hg'g : (g' * g) % m = 1 := by rw [Nat.mul_comm, hgg']
  have hg'_cop : Nat.Coprime g' m := by
    exact Nat.coprime_of_mul_modEq_one g (by
      change (g' * g) % m = 1 % m
      rw [hg'g, Nat.mod_eq_of_lt (by omega : 1 < m)])
  have hg'_jac : OMA.S_oeis_a393131.jacobiOfUnit g' m = -1 := by
    have h1 := jacobiOfUnit_mul_mod hg_cop hg'_cop
    rw [hgg', jacobiOfUnit_one, hg_jac] at h1
    omega
  have hmul_inv : ∀ a b x : ℕ, (a * b) % m = 1 → x < m → (a * ((b * x) % m)) % m = x := by
    intro a b x hab hx
    calc
      (a * ((b * x) % m)) % m
          = (a % m) * (((b * x) % m) % m) % m := Nat.mul_mod ..
      _ = (a % m) * ((b * x) % m) % m := by rw [Nat.mod_mod]
      _ = (a * (b * x)) % m := (Nat.mul_mod a (b * x) m).symm
      _ = ((a * b) * x) % m := by rw [Nat.mul_assoc]
      _ = (((a * b) % m) * (x % m)) % m := Nat.mul_mod (a * b) x m
      _ = (1 * x) % m := by rw [hab, Nat.mod_eq_of_lt hx]
      _ = x := by rw [Nat.one_mul, Nat.mod_eq_of_lt hx]
  have hbij : passing.card = nonpassing.card := by
    refine Finset.card_bij' (fun r _ => (g * r) % m) (fun s _ => (g' * s) % m) ?_ ?_ ?_ ?_
    · intro r hr
      have hr_u : r ∈ units := (Finset.mem_filter.mp hr).1
      have hr_P : P r := (Finset.mem_filter.mp hr).2
      have hr_cop : Nat.Coprime r m := (Finset.mem_filter.mp hr_u).2
      have hr_jac : OMA.S_oeis_a393131.jacobiOfUnit r m = 1 := (hP_iff r hr_u).mp hr_P
      have hgr_cop : Nat.Coprime ((g * r) % m) m := by
        rw [Nat.Coprime, (Nat.mod_modEq (g * r) m).gcd_eq]
        exact hg_cop.mul_left hr_cop
      have hgr_u : (g * r) % m ∈ units :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hgr_cop⟩
      refine Finset.mem_filter.mpr ⟨hgr_u, ?_⟩
      rw [hP_iff _ hgr_u, jacobiOfUnit_mul_mod hg_cop hr_cop, hg_jac, hr_jac]
      omega
    · intro s hs
      have hs_u : s ∈ units := (Finset.mem_filter.mp hs).1
      have hs_nP : ¬ P s := (Finset.mem_filter.mp hs).2
      have hs_cop : Nat.Coprime s m := (Finset.mem_filter.mp hs_u).2
      have hs_jac1 : OMA.S_oeis_a393131.jacobiOfUnit s m ≠ 1 := mt (hP_iff s hs_u).mpr hs_nP
      have hs_jac : OMA.S_oeis_a393131.jacobiOfUnit s m = -1 :=
        (jacobiOfUnit_dichotomy s m).resolve_left hs_jac1
      have hg's_cop : Nat.Coprime ((g' * s) % m) m := by
        rw [Nat.Coprime, (Nat.mod_modEq (g' * s) m).gcd_eq]
        exact hg'_cop.mul_left hs_cop
      have hg's_u : (g' * s) % m ∈ units :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), hg's_cop⟩
      refine Finset.mem_filter.mpr ⟨hg's_u, ?_⟩
      rw [hP_iff _ hg's_u, jacobiOfUnit_mul_mod hg'_cop hs_cop, hg'_jac, hs_jac]
      omega
    · intro r hr
      exact hmul_inv g' g r hg'g (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
    · intro s hs
      exact hmul_inv g g' s hgg' (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1)
  have h1_u : 1 ∈ units :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left m⟩
  have h1_p : 1 ∈ passing :=
    Finset.mem_filter.mpr ⟨h1_u, (hP_iff 1 h1_u).mpr (jacobiOfUnit_one m)⟩
  have hpos : 0 < passing.card := Finset.card_pos.mpr ⟨1, h1_p⟩
  have hcard : units.card = 2 * passing.card := by omega
  rw [hcard, Nat.mul_div_cancel _ hpos]
