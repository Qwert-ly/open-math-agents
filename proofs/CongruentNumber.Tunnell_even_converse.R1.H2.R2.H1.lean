import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2

-- Step CongruentNumber.Tunnell_even_converse.R1.H2.R2.H1: hypothesis H1 of reduction CongruentNumber.Tunnell_even_converse.R1.H2.R2
-- Credit: @Qwert-ly

namespace OMA.P_CongruentNumber_Tunnell_even_converse_R1_H2_R2_H1

open scoped BigOperators

private lemma exists_unique_four_sq_add_sq {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5) :
    ∃! ab : ℕ × ℕ, 0 < ab.1 ∧ 0 < ab.2 ∧ 4 * ab.1 ^ 2 + ab.2 ^ 2 = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega : p % 4 ≠ 3)
  have hpar : (Even u ∧ Odd v) ∨ (Odd u ∧ Even v) := by
    by_cases hu : Even u <;> by_cases hv : Even v
    · obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
      have : (u ^ 2 + v ^ 2) % 2 = 0 := by rw [ha, hb]; ring_nf; omega
      omega
    · exact Or.inl ⟨hu, Nat.not_even_iff_odd.mp hv⟩
    · exact Or.inr ⟨Nat.not_even_iff_odd.mp hu, hv⟩
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hu
      obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hv
      have : (u ^ 2 + v ^ 2) % 2 = 0 := by rw [ha, hb]; ring_nf; omega
      omega
  have hex : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 4 * a ^ 2 + b ^ 2 = p := by
    rcases hpar with ⟨⟨a, ha⟩, hv⟩ | ⟨hu, ⟨a, ha⟩⟩
    · have heq : 4 * a ^ 2 + v ^ 2 = p := by
        have : u = 2 * a := by omega
        rw [this] at huv; linarith
      have ha0 : 0 < a := by
        by_contra h0
        have ha' : a = 0 := by omega
        rw [ha'] at heq
        have hv2 : v * v = p := by nlinarith
        have hd : v ∣ p := ⟨v, hv2.symm⟩
        rcases hp.eq_one_or_self_of_dvd v hd with rfl | rfl
        · norm_num at heq; omega
        · nlinarith [hp.two_le]
      have hv0 : 0 < v := by
        obtain ⟨k, hk⟩ := hv; omega
      exact ⟨a, v, ha0, hv0, heq⟩
    · have heq : 4 * a ^ 2 + u ^ 2 = p := by
        have : v = 2 * a := by omega
        rw [this] at huv; linarith
      have ha0 : 0 < a := by
        by_contra h0
        have ha' : a = 0 := by omega
        rw [ha'] at heq
        have hu2 : u * u = p := by nlinarith
        have hd : u ∣ p := ⟨u, hu2.symm⟩
        rcases hp.eq_one_or_self_of_dvd u hd with rfl | rfl
        · norm_num at heq; omega
        · nlinarith [hp.two_le]
      have hu0 : 0 < u := by
        obtain ⟨k, hk⟩ := hu; omega
      exact ⟨a, u, ha0, hu0, heq⟩
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := hex
  refine ⟨(a₀, b₀), ⟨ha₀, hb₀, h₀⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  dsimp only at ha hb hab
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1Z : (2 * (a : ℤ)) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by
    have : 4 * (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
    linarith
  have h2Z : (2 * (a₀ : ℤ)) ^ 2 + (b₀ : ℤ) ^ 2 = (p : ℤ) := by
    have : 4 * (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h₀
    linarith
  set u₁ : ℤ := 2 * (a : ℤ)
  set u₂ : ℤ := 2 * (a₀ : ℤ)
  have hu₁ : 0 < u₁ := by positivity
  have hu₂ : 0 < u₂ := by positivity
  have hbZ : 0 < (b : ℤ) := by positivity
  have hb₀Z : 0 < (b₀ : ℤ) := by positivity
  have hprod : (u₁ * (b₀ : ℤ) - u₂ * (b : ℤ)) * (u₁ * (b₀ : ℤ) + u₂ * (b : ℤ)) =
      (p : ℤ) * (u₁ ^ 2 - u₂ ^ 2) := by
    nlinarith only [h1Z, h2Z]
  have hdvd : (p : ℤ) ∣ (u₁ * (b₀ : ℤ) - u₂ * (b : ℤ)) * (u₁ * (b₀ : ℤ) + u₂ * (b : ℤ)) :=
    ⟨u₁ ^ 2 - u₂ ^ 2, hprod⟩
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  rcases hpZ.dvd_or_dvd hdvd with hsub | hadd
  · have hlt1 : u₁ * (b₀ : ℤ) < (p : ℤ) := by
      have hu1_sq : u₁ ^ 2 < (p : ℤ) := by nlinarith only [h1Z, hbZ]
      have hb0_sq : (b₀ : ℤ) ^ 2 < (p : ℤ) := by nlinarith only [h2Z, hu₂]
      have hu1_pos : 0 < u₁ ^ 2 := by positivity
      have hb0_pos : 0 < (b₀ : ℤ) ^ 2 := by positivity
      have hsq : (u₁ * (b₀ : ℤ)) ^ 2 < (p : ℤ) ^ 2 := by
        calc
          (u₁ * (b₀ : ℤ)) ^ 2 = u₁ ^ 2 * (b₀ : ℤ) ^ 2 := by ring
          _ < (p : ℤ) * (p : ℤ) := by nlinarith only [hu1_sq, hb0_sq, hu1_pos, hb0_pos]
          _ = (p : ℤ) ^ 2 := by ring
      nlinarith only [hsq, hu₁, hb₀Z, hppos]
    have hlt2 : u₂ * (b : ℤ) < (p : ℤ) := by
      have hu2_sq : u₂ ^ 2 < (p : ℤ) := by nlinarith only [h2Z, hb₀Z]
      have hb_sq : (b : ℤ) ^ 2 < (p : ℤ) := by nlinarith only [h1Z, hu₁]
      have hu2_pos : 0 < u₂ ^ 2 := by positivity
      have hb_pos : 0 < (b : ℤ) ^ 2 := by positivity
      have hsq : (u₂ * (b : ℤ)) ^ 2 < (p : ℤ) ^ 2 := by
        calc
          (u₂ * (b : ℤ)) ^ 2 = u₂ ^ 2 * (b : ℤ) ^ 2 := by ring
          _ < (p : ℤ) * (p : ℤ) := by nlinarith only [hu2_sq, hb_sq, hu2_pos, hb_pos]
          _ = (p : ℤ) ^ 2 := by ring
      nlinarith only [hsq, hu₂, hbZ, hppos]
    obtain ⟨q, hq⟩ := hsub
    have hq0 : q = 0 := by nlinarith only [hq, hlt1, hlt2, hu₁, hu₂, hbZ, hb₀Z]
    have heq0 : u₁ * (b₀ : ℤ) = u₂ * (b : ℤ) := by nlinarith only [hq, hq0]
    have husq : (p : ℤ) * u₁ ^ 2 = (p : ℤ) * u₂ ^ 2 := by
      calc
        (p : ℤ) * u₁ ^ 2 = (u₂ ^ 2 + (b₀ : ℤ) ^ 2) * u₁ ^ 2 := by rw [h2Z]
        _ = u₂ ^ 2 * u₁ ^ 2 + (u₁ * (b₀ : ℤ)) ^ 2 := by ring
        _ = u₂ ^ 2 * u₁ ^ 2 + (u₂ * (b : ℤ)) ^ 2 := by rw [heq0]
        _ = (u₁ ^ 2 + (b : ℤ) ^ 2) * u₂ ^ 2 := by ring
        _ = (p : ℤ) * u₂ ^ 2 := by rw [h1Z]
    have hu_sq : u₁ ^ 2 = u₂ ^ 2 := mul_left_cancel₀ (ne_of_gt hppos) husq
    have hu_eq : u₁ = u₂ := by nlinarith only [hu_sq, hu₁, hu₂]
    have ha_eq : a = a₀ := by omega
    have hb_eq : b = b₀ := by nlinarith only [hab, h₀, ha_eq]
    exact Prod.ext ha_eq hb_eq
  · have hbrah : (u₁ * u₂ - (b : ℤ) * (b₀ : ℤ)) ^ 2 + (u₁ * (b₀ : ℤ) + u₂ * (b : ℤ)) ^ 2 =
        (p : ℤ) ^ 2 := by
      nlinarith only [h1Z, h2Z]
    have hpos : 0 < u₁ * (b₀ : ℤ) + u₂ * (b : ℤ) := by positivity
    have hle : u₁ * (b₀ : ℤ) + u₂ * (b : ℤ) ≤ (p : ℤ) := by
      nlinarith only [hbrah, sq_nonneg (u₁ * u₂ - (b : ℤ) * (b₀ : ℤ)), hpos]
    obtain ⟨q, hq⟩ := hadd
    have hq1 : q = 1 := by nlinarith only [hq, hpos, hle]
    have heqp : u₁ * (b₀ : ℤ) + u₂ * (b : ℤ) = (p : ℤ) := by nlinarith only [hq, hq1]
    have hzero : u₁ * u₂ = (b : ℤ) * (b₀ : ℤ) := by nlinarith only [hbrah, heqp]
    have hnat : 4 * a * a₀ = b * b₀ := by
      have : (4 * a * a₀ : ℤ) = (b * b₀ : ℤ) := by dsimp [u₁, u₂] at hzero; linarith
      exact_mod_cast this
    have hbodd : b % 2 = 1 := by
      have : b ^ 2 % 2 = 1 := by omega
      by_contra h
      have h0 : b % 2 = 0 := by omega
      have : b ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
      omega
    have hb₀odd : b₀ % 2 = 1 := by
      have : b₀ ^ 2 % 2 = 1 := by omega
      by_contra h
      have h0 : b₀ % 2 = 0 := by omega
      have : b₀ ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
      omega
    have hmulodd : (b * b₀) % 2 = 1 := by rw [Nat.mul_mod, hbodd, hb₀odd]
    have hmuleven : (b * b₀) % 2 = 0 := by
      rw [← hnat, show 4 * a * a₀ = 2 * (2 * a * a₀) by ring]
      omega
    omega

private lemma card_mod_eight {p k : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hk : 8 ∣ k) (hkpos : 0 < k) :
    let B := Finset.Icc (-(p : ℤ)) (p : ℤ)
    let F := (B ×ˢ B ×ˢ B).filter fun t : ℤ × ℤ × ℤ =>
      4 * t.1 ^ 2 + t.2.1 ^ 2 + (k : ℤ) * t.2.2 ^ 2 = (p : ℤ)
    F.card % 8 = 4 := by
  intro B F
  have hxy_ne : ∀ t ∈ F, t.1 ≠ 0 ∧ t.2.1 ≠ 0 := by
    rintro ⟨x, y, z⟩ ht
    simp only [F, Finset.mem_filter] at ht
    have heq : 4 * x ^ 2 + y ^ 2 + (k : ℤ) * z ^ 2 = (p : ℤ) := ht.2
    obtain ⟨k', rfl⟩ := hk
    have heq' : 4 * x ^ 2 + y ^ 2 + 8 * ((k' : ℤ) * z ^ 2) = (p : ℤ) := by
      push_cast at heq
      linarith
    have hyodd : y % 2 = 1 := by
      have : (y ^ 2) % 2 = 1 := by omega
      by_contra h
      have h0 : y % 2 = 0 := by omega
      have h2 : (y ^ 2) % 2 = 0 := by rw [pow_two, Int.mul_emod, h0]; norm_num
      omega
    have hy8 : y ^ 2 % 8 = 1 := by
      have hmod : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
      rcases hmod with h | h | h | h <;>
        · rw [pow_two, Int.mul_emod, h]; norm_num
    have hx4 : (4 * x ^ 2) % 8 = 4 := by omega
    have hyne : y ≠ 0 := by omega
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0] at hx4
      norm_num at hx4
    exact ⟨hxne, hyne⟩
  let F0 := F.filter fun t => t.2.2 = 0
  let F1 := F.filter fun t => t.2.2 ≠ 0
  have hsplit : F0.card + F1.card = F.card := Finset.card_filter_add_card_filter_not _
  -- Show 8 ∣ F1.card via bijection with (Bool × Bool × Bool) × F1pos
  let F1pos := F1.filter fun t => 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2
  have hF1_card : F1.card = 8 * F1pos.card := by
    have hbij : F1.card =
        ((Finset.univ : Finset (Bool × Bool × Bool)) ×ˢ F1pos).card := by
      refine Finset.card_bij
        (fun t _ => ((decide (0 < t.1), decide (0 < t.2.1), decide (0 < t.2.2)),
          (|t.1|, |t.2.1|, |t.2.2|))) ?_ ?_ ?_
      · rintro ⟨x, y, z⟩ ht
        have hF : (x, y, z) ∈ F := (Finset.mem_filter.mp ht).1
        have hz : z ≠ 0 := (Finset.mem_filter.mp ht).2
        have ⟨hx, hy⟩ := hxy_ne (x, y, z) hF
        dsimp only at hx hy
        simp only [F1pos, F1, F, B, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_filter, Finset.mem_Icc] at hF ⊢
        obtain ⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩, heq⟩ := hF
        have hax : |x| ≤ (p : ℤ) := abs_le.mpr ⟨hxl, hxu⟩
        have hay : |y| ≤ (p : ℤ) := abs_le.mpr ⟨hyl, hyu⟩
        have haz : |z| ≤ (p : ℤ) := abs_le.mpr ⟨hzl, hzu⟩
        refine ⟨⟨⟨⟨⟨by linarith [abs_nonneg x], hax⟩, ⟨by linarith [abs_nonneg y], hay⟩,
          ⟨by linarith [abs_nonneg z], haz⟩⟩, ?_⟩,
          by positivity⟩, by positivity, by positivity, by positivity⟩
        simpa only [sq_abs] using heq
      · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ h
        have hF₁ := (Finset.mem_filter.mp ht₁).1
        have hF₂ := (Finset.mem_filter.mp ht₂).1
        have ⟨hx₁, hy₁⟩ := hxy_ne (x₁, y₁, z₁) hF₁
        have ⟨hx₂, hy₂⟩ := hxy_ne (x₂, y₂, z₂) hF₂
        dsimp only at hx₁ hy₁ hx₂ hy₂
        have hz₁ : z₁ ≠ 0 := (Finset.mem_filter.mp ht₁).2
        have hz₂ : z₂ ≠ 0 := (Finset.mem_filter.mp ht₂).2
        simp only [Prod.mk.injEq] at h ⊢
        obtain ⟨⟨hsx, hsy, hsz⟩, hax, hay, haz⟩ := h
        have ex : x₁ = x₂ := by
          rcases abs_eq_abs.mp hax with h | h <;>
            by_cases h1 : 0 < x₁ <;> by_cases h2 : 0 < x₂ <;> simp [h1, h2] at hsx <;> omega
        have ey : y₁ = y₂ := by
          rcases abs_eq_abs.mp hay with h | h <;>
            by_cases h1 : 0 < y₁ <;> by_cases h2 : 0 < y₂ <;> simp [h1, h2] at hsy <;> omega
        have ez : z₁ = z₂ := by
          rcases abs_eq_abs.mp haz with h | h <;>
            by_cases h1 : 0 < z₁ <;> by_cases h2 : 0 < z₂ <;> simp [h1, h2] at hsz <;> omega
        exact ⟨ex, ey, ez⟩
      · rintro ⟨⟨bx, by_, bz⟩, ⟨x, y, z⟩⟩ hu
        simp only [F1pos, F1, F, B, Finset.mem_product, Finset.mem_univ, true_and,
          Finset.mem_filter, Finset.mem_Icc] at hu
        obtain ⟨⟨⟨⟨⟨hxl, hxu⟩, ⟨hyl, hyu⟩, ⟨hzl, hzu⟩⟩, heq⟩, _⟩, hx, hy, hz⟩ := hu
        let sx : ℤ := if bx then x else -x
        let sy : ℤ := if by_ then y else -y
        let sz : ℤ := if bz then z else -z
        refine ⟨(sx, sy, sz), ?_, ?_⟩
        · simp only [F1, F, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hsqx : sx ^ 2 = x ^ 2 := by cases bx <;> simp [sx]
          have hsqy : sy ^ 2 = y ^ 2 := by cases by_ <;> simp [sy]
          have hsqz : sz ^ 2 = z ^ 2 := by cases bz <;> simp [sz]
          refine ⟨⟨⟨⟨by cases bx <;> dsimp [sx] <;> omega, by cases bx <;> dsimp [sx] <;> omega⟩,
            ⟨by cases by_ <;> dsimp [sy] <;> omega, by cases by_ <;> dsimp [sy] <;> omega⟩,
            ⟨by cases bz <;> dsimp [sz] <;> omega, by cases bz <;> dsimp [sz] <;> omega⟩⟩, ?_⟩,
            by cases bz <;> dsimp [sz] <;> omega⟩
          rw [hsqx, hsqy, hsqz]
          exact heq
        · simp only [Prod.mk.injEq]
          refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
          · cases bx <;> (simp [sx, hx]; try omega)
          · cases by_ <;> (simp [sy, hy]; try omega)
          · cases bz <;> (simp [sz, hz]; try omega)
          · cases bx <;> simp [sx, abs_of_pos hx]
          · cases by_ <;> simp [sy, abs_of_pos hy]
          · cases bz <;> simp [sz, abs_of_pos hz]
    rw [hbij, Finset.card_product]
    simp
  -- Show F0.card = 4 via exists_unique_four_sq_add_sq
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, h₀⟩, huniq⟩ := exists_unique_four_sq_add_sq hp hp8
  dsimp only at ha₀ hb₀ h₀
  have hF0_card : F0.card = 4 := by
    have hbij : F0.card = (Finset.univ : Finset (Bool × Bool)).card := by
      refine Finset.card_bij
        (fun t _ => (decide (0 < t.1), decide (0 < t.2.1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ h
        have hF₁ := (Finset.mem_filter.mp ht₁).1
        have hF₂ := (Finset.mem_filter.mp ht₂).1
        have hz₁ : z₁ = 0 := (Finset.mem_filter.mp ht₁).2
        have hz₂ : z₂ = 0 := (Finset.mem_filter.mp ht₂).2
        have ⟨hx₁, hy₁⟩ := hxy_ne (x₁, y₁, z₁) hF₁
        have ⟨hx₂, hy₂⟩ := hxy_ne (x₂, y₂, z₂) hF₂
        have heq₁ : 4 * x₁ ^ 2 + y₁ ^ 2 = (p : ℤ) := by
          have := (Finset.mem_filter.mp hF₁).2; rw [hz₁] at this; linarith
        have heq₂ : 4 * x₂ ^ 2 + y₂ ^ 2 = (p : ℤ) := by
          have := (Finset.mem_filter.mp hF₂).2; rw [hz₂] at this; linarith
        have hnat₁ : 4 * x₁.natAbs ^ 2 + y₁.natAbs ^ 2 = p := by
          zify; simpa only [sq_abs, Int.natCast_natAbs] using heq₁
        have hnat₂ : 4 * x₂.natAbs ^ 2 + y₂.natAbs ^ 2 = p := by
          zify; simpa only [sq_abs, Int.natCast_natAbs] using heq₂
        have hp₁ := huniq (x₁.natAbs, y₁.natAbs) ⟨Int.natAbs_pos.mpr hx₁, Int.natAbs_pos.mpr hy₁, hnat₁⟩
        have hp₂ := huniq (x₂.natAbs, y₂.natAbs) ⟨Int.natAbs_pos.mpr hx₂, Int.natAbs_pos.mpr hy₂, hnat₂⟩
        have hax : x₁.natAbs = x₂.natAbs := by
          have := congrArg Prod.fst (hp₁.trans hp₂.symm); exact this
        have hay : y₁.natAbs = y₂.natAbs := by
          have := congrArg Prod.snd (hp₁.trans hp₂.symm); exact this
        simp only [Prod.mk.injEq] at h ⊢
        obtain ⟨hsx, hsy⟩ := h
        have ex : x₁ = x₂ := by
          by_cases h1 : 0 < x₁ <;> by_cases h2 : 0 < x₂ <;> simp [h1, h2] at hsx <;> omega
        have ey : y₁ = y₂ := by
          by_cases h1 : 0 < y₁ <;> by_cases h2 : 0 < y₂ <;> simp [h1, h2] at hsy <;> omega
        exact ⟨ex, ey, hz₁.trans hz₂.symm⟩
      · rintro ⟨bx, by_⟩ _
        let sx : ℤ := if bx then (a₀ : ℤ) else -(a₀ : ℤ)
        let sy : ℤ := if by_ then (b₀ : ℤ) else -(b₀ : ℤ)
        have hale : a₀ ≤ p := by nlinarith only [h₀]
        have hble : b₀ ≤ p := by nlinarith only [h₀]
        refine ⟨(sx, sy, 0), ?_, ?_⟩
        · simp only [F0, F, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          have hsqx : sx ^ 2 = (a₀ : ℤ) ^ 2 := by cases bx <;> simp [sx]
          have hsqy : sy ^ 2 = (b₀ : ℤ) ^ 2 := by cases by_ <;> simp [sy]
          have h₀Z : 4 * (a₀ : ℤ) ^ 2 + (b₀ : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast h₀
          refine ⟨⟨⟨⟨by cases bx <;> dsimp [sx] <;> omega, by cases bx <;> dsimp [sx] <;> omega⟩,
            ⟨by cases by_ <;> dsimp [sy] <;> omega, by cases by_ <;> dsimp [sy] <;> omega⟩,
            ⟨by omega, by omega⟩⟩, ?_⟩, trivial⟩
          rw [hsqx, hsqy]
          linarith
        · simp only [Prod.mk.injEq]
          constructor
          · cases bx <;> simp [sx, ha₀]
          · cases by_ <;> simp [sy, hb₀]
    rw [hbij]
    decide
  omega

end OMA.P_CongruentNumber_Tunnell_even_converse_R1_H2_R2_H1

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H1 := by
  open OMA.P_CongruentNumber_Tunnell_even_converse_R1_H2_R2_H1 in
  intro p hp hp8
  let B := Finset.Icc (-(p : ℤ)) (p : ℤ)
  let FC := (B ×ˢ B ×ˢ B).filter fun t : ℤ × ℤ × ℤ =>
    4 * t.1 ^ 2 + t.2.1 ^ 2 + (32 : ℤ) * t.2.2 ^ 2 = (p : ℤ)
  let FD := (B ×ˢ B ×ˢ B).filter fun t : ℤ × ℤ × ℤ =>
    4 * t.1 ^ 2 + t.2.1 ^ 2 + (8 : ℤ) * t.2.2 ^ 2 = (p : ℤ)
  have hC : (CongruentNumber.C (2 * p)) = (FC : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.C, Set.mem_setOf_eq, Finset.mem_coe, FC, B, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro heq
      have h4 : 4 * x ^ 2 + y ^ 2 + 32 * z ^ 2 = (p : ℤ) := by push_cast at heq; linarith
      have hx2 : |x| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : |y| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : |z| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y]
      have hx := abs_le.mp (show |x| ≤ (p : ℤ) by nlinarith [abs_nonneg x])
      have hy := abs_le.mp (show |y| ≤ (p : ℤ) by nlinarith [abs_nonneg y])
      have hz := abs_le.mp (show |z| ≤ (p : ℤ) by nlinarith [abs_nonneg z])
      exact ⟨⟨hx, hy, hz⟩, h4⟩
    · rintro ⟨_, h4⟩
      push_cast
      linarith
  have hD : (CongruentNumber.D (2 * p)) = (FD : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.D, Set.mem_setOf_eq, Finset.mem_coe, FD, B, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · intro heq
      have h4 : 4 * x ^ 2 + y ^ 2 + 8 * z ^ 2 = (p : ℤ) := by push_cast at heq; linarith
      have hx2 : |x| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : |y| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : |z| ^ 2 ≤ (p : ℤ) := by rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y]
      have hx := abs_le.mp (show |x| ≤ (p : ℤ) by nlinarith [abs_nonneg x])
      have hy := abs_le.mp (show |y| ≤ (p : ℤ) by nlinarith [abs_nonneg y])
      have hz := abs_le.mp (show |z| ≤ (p : ℤ) by nlinarith [abs_nonneg z])
      exact ⟨⟨hx, hy, hz⟩, h4⟩
    · rintro ⟨_, h4⟩
      push_cast
      linarith
  rw [hC, hD, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hFC : FC.card % 8 = 4 := card_mod_eight hp hp8 (by decide : 8 ∣ 32) (by decide)
  have hFD : FD.card % 8 = 4 := card_mod_eight hp hp8 (by decide : 8 ∣ 8) (by decide)
  omega
