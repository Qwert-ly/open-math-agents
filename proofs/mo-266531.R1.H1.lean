import OMAReductions.R_mo_266531_R1

open scoped Pointwise commutatorElement

private lemma small_prim_bound :
    ∀ (m : Fin 64) (k : Fin 6), 5 ≤ m.1 → k.1 ≤ Nat.log 2 m.1 →
      m.1 * (m.1 - 1).descFactorial k.1 ≤ 3 ^ (m.1 - 1) := by
  decide

private lemma quad_le_pow_sub_one {r : ℕ} (hr : 6 ≤ r) : (r + 1) * (r + 1) ≤ 2 ^ r - 1 := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    have h1 : (s + 1) * (s + 1) + 1 ≤ 2 ^ s := by
      have := Nat.one_le_two_pow (n := s)
      omega
    have h2 : (s + 1 + 1) * (s + 1 + 1) + 1 ≤ 2 * ((s + 1) * (s + 1) + 1) := by nlinarith
    rw [pow_succ']
    omega

private lemma prim_num_bound {m k : ℕ} (hm : 5 ≤ m) (hk : k ≤ Nat.log 2 m) :
    m * (m - 1).descFactorial k ≤ 3 ^ (m - 1) := by
  by_cases hm64 : m < 64
  · have hlog : Nat.log 2 m < 6 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    exact small_prim_bound ⟨m, hm64⟩ ⟨k, hk.trans_lt hlog⟩ hm hk
  · let r := Nat.log 2 m
    have hr : 6 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega)
    have hpow : 2 ^ r ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hlt : m ≤ 2 ^ (r + 1) := (Nat.lt_pow_succ_log_self (by decide) m).le
    calc
      m * (m - 1).descFactorial k
          ≤ m * (m - 1) ^ k := Nat.mul_le_mul_left m (Nat.descFactorial_le_pow _ _)
      _ ≤ m * m ^ k := Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.sub_le _ 1) k)
      _ ≤ m * m ^ r := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega) hk)
      _ = m ^ (r + 1) := (pow_succ' m r).symm
      _ ≤ (2 ^ (r + 1)) ^ (r + 1) := Nat.pow_le_pow_left hlt _
      _ = 2 ^ ((r + 1) * (r + 1)) := (pow_mul 2 _ _).symm
      _ ≤ 2 ^ (2 ^ r - 1) := Nat.pow_le_pow_right (by decide) (quad_le_pow_sub_one hr)
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hpow 1)
      _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_left (by decide) _

private lemma subgroup_gen_finset (N : Type) [Group N] [Fintype N] :
    ∀ (d : ℕ) (H : Subgroup N), Fintype.card N - Nat.card H = d →
      ∃ s : Finset N, (∀ y ∈ s, y ∉ H) ∧ 2 ^ s.card * Nat.card H ≤ Fintype.card N ∧
        H ⊔ Subgroup.closure (s : Set N) = ⊤ := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro H hd
    by_cases htop : H = ⊤
    · refine ⟨∅, by simp, ?_, by simp [htop]⟩
      rw [Finset.card_empty, pow_zero, one_mul, htop,
        Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]
    · obtain ⟨x, hx⟩ : ∃ x : N, x ∉ H :=
        not_forall.mp fun h => htop (eq_top_iff.mpr fun y _ => h y)
      let H' := H ⊔ Subgroup.zpowers x
      let J := H.subgroupOf H'
      have hJ : Nat.card J = Nat.card H :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
      have hJ1 : J.index ≠ 1 := fun h => hx <| Subgroup.mem_subgroupOf.mp <|
        (Subgroup.index_eq_one.mp h).symm ▸
          Subgroup.mem_top (⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ : H')
      have hJ0 : J.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h2 : 2 * Nat.card H ≤ Nat.card H' := by
        have := J.card_mul_index
        rw [hJ] at this
        nlinarith [show 2 ≤ J.index by omega]
      have hleN : Nat.card H' ≤ Fintype.card N := by
        rw [← Nat.card_eq_fintype_card (α := N)]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      have hpos : 0 < Nat.card H := Nat.card_pos
      obtain ⟨s', hs', hpow', hsup'⟩ := ih (Fintype.card N - Nat.card H') (by omega) H' rfl
      have hxs' : x ∉ s' := fun h => hs' x h (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
      refine ⟨insert x s', fun y hy => (Finset.mem_insert.mp hy).elim
        (fun h => h ▸ hx) (fun hy' hyH => hs' y hy' (Subgroup.mem_sup_left hyH)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hxs', pow_succ']
        nlinarith
      · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union,
          ← Subgroup.zpowers_eq_closure, ← sup_assoc]
        exact hsup'

private lemma card_mulAut_le (N : Type) [Group N] [Fintype N] :
    ∃ k ≤ Nat.log 2 (Fintype.card N), Nat.card (MulAut N) ≤ (Fintype.card N - 1).descFactorial k := by
  classical
  obtain ⟨s, hs, hpow, hsup⟩ :=
    subgroup_gen_finset N (Fintype.card N - Nat.card (⊥ : Subgroup N)) ⊥ rfl
  have hbot : Nat.card (⊥ : Subgroup N) = 1 := by simp
  rw [hbot, mul_one] at hpow
  rw [bot_sup_eq] at hsup
  refine ⟨s.card, Nat.le_log_of_pow_le (by decide) hpow, ?_⟩
  let T := Finset.univ.erase (1 : N)
  let Φ : MulAut N → (↥s ↪ ↥T) := fun α =>
    ⟨fun x => ⟨α x.1, Finset.mem_erase.mpr
      ⟨fun h => hs x.1 x.2 (Subgroup.mem_bot.mpr (α.injective (h.trans α.map_one.symm))),
       Finset.mem_univ _⟩⟩,
     fun x y h => Subtype.ext (α.injective (congrArg Subtype.val h))⟩
  have hΦ : Function.Injective Φ := fun α β h => by
    have hsub : (s : Set N) ⊆ (MonoidHom.eqLocus α.toMonoidHom β.toMonoidHom : Set N) :=
      fun y hy => congrArg (fun e : ↥s ↪ ↥T => (e ⟨y, hy⟩).1) h
    have htop : ⊤ ≤ MonoidHom.eqLocus α.toMonoidHom β.toMonoidHom :=
      hsup ▸ (Subgroup.closure_le _).mpr hsub
    exact MulEquiv.ext fun y => htop (Subgroup.mem_top y)
  have hle := Nat.card_le_card_of_injective Φ hΦ
  rwa [Nat.card_eq_fintype_card (α := ↥s ↪ ↥T), Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at hle

private def subPerm {M α : Type} [Group M] [MulAction M α] (T : Set α)
    (hT : ∀ (g : M) {x}, x ∈ T → g • x ∈ T) : M →* Equiv.Perm ↥T where
  toFun g := ⟨fun x => ⟨g • x.1, hT g x.2⟩, fun x => ⟨g⁻¹ • x.1, hT g⁻¹ x.2⟩,
    fun x => Subtype.ext (inv_smul_smul g x.1), fun x => Subtype.ext (smul_inv_smul g x.1)⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]

private theorem solvable_perm_bound :
    ∀ (m : ℕ) (X : Type) [Fintype X], Fintype.card X = m →
      ∀ (G : Subgroup (Equiv.Perm X)), Group.IsSolvable G → Nat.card G ≤ 3 ^ (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X _ hm G hG
    classical
    by_cases hm4 : m ≤ 4
    · have hle : Nat.card G ≤ Nat.card (Equiv.Perm X) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm X), Fintype.card_perm, hm] at hle
      have hsm : m.factorial ≤ 3 ^ (m - 1) := by interval_cases m <;> decide
      exact hle.trans hsm
    · have hm5 : 5 ≤ m := by omega
      have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
      have hX_nt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      by_cases htrans : MulAction.IsPretransitive G X
      · by_cases hprim : MulAction.IsPreprimitive G X
        · have hG_nt : (⊤ : Subgroup G) ≠ ⊥ := fun h => by
            obtain ⟨x, y, hxy⟩ := exists_pair_ne X
            obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x y
            have hg1 : g = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top g)
            exact hxy (by simp [hg1])
          let P : ℕ → Prop := fun c => ∃ M : Subgroup G, M ≠ ⊥ ∧ M.Normal ∧ Nat.card M = c
          have hP_ex : ∃ c, P c := ⟨Nat.card (⊤ : Subgroup G), ⊤, hG_nt, inferInstance, rfl⟩
          obtain ⟨N, hN_ne, hN_norm, hN_card_eq⟩ := Nat.find_spec hP_ex
          have : N.Normal := hN_norm
          have hcomm_bot : ⁅N, N⁆ = ⊥ := by
            by_contra hne
            have hlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hN_ne
            have hlt_nc := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt)
            rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hlt_nc
            exact Nat.find_min hP_ex (by rw [← hN_card_eq]; exact hlt_nc)
              ⟨⁅N, N⁆, hne, Subgroup.commutator_normal N N, rfl⟩
          have hN_comm : ∀ a b : ↥N, a * b = b * a := fun a b => Subtype.ext <| by
            have hmem : ⁅a.1, b.1⁆ ∈ (⊥ : Subgroup G) :=
              hcomm_bot ▸ Subgroup.commutator_mem_commutator a.2 b.2
            exact eq_mul_of_mul_inv_eq (eq_of_mul_inv_eq_one
              (by simpa [commutatorElement_def] using hmem))
          have hfix : MulAction.fixedPoints (↥N) X ≠ Set.univ := fun huniv =>
            hN_ne <| eq_bot_iff.mpr fun n hn => Subtype.ext <| Equiv.ext fun x =>
              (huniv ▸ Set.mem_univ x) ⟨n, hn⟩
          have hN_trans : MulAction.IsPretransitive (↥N) X :=
            @MulAction.IsQuasiPreprimitive.isPretransitive_of_normal _ _ _ _
              MulAction.IsPreprimitive.isQuasiPreprimitive N hN_norm hfix
          obtain ⟨x₀⟩ := hX_ne
          have horb_bij : Function.Bijective (fun n : ↥N => n • x₀) := by
            refine ⟨fun n₁ n₂ h => ?_, hN_trans.exists_smul_eq x₀⟩
            dsimp at h
            have hstab : (n₂⁻¹ * n₁) • x₀ = x₀ := by rw [mul_smul, h, inv_smul_smul]
            have hall : ∀ y : X, (n₂⁻¹ * n₁) • y = y := fun y => by
              obtain ⟨v, rfl⟩ := hN_trans.exists_smul_eq x₀ y
              rw [← mul_smul, hN_comm, mul_smul, hstab]
            exact (eq_of_inv_mul_eq_one (Subtype.ext (Subtype.ext (Equiv.ext hall)))).symm
          let _ : Fintype ↥N := Fintype.ofFinite ↥N
          have hN_card : Fintype.card ↥N = m := by rw [Fintype.card_of_bijective horb_bij, hm]
          let G₀ := MulAction.stabilizer G x₀
          have hstab := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
          have horb_card : Fintype.card ↥(MulAction.orbit G x₀) = m := by
            rw [← Nat.card_eq_fintype_card, MulAction.orbit_eq_univ G x₀, Nat.card_coe_set_eq,
              Set.ncard_univ, Nat.card_eq_fintype_card, hm]
          rw [horb_card, ← Nat.card_eq_fintype_card (α := G)] at hstab
          let conj : ↥G₀ →* MulAut ↥N := MulAut.conjNormal.comp G₀.subtype
          have hconj_inj : Function.Injective conj := fun g₁ g₂ h12 => by
            let g := g₂⁻¹ * g₁
            have hconj1 : conj g = 1 := by simp [g, map_mul, map_inv, h12]
            have hg_comm : ∀ n : ↥N, g.1 * n.1 = n.1 * g.1 := fun n => by
              have h1 := congrArg (fun (α : MulAut ↥N) => (α n).1) hconj1
              simpa [conj, MulAut.conjNormal_apply] using eq_mul_of_mul_inv_eq h1
            have hg_all : ∀ y : X, g.1 • y = y := fun y => by
              obtain ⟨n, rfl⟩ := hN_trans.exists_smul_eq x₀ y
              change g.1 • (n.1 • x₀) = n.1 • x₀
              rw [← mul_smul, hg_comm n, mul_smul, g.2]
            exact (eq_of_inv_mul_eq_one (Subtype.ext (Subtype.ext (Equiv.ext hg_all)))).symm
          have hG₀_le : Fintype.card ↥G₀ ≤ Nat.card (MulAut ↥N) := by
            rw [← Nat.card_eq_fintype_card]
            exact Nat.card_le_card_of_injective conj hconj_inj
          obtain ⟨k, hk, hAut⟩ := card_mulAut_le ↥N
          rw [hN_card] at hk hAut
          calc
            Nat.card G = m * Fintype.card ↥G₀ := hstab.symm
            _ ≤ m * Nat.card (MulAut ↥N) := Nat.mul_le_mul_left m hG₀_le
            _ ≤ m * (m - 1).descFactorial k := Nat.mul_le_mul_left m hAut
            _ ≤ 3 ^ (m - 1) := prim_num_bound hm5 hk
        · obtain ⟨B, hB, hB_nt, hB_ne_univ⟩ :
              ∃ B : Set X, MulAction.IsBlock G B ∧ B.Nontrivial ∧ B ≠ Set.univ := by
            by_contra! h
            apply hprim
            refine ⟨fun {B} hB => ?_⟩
            by_cases h1 : B.Subsingleton
            · exact Or.inl h1
            · exact Or.inr (h B hB (Set.not_subsingleton_iff.mp h1))
          have hB_ne := hB_nt.nonempty
          let s := B.ncard
          let ORB : Set (Set X) := MulAction.orbit G B
          let r := ORB.ncard
          have hs2 : 2 ≤ s := Set.one_lt_ncard_iff_nontrivial.mpr hB_nt
          have hprod : s * r = m := (hB.ncard_block_mul_ncard_orbit_eq hB_ne).trans
            (by rw [Nat.card_eq_fintype_card, hm])
          have hs_lt : s < m := by
            have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hB_ne_univ)
            rwa [Set.ncard_univ, Nat.card_eq_fintype_card, hm] at hlt
          have hr2 : 2 ≤ r := by
            by_contra hr_lt
            have : r ≤ 1 := by omega
            interval_cases r <;> simp at hprod <;> omega
          have hr_lt : r < m := by nlinarith
          let φ := subPerm ORB fun g _ ⟨a, ha⟩ => ⟨g * a, by dsimp at ha ⊢; rw [mul_smul, ha]⟩
          let Q := φ.range
          let K := φ.ker
          have hG_card : Nat.card G = Nat.card Q * Nat.card K := by
            rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K]
            congr 1
            exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          let _ : Fintype ↥ORB := Fintype.ofFinite ↥ORB
          have hORB_card : Fintype.card ↥ORB = r := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          have hQ_le : Nat.card Q ≤ 3 ^ (r - 1) :=
            ih r hr_lt ↥ORB hORB_card Q (Group.isSolvable_of_surjective φ.rangeRestrict_surjective)
          have hK_fix : ∀ (C : ↥ORB) (k : K), (k : G) • C.1 = C.1 := fun C k =>
            congrArg (fun σ : Equiv.Perm ↥ORB => (σ C).1) (MonoidHom.mem_ker.mp k.2)
          let ψ (C : ↥ORB) := subPerm C.1 fun k _ hx => hK_fix C k ▸ Set.smul_mem_smul_set hx
          have hΨ_part : ∀ C : ↥ORB, Nat.card (ψ C).range ≤ 3 ^ (s - 1) := fun C => by
            let _ : Fintype ↥(C.1) := Fintype.ofFinite ↥(C.1)
            have hC_card : Fintype.card ↥(C.1) = s := by
              obtain ⟨g₀, hg₀⟩ := C.2
              rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hg₀]
              exact Set.ncard_image_of_injective B (MulAction.injective g₀)
            exact ih s hs_lt ↥(C.1) hC_card (ψ C).range
              (Group.isSolvable_of_surjective (ψ C).rangeRestrict_surjective)
          let Ψ : K → ∀ C : ↥ORB, (ψ C).range := fun k C => (ψ C).rangeRestrict k
          have hΨ_inj : Function.Injective Ψ := fun k₁ k₂ h12 => by
            refine Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))
            obtain ⟨b₀, hb₀⟩ := hB_ne
            obtain ⟨g, hg⟩ := htrans.exists_smul_eq b₀ x
            exact congrArg (fun f : ∀ C : ↥ORB, (ψ C).range =>
              ((f ⟨g • B, ⟨g, rfl⟩⟩).1 ⟨x, ⟨b₀, hb₀, hg⟩⟩).1) h12
          have hK_le : Nat.card K ≤ 3 ^ ((s - 1) * r) := by
            have h1 := Nat.card_le_card_of_injective Ψ hΨ_inj
            rw [Nat.card_pi] at h1
            have h2 : (∏ C : ↥ORB, Nat.card (ψ C).range) ≤ ∏ _ : ↥ORB, 3 ^ (s - 1) :=
              Finset.prod_le_prod' fun C _ => hΨ_part C
            rw [Finset.prod_const, Finset.card_univ, hORB_card, ← pow_mul] at h2
            exact h1.trans h2
          have hexp : (r - 1) + (s - 1) * r = m - 1 := by
            zify [show 1 ≤ r by omega, show 1 ≤ s by omega, show 1 ≤ m by omega]
            have hpz : (s : ℤ) * (r : ℤ) = (m : ℤ) := by exact_mod_cast hprod
            linarith
          calc
            Nat.card G = Nat.card Q * Nat.card K := hG_card
            _ ≤ 3 ^ (r - 1) * 3 ^ ((s - 1) * r) := Nat.mul_le_mul hQ_le hK_le
            _ = 3 ^ ((r - 1) + (s - 1) * r) := (pow_add 3 _ _).symm
            _ = 3 ^ (m - 1) := by rw [hexp]
      · obtain ⟨x₀⟩ := hX_ne
        let S : Set X := MulAction.orbit G x₀
        have hS_ne : S.Nonempty := ⟨x₀, MulAction.mem_orbit_self x₀⟩
        have hS_ne_univ : S ≠ Set.univ := fun huniv => htrans ⟨fun x y => by
          obtain ⟨g₁, rfl⟩ : x ∈ S := huniv ▸ Set.mem_univ x
          obtain ⟨g₂, rfl⟩ : y ∈ S := huniv ▸ Set.mem_univ y
          exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩⟩
        have hS_inv : ∀ (g : G) {x}, x ∈ S → g • x ∈ S :=
          fun g _ ⟨a, ha⟩ => ⟨g * a, by dsimp at ha ⊢; rw [mul_smul, ha]⟩
        let res₁ := subPerm S hS_inv
        let res₂ := subPerm Sᶜ fun (g : G) {x} hx hgx =>
          hx (inv_smul_smul g x ▸ hS_inv g⁻¹ hgx)
        let _ : Fintype ↥S := Fintype.ofFinite ↥S
        let _ : Fintype ↥(Sᶜ) := Fintype.ofFinite ↥(Sᶜ)
        let m₁ := Fintype.card ↥S
        let m₂ := Fintype.card ↥(Sᶜ)
        have hm₁_pos : 1 ≤ m₁ := Fintype.card_pos_iff.mpr hS_ne.to_subtype
        have hm₂_pos : 1 ≤ m₂ := Fintype.card_pos_iff.mpr (Set.nonempty_compl.mpr hS_ne_univ).to_subtype
        have hm_sum : m₁ + m₂ = m := by
          rw [← Fintype.card_sum]
          exact (Fintype.card_congr (Equiv.Set.sumCompl S)).trans hm
        have h1_le := ih m₁ (by omega) ↥S rfl res₁.range
          (Group.isSolvable_of_surjective res₁.rangeRestrict_surjective)
        have h2_le := ih m₂ (by omega) ↥(Sᶜ) rfl res₂.range
          (Group.isSolvable_of_surjective res₂.rangeRestrict_surjective)
        let Φ : G → res₁.range × res₂.range := fun g =>
          (res₁.rangeRestrict g, res₂.rangeRestrict g)
        have hΦ_inj : Function.Injective Φ := fun g₁ g₂ h12 => by
          refine Subtype.ext (Equiv.ext fun x => ?_)
          by_cases hx : x ∈ S
          · exact congrArg (fun p => (p.1.1 ⟨x, hx⟩).1) h12
          · exact congrArg (fun p => (p.2.1 ⟨x, hx⟩).1) h12
        have hG_le := Nat.card_le_card_of_injective Φ hΦ_inj
        rw [Nat.card_prod] at hG_le
        calc
          Nat.card G ≤ Nat.card res₁.range * Nat.card res₂.range := hG_le
          _ ≤ 3 ^ (m₁ - 1) * 3 ^ (m₂ - 1) := Nat.mul_le_mul h1_le h2_le
          _ = 3 ^ ((m₁ - 1) + (m₂ - 1)) := (pow_add 3 _ _).symm
          _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)

theorem OMA.solution : OMA.R_mo_266531_R1.H1 := by
  intro m H _ _
  let f := (alternatingGroup (Fin m)).subtype
  let G := H.map f
  have e := H.equivMapOfInjective f Subtype.coe_injective
  calc
    Nat.card H = Nat.card G := Nat.card_congr e.toEquiv
    _ ≤ 3 ^ (m - 1) := solvable_perm_bound m (Fin m) (Fintype.card_fin m) G
        (Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective)
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
