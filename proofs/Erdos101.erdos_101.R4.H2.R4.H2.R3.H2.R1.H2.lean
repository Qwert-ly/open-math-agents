import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R4.H2.R4.H2.R3.H2.R1.H2
-- Credit: @Qwert-ly

open EuclideanGeometry
open scoped Classical

/-- All three fibres contain the selected point, so only seven other
candidates can be lost. The factor eight suffices even with zero slopes. -/
private theorem select_marks (T X : Finset ℝ²) (hXT : X ⊆ T)
    (h : ∀ w ∈ X, w 0 ≠ 0 ∧ (T.filter (fun q => q 0 = w 0)).card ≤ 3 ∧
      (T.filter (fun q => q 1 = w 1)).card ≤ 3 ∧
      (T.filter (fun q => q 1 * w 0 = q 0 * w 1)).card ≤ 4) :
    ∃ P ⊆ X, X.card ≤ 8 * P.card ∧ Set.InjOn (fun w : ℝ² => w 0) P ∧
      Set.InjOn (fun w : ℝ² => w 1) P ∧ Set.InjOn (fun w : ℝ² => w 1 / w 0) P := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨hw0, ha, hb, hc⟩ := h w hw
    let A := T.filter (fun q => q 0 = w 0)
    let B := T.filter (fun q => q 1 = w 1)
    let C := T.filter (fun q => q 1 * w 0 = q 0 * w 1)
    let D := A.erase w ∪ B.erase w ∪ C
    have hD : D.card ≤ 8 := by
      have ea := Finset.card_erase_add_one (show w ∈ A from Finset.mem_filter.mpr ⟨hXT hw, rfl⟩)
      have eb := Finset.card_erase_add_one (show w ∈ B from Finset.mem_filter.mpr ⟨hXT hw, rfl⟩)
      apply (Finset.card_union_le (A.erase w ∪ B.erase w) C).trans
      have hu := Finset.card_union_le (A.erase w) (B.erase w)
      change A.card ≤ 3 at ha
      change B.card ≤ 3 at hb
      change C.card ≤ 4 at hc
      omega
    have hwD : w ∈ D :=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hXT hw, mul_comm _ _⟩)
    have hsub : X \ D ⊆ X := Finset.sdiff_subset
    have hstrict : X \ D ⊂ X :=
      ⟨hsub, fun hrev => (Finset.mem_sdiff.mp (hrev hw)).2 hwD⟩
    obtain ⟨P, hp, hs, hx, hy, hr⟩ := ih _ hstrict (hsub.trans hXT)
      (fun q hq => h q (hsub hq))
    have avoid {q} (hq : q ∈ P) : q ∉ D := (Finset.mem_sdiff.mp (hp hq)).2
    have hwp : w ∉ P := fun hwP => avoid hwP hwD
    have hpx := hp.trans hsub
    refine ⟨insert w P, Finset.insert_subset hw hpx, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hwp]
      have hcard : X.card ≤ (X \ D).card + D.card := Finset.card_le_card_sdiff_add_card
      omega
    · rw [Finset.coe_insert, Set.injOn_insert (show w ∉ (P : Set ℝ²) from hwp)]
      refine ⟨hx, ?_⟩
      rintro ⟨q, hq, he⟩
      exact avoid hq (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨fun e => hwp (e ▸ hq), Finset.mem_filter.mpr ⟨hXT (hpx hq), he⟩⟩)))
    · rw [Finset.coe_insert, Set.injOn_insert (show w ∉ (P : Set ℝ²) from hwp)]
      refine ⟨hy, ?_⟩
      rintro ⟨q, hq, he⟩
      exact avoid hq (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun e => hwp (e ▸ hq), Finset.mem_filter.mpr ⟨hXT (hpx hq), he⟩⟩)))
    · rw [Finset.coe_insert, Set.injOn_insert (show w ∉ (P : Set ℝ²) from hwp)]
      refine ⟨hr, ?_⟩
      rintro ⟨q, hq, he⟩
      have heq := (div_eq_div_iff (h q (hpx hq)).1 hw0).mp he
      exact avoid hq (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hXT (hpx hq), heq.trans (mul_comm _ _)⟩))

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3_H2_R1.H2 := by
  intro T X hXT h
  obtain ⟨P, hp, hs, hinj⟩ := select_marks T X hXT h
  exact ⟨P, hp, by omega, hinj⟩
