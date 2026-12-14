import OMAReductions.R_arxiv_2503_08406_R1_H2_R1_H2_R1

/-!
# Local crossing and codegree bounds for resilient triple systems

Credit: @Qwert-ly

Consider a core W of size 3s−1 with complement U. A matching of r edges
covering four points in U leaves room in W for s+1−r more edges. Missing
triples must prevent that completion. We quantify the loss by counting
disjoint pairs of an edge and a missing triple.

If no disjoint pair covers four points in U, the links on U of different
core vertices are cross-intersecting. Counting them and the edges inside U
gives a lower bound for the sum of the outside degrees of core pairs in a
counterexample. A pair meeting U with four outside extensions incurs a
larger loss, via a matching of three edges. This accounts for the extra
cost of links of high degree.
-/

namespace OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_arxiv_2503_08406

namespace ThreeOutside

section

variable {n s : ℕ} {E : Finset (Finset (Fin n))} {V W U : Finset (Fin n)}

private lemma choose_three {k : ℕ} (hk : 1 ≤ k) :
    (3*k).choose 3 = k * (3*k-1).choose 2 := by
  have h := Nat.add_one_mul_choose_eq (3*k-1) 2
  rw [Nat.sub_add_cancel (by omega)] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
  rw [← Nat.mul_assoc, h, mul_comm]

/-- A family on 3k vertices missing a perfect matching misses at least
    C(3k−1,2) triples. Count disjoint (edge, nonedge) pairs and induct. -/
theorem missing_triples {k : ℕ} (hk : 1 ≤ k) (hv : V.card = 3*k)
    (bad : ∀ M, IsMatching E M → (∀ e ∈ M, e ⊆ V) → M.card ≠ k) :
    (3*k-1).choose 2 ≤ (V.powersetCard 3 \ E).card := by
  induction k generalizing V with
  | zero => omega
  | succ k ih =>
    let A := V.powersetCard 3 ∩ E
    let B := V.powersetCard 3 \ E
    have ha : ∀ e ∈ A, e ⊆ V ∧ e.card = 3 ∧ e ∈ E := by
      intro e he
      obtain ⟨he,he'⟩ := mem_inter.mp he
      exact ⟨(mem_powersetCard.mp he).1, (mem_powersetCard.mp he).2, he'⟩
    have hsub : ∀ e ∈ A, ∀ M, IsMatching E M → (∀ f ∈ M, f ⊆ V \ e) → M.card ≠ k := by
      intro e he M hm hv' ms
      obtain ⟨ev,ec,ee⟩ := ha e he
      have dis : ∀ f ∈ M, Disjoint e f := fun f hf =>
        disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp (hv' _ hf hx')).2 hx
      have hem : e ∉ M := by
        intro he'
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
        exact disjoint_left.mp (dis _ he') hx hx
      apply bad (insert e M) _ _ (by rw [card_insert_of_notMem hem,ms])
      · refine ⟨insert_subset_iff.mpr ⟨ee,hm.1⟩,?_⟩
        intro a hab b hbb ab
        rcases mem_insert.mp hab with rfl | hma <;> rcases mem_insert.mp hbb with rfl | hmb
        · exact False.elim (ab rfl)
        · exact dis b hmb
        · exact (dis a hma).symm
        · exact hm.2 _ hma _ hmb ab
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact ev
        · exact (hv' f hf).trans sdiff_subset
    have leAB : A.card ≤ k * B.card := by
      by_cases hk' : 1 ≤ k
      · have mul : A.card * (3*k-1).choose 2 ≤ B.card * (3*k).choose 3 := by
          apply card_mul_le_card_mul (fun e f => Disjoint e f)
          · intro e he
            obtain ⟨ev,ec,_⟩ := ha e he
            have ce : (V \ e).card = 3*k := by rw [card_sdiff_of_subset ev,hv,ec]; omega
            apply le_trans (ih hk' ce (hsub e he))
            apply card_le_card
            intro f hf
            obtain ⟨hf,hne⟩ := mem_sdiff.mp hf
            obtain ⟨fv,fc⟩ := mem_powersetCard.mp hf
            exact mem_filter.mpr ⟨mem_sdiff.mpr
              ⟨mem_powersetCard.mpr ⟨fv.trans sdiff_subset,fc⟩,hne⟩,
              disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (fv hy)).2 hx⟩
          · intro f hf
            obtain ⟨fv,fc⟩ := mem_powersetCard.mp (mem_sdiff.mp hf).1
            have cf : (V \ f).card = 3*k := by rw [card_sdiff_of_subset fv,hv,fc]; omega
            rw [← cf, ← card_powersetCard]
            apply card_le_card
            intro e he
            obtain ⟨he,d⟩ := mem_filter.mp he
            obtain ⟨ev,ec,_⟩ := ha _ he
            exact mem_powersetCard.mpr ⟨fun x hx =>
              mem_sdiff.mpr ⟨ev hx,disjoint_left.mp d hx⟩,ec⟩
        rw [choose_three hk',← mul_assoc,mul_comm B.card k] at mul
        exact Nat.le_of_mul_le_mul_right mul (Nat.choose_pos (by omega))
      · have h0 : k = 0 := by omega
        have hem : A = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro e he
          exact hsub e he ∅ ⟨empty_subset _, by simp⟩ (by simp) (by simp [h0])
        simp [hem]
    have tot : A.card + B.card = (k+1) * (3*(k+1)-1).choose 2 := by
      rw [← choose_three hk,← hv,← card_powersetCard]
      exact card_inter_add_card_sdiff _ _
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [← tot,add_mul,one_mul]
    exact Nat.add_le_add_right leAB _

end

section

variable {n s : ℕ} {E M : Finset (Finset (Fin n))} {V W U : Finset (Fin n)}

/-- A matching using at least four outside vertices leaves enough core vertices
    to try completing an (s+1)-matching. Each such attempt needs missing triples. -/
theorem crossing_cost
    (h3 : ∀ e ∈ E, e.card = 3) (h : HasMatchingNumber E s)
    (hw : (univ \ U).card + 1 = 3*s) (hm : IsMatching E M)
    (cross : 4 ≤ ((M.biUnion id) ∩ U).card) :
    (3*(s+1-M.card)-1).choose 2 ≤ ((univ \ U).powersetCard 3 \ E).card := by
  let W := univ \ U
  let S := M.biUnion id
  have ms : M.card ≤ s := h.2 ⟨M,hm,rfl⟩
  have room : 3*(s+1-M.card) ≤ (W \ S).card := by
    have size : S.card ≤ M.card * 3 :=
      card_biUnion_le_card_mul M id 3 fun e he => (h3 e (hm.1 he)).le
    have eq : S \ W = S ∩ U := by
      ext x
      simp [W]
    have u := card_sdiff_add_card S W
    rw [eq,union_comm] at u
    have w := card_sdiff_add_card W S
    change W.card + 1 = 3*s at hw
    change 4 ≤ (S ∩ U).card at cross
    omega
  obtain ⟨V,hv,cv⟩ := exists_subset_card_eq room
  have bad : ∀ N, IsMatching E N → (∀ e ∈ N, e ⊆ V) → N.card ≠ s+1-M.card := by
    intro N hn nv cn
    have dis : ∀ e ∈ M, ∀ f ∈ N, Disjoint e f := by
      intro e he f hf
      exact disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp (hv (nv _ hf hy))).2 (mem_biUnion.mpr ⟨e,he,hx⟩)
    have d : Disjoint M N := by
      apply disjoint_left.mpr
      intro e he hf
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [h3 _ (hm.1 he)]; decide)
      exact disjoint_left.mp (dis e he e hf) hx hx
    have both : IsMatching E (M ∪ N) := by
      refine ⟨union_subset hm.1 hn.1,?_⟩
      intro e he f hf ne
      rcases mem_union.mp he with he | he <;> rcases mem_union.mp hf with hf | hf
      · exact hm.2 _ he _ hf ne
      · exact dis _ he _ hf
      · exact (dis _ hf _ he).symm
      · exact hn.2 _ he _ hf ne
    have b : (M ∪ N).card ≤ s := h.2 ⟨_,both,rfl⟩
    rw [card_union_of_disjoint d] at b
    omega
  exact (missing_triples (by omega) cv bad).trans (card_le_card
    (sdiff_subset_sdiff (powersetCard_mono (hv.trans sdiff_subset)) (Subset.refl _)))

end

section

variable {α : Type} [DecidableEq α]

private lemma pair_shape {A : Finset α} (h : A.card = 2) {x : α} (hx : x ∈ A) :
    ∃ y, y ≠ x ∧ A = {x,y} := by
  have h1 : (A.erase x).card = 1 := by rw [card_erase_of_mem hx, h]
  obtain ⟨y, hy⟩ := card_eq_one.mp h1
  exact ⟨y, (mem_erase.mp (hy.symm ▸ mem_singleton_self y : y ∈ A.erase x)).1,
    by rw [← hy, insert_erase hx]⟩

private lemma cross_disjoint {F G : Finset (Finset α)}
    (hf : ∀ p ∈ F, p.card = 2) (hg : ∀ p ∈ G, p.card = 2)
    (hc : ∀ p ∈ F, ∀ q ∈ G, ¬ Disjoint p q)
    (h3 : 3 ≤ G.card)
    {A B : Finset α} (ha : A ∈ G) (hb : B ∈ G) (hd : Disjoint A B) :
    F.card ≤ 3 := by
  have ha2 := hg _ ha
  have hb2 := hg _ hb
  have nex : ¬ G ⊆ {A,B} := by
    intro h
    have hle := (card_le_card h).trans card_le_two
    omega
  obtain ⟨C,hC,hC'⟩ := not_subset.mp nex
  have hc2 := hg _ hC
  simp only [mem_insert, mem_singleton, not_or] at hC'
  obtain ⟨a,ha',hca⟩ := not_subset.mp (show ¬A ⊆ C from
    fun h => hC'.1 (eq_of_subset_of_card_le h (by omega)).symm)
  obtain ⟨b,hb',hcb⟩ := not_subset.mp (show ¬B ⊆ C from
    fun h => hC'.2 (eq_of_subset_of_card_le h (by omega)).symm)
  let f : α × α → Finset α := fun z => {z.1,z.2}
  have sub : F ⊆ ((A ×ˢ B).erase (a,b)).image f := by
    intro p hp
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp (hc _ hp _ ha)
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp (hc _ hp _ hb)
    have uv : u ≠ v := disjoint_iff_ne.mp hd _ hu' _ hv'
    have ep : {u,v} = p := eq_of_subset_of_card_le (by simp [insert_subset_iff,hu,hv]) (by
      rw [card_pair uv,hf _ hp])
    refine mem_image.mpr ⟨(u,v),mem_erase.mpr ⟨?_,mem_product.mpr ⟨hu',hv'⟩⟩,ep⟩
    rintro heq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    exact hc _ hp _ hC (by rw [← ep]; simp [disjoint_insert_left,hca,hcb])
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (mem_product.mpr ⟨ha',hb'⟩),card_product,ha2,hb2]

private lemma cross_three {d : ℕ} (hd3 : 3 ≤ d) {F G : Finset (Finset α)}
    (hf : ∀ p ∈ F, p.card = 2) (hg : ∀ p ∈ G, p.card = 2)
    (hdeg : ∀ x, (F.filter (fun p => x ∈ p)).card ≤ d)
    (hc : ∀ p ∈ F, ∀ q ∈ G, ¬ Disjoint p q)
    (h3 : 3 ≤ G.card) :
    F.card ≤ d := by
  by_cases hd : ∃ A ∈ G, ∃ B ∈ G, Disjoint A B
  · obtain ⟨A,ha,B,hb,d⟩ := hd
    exact (cross_disjoint hf hg hc h3 ha hb d).trans hd3
  push Not at hd
  obtain ⟨A,ha,B,hb,ne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  obtain ⟨x,hxa,hxb⟩ := not_disjoint_iff.mp (hd _ ha _ hb)
  obtain ⟨a,ax,ea⟩ := pair_shape (hg _ ha) hxa
  obtain ⟨b,bx,eb⟩ := pair_shape (hg _ hb) hxb
  subst A B
  have ab : a ≠ b := by intro h; apply ne; rw [h]
  have shape : ∀ p : Finset α, p.card = 2 → x ∉ p → ¬ Disjoint p {x,a} →
      ¬ Disjoint p {x,b} → p = {a,b} := by
    intro p hp hx h₁ h₂
    have hp₁ : a ∈ p := by simpa [disjoint_insert_right,hx] using h₁
    have hp₂ : b ∈ p := by simpa [disjoint_insert_right,hx] using h₂
    exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,hp₁,hp₂] : ({a,b} : Finset α) ⊆ p)
      (by rw [card_pair ab,hp])).symm
  by_cases common : ∀ C ∈ G, x ∈ C
  · refine (card_le_card (show F ⊆ F.filter (fun p => x ∈ p) from ?_)).trans (hdeg x)
    intro p hp
    refine mem_filter.mpr ⟨hp, ?_⟩
    by_contra hxp
    have ep := shape p (hf _ hp) hxp (hc _ hp _ ha) (hc _ hp _ hb)
    subst p
    have sub : G ⊆ {{x,a},{x,b}} := by
      intro q hq
      obtain ⟨y,_,rfl⟩ := pair_shape (hg _ hq) (common q hq)
      have hmem : y = a ∨ y = b := by
        by_cases hy : y = a
        · exact Or.inl hy
        · right; simpa [disjoint_insert_right, Ne.symm ax, Ne.symm bx, hy] using hc _ hp _ hq
      rcases hmem with rfl | rfl <;> simp
    have hle := (card_le_card sub).trans card_le_two
    omega
  push Not at common
  obtain ⟨C,hcG,hcx⟩ := common
  have ce := shape C (hg _ hcG) hcx (hd _ hcG _ ha) (hd _ hcG _ hb)
  subst C
  have sub : F ⊆ {{x,a},{x,b},{a,b}} := by
    intro p hp
    by_cases hx : x ∈ p
    · obtain ⟨y,_,rfl⟩ := pair_shape (hf _ hp) hx
      have hmem : y = a ∨ y = b := by
        have h := hc _ hp _ hcG
        rw [disjoint_comm] at h
        by_cases hy : y = a
        · exact Or.inl hy
        · right; simpa [disjoint_insert_right, Ne.symm ax, Ne.symm bx, hy] using h
      rcases hmem with rfl | rfl <;> simp
    · simp [shape p (hf _ hp) hx (hc _ hp _ ha) (hc _ hp _ hb)]
  exact (card_le_card sub).trans (card_insert_le _ _ |>.trans
    (Nat.succ_le_succ card_le_two)) |>.trans hd3

/-- For cross-intersecting systems of pairs with local degree bound d, the average
    family size is at most d unless a single family exceeds the entire budget. -/
theorem sum_cross_pairs {d : ℕ} (hd3 : 3 ≤ d) {W : Finset α} {L : α → Finset (Finset α)}
    (hw : 5 ≤ W.card)
    (hsz : ∀ x, ∀ p ∈ L x, p.card = 2)
    (hwide : ∀ x, (L x).card ≤ W.card * d)
    (hdeg : ∀ x y, ((L x).filter (fun p => y ∈ p)).card ≤ d)
    (cross : ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      ∀ p ∈ L x, ∀ q ∈ L y, ¬ Disjoint p q) :
    ∑ x ∈ W, (L x).card ≤ W.card * d := by
  by_cases small : ∀ x ∈ W, (L x).card ≤ d
  · exact sum_le_card_nsmul W (fun x => (L x).card) d small
  push Not at small
  obtain ⟨x,hx,hl⟩ := small
  have hc' : ∀ y ∈ W.erase x, (L y).card ≤ 2 := by
    intro y hy
    obtain ⟨ne,h⟩ := mem_erase.mp hy
    by_contra! h3
    exact (not_le.mpr hl) (cross_three hd3 (hsz x) (hsz y) (hdeg x)
      (cross x hx y h ne.symm) h3)
  rw [← sum_erase_add _ _ hx]
  by_cases some : ∃ y ∈ W.erase x, (L y).Nonempty
  · obtain ⟨y,hy,q,hq⟩ := some
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (hsz y _ hq)
    have sub : L x ⊆ (L x).filter (fun p => a ∈ p) ∪ (L x).filter (fun p => b ∈ p) := by
      intro p hp
      obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp
        (cross x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm p hp _ hq)
      rcases mem_insert.mp hu' with rfl | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,hu⟩)
      · rw [mem_singleton.mp h] at hu
        exact mem_union_right _ (mem_filter.mpr ⟨hp,hu⟩)
    have h6 := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hdeg x a) (hdeg x b)))
    have hc : ∑ y ∈ W.erase x, (L y).card ≤ (W.erase x).card * 2 :=
      sum_le_card_nsmul (W.erase x) (fun y => (L y).card) 2 hc'
    rw [card_erase_of_mem hx] at hc
    have aux : 2*W.card + 2*d ≤ W.card*d + 2 := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hw
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hd3
      rw [ha,hb]
      nlinarith [Nat.zero_le (a*b)]
    omega
  · have hempty : ∑ y ∈ W.erase x, (L y).card = 0 := by
      refine sum_eq_zero fun y hy => ?_
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp fun h => some ⟨y,hy,h⟩)
    rw [hempty]
    have hh := hwide x
    omega

end

section

variable {n s : ℕ} {E : Finset (Finset (Fin n))} {U : Finset (Fin n)}
    {L : Fin n → Finset (Finset (Fin n))}

theorem max_hits (h : HasMatchingNumber E s)
    {M : Finset (Finset (Fin n))} (hm : IsMatching E M) (ms : M.card = s)
    {e : Finset (Fin n)} (he : e ∈ E) (hne : e.Nonempty) :
    ∃ x ∈ e, x ∈ M.biUnion id := by
  by_contra! hbad
  have hem : e ∉ M := by
    intro hmem
    obtain ⟨x,hx⟩ := hne
    exact hbad _ hx (mem_biUnion.mpr ⟨e,hmem,hx⟩)
  have dis : ∀ f ∈ M, Disjoint e f := fun f hf =>
    disjoint_left.mpr fun _ hu hv => hbad _ hu (mem_biUnion.mpr ⟨f,hf,hv⟩)
  have hm' : IsMatching E (insert e M) := by
    refine ⟨insert_subset_iff.mpr ⟨he,hm.1⟩,?_⟩
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl | hma <;> rcases mem_insert.mp hb with rfl | hmb
    · exact False.elim (ab rfl)
    · exact dis b hmb
    · exact (dis a hma).symm
    · exact hm.2 _ hma _ hmb ab
  have hle : (insert e M).card ≤ s := h.2 ⟨insert e M,hm',rfl⟩
  rw [card_insert_of_notMem hem,ms] at hle
  omega

private lemma link_degree {d : ℕ}
    (hpair : ∀ p : Finset (Fin n), p.card ≤ 2 → ¬Disjoint p U →
      (U.filter (fun u => insert u p ∈ E)).card ≤ d)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    (x y : Fin n) :
    ((L x).filter (fun p => y ∈ p)).card ≤ d := by
  by_cases hyu : y ∈ U
  swap
  · have empty : (L x).filter (fun p => y ∈ p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hy⟩ := mem_filter.mp hp
      exact hyu (((hL _ _).mp hp).1 hy)
    simp [empty]
  let A := U.filter (fun u => insert u ({x,y} : Finset (Fin n)) ∈ E)
  have sub : (L x).filter (fun p => y ∈ p) ⊆ A.image (fun u => {y,u}) := by
    intro p hp
    obtain ⟨hp',hy⟩ := mem_filter.mp hp
    obtain ⟨hu,h2,he⟩ := (hL _ _).mp hp'
    obtain ⟨z,_,rfl⟩ := pair_shape h2 hy
    refine mem_image.mpr ⟨z,mem_filter.mpr ⟨hu (by simp),?_⟩,rfl⟩
    rwa [insert_comm z x, pair_comm z y]
  exact (card_le_card sub).trans (card_image_le.trans (hpair _ card_le_two (not_disjoint_iff.mpr ⟨y,by simp,hyu⟩)))

private lemma link_card {d : ℕ}
    (h : HasMatchingNumber E s) (hr : IsResilient E s)
    (hpair : ∀ p : Finset (Fin n), p.card ≤ 2 → ¬Disjoint p U →
      (U.filter (fun u => insert u p ∈ E)).card ≤ d)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    (x : Fin n) {k : ℕ}
    (small : ∀ M, IsMatching E M → M.card = s → (∀ e ∈ M, x ∉ e) →
      ((M.biUnion id) ∩ U).card ≤ k) :
    (L x).card ≤ k * d := by
  obtain ⟨M,hm,ms,avoid⟩ := hr {x} (by simp)
  have nox : ∀ e ∈ M, x ∉ e := fun e he hx => disjoint_left.mp (avoid _ he) hx (by simp)
  let C := M.biUnion id ∩ U
  have hc : C.card ≤ k := small M hm ms nox
  let A := fun y => (L x).filter (fun p => y ∈ p)
  have sub : L x ⊆ C.biUnion A := by
    intro p hp
    obtain ⟨hu,h2,he⟩ := (hL _ _).mp hp
    obtain ⟨y,hy,hy'⟩ := max_hits h hm ms he (by exact ⟨x,mem_insert_self _ _⟩)
    have hym : y ∈ p := by
      rcases mem_insert.mp hy with hy | hy
      · obtain ⟨e,he',hye⟩ := mem_biUnion.mp hy'
        exact False.elim (nox e he' (hy ▸ hye))
      · exact hy
    exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨hy',hu hym⟩,mem_filter.mpr ⟨hp,hym⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul C A d
    (fun y _ => link_degree hpair hL x y)).trans (Nat.mul_le_mul_right _ hc))

theorem two_hit
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    {e f : Finset (Fin n)} (he : e ∈ E) (hf : f ∈ E)
    {A B : Finset (Fin n)} (ha : A ⊆ e) (hb : B ⊆ f)
    (ha' : A ⊆ U) (hb' : B ⊆ U) (hsize : 4 ≤ A.card + B.card) :
    ¬ Disjoint e f := by
  intro hd
  have sub : A ∪ B ⊆ (e ∪ f) ∩ U :=
    subset_inter (union_subset_union ha hb) (union_subset ha' hb')
  have bound := (card_le_card sub).trans (cap _ he _ hf hd)
  rw [card_union_of_disjoint (hd.mono ha hb)] at bound
  omega

private lemma link_cross
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    {x y : Fin n} (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y)
    (p : Finset (Fin n)) (hp : p ∈ L x)
    (q : Finset (Fin n)) (hq : q ∈ L y) :
    ¬ Disjoint p q := by
  obtain ⟨pu,h2,he⟩ := (hL _ _).mp hp
  obtain ⟨qu,k2,hf⟩ := (hL _ _).mp hq
  have h := two_hit cap he hf (subset_insert _ _) (subset_insert _ _) pu qu (by omega)
  intro dis
  exact h (disjoint_insert_left.mpr ⟨by simp [hxy,show x ∉ q from fun h => hx (qu h)],
    disjoint_insert_right.mpr ⟨fun h => hy (pu h),dis⟩⟩)

end

section

variable {n s : ℕ} {E G : Finset (Finset (Fin n))} {U W : Finset (Fin n)}
    {L : Fin n → Finset (Finset (Fin n))}

/-- Count the outside edges by a set hitting all of them. -/
private lemma cover_outer
    (h3 : ∀ e ∈ E, e.card = 3)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    (h9 : ∀ x ∈ U, (L x).card ≤ 9)
    (hG : ∀ e ∈ G, e ∈ E ∧ e ⊆ U)
    (T : Finset (Fin n)) (htu : T ⊆ U) (ht : ∀ e ∈ G, ∃ x ∈ T, x ∈ e) :
    G.card ≤ T.card * 9 := by
  let K := fun x => (L x).image (insert x)
  have sub : G ⊆ T.biUnion K := by
    intro e he
    obtain ⟨x,hx,hxe⟩ := ht _ he
    obtain ⟨he',heu⟩ := hG _ he
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨e.erase x,?_,insert_erase hxe⟩⟩
    exact (hL _ _).mpr ⟨(erase_subset _ _).trans heu,
      by rw [card_erase_of_mem hxe,h3 _ he'], by rwa [insert_erase hxe]⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _
    (fun x hx => card_image_le.trans (h9 x (htu hx))))

private lemma outer_cost
    (h3 : ∀ e ∈ E, e.card = 3)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    (h9 : ∀ x ∈ U, (L x).card ≤ 9)
    (hG : ∀ e ∈ G, e ∈ E ∧ e ⊆ U)
    (hw : 5 ≤ W.card)
    (hWU : ∀ x ∈ W, x ∉ U)
    (hx : ∀ p : Finset (Fin n), p.card ≤ 2 →
      (U.filter (fun u => insert u p ∈ E)).card ≤ 3) :
    (∑ p ∈ W.powersetCard 2, (U.filter (fun u => insert u p ∈ E)).card) + G.card ≤
      W.card.choose 2 * 3 + 1 := by
  let N := fun p : Finset (Fin n) => U.filter (fun u => insert u p ∈ E)
  have bound : ∀ k, (∀ p ∈ W.powersetCard 2, (N p).card ≤ k) →
      (∑ p ∈ W.powersetCard 2, (N p).card) ≤ W.card.choose 2 * k := by
    intro k hk
    have h : (∑ p ∈ W.powersetCard 2, (N p).card) ≤ (W.powersetCard 2).card * k :=
      sum_le_card_nsmul _ _ _ hk
    rwa [card_powersetCard] at h
  change (∑ p ∈ W.powersetCard 2, (N p).card) + G.card ≤ _
  by_cases hs : G.card ≤ 1
  · exact Nat.add_le_add (bound 3 fun p hp =>
      hx p (mem_powersetCard.mp hp).2.le) hs
  have hn : 1 < G.card := by omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp hn
  obtain ⟨hae,hau⟩ := hG a ha
  obtain ⟨hbe,_⟩ := hG b hb
  have ha3 := h3 a hae
  have hb3 := h3 b hbe
  have inside : ∀ p ∈ W.powersetCard 2, ∀ x ∈ N p, ∀ e ∈ G, x ∈ e := by
    intro p hp x hn e he
    obtain ⟨hxU,hE⟩ := mem_filter.mp hn
    obtain ⟨heE,heU⟩ := hG _ he
    have hdis := two_hit cap hE heE (by simp : ({x} : Finset _) ⊆ insert x p)
      (Subset.refl _) (singleton_subset_iff.mpr hxU) heU (by rw [card_singleton,h3 _ heE])
    obtain ⟨v,hv,hve⟩ := not_disjoint_iff.mp hdis
    rcases mem_insert.mp hv with h | h
    · rwa [← h]
    · exact False.elim (hWU v ((mem_powersetCard.mp hp).1 h) (heU hve))
  have h10 : 10 ≤ W.card.choose 2 := Nat.choose_le_choose 2 hw
  by_cases common : ∃ x, ∀ e ∈ G, x ∈ e
  · obtain ⟨x,c⟩ := common
    have h2 := bound 2 (by
      intro p hp
      by_contra! hh
      have sub : ∀ e ∈ G, N p ⊆ e := fun e he u hu => inside p hp u hu e he
      exact ne ((eq_of_subset_of_card_le (sub _ ha) (by omega)).symm.trans
        (eq_of_subset_of_card_le (sub _ hb) (by omega))))
    have h9' := cover_outer h3 hL h9 hG {x} (singleton_subset_iff.mpr (hau (c _ ha))) (fun e he => ⟨x,mem_singleton_self _,c _ he⟩)
    rw [card_singleton] at h9'
    omega
  · have h0 := bound 0 (by
      intro p hp
      by_contra! h
      obtain ⟨x,hx'⟩ := card_pos.mp h
      exact common ⟨x,inside p hp _ hx'⟩)
    have h27 := cover_outer h3 hL h9 hG a hau (by
      intro e he
      obtain ⟨heE,heU⟩ := hG _ he
      exact not_disjoint_iff.mp (two_hit cap hae heE (Subset.refl _) (Subset.refl _)
        hau heU (by rw [ha3,h3 _ heE]; decide)))
    rw [ha3] at h27
    omega

private lemma partition_bound
    (h3 : ∀ e ∈ E, e.card = 3)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E)
    (hG : ∀ e, e ∈ G ↔ e ∈ E ∧ e ⊆ U)
    (hw : W = univ \ U)
    (ht : (∑ x ∈ W, (L x).card) +
      (∑ p ∈ W.powersetCard 2, (U.filter (fun u => insert u p ∈ E)).card) + G.card ≤
      W.card * 3 + W.card.choose 2 * 3 + 1 + (W.powersetCard 3 \ E).card) :
    E.card ≤ (W.card + 3).choose 3 := by
  let D := fun p : Finset (Fin n) => (U.filter
    (fun u => insert u p ∈ E)).image (fun u => insert u p)
  let K := fun x => (L x).image (insert x)
  have sub : E ⊆ ((W.powersetCard 3 ∩ E) ∪ W.biUnion K) ∪ (G ∪ (W.powersetCard 2).biUnion D) := by
    intro e he
    let p := e \ U
    let q := e ∩ U
    have hp : p ⊆ W := by rw [hw]; exact sdiff_subset_sdiff (subset_univ e) (Subset.refl _)
    have hq : q ⊆ U := inter_subset_right
    have hh : p ∪ q = e := by
      ext x
      simp only [p,q,mem_union,mem_sdiff,mem_inter]
      tauto
    have hd : Disjoint p q := disjoint_left.mpr fun _ hv hu =>
      (mem_sdiff.mp hv).2 ((mem_inter.mp hu).2)
    have hsize : p.card + q.card = 3 := by
      rw [← card_union_of_disjoint hd,hh,h3 _ he]
    rcases (show p.card = 3 ∨ p.card = 1 ∨ p.card = 0 ∨ p.card = 2 by omega) with h | h | h | h
    · have qe : q = ∅ := card_eq_zero.mp (by omega)
      rw [qe,union_empty] at hh
      exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hh ▸ hp, h3 _ he⟩,he⟩))
    · obtain ⟨x,hx⟩ := card_eq_one.mp h
      have h2 : q.card = 2 := by omega
      rw [hx,singleton_union] at hh
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hp (by simp [hx]), mem_image.mpr ⟨q,(hL _ _).mpr ⟨hq,h2,hh.symm ▸ he⟩,hh⟩⟩))
    · rw [card_eq_zero.mp h,empty_union] at hh
      exact mem_union_right _ (mem_union_left _ ((hG _).mpr ⟨he,hh ▸ hq⟩))
    · obtain ⟨x,hx⟩ := card_eq_one.mp (show q.card = 1 by omega)
      rw [hx,union_singleton] at hh
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_powersetCard.mpr ⟨hp,h⟩,mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hq (by simp [hx]),hh.symm ▸ he⟩,hh⟩⟩))
  have hK : (W.biUnion K).card ≤ ∑ x ∈ W, (L x).card :=
    card_biUnion_le.trans (sum_le_sum (fun x _ => card_image_le))
  have hD : ((W.powersetCard 2).biUnion D).card ≤
      ∑ p ∈ W.powersetCard 2, (U.filter (fun u => insert u p ∈ E)).card :=
    card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
  have hbound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have core := card_inter_add_card_sdiff (W.powersetCard 3) E
  rw [card_powersetCard] at core
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

private lemma support_lt
    (h3 : ∀ e ∈ E, e.card = 3)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    {M : Finset (Finset (Fin n))} (hm : IsMatching E M) (ms : M.card = s)
    (hs : 2 ≤ s) : ((M.biUnion id) ∩ U).card < 3*s := by
  have hb : (M.biUnion id).card ≤ 3*s := by
    have b := card_biUnion_le_card_mul M id 3 (fun e he => (h3 e (hm.1 he)).le)
    rwa [ms,mul_comm] at b
  by_contra! hn
  have hsub : M.biUnion id ⊆ U := by
    have h := eq_of_subset_of_card_le (inter_subset_left (s₁ := M.biUnion id) (s₂ := U))
      (hb.trans hn)
    exact fun x hx => (mem_inter.mp (h.symm ▸ hx : x ∈ M.biUnion id ∩ U)).2
  obtain ⟨a,ha,b,hb',ne⟩ := one_lt_card.mp (show 1 < M.card by omega)
  have aa := hm.1 ha
  have bb := hm.1 hb'
  have ab := hm.2 _ ha _ hb' ne
  have au : a ⊆ U := fun x hx => hsub (mem_biUnion.mpr ⟨a,ha,hx⟩)
  have bu : b ⊆ U := fun x hx => hsub (mem_biUnion.mpr ⟨b,hb',hx⟩)
  exact two_hit cap aa bb (Subset.refl _) (Subset.refl _) au bu
    (by rw [h3 _ aa,h3 _ bb]; decide) ab

private lemma thin_support
    (h3 : ∀ e ∈ E, e.card = 3)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    {M : Finset (Finset (Fin n))} (hm : IsMatching E M)
    {x : Fin n} (avoid : ∀ e ∈ M, x ∉ e)
    {p : Finset (Fin n)} (he : insert x p ∈ E) (pu : p ⊆ U) (h2 : p.card = 2)
    (hx : x ∈ U) :
    (M.biUnion id ∩ U).card ≤ 3 := by
  let active := M.filter fun f => ¬ Disjoint f U
  have act : ∀ f ∈ active, f ∈ M := fun _ hf => (mem_filter.mp hf).1
  have hit : ∀ f ∈ active, ∃ z ∈ p, z ∈ f := by
    intro f hf
    obtain ⟨y,hy,yu⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
    have hxf : ¬ Disjoint (insert x p) f := two_hit cap he (hm.1 (act _ hf))
      (Subset.refl _) (singleton_subset_iff.mpr hy)
      (insert_subset_iff.mpr ⟨hx,pu⟩) (singleton_subset_iff.mpr yu)
      (by rw [h3 _ he, card_singleton])
    obtain ⟨z,hz,hzf⟩ := not_disjoint_iff.mp hxf
    rcases mem_insert.mp hz with rfl | hp
    · exact False.elim (avoid _ (act _ hf) hzf)
    · exact ⟨z,hp,hzf⟩
  have : Nonempty (Fin n) := ⟨x⟩
  choose! g hg hg' using hit
  have hcard : active.card ≤ 2 := by
    rw [← h2]
    refine card_le_card_of_injOn g (fun f hf => hg _ hf) ?_
    intro a ha b hb e
    by_contra ne
    exact disjoint_left.mp (hm.2 _ (act _ ha) _ (act _ hb) ne)
      (hg' _ ha) (by rw [e]; exact hg' _ hb)
  have sub : M.biUnion id ∩ U ⊆ active.biUnion id ∩ U := by
    intro z hz
    obtain ⟨hz',hzu⟩ := mem_inter.mp hz
    obtain ⟨f,hf,hzf⟩ := mem_biUnion.mp hz'
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨f,
      mem_filter.mpr ⟨hf,not_disjoint_iff.mpr ⟨z,hzf,hzu⟩⟩,hzf⟩,hzu⟩
  apply le_trans (card_le_card sub)
  by_cases small : active.card ≤ 1
  · apply le_trans (card_le_card inter_subset_left)
    exact (card_biUnion_le_card_mul active id 3
      (fun f hf => (h3 f (hm.1 (act _ hf))).le)).trans (by omega)
  obtain ⟨a,b,ne,hact⟩ := card_eq_two.mp (show active.card = 2 by omega)
  have ha : a ∈ M := act _ (by simp [hact])
  have hb : b ∈ M := act _ (by simp [hact])
  simpa [hact,biUnion_insert] using cap a (hm.1 ha) b (hm.1 hb) (hm.2 a ha b hb ne)

private lemma links_sum {d : ℕ} (hd : 3 ≤ d)
    (h3 : ∀ e ∈ E, e.card = 3)
    (h : HasMatchingNumber E s) (hr : IsResilient E s)
    (hs : 2 ≤ s) (hw : (univ \ U).card + 1 = 3*s)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hpair : ∀ p : Finset (Fin n), p.card ≤ 2 → ¬Disjoint p U →
      (U.filter (fun u => insert u p ∈ E)).card ≤ d)
    (hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E) :
    (∑ x ∈ univ \ U, (L x).card) ≤ (univ \ U).card * d := by
  let W := univ \ U
  have hW : W.card + 1 = 3*s := hw
  have hw' : 5 ≤ W.card := by omega
  have hwide : ∀ x, (L x).card ≤ W.card * d := by
    intro x
    apply link_card h hr hpair hL x
    intro M hm ms _
    have hlt := support_lt h3 cap hm ms hs
    omega
  have hWU : ∀ x ∈ W, x ∉ U := fun _ hx => (mem_sdiff.mp hx).2
  exact sum_cross_pairs hd hw' (fun x p hp => ((hL x p).mp hp).2.1) hwide
    (link_degree hpair hL)
    (fun x hx y hy hxy => link_cross cap hL (hWU _ hx) (hWU _ hy) hxy)

end

section

variable {n s : ℕ} {E M : Finset (Finset (Fin n))} {p X U : Finset (Fin n)}

/-- A matching avoiding a pair covers all its extension vertices, and
    we need at most one edge per extension vertex. -/
theorem extensions_cover
    (h : HasMatchingNumber E s) (hr : IsResilient E s)
    (hp : p.card ≤ 2) (he : ∀ x ∈ X, insert x p ∈ E) :
    ∃ N, IsMatching E N ∧ N.card ≤ X.card ∧ X ⊆ N.biUnion id ∧
      ∀ f ∈ N, Disjoint f p ∧ ¬Disjoint f X := by
  obtain ⟨M,hm,ms,avoid⟩ := hr p hp
  have hit : ∀ x ∈ X, ∃ f ∈ M, x ∈ f := by
    intro x hx'
    obtain ⟨y,hy,hym⟩ := max_hits h hm ms (he _ hx') ⟨x,mem_insert_self _ _⟩
    obtain ⟨f,hf,hyf⟩ := mem_biUnion.mp hym
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨f,hf,hyf⟩
    · exact False.elim (disjoint_left.mp (avoid _ hf) hyf hy)
  choose! F hF hF' using hit
  let N := X.image F
  have nm : N ⊆ M := by
    intro f hf
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hf
    exact hF _ hx'
  refine ⟨N,⟨nm.trans hm.1, fun _ ha _ hb => hm.2 _ (nm ha) _ (nm hb)⟩,
    card_image_le,?_,?_⟩
  · exact fun x hx' => mem_biUnion.mpr ⟨F x,mem_image_of_mem _ hx',hF' _ hx'⟩
  · intro f hf
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hf
    exact ⟨avoid _ (hF _ hx'),not_disjoint_iff.mpr ⟨x,hF' _ hx',hx'⟩⟩

private lemma fresh {T : Finset (Fin n)} (hx : 4 ≤ X.card) (ht : T.card = 3) :
    ∃ x ∈ X, x ∉ T := by
  by_contra! h
  have := card_le_card (show X ⊆ T from fun x hx' => h x hx')
  omega

/-- With every pair of disjoint edges covering at most three outside vertices,
    at least three edges are required. A mixed pair requires four edges. -/
theorem four_extensions_shape
    (h3 : ∀ e ∈ E, e.card = 3)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hp : p.card = 2) (hx : 4 ≤ X.card) (xu : X ⊆ U) (he : ∀ x ∈ X, insert x p ∈ E)
    (hm : IsMatching E M) (xm : X ⊆ M.biUnion id)
    (hit : ∀ f ∈ M, Disjoint f p ∧ ¬Disjoint f X) :
    3 ≤ M.card ∧ (∀ e ∈ E, ¬e ⊆ U) ∧ (¬Disjoint p U → X.card ≤ M.card) := by
  have cover : 4 ≤ ((M.biUnion id) ∩ U).card :=
    hx.trans (card_le_card (subset_inter xm xu))
  have lb : 3 ≤ M.card := by
    by_contra! small
    by_cases h1 : M.card ≤ 1
    · have b := (card_le_card (inter_subset_left (s₁ := M.biUnion id) (s₂ := U))).trans
        (card_biUnion_le_card_mul M id 3 (fun f hf => (h3 _ (hm.1 hf)).le))
      omega
    obtain ⟨a,b,ne,hM⟩ := card_eq_two.mp (show M.card = 2 by omega)
    have ha : a ∈ M := by simp [hM]
    have hb : b ∈ M := by simp [hM]
    have b' := cap a (hm.1 ha) b (hm.1 hb) (hm.2 a ha b hb ne)
    simp [hM,biUnion_insert] at cover
    omega
  have lim : ∀ f ∈ M, (p ∩ U).card + (f ∩ U).card ≤ 2 := by
    intro f hf
    obtain ⟨x,hx',xf⟩ := fresh hx (h3 _ (hm.1 hf))
    have edge := he _ hx'
    have xp : x ∉ p := by
      intro h
      rw [insert_eq_of_mem h] at edge
      have := h3 _ edge
      omega
    have dis : Disjoint (insert x p) f := by
      exact disjoint_left.mpr fun y hy yf => (mem_insert.mp hy).elim
        (fun h => xf (h ▸ yf)) (fun h => disjoint_left.mp (hit _ hf).1 yf h)
    by_contra! big
    exact two_hit cap edge (hm.1 hf) (insert_subset_insert x inter_subset_left)
      inter_subset_left (insert_subset_iff.mpr ⟨xu hx',inter_subset_right⟩) inter_subset_right
      (by rw [card_insert_of_notMem (fun h => xp (mem_inter.mp h).1)]; omega) dis
  have bound : ¬Disjoint p U → X.card ≤ M.card := by
    intro nd
    obtain ⟨x,xp,xu'⟩ := not_disjoint_iff.mp nd
    have pos := card_pos.mpr (show (p ∩ U).Nonempty from ⟨x,mem_inter.mpr ⟨xp,xu'⟩⟩)
    have sub : X ⊆ M.biUnion (fun f => f ∩ U) := by
      intro y hy
      obtain ⟨f,hf,hyf⟩ := mem_biUnion.mp (xm hy)
      exact mem_biUnion.mpr ⟨f,hf,mem_inter.mpr ⟨hyf,xu hy⟩⟩
    simpa using (card_le_card sub).trans
      (card_biUnion_le_card_mul M _ 1 (fun f hf => by
        have := lim _ hf
        omega))
  refine ⟨lb,?_,bound⟩
  intro e he' eu
  obtain ⟨x,hx',xe⟩ := fresh hx (h3 _ he')
  have ne := two_hit cap he' (he _ hx') (Subset.refl _) (singleton_subset_iff.mpr
    (mem_insert_self _ _)) eu (singleton_subset_iff.mpr (xu hx')) (by rw [h3 _ he',card_singleton])
  obtain ⟨y,ye,yp⟩ := not_disjoint_iff.mp ne
  have hy := (mem_insert.mp yp).resolve_left (fun h => xe (h ▸ ye))
  have avoid : ∀ f ∈ M, y ∉ f := fun f hf h => disjoint_left.mp (hit _ hf).1 h hy
  have small := thin_support h3 cap hm avoid
    (show insert y (e.erase y) ∈ E by rwa [insert_erase ye])
    ((erase_subset _ _).trans eu) (by rw [card_erase_of_mem ye,h3 _ he']) (eu ye)
  omega

end

section

variable {n s : ℕ} {E M : Finset (Finset (Fin n))} {p X U : Finset (Fin n)}

private lemma pair_size (h3 : ∀ e ∈ E, e.card = 3) (hp : p.card ≤ 2)
    (hx : 4 ≤ X.card) (he : ∀ x ∈ X, insert x p ∈ E) : p.card = 2 := by
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < X.card by omega)
  have := (h3 _ (he _ hx')).ge.trans (card_insert_le x p)
  omega

/-- An overfull mixed pair forces a three-edge crossing. Take two edges
    of a matching avoiding the pair, then use an extension missing their union. -/
theorem mixed_cost
    (h3 : ∀ e ∈ E, e.card = 3) (h : HasMatchingNumber E s) (hr : IsResilient E s)
    (hw : (univ \ U).card + 1 = 3*s)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hp : p.card ≤ 2) (mix : ¬Disjoint p U)
    (hx : 4 ≤ X.card) (xu : X ⊆ U) (he : ∀ x ∈ X, insert x p ∈ E) :
    X.card ≤ s ∧ (∀ e ∈ E, ¬e ⊆ U) ∧
      (3*s-7).choose 2 ≤ ((univ \ U).powersetCard 3 \ E).card := by
  have h2 := pair_size h3 hp hx he
  obtain ⟨M,hm,_,xm,hit⟩ := extensions_cover h hr hp he
  obtain ⟨lb,empty,ub⟩ := four_extensions_shape h3 cap h2 hx xu he hm xm hit
  have ms : M.card ≤ s := h.2 ⟨_,hm,rfl⟩
  refine ⟨(ub mix).trans ms,empty,?_⟩
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < M.card by omega)
  have ab := hm.2 _ ha _ hb ne
  have bad := cap _ (hm.1 ha) _ (hm.1 hb) ab
  obtain ⟨z,hz,out⟩ := not_subset.mp (show ¬X ⊆ a ∪ b by
    intro hsub
    have := card_le_card (subset_inter hsub xu)
    omega)
  let e := insert z p
  have edge : e ∈ E := he _ hz
  have zp : z ∉ p := by
    intro hzp
    have c := he _ hz
    rw [insert_eq_of_mem hzp] at c
    have := h3 _ c
    omega
  have dis : Disjoint e (a ∪ b) := by
    apply disjoint_left.mpr
    intro x xE xab
    rcases mem_insert.mp xE with rfl | xp
    · exact out xab
    · rcases mem_union.mp xab with ha' | hb'
      · exact disjoint_left.mp (hit _ ha).1 ha' xp
      · exact disjoint_left.mp (hit _ hb).1 hb' xp
  have ea := dis.mono_right (subset_union_left (s₁ := a) (s₂ := b))
  have eb := dis.mono_right (subset_union_right (s₁ := a) (s₂ := b))
  have e_ne : e ≠ a ∧ e ≠ b := by
    have ze : z ∈ e := mem_insert_self _ _
    exact ⟨fun h => out (mem_union_left _ (h ▸ ze)), fun h => out (mem_union_right _ (h ▸ ze))⟩
  have match3 : IsMatching E {e,a,b} := by
    refine ⟨by simp [insert_subset_iff,edge,hm.1 ha,hm.1 hb],?_⟩
    intro f hf g hg fg
    simp only [mem_insert,mem_singleton] at hf hg
    rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
    · exact False.elim (fg rfl)
    · exact ea
    · exact eb
    · exact ea.symm
    · exact False.elim (fg rfl)
    · exact ab
    · exact eb.symm
    · exact ab.symm
    · exact False.elim (fg rfl)
  have c3 : ({e,a,b} : Finset _).card = 3 :=
    card_triple_eq_three_iff.mpr ⟨e_ne.1,e_ne.2,ne⟩
  have cover : 4 ≤ ((({e,a,b} : Finset _).biUnion id) ∩ U).card := by
    obtain ⟨x,xa,xx⟩ := not_disjoint_iff.mp (hit _ ha).2
    obtain ⟨y,yb,yx⟩ := not_disjoint_iff.mp (hit _ hb).2
    obtain ⟨u,up,uu⟩ := not_disjoint_iff.mp mix
    have xy := disjoint_iff_ne.mp ab _ xa _ yb
    have zu : z ≠ u := fun h => zp (h ▸ up)
    have sub : ({z,u} : Finset _) ⊆ e := by simp [e,insert_subset_iff,up]
    have sub' : ({x,y} : Finset _) ⊆ a ∪ b := by simp [insert_subset_iff,xa,yb]
    have d := dis.mono sub sub'
    have c4 : (({z,u} : Finset _) ∪ {x,y}).card = 4 := by
      rw [card_union_of_disjoint d,card_pair zu,card_pair xy]
    rw [← c4]
    refine card_le_card (subset_inter ?_ ?_)
    · simpa [biUnion_insert] using union_subset_union sub sub'
    · simp [insert_subset_iff,xu xx,xu yx,uu,xu hz]
  have cost := crossing_cost h3 h hw match3 cover
  rwa [c3, show 3*(s+1-3)-1 = 3*s-7 by omega] at cost

end

section

variable {n s : ℕ} {E M : Finset (Finset (Fin n))} {p X U : Finset (Fin n)}

/-- In the absence of a two-edge crossing, any pair has at most s+1 extensions
    outside the core. Only one edge of a matching can cover two outside points. -/
theorem degree_bound (h3 : ∀ e ∈ E, e.card = 3)
    (h : HasMatchingNumber E s) (hr : IsResilient E s) (hs : 3 ≤ s)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3)
    (hp : p.card ≤ 2) : (U.filter (fun x => insert x p ∈ E)).card ≤ s+1 := by
  let X := U.filter (fun x => insert x p ∈ E)
  obtain ⟨M,hm,_,xm,_⟩ := extensions_cover h hr hp
    (show ∀ x ∈ X, insert x p ∈ E from fun x hx => (mem_filter.mp hx).2)
  have ms : M.card ≤ s := h.2 ⟨M,hm,rfl⟩
  let B : Finset (Fin n) → Finset (Fin n) := fun e => e ∩ U
  have sub : X ⊆ M.biUnion B := by
    intro x hx
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp (xm hx)
    exact mem_biUnion.mpr ⟨e,he,mem_inter.mpr ⟨xe,(mem_filter.mp hx).1⟩⟩
  apply le_trans (card_le_card sub)
  by_cases small : ∀ e ∈ M, (B e).card ≤ 1
  · exact (card_biUnion_le_card_mul _ _ _ small).trans (by omega)
  push Not at small
  obtain ⟨e,he,big⟩ := small
  have ub : (B e).card ≤ 3 := (card_le_card inter_subset_left).trans (h3 e (hm.1 he)).le
  have rest : ∀ f ∈ M.erase e, (B f).card ≤ 3 - (B e).card := by
    intro f hf
    obtain ⟨ne,hf⟩ := mem_erase.mp hf
    have c := cap _ (hm.1 hf) _ (hm.1 he) (hm.2 _ hf _ he ne)
    have dis : Disjoint (B f) (B e) := (hm.2 _ hf _ he ne).mono inter_subset_left inter_subset_left
    have b : (B f).card + (B e).card ≤ 3 := by
      rw [← card_union_of_disjoint dis]
      exact (card_le_card (subset_inter (union_subset_union inter_subset_left inter_subset_left)
        (union_subset inter_subset_right inter_subset_right))).trans c
    omega
  have le := card_biUnion_le_card_mul _ _ _ rest
  rw [card_erase_of_mem he] at le
  rw [← insert_erase he,biUnion_insert]
  apply le_trans (card_union_le _ _)
  rcases (show (B e).card = 2 ∨ (B e).card = 3 by omega) with h2 | h3
  · rw [h2] at le
    omega
  · rw [h3] at le
    omega

private lemma allowance (hs : 3 ≤ s) :
    3*(s-4).choose 2 + (s-4) + 1 ≤ (3*s-10).choose 2 + 2 ∧
    (3*s-1)*s + (3*(s-4).choose 2 + (s-4) + 1) ≤
      (3*s-1)*3 + (3*s-7).choose 2 + 2 := by
  by_cases h3 : s = 3
  · subst s; decide
  by_cases h4 : s = 4
  · subst s; decide
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ s by omega)
  rw [show 5+t-4 = t+1 by omega, show 3*(5+t)-10 = (3*t+4)+1 by omega,
    show 3*(5+t)-7 = (3*t+7)+1 by omega, show 3*(5+t)-1 = 3*t+14 by omega]
  have bin : ∀ k : ℕ, (k+1)*k = (k+1).choose 2 * 2 := by
    intro k
    simpa only [Nat.choose_one_right] using Nat.add_one_mul_choose_eq k 1
  constructor
  · nlinarith [bin t,bin (3*t+4), Nat.zero_le (t*t)]
  · nlinarith [bin t,bin (3*t+7)]

end

section

variable {n s : ℕ} {E : Finset (Finset (Fin n))} {U : Finset (Fin n)}

/-- All local configurations surviving the count in the absence of
    a disjoint pair with four outside vertices. -/
theorem local_surplus
    (h3 : ∀ e ∈ E, e.card = 3) (h : HasMatchingNumber E s) (hr : IsResilient E s)
    (hs : 3 ≤ s) (hc : E.card = (3*s+2).choose 3+1)
    (hw : (univ \ U).card + 1 = 3*s)
    (cap : ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3) :
    (∀ e ∈ E, ¬e ⊆ U) ∧
    (3*s-10).choose 2 ≤ ((univ \ U).powersetCard 3 \ E).card ∧
    (univ \ U).card.choose 2 * 3 + (3*(s-4).choose 2 + (s-4) + 1) ≤
      ∑ p ∈ (univ \ U).powersetCard 2, (U.filter (fun x => insert x p ∈ E)).card := by
  let W := univ \ U
  let L := fun x : Fin n => (U.powersetCard 2).filter (fun p => insert x p ∈ E)
  let G := E.filter (fun e => e ⊆ U)
  let N := fun p : Finset (Fin n) => U.filter (fun x => insert x p ∈ E)
  let A := (W.powersetCard 3 \ E).card
  let B := ∑ x ∈ W, (L x).card
  let C := ∑ p ∈ W.powersetCard 2, (N p).card
  have hW : W.card + 1 = 3*s := hw
  have hw' : 5 ≤ W.card := by omega
  have hL : ∀ x p, p ∈ L x ↔ p ⊆ U ∧ p.card = 2 ∧ insert x p ∈ E := by
    intro x p
    simp [L,mem_powersetCard,and_assoc]
  have hG : ∀ e, e ∈ G ↔ e ∈ E ∧ e ⊆ U := fun e => mem_filter
  have hWU : ∀ x ∈ W, x ∉ U := fun _ hx => (mem_sdiff.mp hx).2
  have excess : W.card*3 + W.card.choose 2 * 3 + 1 + A < B + C + G.card := by
    by_contra! bound
    have cost := partition_bound h3 hL hG (show W = univ \ U from rfl) bound
    rw [show W.card + 3 = 3*s+2 by omega] at cost
    omega
  have star : ∃ p : Finset (Fin n), p.card ≤ 2 ∧ 4 ≤ (N p).card := by
    by_contra! small
    have hpair : ∀ p : Finset (Fin n), p.card ≤ 2 → (N p).card ≤ 3 :=
      fun p hp => Nat.le_of_lt_succ (small p hp)
    have hsum : B ≤ W.card * 3 := links_sum (le_refl 3) h3 h hr (by omega) hw
      cap (fun p hp _ => hpair p hp) hL
    have h9 : ∀ x ∈ U, (L x).card ≤ 9 := by
      intro x hx
      by_cases hem : (L x).Nonempty
      · obtain ⟨p,hp⟩ := hem
        obtain ⟨pu,h2,he⟩ := (hL _ _).mp hp
        exact link_card h hr (fun p hp _ => hpair p hp) hL x (k := 3) (d := 3)
          (fun M hm _ avoid => thin_support h3 cap hm avoid he pu h2 hx)
      · simp [not_nonempty_iff_eq_empty.mp hem]
    have cost : C + G.card ≤ W.card.choose 2 * 3 + 1 :=
      outer_cost h3 cap hL h9 (fun e he => (hG e).mp he) hw' hWU hpair
    omega
  obtain ⟨p,hp,hp4⟩ := star
  obtain ⟨X,hx,cx⟩ := exists_subset_card_eq hp4
  have xu : X ⊆ U := fun _ h => (mem_filter.mp (hx h)).1
  have he : ∀ x ∈ X, insert x p ∈ E := fun x h => (mem_filter.mp (hx h)).2
  obtain ⟨M,hm,le,xm,hit⟩ := extensions_cover h hr hp he
  obtain ⟨lb,noG,_⟩ := four_extensions_shape h3 cap (pair_size h3 hp cx.ge he) cx.ge xu he hm xm hit
  have four : 4 ≤ (M.biUnion id ∩ U).card :=
    cx.ge.trans (card_le_card (subset_inter xm xu))
  have loss : (3*s-10).choose 2 ≤ A :=
    (Nat.choose_le_choose 2 (show 3*s-10 ≤ 3*(s+1-M.card)-1 by omega)).trans
      (crossing_cost h3 h hw hm four)
  have ge : G.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (by
    intro e he'
    obtain ⟨he',eu⟩ := (hG e).mp he'
    exact noG e he' eu))
  refine ⟨noG,loss,?_⟩
  change W.card.choose 2 * 3 + (3*(s-4).choose 2 + (s-4) + 1) ≤ C
  obtain ⟨allow,allow'⟩ := allowance hs
  by_cases mixed : ∀ p : Finset (Fin n), p.card ≤ 2 → ¬Disjoint p U → (N p).card ≤ 3
  · have b : B ≤ W.card * 3 := links_sum (le_refl 3) h3 h hr (by omega) hw cap mixed hL
    omega
  have b : B ≤ W.card * s := by
    apply links_sum hs h3 h hr (by omega) hw cap _ hL
    intro q hq nd
    by_cases small : (N q).card ≤ 3
    · exact small.trans hs
    · exact (mixed_cost h3 h hr hw cap hq nd (show 4 ≤ (N q).card by omega)
        (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)).1
  push Not at mixed
  obtain ⟨q,hq,nd,hq4⟩ := mixed
  have strong : (3*s-7).choose 2 ≤ A := (mixed_cost h3 h hr hw cap hq nd hq4
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)).2.2
  rw [← show W.card = 3*s-1 by omega] at allow'
  omega

end

end ThreeOutside

/-- In every core a disjoint pair covers at least four outside vertices,
    and the core is missing at least C(3s−4,2) triples. -/
def H1 : Prop := ∀ (s : ℕ) (E : Finset (Finset (Fin (2*((3*s+2).choose 3)+s)))),
    3 ≤ s → (∀ e ∈ E, e.card = 3) → HasMatchingNumber E s → IsResilient E s →
    E.card = (3*s+2).choose 3+1 →
    (∀ U : Finset (Fin (2*((3*s+2).choose 3)+s)), (univ \ U).card + 1 = 3*s →
      (∃ e ∈ E, ∃ f ∈ E, Disjoint e f ∧ 4 ≤ ((e ∪ f) ∩ U).card) ∧
      (3*s-4).choose 2 ≤ ((univ \ U).powersetCard 3 \ E).card) → False

/-- A core with no such pair must meet every edge, have many missing
    triples, and have a large total external degree on its pairs. -/
def H2 : Prop := ∀ (s : ℕ) (E : Finset (Finset (Fin (2*((3*s+2).choose 3)+s)))),
    3 ≤ s → (∀ e ∈ E, e.card = 3) → HasMatchingNumber E s → IsResilient E s →
    E.card = (3*s+2).choose 3+1 →
    ∀ U : Finset (Fin (2*((3*s+2).choose 3)+s)), (univ \ U).card + 1 = 3*s →
      (∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3) →
      (∀ e ∈ E, ¬e ⊆ U) →
      (3*s-10).choose 2 ≤ ((univ \ U).powersetCard 3 \ E).card →
      (∀ p : Finset (Fin (2*((3*s+2).choose 3)+s)), p.card = 2 →
        (U.filter (fun x => insert x p ∈ E)).card ≤ s+1) →
      (univ \ U).card.choose 2 * 3 + (3*(s-4).choose 2 + (s-4) + 1) ≤
        (∑ p ∈ (univ \ U).powersetCard 2, (U.filter (fun x => insert x p ∈ E)).card) →
      False

theorem main : H1 → H2 → OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1.H2 := by
  intro pairs highDegree s E hs h3 h hr hc
  by_cases safe : ∃ U : Finset (Fin (2*((3*s+2).choose 3)+s)),
      (univ \ U).card + 1 = 3*s ∧
      ∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3
  · obtain ⟨U,hw,cap⟩ := safe
    obtain ⟨empty,loss,high⟩ := ThreeOutside.local_surplus h3 h hr hs hc hw cap
    exact highDegree s E hs h3 h hr hc U hw cap empty loss
      (fun p hp => ThreeOutside.degree_bound h3 h hr hs cap hp.le) high
  apply pairs s E hs h3 h hr hc
  intro U hw
  have bad : ¬∀ e ∈ E, ∀ f ∈ E, Disjoint e f → ((e ∪ f) ∩ U).card ≤ 3 :=
    fun cap => safe ⟨U,hw,cap⟩
  push Not at bad
  obtain ⟨e,he,f,hf,d,cross⟩ := bad
  have ne : e ≠ f := by
    intro eq
    subst f
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [h3 _ he]; decide)
    exact disjoint_left.mp d hx hx
  have hm : IsMatching E {e,f} := by
    refine ⟨by simp [insert_subset_iff,he,hf],?_⟩
    intro a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (ab rfl)
    · exact d
    · exact d.symm
    · exact False.elim (ab rfl)
  have c : 4 ≤ ((({e,f} : Finset _).biUnion id) ∩ U).card := by
    simpa [biUnion_insert] using Nat.succ_le_of_lt cross
  have loss := ThreeOutside.crossing_cost h3 h hw hm c
  rw [card_pair ne,show 3*(s+1-2)-1 = 3*s-4 by omega] at loss
  exact ⟨⟨e,he,f,hf,d,cross⟩,loss⟩

end OMA.R_arxiv_2503_08406_R1_H2_R1_H2_R1_H2_R1
