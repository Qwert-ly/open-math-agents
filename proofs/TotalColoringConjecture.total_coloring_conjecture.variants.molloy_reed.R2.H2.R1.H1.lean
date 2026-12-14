import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
import Mathlib

-- Credit: @Qwert-ly
-- Related local lemma proof consulted for context:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H1.R1.H1.lean (via LTS Wiki)

/-
We construct a full proper coloring. Call x a hit at u if the color
of x equals the label of ux. Each x is a hit at at most one center.

A move changes x to a color used by at most one neighbor y. If y exists,
it changes color too. Choosing the alternatives at y with multiplicity
at most two keeps the number of moves involving any given vertex and
new color at most three. Consequently each move conflicts with only
linearly many moves, including conflicts caused by hitting the same center.

For each center with at least 6144 hits we take three disjoint blocks of
2048 hits each. An independent transversal gives one move per block.
These simultaneous changes remove at least three hits at each such center,
while at most two hits are gained anywhere. Minimizing the maximum number
of hits therefore gives a uniform bound of 6145.
-/

namespace Astra

section

open Finset

/- Count conflict-free choices by induction over the set of blocks used.
Erasing the block containing a prescribed symbol bounds its frequency. -/
set_option maxHeartbeats 800000 in
theorem transversal {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (opts : I → Finset A) (R : A → A → Prop) [DecidableRel R]
    (hs : ∀ a b, R a b → R b a)
    (ho : ∀ i j a, a ∈ opts i → a ∈ opts j → i = j)
    (k : ℕ) (hk : 0 < k) (hsize : ∀ i, 16 * k ≤ (opts i).card)
    (hdeg : ∀ a, (Finset.univ.filter (R a)).card ≤ k) :
    ∃ f : I → A, (∀ i, f i ∈ opts i) ∧ ∀ i j, i ≠ j → ¬ R (f i) (f j) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨isEmptyElim, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr he =>
  obtain ⟨i₀⟩ := he
  obtain ⟨z, _⟩ := card_pos.mp (lt_of_lt_of_le (by omega) (hsize i₀))
  let good (S : Finset I) := univ.filter fun f : I → A =>
    (∀ i ∈ S, f i ∈ opts i) ∧ (∀ i ∉ S, f i = z) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j)
  have memGood (S : Finset I) (f : I → A) : f ∈ good S ↔
      (∀ i ∈ S, f i ∈ opts i) ∧ (∀ i ∉ S, f i = z) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ R (f i) (f j) := by simp only [good, mem_filter, mem_univ, true_and]
  have grow (S : Finset I) : ∀ i ∉ S, 2 * k * (good S).card ≤ (good (insert i S)).card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
    intro i hi
    let bad (b : A) := (good S).filter fun f => ∃ j ∈ S, f j = b
    have rare (b : A) : 2 * k * (bad b).card ≤ (good S).card := by
      by_cases ex : ∃ j ∈ S, b ∈ opts j
      · obtain ⟨j, hj, hb⟩ := ex
        have atJ (f : I → A) (hf : f ∈ bad b) : f j = b := by
          obtain ⟨hg, w, hw, hw'⟩ := mem_filter.mp hf
          have hwj : w = j := ho w j b (hw' ▸ ((memGood S f).mp hg).1 w hw) hb
          exact hwj ▸ hw'
        have hle : (bad b).card ≤ (good (S.erase j)).card := by
          refine card_le_card_of_injOn (fun f => Function.update f j z) ?_ ?_
          · intro f hf
            obtain ⟨h₁, h₂, h₃⟩ := (memGood S f).mp (mem_filter.mp hf).1
            apply (memGood (S.erase j) (Function.update f j z)).mpr
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              obtain ⟨hne, hx⟩ := mem_erase.mp hx
              rw [Function.update_of_ne hne]
              exact h₁ x hx
            · intro x hx
              by_cases he : x = j
              · simp [he]
              · rw [Function.update_of_ne he]
                exact h₂ x (fun h => hx (mem_erase.mpr ⟨he,h⟩))
            · intro x hx y hy hxy
              obtain ⟨hxj,hx⟩ := mem_erase.mp hx
              obtain ⟨hyj,hy⟩ := mem_erase.mp hy
              rw [Function.update_of_ne hxj, Function.update_of_ne hyj]
              exact h₃ x hx y hy hxy
          · intro f hf g hg h
            funext x
            by_cases he : x = j
            · rw [he, atJ f hf, atJ g hg]
            · simpa [Function.update_of_ne he] using congrFun h x
        have h := ih (S.erase j) (erase_ssubset hj) j (notMem_erase _ _)
        rw [insert_erase hj] at h
        exact (Nat.mul_le_mul_left _ hle).trans h
      · have hemp : bad b = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro f hf
          obtain ⟨hg, j, hj, he⟩ := mem_filter.mp hf
          exact ex ⟨j,hj,he ▸ ((memGood S f).mp hg).1 j hj⟩
        simp [hemp]
    let ext (a : A) := (good (insert i S)).filter fun f => f i = a
    have lower (a : A) (ha : a ∈ opts i) : (good S).card ≤ 2 * (ext a).card := by
      let blocked := (univ.filter (R a)).biUnion bad
      have hblocked : 2 * k * blocked.card ≤ k * (good S).card := by
        calc 2 * k * blocked.card
            ≤ 2 * k * ∑ b ∈ univ.filter (R a), (bad b).card :=
              Nat.mul_le_mul_left _ card_biUnion_le
          _ = ∑ b ∈ univ.filter (R a), 2 * k * (bad b).card := mul_sum _ _ _
          _ ≤ ∑ _b ∈ univ.filter (R a), (good S).card := sum_le_sum (fun b _ => rare b)
          _ = (univ.filter (R a)).card * (good S).card := by simp
          _ ≤ k * (good S).card := Nat.mul_le_mul_right _ (hdeg a)
      have hhalf : 2 * blocked.card ≤ (good S).card :=
        Nat.le_of_mul_le_mul_left (by rw [← Nat.mul_assoc, Nat.mul_comm k 2]; exact hblocked) hk
      have hle : (good S \ blocked).card ≤ (ext a).card := by
        refine card_le_card_of_injOn (fun f => Function.update f i a) ?_ ?_
        · intro f hf
          obtain ⟨hg, hb⟩ := mem_sdiff.mp hf
          obtain ⟨h₁, h₂, h₃⟩ := (memGood S f).mp hg
          have free (x : I) (hx : x ∈ S) : ¬ R a (f x) := fun h =>
            hb (mem_biUnion.mpr ⟨f x, mem_filter.mpr ⟨mem_univ _,h⟩,
              mem_filter.mpr ⟨hg, x, hx, rfl⟩⟩)
          refine mem_filter.mpr ⟨(memGood (insert i S) (Function.update f i a)).mpr ⟨?_,?_,?_⟩, by simp⟩
          · intro x hx
            by_cases he : x = i
            · simpa [he] using ha
            · rw [Function.update_of_ne he]
              exact h₁ x ((mem_insert.mp hx).resolve_left he)
          · intro x hx
            rw [mem_insert, not_or] at hx
            rw [Function.update_of_ne hx.1]
            exact h₂ x hx.2
          · intro x hx y hy hxy
            by_cases he : x = i
            · subst x
              rw [Function.update_self, Function.update_of_ne hxy.symm]
              exact free y ((mem_insert.mp hy).resolve_left hxy.symm)
            by_cases he' : y = i
            · subst y
              rw [Function.update_self, Function.update_of_ne he]
              exact fun h => free x ((mem_insert.mp hx).resolve_left he) (hs _ _ h)
            rw [Function.update_of_ne he, Function.update_of_ne he']
            exact h₃ x ((mem_insert.mp hx).resolve_left he) y ((mem_insert.mp hy).resolve_left he') hxy
        · intro f hf g hg h
          funext x
          by_cases he : x = i
          · rw [he, ((memGood S f).mp (mem_sdiff.mp hf).1).2.1 i hi,
              ((memGood S g).mp (mem_sdiff.mp hg).1).2.1 i hi]
          · simpa [Function.update_of_ne he] using congrFun h x
      have hsplit : (good S).card ≤ (good S \ blocked).card + blocked.card := by
        have hsub : good S ⊆ (good S \ blocked) ∪ blocked := by
          intro f hf
          by_cases h : f ∈ blocked
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hf,h⟩)
        exact (card_le_card hsub).trans (card_union_le _ _)
      omega
    have htotal : (good (insert i S)).card = ∑ a ∈ opts i, (ext a).card :=
      card_eq_sum_card_fiberwise (f := fun f : I → A => f i)
        (fun f hf => ((memGood _ _).mp hf).1 i (mem_insert_self _ _))
    have hle : 4 * k * (good S).card ≤ 2 * (good (insert i S)).card := by
      rw [htotal, mul_sum]
      calc 4 * k * (good S).card
          ≤ (opts i).card * (good S).card := Nat.mul_le_mul_right _ (by have := hsize i; omega)
        _ = ∑ _a ∈ opts i, (good S).card := by simp
        _ ≤ ∑ a ∈ opts i, 2 * (ext a).card := sum_le_sum lower
    rw [show 4 * k * (good S).card = 2 * (2 * k * (good S).card) by ring] at hle
    omega
  have pos (S : Finset I) : 0 < (good S).card := by
    induction S using Finset.induction_on with
    | empty => exact card_pos.mpr ⟨fun _ => z, (memGood _ _).mpr (by simp)⟩
    | insert i S hi ih => exact lt_of_lt_of_le (by positivity) (grow S i hi)
  obtain ⟨f, hf⟩ := card_pos.mp (pos univ)
  obtain ⟨h₁, _, h₃⟩ := (memGood _ _).mp hf
  exact ⟨f, fun i => h₁ i (mem_univ _), fun i j => h₃ i (mem_univ _) j (mem_univ _)⟩

end

end Astra

namespace Astra

open Finset SimpleGraph

theorem doubleHits {V A : Type} [DecidableEq A] (N : Finset V) (f : V → A)
    (T : Finset A) (h : ∀ a ∈ T, 2 ≤ (N.filter fun z => f z = a).card) :
    2 * T.card ≤ (N.filter fun z => f z ∈ T).card := by
  rw [← sum_card_fiberwise_eq_card_filter]
  calc
    2 * T.card = ∑ _a ∈ T, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum h

theorem many {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hr : G.IsRegularOfDegree d) (f : V → Fin (d+1)) (x : V) :
    d ≤ 2 * (Finset.univ.filter fun a : Fin (d+1) =>
      ((G.neighborFinset x).filter fun y => f y = a).card ≤ 1).card := by
  let N := G.neighborFinset x
  let small (a : Fin (d+1)) := (N.filter fun z => f z = a).card ≤ 1
  let T := univ.filter fun a => ¬ small a
  have hT : 2 * T.card ≤ N.card := by
    apply (doubleHits N f T ?_).trans (card_filter_le _ _)
    intro a ha
    exact Nat.lt_of_not_ge (mem_filter.mp ha).2
  have hN : N.card = d := (G.card_neighborFinset_eq_degree x).trans (hr.degree_eq x)
  have h := univ.card_filter_add_card_filter_not small
  rw [card_univ, Fintype.card_fin] at h
  change (univ.filter small).card + T.card = d + 1 at h
  change d ≤ 2 * (univ.filter small).card
  omega

theorem helperRow {V : Type} [DecidableEq V] (d : ℕ) (N : Finset V) (hN : N.card = d)
    (f : V → Fin (d+1)) (b : Fin (d+1)) (hb : ∀ x ∈ N, f x ≠ b) :
    ∃ g : V → Fin (d+1), (∀ x ∈ N, ∀ z ∈ N, z ≠ x → f z ≠ g x) ∧
      (∀ x ∈ N, g x ≠ b) ∧ ∀ a, (N.filter (fun x => g x = a)).card ≤ 2 := by
  classical
  let T := univ.filter fun a : Fin (d+1) => 2 ≤ (N.filter fun z => f z = a).card
  let X := N.filter fun x => f x ∈ T
  let U := univ \ insert b (N.image f)
  have hT : 2 * T.card ≤ X.card := doubleHits N f T fun _ ha => (mem_filter.mp ha).2
  have hX : X.card ≤ U.card * 2 := by
    have sub : N.image f ⊆ T ∪ (N \ X).image f := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      by_cases ht : f x ∈ T
      · exact mem_union_left _ ht
      · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
          ⟨hx, fun h => ht (mem_filter.mp h).2⟩))
    have h1 := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le T.card))
    rw [card_sdiff_of_subset (show X ⊆ N from filter_subset _ _)] at h1
    have h2 : X.card ≤ N.card := card_filter_le _ _
    have h3 := card_insert_le b (N.image f)
    dsimp only [U]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (U × Fin 2) by simpa using hX)
  let g (x : V) := if h : x ∈ X then (j ⟨x,h⟩).1.val else f x
  let i (x : V) := if h : x ∈ X then (j ⟨x,h⟩).2 else 0
  have fresh (x : V) (h : x ∈ X) : g x ≠ b ∧ g x ∉ N.image f := by
    rw [show g x = (j ⟨x,h⟩).1.val from dif_pos h]
    exact not_or.mp (mt mem_insert.mpr (mem_sdiff.mp (j ⟨x,h⟩).1.property).2)
  have good (x : V) (hx : x ∈ N) (z : V) (hz : z ∈ N) (hne : z ≠ x) : f z ≠ g x := by
    by_cases ht : x ∈ X
    · intro h
      exact (fresh x ht).2 (mem_image.mpr ⟨z,hz,h⟩)
    · rw [show g x = f x from dif_neg ht]
      intro h
      apply ht
      refine mem_filter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact Finset.one_lt_card.mpr ⟨z,mem_filter.mpr ⟨hz,h⟩,x,mem_filter.mpr ⟨hx,rfl⟩,hne⟩
  refine ⟨g,good,?_,?_⟩
  · intro x hx
    by_cases ht : x ∈ X
    · exact (fresh x ht).1
    · rw [show g x = f x from dif_neg ht]
      exact hb x hx
  · intro a
    have bound : (N.filter fun x => g x = a).card ≤ (univ : Finset (Fin 2)).card := by
      apply card_le_card_of_injOn i (fun _ _ => mem_univ _)
      intro x hx z hz hi
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨hz,hza⟩ := mem_filter.mp hz
      have heq : g x = g z := hxa.trans hza.symm
      by_contra hxz
      have hxt : x ∈ X := by
        by_contra h
        exact good z hz x hx hxz ((dif_neg h : g x = f x).symm.trans heq)
      have hzt : z ∈ X := by
        by_contra h
        exact good x hx z hz (Ne.symm hxz) ((dif_neg h : g z = f z).symm.trans heq.symm)
      simp only [g,i,dif_pos hxt,dif_pos hzt] at heq hi
      exact hxz (congrArg Subtype.val (j.injective (Prod.ext (Subtype.ext heq) hi)))
    simpa using bound

theorem helpers {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hr : G.IsRegularOfDegree d) (f : V → Fin (d+1))
    (hp : ∀ x y, G.Adj x y → f x ≠ f y) :
    ∃ g : V → V → Fin (d+1),
      (∀ y x, G.Adj y x → ∀ z, G.Adj y z → z ≠ x → f z ≠ g y x) ∧
      (∀ y x, G.Adj y x → g y x ≠ f y) ∧
      ∀ y a, ((G.neighborFinset y).filter (fun x => g y x = a)).card ≤ 2 := by
  choose g h₁ h₂ h₃ using fun y => helperRow d (G.neighborFinset y)
    ((G.card_neighborFinset_eq_degree y).trans (hr.degree_eq y)) f (f y)
    (fun x hx => hp x y ((G.mem_neighborFinset y x).mp hx).symm)
  exact ⟨g,fun y x h z k => h₁ y x ((G.mem_neighborFinset y x).mpr h)
    z ((G.mem_neighborFinset y z).mpr k),
    fun y x h => h₂ y x ((G.mem_neighborFinset y x).mpr h),h₃⟩

end Astra

namespace Astra

open Finset

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- A move records the new colors of precisely the vertices it changes. -/
structure Legal (G : SimpleGraph V) (f : V → P) (s : Finset (V × P)) : Prop where
  changes : ∀ x a, (x,a) ∈ s → a ≠ f x
  single : ∀ x a b, (x,a) ∈ s → (x,b) ∈ s → a = b
  inside : ∀ x y a, (x,a) ∈ s → (y,a) ∈ s → ¬ G.Adj x y
  outside : ∀ x y a, (x,a) ∈ s → G.Adj x y → f y = a → ∃ b, (y,b) ∈ s

/-- Recolor x with a color occurring at most once in its neighborhood.
When a neighbor y has that color, move y to its designated alternative. -/
theorem moves (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → P) (g : V → V → P)
    (hg : ∀ y x, G.Adj y x → ∀ z, G.Adj y z → z ≠ x → f z ≠ g y x)
    (hc : ∀ y x, G.Adj y x → g y x ≠ f y)
    (hn : ∀ y a, ((G.neighborFinset y).filter (fun x => g y x = a)).card ≤ 2)
    (good : V → Finset P)
    (hgood : ∀ x a, a ∈ good x → a ≠ f x ∧
      ((G.neighborFinset x).filter fun y => f y = a).card ≤ 1) :
    ∃ m : V × P → Finset (V × P), (∀ a, (m a).card ≤ 2) ∧
      (∀ p, (univ.filter fun a => p ∈ m a).card ≤ 3) ∧
      ∀ a, a.2 ∈ good a.1 → a ∈ m a ∧ Legal G f (m a) := by
  let N (x : V) (a : P) := (G.neighborFinset x).filter fun y => f y = a
  let m (p : V × P) := if p.2 ∈ good p.1 then
    insert p ((N p.1 p.2).image fun y => (y, g y p.1)) else ∅
  have spec (x : V) (a : P) (h : a ∈ good x) (y : V) (b : P) :
      (y,b) ∈ m (x,a) ↔ (y = x ∧ b = a) ∨ (G.Adj x y ∧ f y = a ∧ b = g y x) := by
    simp [m, h, N, G.mem_neighborFinset, (eq_comm : g y x = b ↔ b = g y x), and_assoc]
  refine ⟨m, ?_, ?_, ?_⟩
  · rintro ⟨x,a⟩
    by_cases ha : a ∈ good x
    · simp only [m, if_pos ha]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        (card_image_le.trans (hgood x a ha).2))
    · simp [m, ha]
  · rintro ⟨y,b⟩
    let T := (G.neighborFinset y).filter fun x => g y x = b
    have sub : (univ.filter fun a => (y,b) ∈ m a) ⊆
        insert (y,b) (T.image fun x => (x, f y)) := by
      rintro ⟨x,a⟩ h
      have hp := (mem_filter.mp h).2
      by_cases ha : a ∈ good x
      · rcases (spec x a ha y b).mp hp with ⟨rfl,rfl⟩ | ⟨had, hf, hb⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.mpr ⟨x, mem_filter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr had.symm, hb.symm⟩, Prod.ext rfl hf⟩)
      · simp [m,ha] at hp
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_image_le.trans (hn y b))))
  · rintro ⟨x,a⟩ ha
    change a ∈ good x at ha
    have hs := spec x a ha
    refine ⟨(hs x a).mpr (Or.inl ⟨rfl,rfl⟩), ?_, ?_, ?_, ?_⟩
    · intro y b hmem
      rcases (hs y b).mp hmem with ⟨rfl,rfl⟩ | ⟨hy,_,rfl⟩
      · exact (hgood _ _ ha).1
      · exact hc y x hy.symm
    · intro y b c hb hc'
      rcases (hs y b).mp hb with ⟨hy,hb⟩ | ⟨hy,_,hb⟩ <;>
        rcases (hs y c).mp hc' with ⟨hz,hc'⟩ | ⟨hz,_,hc'⟩
      · exact hb.trans hc'.symm
      · exact (hz.ne hy.symm).elim
      · exact (hy.ne hz.symm).elim
      · exact hb.trans hc'.symm
    · intro y z b hy hz hyz
      rcases (hs y b).mp hy with ⟨hy,hb⟩ | ⟨hy,fy,hb⟩ <;>
        rcases (hs z b).mp hz with ⟨hz,hc'⟩ | ⟨hz,fz,hc'⟩
      · exact hyz.ne (hy.trans hz.symm)
      · exact hc z x hz.symm (hc'.symm.trans (hb.trans fz.symm))
      · exact hc y x hy.symm (hb.symm.trans (hc'.trans fy.symm))
      · exact hyz.ne (card_le_one.mp (hgood x a ha).2 y
          (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hy,fy⟩) z
          (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz,fz⟩))
    · intro y z b hmem hyz hf
      rcases (hs y b).mp hmem with ⟨rfl,rfl⟩ | ⟨hy,_,rfl⟩
      · exact ⟨g z y, (hs z _).mpr (Or.inr ⟨hyz,hf,rfl⟩)⟩
      · have he : z = x := Classical.byContradiction fun h => hg y x hy.symm z hyz h hf
        exact ⟨a, (hs z _).mpr (Or.inl ⟨he,rfl⟩)⟩

end Astra

namespace Astra

open Finset

def clash {V P : Type} (G : SimpleGraph V) (l : V → V → P) (p q : V × P) : Prop :=
  p.1 = q.1 ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨
    ∃ u, G.Adj u p.1 ∧ p.2 = l u p.1 ∧ G.Adj u q.1 ∧ q.2 = l u q.1

theorem clash_bound {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hr : G.IsRegularOfDegree d)
    (hP : Fintype.card P = d + 1) (l : V → V → P)
    (hl : ∀ u w v, G.Adj u v → G.Adj w v → l u v = l w v → u = w)
    (m : V × P → Finset (V × P)) (hm : ∀ a, (m a).card ≤ 2)
    (hn : ∀ p, (Finset.univ.filter fun a => p ∈ m a).card ≤ 3) (a : V × P) :
    open Classical in
    (Finset.univ.filter fun b => ∃ p ∈ m a, ∃ q ∈ m b, clash G l p q).card ≤ 24 * (d+1) := by
  classical
  have hN (v : V) : (G.neighborFinset v).card = d := by
    rw [G.card_neighborFinset_eq_degree, hr.degree_eq]
  let near (p : V × P) := univ.filter fun q => clash G l p q
  have hnear (p : V × P) : (near p).card ≤ 3 * d + 1 := by
    let same : Finset (V × P) := univ.image fun c => (p.1, c)
    let adjacent := (G.neighborFinset p.1).image fun v => (v, p.2)
    let targets := (G.neighborFinset p.1).filter fun u => p.2 = l u p.1
    let row (u : V) := (G.neighborFinset u).image fun v => (v, l u v)
    have htargets : targets.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu w hw
      obtain ⟨hvu, hcu⟩ := mem_filter.mp hu
      obtain ⟨hvw, hcw⟩ := mem_filter.mp hw
      exact hl u w p.1 ((G.mem_neighborFinset _ _).mp hvu).symm
        ((G.mem_neighborFinset _ _).mp hvw).symm (hcu.symm.trans hcw)
    have hrow (u : V) : (row u).card ≤ d := card_image_le.trans (hN u).le
    have hshared : (targets.biUnion row).card ≤ d := by
      exact (card_biUnion_le_card_mul targets row d (fun u _ => hrow u)).trans
        ((Nat.mul_le_mul_right d htargets).trans (Nat.one_mul d).le)
    have hsame : same.card ≤ d + 1 :=
      card_image_le.trans ((card_univ.trans hP).le)
    have hadjacent : adjacent.card ≤ d := card_image_le.trans (hN p.1).le
    have hsub : near p ⊆ (same ∪ adjacent) ∪ targets.biUnion row := by
      intro q hq
      rcases (mem_filter.mp hq).2 with h | ⟨h, hc⟩ | ⟨u, hu, hc, hv, he⟩
      · exact mem_union_left _ (mem_union_left _
          (mem_image.mpr ⟨q.2, mem_univ _, Prod.ext h rfl⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨q.1, (G.mem_neighborFinset _ _).mpr h, Prod.ext rfl hc⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u,
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu.symm, hc⟩,
          mem_image.mpr ⟨q.1, (G.mem_neighborFinset _ _).mpr hv, Prod.ext rfl he.symm⟩⟩)
    have H := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hsame hadjacent)) hshared))
    omega
  let covers (q : V × P) := univ.filter fun b => q ∈ m b
  let conflicts (p : V × P) := (near p).biUnion covers
  have hconf (p : V × P) : (conflicts p).card ≤ (3 * d + 1) * 3 :=
    (card_biUnion_le_card_mul (near p) covers 3 (fun q _ => hn q)).trans
      (Nat.mul_le_mul_right 3 (hnear p))
  have hsub : (univ.filter fun b => ∃ p ∈ m a, ∃ q ∈ m b, clash G l p q) ⊆
      (m a).biUnion conflicts := by
    intro b hb
    obtain ⟨p, hp, q, hq, hc⟩ := (mem_filter.mp hb).2
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hc⟩,
      mem_filter.mpr ⟨mem_univ _, hq⟩⟩⟩
  have H := (card_le_card hsub).trans
    ((card_biUnion_le_card_mul (m a) conflicts ((3 * d + 1) * 3) (fun p _ => hconf p)).trans
      (Nat.mul_le_mul_right _ (hm a)))
  omega

end Astra

namespace Astra

open Finset

theorem blocksAux {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (d : ℕ) (hd : 4 ≤ d) (k : ℕ) (hk : k = 2048) (hits : V → Finset V)
    (hu : ∀ u w v, v ∈ hits u → v ∈ hits w → u = w)
    (good : V → Finset P) (hg : ∀ x, d ≤ 2 * (good x).card + 2) :
    ∃ opts : ({u : V // 6144 ≤ (hits u).card} × Fin 3) → Finset (V × P),
      (∀ i j a, a ∈ opts i → a ∈ opts j → i = j) ∧
      (∀ i, 16 * (24 * (d+1)) ≤ (opts i).card) ∧
      ∀ i a, a ∈ opts i → a.1 ∈ hits i.1.val ∧ a.2 ∈ good a.1 := by
  classical
  let U := {u : V // 6144 ≤ (hits u).card}
  let n := (d - 1) / 2
  have hsize : 16 * (24 * (d + 1)) ≤ k * n := by rw [hk]; omega
  have eHits (u : U) : Nonempty ((Fin 3 × Fin k) ↪ (hits u.val)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [hk] using u.property
  have eGood (x : V) : Nonempty (Fin n ↪ (good x)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe]
    have := hg x
    omega
  let X (u : U) := (eHits u).some
  let A (x : V) := (eGood x).some
  let move (i : U × Fin 3) (z : Fin k × Fin n) : V × P :=
    let v := (X i.1 (i.2, z.1)).val
    (v, (A v z.2).val)
  have inj (i : U × Fin 3) : Function.Injective (move i) := by
    rintro ⟨p,c⟩ ⟨q,b⟩ heq
    have h : (i.2,p) = (i.2,q) :=
      (X i.1).injective (Subtype.ext (congrArg Prod.fst heq))
    have hpq : p = q := congrArg Prod.snd h
    subst q
    have hcb : c = b :=
      (A (X i.1 (i.2,p)).val).injective (Subtype.ext (congrArg Prod.snd heq))
    rw [hcb]
  refine ⟨fun i => univ.image (move i), ?_, ?_, ?_⟩
  · rintro ⟨u,i⟩ ⟨w,j⟩ a hi hj
    obtain ⟨⟨p,c⟩, _, rfl⟩ := mem_image.mp hi
    obtain ⟨⟨q,b⟩, _, heq⟩ := mem_image.mp hj
    have hv : (X w (j,q)).val = (X u (i,p)).val := congrArg Prod.fst heq
    have hw : w = u := Subtype.ext
      (hu w.val u.val _ (X w (j,q)).property (hv.symm ▸ (X u (i,p)).property))
    subst w
    have hij : (j,q) = (i,p) := (X u).injective (Subtype.ext hv)
    exact Prod.ext rfl (congrArg Prod.fst hij.symm)
  · intro i
    rw [card_image_of_injective _ (inj i), card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    exact hsize
  · intro i a ha
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    exact ⟨(X i.1 (i.2,z.1)).property, (A _ z.2).property⟩

theorem blocks {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    (d : ℕ) (hd : 4 ≤ d) (hits : V → Finset V)
    (hu : ∀ u w v, v ∈ hits u → v ∈ hits w → u = w)
    (good : V → Finset P) (hg : ∀ x, d ≤ 2 * (good x).card + 2) :
    ∃ opts : ({u : V // 6144 ≤ (hits u).card} × Fin 3) → Finset (V × P),
      (∀ i j a, a ∈ opts i → a ∈ opts j → i = j) ∧
      (∀ i, 16 * (24 * (d+1)) ≤ (opts i).card) ∧
      ∀ i a, a ∈ opts i → a.1 ∈ hits i.1.val ∧ a.2 ∈ good a.1 :=
  blocksAux d hd 2048 rfl hits hu good hg

end Astra

namespace Astra

open Finset

variable {V P : Type} [Fintype V] [DecidableEq P]

def hits (G : SimpleGraph V) [DecidableRel G.Adj] (l : V → V → P) (f : V → P)
    (u : V) : Finset V :=
  (G.neighborFinset u).filter fun x => f x = l u x

theorem mem_hits {G : SimpleGraph V} [DecidableRel G.Adj] {l : V → V → P} {f : V → P}
    {u x : V} : x ∈ hits G l f u ↔ G.Adj u x ∧ f x = l u x := by
  simp [hits, G.mem_neighborFinset]

/-- Apply compatible moves simultaneously. All gains at any one center come
from a single move, even when both of its vertices contribute. -/
theorem execute {I : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (l : V → V → P)
    (f : V → P) (hp : ∀ x y, G.Adj x y → f x ≠ f y) (m : I → Finset (V × P))
    (hs : ∀ i, (m i).card ≤ 2) (hl : ∀ i, Legal G f (m i))
    (hc : ∀ i j, i ≠ j → ¬ ∃ p ∈ m i, ∃ q ∈ m j, clash G l p q) :
    ∃ c : V → P, (∀ x y, G.Adj x y → c x ≠ c y) ∧
      (∀ i, ∀ p ∈ m i, c p.1 ≠ f p.1) ∧
      ∀ u, (hits G l c u \ hits G l f u).card ≤ 2 := by
  classical
  let touched (x : V) (a : P) := ∃ i, (x,a) ∈ m i
  have unique (x : V) (a b : P) (ha : touched x a) (hb : touched x b) : a = b := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    by_cases hij : i = j
    · subst j
      exact (hl i).single x a b hi hj
    · exact (hc i j hij ⟨_,hi,_,hj,Or.inl rfl⟩).elim
  let c (x : V) := if h : ∃ a, touched x a then h.choose else f x
  have value (x : V) (a : P) (h : touched x a) : c x = a := by
    have ex : ∃ b, touched x b := ⟨a,h⟩
    rw [show c x = ex.choose from dif_pos ex]
    exact unique x _ _ ex.choose_spec h
  have moved (x : V) (h : c x ≠ f x) : touched x (c x) := by
    by_cases ex : ∃ a, touched x a
    · rw [show c x = ex.choose from dif_pos ex]
      exact ex.choose_spec
    · exact (h (dif_neg ex)).elim
  have changed (i : I) (x : V) (a : P) (ha : (x,a) ∈ m i) : c x ≠ f x := by
    rw [value x a ⟨i,ha⟩]
    exact (hl i).changes x a ha
  have stable (x y : V) (hxy : G.Adj x y) (hy : c y = f y) : c x ≠ c y := by
    rw [hy]
    intro he
    obtain ⟨i,hi⟩ := moved x (fun hx => hp x y hxy (hx.symm.trans he))
    obtain ⟨b,hb⟩ := (hl i).outside x y (c x) hi hxy he.symm
    exact changed i y b hb hy
  refine ⟨c, ?_, fun i p h => changed i p.1 p.2 h, ?_⟩
  · intro x y hxy he
    by_cases hy : c y = f y
    · exact stable x y hxy hy he
    by_cases hx : c x = f x
    · exact stable y x hxy.symm hx he.symm
    obtain ⟨i,hi⟩ := moved x hx
    obtain ⟨j,hj⟩ := moved y hy
    by_cases hij : i = j
    · subst j
      rw [he] at hi
      exact (hl i).inside x y _ hi hj hxy
    · exact hc i j hij ⟨_,hi,_,hj,Or.inr (Or.inl ⟨hxy,he⟩)⟩
  · intro u
    let T := hits G l c u \ hits G l f u
    have step (x : V) (hx : x ∈ T) :
        G.Adj u x ∧ c x = l u x ∧ touched x (c x) := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hx
      obtain ⟨ha,hb⟩ := mem_hits.mp h
      exact ⟨ha,hb,moved x fun he => h' (mem_hits.mpr ⟨ha,he.symm.trans hb⟩)⟩
    change T.card ≤ 2
    rcases T.eq_empty_or_nonempty with ht | ⟨x,hx⟩
    · simp [ht]
    obtain ⟨ha,hb,i,hi⟩ := step x hx
    have sub : T ⊆ (m i).image Prod.fst := by
      intro y hy
      obtain ⟨had,he,j,hj⟩ := step y hy
      have hij : i = j := Classical.byContradiction fun h =>
        hc i j h ⟨_,hi,_,hj,Or.inr (Or.inr ⟨u,ha,hb,had,he⟩)⟩
      subst j
      exact mem_image.mpr ⟨_,hj,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (hs i))

end Astra

namespace Astra

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/- If the current upper bound exceeds 6145, lower it by one. Each center
with at least 6144 hits gets three distinct primary recolorings. -/
set_option maxHeartbeats 800000 in
theorem improve (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 4 ≤ d)
    (hr : G.IsRegularOfDegree d) (l : V → V → Fin (d+1))
    (hl : ∀ u w v, G.Adj u v → G.Adj w v → l u v = l w v → u = w)
    (M : ℕ) (hM : 6145 < M) (f : V → Fin (d+1))
    (hp : ∀ x y, G.Adj x y → f x ≠ f y) (hb : ∀ u, (hits G l f u).card ≤ M) :
    ∃ c : V → Fin (d+1), (∀ x y, G.Adj x y → c x ≠ c y) ∧
      ∀ u, (hits G l c u).card ≤ M - 1 := by
  classical
  let T := hits G l f
  have hu (u w v : V) (h : v ∈ T u) (h' : v ∈ T w) : u = w := by
    obtain ⟨ha,he⟩ := mem_hits.mp h
    obtain ⟨ha',he'⟩ := mem_hits.mp h'
    exact hl u w v ha ha' (he.symm.trans he')
  let small (x : V) := univ.filter fun a : Fin (d+1) =>
    ((G.neighborFinset x).filter fun y => f y = a).card ≤ 1
  let good (x : V) := (small x).erase (f x)
  have hg (x : V) : d ≤ 2 * (good x).card + 2 := by
    have h : d ≤ 2 * (small x).card := many G d hr f x
    have h' : (small x).card ≤ (good x).card + 1 := by
      by_cases hx : f x ∈ small x
      · rw [show (good x).card = (small x).card - 1 from card_erase_of_mem hx]
        omega
      · simp [good,hx]
    omega
  obtain ⟨g,hg₁,hg₂,hg₃⟩ := helpers G d hr f hp
  obtain ⟨m,hm,hn,hmv⟩ := moves G f g hg₁ hg₂ hg₃ good (by
    intro x a ha
    obtain ⟨hne,hs⟩ := mem_erase.mp ha
    exact ⟨hne,(mem_filter.mp hs).2⟩)
  obtain ⟨opts,ho,hsize,hopt⟩ := blocks d hd T hu good hg
  let R (a b : V × Fin (d+1)) := ∃ p ∈ m a, ∃ q ∈ m b, clash G l p q
  have sym (a b : V × Fin (d+1)) : R a b → R b a := by
    rintro ⟨p,hp',q,hq,h⟩
    refine ⟨q,hq,p,hp',?_⟩
    rcases h with h | ⟨ha,he⟩ | ⟨u,ha,he,ha',he'⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨ha.symm,he.symm⟩)
    · exact Or.inr (Or.inr ⟨u,ha',he',ha,he⟩)
  obtain ⟨s,hs,hfree⟩ := transversal opts R sym ho (24 * (d+1)) (by omega)
    hsize (clash_bound G d hr (Fintype.card_fin _) l hl m hm hn)
  have legal := fun i => hmv (s i) (hopt i (s i) (hs i)).2
  obtain ⟨c,hc,hchange,hgain⟩ := execute G l f hp (fun i => m (s i))
    (fun i => hm (s i)) (fun i => (legal i).2) hfree
  refine ⟨c,hc,?_⟩
  intro u
  have gain := hgain u
  have prev := hb u
  have hold := card_sdiff_add_card_inter (hits G l f u) (hits G l c u)
  have hnew := card_sdiff_add_card_inter (hits G l c u) (hits G l f u)
  rw [inter_comm] at hnew
  by_cases h : 6144 ≤ (hits G l f u).card
  · let i (j : Fin 3) : {u : V // 6144 ≤ (T u).card} × Fin 3 := (⟨u,h⟩,j)
    let x (j : Fin 3) := (s (i j)).1
    have hinj : Function.Injective x := by
      intro j k he
      by_contra hne
      exact hfree (i j) (i k) (fun e => hne (congrArg Prod.snd e))
        ⟨_, (legal (i j)).1, _, (legal (i k)).1, Or.inl he⟩
    have sub : univ.image x ⊆ hits G l f u \ hits G l c u := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have hhit : x j ∈ hits G l f u := (hopt (i j) _ (hs (i j))).1
      refine mem_sdiff.mpr ⟨hhit,fun h' => ?_⟩
      exact hchange (i j) _ (legal (i j)).1
        ((mem_hits.mp h').2.trans (mem_hits.mp hhit).2.symm)
    have hloss := card_le_card sub
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at hloss
    omega
  · omega

end Astra

namespace Astra

/-- Minimize a uniform bound on incoming rejects over full proper colorings. -/
theorem bounded {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (hd : 4 ≤ d) (hr : G.IsRegularOfDegree d)
    (l : V → V → Fin (d+1))
    (hl : ∀ u w v, G.Adj u v → G.Adj w v → l u v = l w v → u = w) :
    ∃ f : V → Fin (d+1), (∀ x y, G.Adj x y → f x ≠ f y) ∧
      ∀ u, (hits G l f u).card ≤ 6145 := by
  classical
  let P (M : ℕ) := ∃ f : V → Fin (d+1), (∀ x y, G.Adj x y → f x ≠ f y) ∧
    ∀ u, (hits G l f u).card ≤ M
  have ex : ∃ M, P M := by
    obtain ⟨f,hf⟩ := MolloyReedTransfer.exists_vertex_coloring_of_maxDegree_lt G
      (Nat.lt_succ_of_le (MolloyReedTransfer.maxDegree_le_of_regular hr))
    exact ⟨Fintype.card V,f,hf,fun _ => Finset.card_le_univ _⟩
  obtain ⟨f,hp,hb⟩ := Nat.find_spec ex
  have h : Nat.find ex ≤ 6145 := by
    by_contra! h
    have h' := Nat.find_min' ex (improve G d hd hr l hl (Nat.find ex) h f hp hb)
    omega
  exact ⟨f,hp,fun u => (hb u).trans h⟩

end Astra

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H1 := by
  classical
  refine ⟨4,6145,?_⟩
  intro V _ _ G _ d hd hr e he
  let l (u v : V) := if h : G.Adj u v then e ⟨s(u,v),G.mem_edgeSet.mpr h⟩ else 0
  have hl (u w v : V) (hu : G.Adj u v) (hw : G.Adj w v) (h : l u v = l w v) : u = w := by
    by_contra hne
    simp only [l, dif_pos hu, dif_pos hw] at h
    exact he ⟨s(u,v),G.mem_edgeSet.mpr hu⟩ ⟨s(w,v),G.mem_edgeSet.mpr hw⟩
      (fun heq => hne (Sym2.congr_left.mp (congrArg Subtype.val heq)))
      ⟨v,Sym2.mem_iff.mpr (Or.inr rfl),Sym2.mem_iff.mpr (Or.inr rfl)⟩ h
  obtain ⟨f,hp,hb⟩ := Astra.bounded G d hd hr l hl
  refine ⟨fun v => some (f v), ?_, ?_, ?_⟩
  · intro v w a hvw hv hw
    exact hp v w hvw ((Option.some.inj hv).trans (Option.some.inj hw).symm)
  · intro u
    have sub : {v | ∃ h : G.Adj u v, some (f v) = some (e ⟨s(u,v),G.mem_edgeSet.mpr h⟩)} ⊆
        (Astra.hits G l f u : Set V) := by
      rintro v ⟨h,hv⟩
      exact Astra.mem_hits.mpr ⟨h,by simpa [l,h] using hv⟩
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).le.trans (hb u))
  · intro p h v hv
    have heq := h v (f v) rfl
    rw [hv] at heq
    cases heq
