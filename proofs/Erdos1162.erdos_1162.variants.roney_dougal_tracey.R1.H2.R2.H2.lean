import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2
-- Adapted from proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H2.R1.H2.lean (same author, generalized to arbitrary Monotone g and all n).
import Mathlib

/-
We charge extra generators to points fixed by the final bounded-orbit subgroup.
A large prime divisor gives a long cycle and a cheap stabilizer chain. For the
other primes we arrange the rows in recursively ordered Sylow orbits. An orbit
potential and a width bound leave few strict extensions. Their generators come
from a short list of Sylow subgroups, so each costs only linearly many bits.
The only reduction to solvable groups takes place on bounded orbits.
-/

/- Orbit lengths and the increase of a truncated orbit sum along stabilizer chains -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def len (K : Subgroup G) (x : X) : ℕ := Nat.card (orbit K x)

theorem len_pos (K : Subgroup G) (x : X) : 0 < len K x :=
  by
    let _ : Nonempty (orbit K x) := ⟨⟨x, mem_orbit_self _⟩⟩
    exact Nat.card_pos

theorem orb_sub {J K : Subgroup G} (h : J ≤ K) (x : X) : orbit J x ⊆ orbit K x := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, h g.2⟩, rfl⟩

theorem len_mono {J K : Subgroup G} (h : J ≤ K) (x : X) : len J x ≤ len K x :=
  Nat.card_le_card_of_injective (Set.inclusion (orb_sub h x)) (Set.inclusion_injective _)

theorem len_eq {K : Subgroup G} {x y : X} (h : y ∈ orbit K x) :
    len K y = len K x := by
  unfold len
  rw [orbit_eq_iff.mpr h]

def cap (T : ℕ) (K : Subgroup G) (x : X) : ℝ := min 1 ((T : ℝ) / len K x)

def pot (X : Type) [Fintype X] [MulAction G X] (T : ℕ) (K : Subgroup G) : ℝ :=
  ∑ x : X, cap T K x

theorem cap_le {J K : Subgroup G} (h : J ≤ K) (T : ℕ) (x : X) :
    cap T K x ≤ cap T J x := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast len_pos J x)
    (by exact_mod_cast len_mono h x)

theorem pot_le {J K : Subgroup G} (h : J ≤ K) (T : ℕ) :
    pot X T K ≤ pot X T J :=
  Finset.sum_le_sum fun x _ => cap_le h T x

theorem pot_nonneg (K : Subgroup G) (T : ℕ) : 0 ≤ pot X T K := by
  apply Finset.sum_nonneg
  intro i _
  unfold cap
  positivity

theorem pot_card (K : Subgroup G) (T : ℕ) : pot X T K ≤ (Fintype.card X : ℝ) := by
  simpa [pot] using (Finset.sum_le_sum (s := Finset.univ) (f := cap T K)
    (g := fun _ : X => (1 : ℝ)) (fun _ _ => min_le_left _ _))

theorem pot_gain {J K : Subgroup G} (h : J ≤ K) {T : ℕ} {x : X}
    (ht : T ≤ len J x) (hd : 2 * len J x ≤ len K x) :
    (T : ℝ) / 2 ≤ pot X T J - pot X T K := by
  classical
  let s := (orbit J x).toFinset
  have hs : s.card = len J x := by
    simp [s, len, Nat.card_eq_fintype_card]
  have hJ : (0 : ℝ) < len J x := by exact_mod_cast len_pos J x
  have hD : 2 * (len J x : ℝ) ≤ len K x := by exact_mod_cast hd
  have hT : (T : ℝ) ≤ len J x := by exact_mod_cast ht
  have hsmall : cap T K x ≤ (T : ℝ) / (2 * len J x) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hD)
  have hbig : cap T J x = (T : ℝ) / len J x :=
    min_eq_right ((div_le_iff₀ hJ).mpr (by simpa))
  unfold pot
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _i ∈ s, ((T : ℝ) / len J x - (T : ℝ) / (2 * len J x)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hs]
      field_simp
      ring
    _ ≤ ∑ y ∈ s, (cap T J y - cap T K y) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy' : y ∈ orbit J x := Set.mem_toFinset.mp hy
      have eq1 : cap T J y = cap T J x := by unfold cap; rw [len_eq hy']
      have eq2 : cap T K y = cap T K x := by unfold cap; rw [len_eq (orb_sub h x hy')]
      rw [eq1, eq2, hbig]
      exact sub_le_sub_left hsmall _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => sub_nonneg.mpr (cap_le h T y))

def cut (K : Subgroup G) (x : X) : Subgroup G := K ⊓ stabilizer G x

theorem card_cut (K : Subgroup G) (x : X) : len K x * Nat.card (cut K x) = Nat.card K := by
  have e : (stabilizer K x).map K.subtype = cut K x := by
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g.2, hg⟩
    · rintro ⟨ha,hx⟩
      exact ⟨⟨a,ha⟩, hx, rfl⟩
  rw [← e, Subgroup.card_map_of_injective K.subtype_injective]
  unfold len
  rw [Nat.card_congr (orbitEquivQuotientStabilizer K x), ← Subgroup.index_eq_card]
  exact Subgroup.index_mul_card _

theorem len_double {J K : Subgroup G} {x : X} (h : J < K) (hc : cut K x ≤ J) :
    2 * len J x ≤ len K x := by
  have e : cut J x = cut K x := le_antisymm (inf_le_inf h.le le_rfl) (le_inf hc inf_le_right)
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α := cut K x))
  rw [mul_assoc, card_cut K, ← e, card_cut J]
  obtain ⟨j,hj⟩ := Subgroup.card_dvd_of_le h.le
  have hlt : Nat.card J < Nat.card K := by
    change Nat.card (J : Set G) < Nat.card (K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard h
  rw [hj] at hlt ⊢
  have : 2 ≤ j := by
    by_contra! hbad
    exact (not_le_of_gt hlt) (by simpa using Nat.mul_le_mul_left (Nat.card J) (show j ≤ 1 by omega))
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ this

end OMA.Lane
end

/- Reading the stabilizer chain in the order given by a list of points -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def finish (K : Subgroup G) : List X → Subgroup G
  | [] => K
  | x :: xs => finish (cut K x) xs

def score (w : Subgroup G → X → ℕ) (K : Subgroup G) : List X → ℕ
  | [] => 0
  | x :: xs => w K x + score w (cut K x) xs

theorem finish_cat (K : Subgroup G) (a b : List X) :
    finish K (a ++ b) = finish (finish K a) b := by
  induction a generalizing K with
  | nil => rfl
  | cons x xs ih => exact ih (cut K x)

theorem score_cat (w : Subgroup G → X → ℕ) (K : Subgroup G) (a b : List X) :
    score w K (a ++ b) = score w K a + score w (finish K a) b := by
  induction a generalizing K with
  | nil => simp [score, finish]
  | cons x xs ih => simp only [List.cons_append, score, finish, ih, add_assoc]

theorem score_le_length {w : Subgroup G → X → ℕ} (hw : ∀ K x, w K x ≤ 1)
    (K : Subgroup G) (l : List X) : score w K l ≤ l.length := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, List.length_cons, add_comm]
    exact Nat.add_le_add (ih _) (hw _ _)

theorem mem_finish {l : List X} {K : Subgroup G} {g : G} :
    g ∈ finish K l ↔ g ∈ K ∧ ∀ x ∈ l, g • x = x := by
  induction l generalizing K with
  | nil => simp [finish]
  | cons x xs ih =>
    simp only [finish, ih, cut, Subgroup.mem_inf, mem_stabilizer_iff, List.forall_mem_cons,
      and_assoc]

theorem finish_le (K : Subgroup G) (l : List X) : finish K l ≤ K :=
  fun _ h => (mem_finish.mp h).1

theorem finish_le_cut {K : Subgroup G} {l : List X} {x : X} (h : x ∈ l) :
    finish K l ≤ cut K x := fun _ hg =>
  ⟨(mem_finish.mp hg).1, (mem_finish.mp hg).2 x h⟩

def base (A K : Subgroup G) (x : X) : Subgroup G :=
  K ⊓ (A ⊔ cut K x)

theorem base_cut (A K : Subgroup G) (x : X) : cut K x ≤ base A K x :=
  le_inf inf_le_left le_sup_right

def mark (A K : Subgroup G) (x : X) : ℕ :=
  if 2 * len (base A K x) x ≤ len K x then 1 else 0

def above (t : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if t ≤ len K x then 1 else 0

def hit (A : Subgroup G) (t : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if len (base A K x) x < t ∧ t ≤ len K x then 1 else 0

theorem mark_le (A K : Subgroup G) (x : X) : mark A K x ≤ 1 := by unfold mark; split <;> omega
theorem above_le (t : ℕ) (K : Subgroup G) (x : X) : above t K x ≤ 1 := by
  unfold above; split <;> omega

def carries (g : G) (J K : Subgroup G) : Prop := ∀ u ∈ J, g * u * g⁻¹ ∈ K

theorem carries_mono {g : G} {J K H : Subgroup G} (h : carries g J K) (hl : H ≤ J) :
    carries g H K := fun u hu => h u (hl hu)

theorem carries_cut {g : G} {J K : Subgroup G} (h : carries g J K) (x : X) :
    carries g (cut J x) (cut K (g • x)) := by
  rintro u ⟨hu,hx⟩
  refine ⟨h _ hu, mem_stabilizer_iff.mpr ?_⟩
  rw [mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp hx]

theorem carries_len {g : G} {J K : Subgroup G} (h : carries g J K) (x : X) :
    len J x ≤ len K (g • x) := by
  have hs (y : orbit J x) : g • (y : X) ∈ orbit K (g • x) := by
    obtain ⟨y, ⟨u,rfl⟩⟩ := y
    refine ⟨⟨g * (u : G) * g⁻¹, h _ u.2⟩, ?_⟩
    change (g * (u : G) * g⁻¹) • (g • x) = g • ((u : G) • x)
    rw [mul_smul, inv_smul_smul, mul_smul]
  apply Nat.card_le_card_of_injective (fun y => (⟨_, hs y⟩ : orbit K (g • x)))
  intro u v e
  exact Subtype.ext (MulAction.injective g (congrArg Subtype.val e))

theorem carries_base {g : G} {J K A : Subgroup G} (hg : g ∈ A) {x : X}
    (h : carries g J K) (hl : J ≤ cut K (g • x)) :
    carries g J (base A K (g • x)) := by
  intro u hu
  exact ⟨h u hu, Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left hg)
    (Subgroup.mem_sup_right (hl hu))) (Subgroup.inv_mem _ (Subgroup.mem_sup_left hg))⟩

def shift (g : G) (l : List X) : List X := l.map (fun x => g • x)

theorem score_compare {g : G} {J K A : Subgroup G} (hg : g ∈ A) (h : carries g J K)
    (l : List X) (hl : J ≤ finish K (shift g l)) (t : ℕ) :
    score (above t) J l + score (hit A t) K (shift g l) ≤ score (above t) K (shift g l) := by
  induction l generalizing J K with
  | nil => simp [score, shift]
  | cons x xs ih =>
    change J ≤ finish (cut K (g • x)) (shift g xs) at hl
    have hstep := ih (carries_cut h x) (le_trans inf_le_left hl)
    have hlen := carries_len (carries_base hg h (hl.trans (finish_le _ _))) x
    have hbig : len (base A K (g • x)) (g • x) ≤ len K (g • x) := len_mono inf_le_left _
    change above t J x + score (above t) (cut J x) xs +
       (hit A t K (g • x) + score (hit A t) (cut K (g • x)) (shift g xs)) ≤
       above t K (g • x) + score (above t) (cut K (g • x)) (shift g xs)
    unfold above hit at *
    split_ifs <;> omega

theorem score_hit_le (A K : Subgroup G) (t : ℕ) (l : List X) :
    score (hit A t) K l ≤ score (above t) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, score]
    exact Nat.add_le_add (by unfold hit above; split_ifs <;> omega) (ih _)

end OMA.Lane
end

/- Extending a subgroup by elements of nested Sylow subgroups -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def sourceSet (Y : Set G) (K : Subgroup G) : Prop :=
  ∀ J : Subgroup G, J < K → ∃ g ∈ Y, g ∈ K ∧ g ∉ J

def pays (Y : Set G) (B K : Subgroup G) (b : ℝ) : Prop :=
  ∃ S : Finset G, (S : Set G) ⊆ Y ∧ (S.card : ℝ) ≤ b ∧
    K ≤ B ⊔ Subgroup.closure (S : Set G)

theorem pays_mono {Y Z : Set G} {B K : Subgroup G} {b c : ℝ}
    (h : pays Y B K b) (hY : Y ⊆ Z) (hb : b ≤ c) :
    pays Z B K c := by
  obtain ⟨S,hS,hs,hk⟩ := h
  exact ⟨S,hS.trans hY,hs.trans hb,hk⟩

theorem pays_triv (Y : Set G) {B K : Subgroup G} {b : ℝ} (h : K ≤ B) (hb : 0 ≤ b) :
    pays Y B K b :=
  ⟨∅, by simp, by simpa using hb, h.trans le_sup_left⟩

theorem pays_step {Y : Set G} {B K J A : Subgroup G} {b c : ℝ}
    (h1 : pays Y B K b) (h2 : pays Y A J c) (h : B ≤ A ⊔ J) :
    pays Y A K (b+c) := by
  classical
  obtain ⟨S,hS,hs,hk⟩ := h1
  obtain ⟨T,hT,ht,hj⟩ := h2
  refine ⟨S ∪ T, by simpa only [Finset.coe_union] using Set.union_subset hS hT, ?_, ?_⟩
  · exact le_trans (show ((S ∪ T).card : ℝ) ≤ S.card + (T.card : ℝ) by
      exact_mod_cast Finset.card_union_le _ _) (add_le_add hs ht)
  · rw [Finset.coe_union, Subgroup.closure_union]
    refine hk.trans (sup_le (h.trans (sup_le le_sup_left (hj.trans ?_))) ?_)
    · exact sup_le_sup le_rfl le_sup_right
    · exact le_sup_left.trans le_sup_right

theorem pay_extend {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K) (x : X) (T : ℕ) (hT : 0 < T) :
    ∀ B : Subgroup G, cut K x ≤ B → B ≤ K →
      pays Y B K (((T - len B x : ℕ) : ℝ) +
        (2 / (T : ℝ)) * (pot X T B - pot X T K)) := by
  classical
  intro B
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    intro hC hB
    rcases hB.eq_or_lt with he | hlt
    · subst B
      exact pays_triv _ le_rfl (by simp)
    obtain ⟨g,hg,hgK,hgB⟩ := hY B hlt
    let J := B ⊔ Subgroup.closure {g}
    have hBJ : B < J := lt_of_le_of_ne le_sup_left (by
      intro he
      exact hgB (he.symm ▸ (Subgroup.mem_sup_right
        (Subgroup.subset_closure (Set.mem_singleton g)) : g ∈ J)))
    have hJK : J ≤ K := sup_le hB ((Subgroup.closure_le K).mpr (Set.singleton_subset_iff.mpr hgK))
    have hd : 2 * len B x ≤ len J x :=
      len_double hBJ (le_trans (inf_le_inf hJK le_rfl : cut J x ≤ cut K x) hC)
    have step := ih J hBJ (hC.trans hBJ.le) hJK
    have one : pays Y B J 1 :=
      ⟨{g}, by simpa using hg, by simp, by simp [J]⟩
    apply pays_mono (pays_step step one (show J ≤ B ⊔ J from le_sup_right)) (Set.Subset.refl _)
    by_cases ht : T ≤ len B x
    · have ht' : 0 < (T : ℝ) := by exact_mod_cast hT
      have hgain := pot_gain hBJ.le ht hd
      have hgain' : 1 ≤ 2 / (T : ℝ) * (pot X T B - pot X T J) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht']
        linarith
      rw [Nat.sub_eq_zero_of_le ht, Nat.sub_eq_zero_of_le (by omega : T ≤ len J x)]
      push_cast
      linarith
    · have hpos := len_pos B x
      have hstep : ((T - len J x : ℕ) : ℝ) + 1 ≤ ((T - len B x : ℕ) : ℝ) := by
        exact_mod_cast (by omega : T - len J x + 1 ≤ T - len B x)
      have hgain := mul_le_mul_of_nonneg_left (pot_le (X := X) hBJ.le T)
        (show (0 : ℝ) ≤ 2 / T by positivity)
      linarith

theorem pay_row {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K)
    (A : Subgroup G) (x : X) {T : ℕ} (hT : 0 < T) :
    pays Y (A ⊔ cut K x) K ((T : ℝ) * mark A K x +
      (2 / (T : ℝ)) * (pot X T (cut K x) - pot X T K)) := by
  have hm := pot_le (X := X) (show cut K x ≤ K from inf_le_left) T
  rcases (show base A K x ≤ K from inf_le_left).eq_or_lt with he|hlt
  · exact pays_triv _ (he.symm.le.trans inf_le_right) (by
      have := sub_nonneg.mpr hm
      positivity)
  have hmark : mark A K x = 1 := if_pos (len_double hlt (base_cut _ _ _))
  have hp := pay_extend hY x T hT _ (base_cut A K x) inf_le_left
  obtain ⟨S,hS,hs,hk⟩ := hp
  refine ⟨S,hS,hs.trans ?_,hk.trans (sup_le_sup (show base A K x ≤ A ⊔ cut K x from inf_le_right) le_rfl)⟩
  rw [hmark, Nat.cast_one, mul_one]
  exact add_le_add (by exact_mod_cast Nat.sub_le _ _)
    (mul_le_mul_of_nonneg_left (sub_le_sub (pot_le (X := X) (base_cut A K x) T) le_rfl)
      (by positivity))

def menu (q : ℕ) (K : Subgroup G) (P : ∀ p : ℕ, Sylow p K) : Set G :=
  {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ ((P p) : Subgroup K).map K.subtype}

def smooth (q : ℕ) (K : Subgroup G) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ Nat.card K → p ≤ q

theorem menu_source {q : ℕ} {K : Subgroup G} (hs : smooth q K) (P : ∀ p : ℕ, Sylow p K) :
    sourceSet (menu q K P) K := by
  intro J hJ
  by_contra h
  apply hJ.ne
  refine Subgroup.eq_of_le_of_card_ge hJ.le (Nat.le_of_dvd Nat.card_pos ?_)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  cases k with
  | zero => simp
  | succ k =>
    have _ : Fact p.Prime := ⟨hp⟩
    have hq := hs p hp ((dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk)
    have hle : ((P p) : Subgroup K).map K.subtype ≤ J := by
      intro g hg
      by_contra hgj
      exact h ⟨g, ⟨p,hp,hq,hg⟩, Subgroup.map_subtype_le _ hg, hgj⟩
    exact (Sylow.pow_dvd_card_of_pow_dvd_card (P p) hpk).trans
      ((dvd_of_eq (Subgroup.card_map_of_injective K.subtype_injective).symm).trans
        (Subgroup.card_dvd_of_le hle))

theorem menu_lift {J K : Subgroup G} (hl : J ≤ K) (q : ℕ) (P : ∀ p : ℕ, Sylow p J) :
    ∃ Q : ∀ p : ℕ, Sylow p K, menu q J P ⊆ menu q K Q := by
  have h (p : ℕ) : ∃ R : Sylow p K,
      ((P p) : Subgroup J).map (Subgroup.inclusion hl) ≤ R :=
    ((P p).isPGroup'.map (Subgroup.inclusion hl)).exists_le_sylow
  choose Q hQ using h
  refine ⟨Q, ?_⟩
  rintro g ⟨p,hp,hq,x,hx,rfl⟩
  exact ⟨p,hp,hq,Subgroup.inclusion hl x,hQ _ ⟨x,hx,rfl⟩,rfl⟩

theorem pay_word {q T : ℕ} (hT : 0 < T) (A K : Subgroup G) (l : List X) (hs : smooth q K) :
    ∃ P : ∀ p : ℕ, Sylow p K, pays (menu q K P) (A ⊔ finish K l) K
      ((T : ℝ) * score (mark A) K l + (2 / (T : ℝ)) * (pot X T (finish K l) - pot X T K)) := by
  induction l generalizing K with
  | nil =>
    refine ⟨fun _ => default, pays_triv _ le_sup_right ?_⟩
    simp [score, finish]
  | cons x xs ih =>
    have hle : cut K x ≤ K := inf_le_left
    obtain ⟨P, hpay⟩ := ih (cut K x) (fun p hp hd =>
      hs _ hp (hd.trans (Subgroup.card_dvd_of_le hle)))
    obtain ⟨Q,hQ⟩ := menu_lift hle q P
    have hrow := pay_row (menu_source hs Q) A x hT
    have hpay' := pays_mono hpay hQ le_rfl
    have H := pays_step hrow hpay' (sup_le_sup (le_sup_left : A ≤ A ⊔ finish (cut K x) xs) le_rfl)
    refine ⟨Q, pays_mono H (Set.Subset.refl _) ?_⟩
    rw [score, finish, Nat.cast_add]
    exact le_of_eq (by ring)

end OMA.Lane
end

/- Recursive orders on transitive p-group orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def pack (b : ℕ → List X) : ℕ → List X
  | 0 => []
  | i+1 => pack b i ++ b i

theorem mem_pack {b : ℕ → List X} {n : ℕ} {x : X} :
    x ∈ pack b n ↔ ∃ i < n, x ∈ b i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.mem_append, ih]
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]

theorem len_pack (b : ℕ → List X) (n m : ℕ) (h : ∀ i < n, (b i).length = m) :
    (pack b n).length = n * m := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, List.length_append, h n (by omega), ih (fun i hi => h i (by omega)), Nat.succ_mul]

theorem score_pack (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X) (n : ℕ) :
    score w K (pack b n) = ∑ i ∈ range n, score w (finish K (pack b i)) (b i) := by
  induction n with
  | zero => simp [pack,score]
  | succ n ih => rw [pack, score_cat, ih, Finset.sum_range_succ]

theorem cast_score_pack (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X) (n : ℕ) :
    (score w K (pack b n) : ℝ) = ∑ i ∈ range n, (score w (finish K (pack b i)) (b i) : ℝ) := by
  rw [score_pack, Nat.cast_sum]

def homogeneous (K : Subgroup G) (l : List X) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, len K x = len K y

def links (A K : Subgroup G) (b : ℕ → List X) (p : ℕ) : Prop :=
  ∀ i, i+1 < p → ∃ g ∈ A, shift g (b (i+1)) = b i ∧
    carries g (finish K (pack b (i+1))) (finish K (pack b i))

inductive Grid (A : Subgroup G) (p : ℕ) : ℕ → Subgroup G → List X → Prop
  | leaf (K : Subgroup G) (x : X) : Grid A p 0 K [x]
  | node {k : ℕ} {K : Subgroup G} (b : ℕ → List X)
      (sub : ∀ i, i < p → Grid A p k (finish K (pack b i)) (b i))
      (hom : homogeneous K (pack b p)) (link : links A K b p) : Grid A p (k+1) K (pack b p)

theorem Grid.size {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l) :
    l.length = p ^ k := by
  induction h with
  | leaf => simp
  | @node k K b hs hh ht ih =>
    rw [len_pack b p (p^k) ih, pow_succ']

theorem Grid.flat {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l) :
    homogeneous K l := by
  cases h with
  | leaf => simp [homogeneous]
  | node _ _ hh _ => exact hh

theorem links_score {A K : Subgroup G} {b : ℕ → List X} {p : ℕ}
    (h : links A K b p) (t : ℕ) (i : ℕ) (hi : i+1 < p) :
    score (above t) (finish K (pack b (i+1))) (b (i+1)) +
      score (hit A t) (finish K (pack b i)) (b i) ≤
      score (above t) (finish K (pack b i)) (b i) := by
  obtain ⟨g,hg,he,hc⟩ := h i hi
  have hnext : finish K (pack b (i+1)) ≤ finish (finish K (pack b i)) (shift g (b (i+1))) := by
    rw [he, pack, finish_cat]
  simpa only [he] using score_compare hg hc (b (i+1)) hnext t

theorem grid_one_layer {A K : Subgroup G} {p k : ℕ} {l : List X}
    (h : Grid A p (k+1) K l) (hp : 0 < p) (t : ℕ) :
    score (hit A t) K l ≤ p^k := by
  cases h with
  | node b hs hh ht =>
    let a (i : ℕ) := score (above t) (finish K (pack b i)) (b i)
    let u (i : ℕ) := score (hit A t) (finish K (pack b i)) (b i)
    have hh' : ∀ j < p, a j + ∑ i ∈ range j, u i ≤ a 0 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hl : a (j+1) + u j ≤ a j := links_score ht t j hj
        rw [Finset.sum_range_succ]
        specialize ih (by omega)
        omega
    have hu : ∀ j, u j ≤ a j := fun _ => score_hit_le _ _ _ _
    have ha : a 0 ≤ p^k := (score_le_length (above_le t) _ _).trans (hs 0 hp).size.le
    rw [score_pack]
    change ∑ i ∈ range p, u i ≤ _
    have e : ∑ i ∈ range p, u i = ∑ i ∈ range (p-1), u i + u (p-1) := by
      simpa only [Nat.sub_add_cancel hp] using (Finset.sum_range_succ u (p-1))
    rw [e]
    specialize hh' (p-1) (by omega)
    specialize hu (p-1)
    omega

end OMA.Lane
end

/- An estimate for rows whose orbit length belongs to a prescribed range -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem drop_bound {p : ℕ} (hp : 2 ≤ p) {u v : ℕ → ℝ} {U V e r : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hr : 0 ≤ r)
    (hu : ∑ i ∈ range p, u i = (p : ℝ) * U)
    (hv : ∑ i ∈ range p, v i = (p : ℝ) * V)
    (hprev : ∀ i < p, u i + e * v i ^ 2 ≤ 2 * e + r)
    (h0 : v 0 ^ 2 ≤ 1) (h01 : v 1 + u 0 ≤ v 0) :
    U + e * V ^ 2 ≤ 2 * e + (r - e^3 / (16 * p)) := by
  classical
  let gap (i : ℕ) : ℝ := (2 * e + r) - (u i + e * (2 * V * v i - V ^ 2))
  have hgap (i : ℕ) (hi : i < p) : e * (v i - V) ^ 2 ≤ gap i := by
    unfold gap
    linarith [hprev i hi]
  have hstrong : ∃ i < p, e^3 / 16 ≤ gap i := by
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    by_cases hc : u 0 ≤ e / 2
    · refine ⟨0, hp0, ?_⟩
      have hh := mul_le_mul_of_nonneg_left h0 he.le
      have he2 : e ^ 2 ≤ 1 := by nlinarith
      have he3 := mul_le_mul_of_nonneg_left he2 he.le
      have hsq := mul_nonneg he.le (sq_nonneg (v 0 - V))
      unfold gap
      linarith
    · by_cases h : e/4 ≤ v 0 - V
      · refine ⟨0,hp0,le_trans ?_ (hgap 0 hp0)⟩
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (by positivity : 0 ≤ e/4) h 2) he.le
        linarith
      · refine ⟨1,hp1,le_trans ?_ (hgap 1 hp1)⟩
        have hh : e/4 ≤ V - v 1 := by linarith
        have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ e/4) hh 2) he.le
        linarith
  obtain ⟨j,hj,hg⟩ := hstrong
  have hsum := hg.trans (Finset.single_le_sum (f := gap)
    (fun i hi => (mul_nonneg he.le (sq_nonneg _)).trans (hgap i (mem_range.mp hi))) (mem_range.mpr hj))
  unfold gap at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hu, hv, Finset.sum_const,
     Finset.card_range, nsmul_eq_mul,nsmul_eq_mul] at hsum
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  apply le_of_mul_le_mul_left _ hp'
  rw [mul_add (p : ℝ) (2*e), mul_sub (p : ℝ) r, ← mul_div_assoc]
  have heq : (p : ℝ) * e^3 / (16 * p) = e^3 / 16 := by field_simp
  rw [heq]
  linarith

def freq (w : Subgroup G → X → ℕ) (K : Subgroup G) (l : List X) : ℝ :=
  (score w K l : ℝ) / l.length

theorem freq_pack {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (w : Subgroup G → X → ℕ) (K : Subgroup G) (b : ℕ → List X)
    (hb : ∀ i < p, (b i).length = d) :
    ∑ i ∈ range p, freq w (finish K (pack b i)) (b i) = (p : ℝ) * freq w K (pack b p) := by
  unfold freq
  calc
    _ = ∑ i ∈ range p, (score w (finish K (pack b i)) (b i) : ℝ) / d := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hb i (mem_range.mp hi)]
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← cast_score_pack, len_pack b p d hb, Nat.cast_mul]
      field_simp

theorem freq_above (t : ℕ) (K : Subgroup G) (l : List X) : freq (above t) K l ^ 2 ≤ 1 := by
  have h0 : 0 ≤ freq (above t) K l := by unfold freq; positivity
  have h1 : freq (above t) K l ≤ 1 := by
    unfold freq
    exact div_le_one_of_le₀ (by exact_mod_cast score_le_length (above_le t) K l) (by positivity)
  nlinarith

def stepSize (e : ℝ) (p : ℕ) : ℝ := e ^ 3 / (16 * p)

theorem grid_estimate {A K : Subgroup G} {p k : ℕ} {l : List X} (h : Grid A p k K l)
    (hp : 2 ≤ p) (t : ℕ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    freq (hit A t) K l + e * freq (above t) K l ^ 2 ≤
      2 * e + max 0 (1 - k * stepSize e p) := by
  induction h with
  | leaf K x =>
    have h1 : freq (hit A t) K [x] ≤ 1 := by
      simp only [freq, score, List.length_cons, List.length_nil, Nat.cast_one,
        add_zero, zero_add, div_one]
      unfold hit
      split <;> norm_num
    have h2 := mul_le_mul_of_nonneg_left (freq_above t K [x]) he.le
    simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    linarith
  | @node k K b hs _ ht ih =>
    have hp0 : 0 < p := by omega
    have hp1 : 1 < p := by omega
    have hl (i : ℕ) (hi : i < p) := (hs i hi).size
    have h01 := links_score ht t 0 hp1
    have hcomp : freq (above t) (finish K (pack b 1)) (b 1) +
        freq (hit A t) (finish K (pack b 0)) (b 0) ≤ freq (above t) (finish K (pack b 0)) (b 0) := by
      unfold freq
      rw [hl 1 hp1, hl 0 hp0, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h01) (by positivity)
    have hu := freq_pack hp0 (pow_pos hp0 k) (hit A t) K b hl
    have hv := freq_pack hp0 (pow_pos hp0 k) (above t) K b hl
    have hdrop := drop_bound hp he he1 (le_max_left 0 (1 - k * stepSize e p)) hu hv ih
      (freq_above t _ _) hcomp
    apply hdrop.trans
    apply add_le_add_right
    change max 0 _ - stepSize e p ≤ _
    have hd : 0 ≤ stepSize e p := by unfold stepSize; positivity
    push_cast
    rcases max_choice (0 : ℝ) (1 - k * stepSize e p) with h|h
    · rw [h]
      exact (sub_nonpos.mpr hd).trans (le_max_left _ _)
    · rw [h]
      exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

theorem grid_thin {p : ℕ} (hp : 2 ≤ p) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
      ∀ {A K : Subgroup G} {l : List X}, Grid A p k K l →
      ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ d * l.length := by
  let e := min 1 (d/2)
  have he : 0 < e := by unfold e; positivity
  have hp' : 0 < p := by omega
  have hs : 0 < stepSize e p := by unfold stepSize; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / stepSize e p)
  refine ⟨n, ?_⟩
  intro k hk G X _ _ _ _ A K l h t
  have hm := grid_estimate h hp t he (min_le_left _ _)
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
  have hk' := (div_lt_iff₀ hs).mp (hn.trans_le hnk)
  rw [max_eq_left (sub_nonpos.mpr hk'.le)] at hm
  have hle : freq (hit A t) K l ≤ d := by
    linarith [mul_nonneg he.le (sq_nonneg (freq (above t) K l)),
      (show e ≤ d/2 from min_le_right _ _)]
  have hl : (0 : ℝ) < l.length := by rw [h.size]; positivity
  exact (div_le_iff₀ hl).mp hle

end OMA.Lane
end

/- A second potential for bounding the cost of many strict extensions -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def wt (K : Subgroup G) (x : X) : ℝ := 1 / Real.sqrt (len K x)

def energy (X : Type) [Fintype X] [MulAction G X] (K : Subgroup G) : ℝ :=
  ∑ x : X, wt K x

theorem wt_le {J K : Subgroup G} (h : J ≤ K) (x : X) : wt K x ≤ wt J x :=
  one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by exact_mod_cast len_pos J x))
    (Real.sqrt_le_sqrt (by exact_mod_cast len_mono h x))

theorem energy_le {J K : Subgroup G} (h : J ≤ K) : energy X K ≤ energy X J :=
  Finset.sum_le_sum fun x _ => wt_le h x

theorem energy_nonneg (K : Subgroup G) : 0 ≤ energy X K := by
  apply Finset.sum_nonneg
  intro i _
  unfold wt
  positivity

theorem energy_card (K : Subgroup G) : energy X K ≤ (Fintype.card X : ℝ) := by
  have h (x : X) : wt K x ≤ 1 := by
    have hl : (1 : ℝ) ≤ (len K x : ℝ) := by
      exact_mod_cast (show 1 ≤ len K x from len_pos K x)
    have hr : 1 ≤ Real.sqrt (len K x) := by simpa using Real.sqrt_le_sqrt hl
    exact div_le_self zero_le_one hr
  simpa [energy] using (Finset.sum_le_sum (s := Finset.univ) (f := wt K)
    (g := fun _ : X => (1 : ℝ)) (fun x _ => h x))

theorem energy_gain {J K : Subgroup G} (h : J ≤ K) {x : X}
    (hd : 2 * len J x ≤ len K x) :
    Real.sqrt (len J x) / 4 ≤ energy X J - energy X K := by
  classical
  let s := (orbit J x).toFinset
  have hs : s.card = len J x := by
    simp [s, len, Nat.card_eq_fintype_card]
  have hJ : (0 : ℝ) < len J x := by exact_mod_cast len_pos J x
  have hK : (0 : ℝ) < len K x := by exact_mod_cast len_pos K x
  have hD : 2 * (len J x : ℝ) ≤ len K x := by exact_mod_cast hd
  have hsj := Real.sqrt_pos.mpr hJ
  have hsk := Real.sqrt_pos.mpr hK
  have hm : 4 * Real.sqrt (len J x) ≤ 3 * Real.sqrt (len K x) := by
    nlinarith [Real.sq_sqrt hJ.le, Real.sq_sqrt hK.le]
  have hsmall : wt K x ≤ 3 / (4 * Real.sqrt (len J x)) := by
    unfold wt
    exact (div_le_div_iff₀ hsk (by positivity)).mpr (by linarith)
  unfold energy
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ _i ∈ s, (wt J x - 3 / (4 * Real.sqrt (len J x))) := by
      rw [Finset.sum_const, nsmul_eq_mul, hs]
      unfold wt
      field_simp
      nlinarith [Real.sq_sqrt hJ.le]
    _ ≤ ∑ y ∈ s, (wt J y - wt K y) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hy' : y ∈ orbit J x := Set.mem_toFinset.mp hy
      have eq1 : wt J y = wt J x := by unfold wt; rw [len_eq hy']
      have eq2 : wt K y = wt K x := by unfold wt; rw [len_eq (orb_sub h x hy')]
      rw [eq1, eq2]
      exact sub_le_sub_left hsmall _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun y _ _ => sub_nonneg.mpr (wt_le h y))

def mass (K : Subgroup G) (l : List X) : ℝ :=
  l.length + (energy X (finish K l) - energy X K)

theorem mass_ge (K : Subgroup G) (l : List X) : (l.length : ℝ) ≤ mass K l :=
  le_add_of_nonneg_right (sub_nonneg.mpr (energy_le (finish_le _ _)))

theorem mass_nonneg (K : Subgroup G) (l : List X) : 0 ≤ mass K l :=
  (Nat.cast_nonneg _).trans (mass_ge _ _)

theorem mass_cat (K : Subgroup G) (a b : List X) :
    mass K (a ++ b) = mass K a + mass (finish K a) b := by
  simp only [mass, List.length_append, Nat.cast_add, finish_cat]
  ring

def small (A : Subgroup G) (q : ℕ) (K : Subgroup G) (x : X) : ℕ :=
  if len K x < 2^q then mark A K x else 0

theorem small_le (A K : Subgroup G) (q : ℕ) (l : List X) :
    score (small A q) K l ≤ score (mark A) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score, score]
    exact Nat.add_le_add (by unfold small; split <;> omega) (ih _)

theorem small_succ (A K : Subgroup G) (q : ℕ) (l : List X) :
    score (small A (q+1)) K l ≤ score (small A q) K l + score (hit A (2^q)) K l := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [score,score,score]
    have h : small A (q+1) K x ≤ small A q K x + hit A (2^q) K x := by
      unfold small mark hit
      rw [pow_succ]
      split_ifs <;> omega
    specialize ih (cut K x)
    omega

theorem small_score {A K : Subgroup G} {l : List X} {c : ℝ}
    (hc : ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ c) (q : ℕ) :
    (score (small A q) K l : ℝ) ≤ (q : ℝ) * c := by
  induction q with
  | zero =>
    have hz : score (small A 0) K l = 0 := by
      clear hc
      induction l generalizing K with
      | nil => rfl
      | cons x xs ih =>
        rw [score, ih, small, pow_zero, if_neg (not_lt.mpr (len_pos K x)), add_zero]
    simp [hz]
  | succ q ih =>
    have h := Nat.cast_le (α := ℝ) |>.mpr (small_succ A K q l)
    rw [Nat.cast_add] at h
    rw [Nat.cast_succ]
    linarith [hc (2^q)]

end OMA.Lane
end

/- Separating small, intermediate and large orbit lengths -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem high_score {A K J : Subgroup G} {l : List X} {M : ℕ}
    (hl : J ≤ K) (hm : ∀ x ∈ l, len K x = M) (r : ℕ) :
    score (mark A) J l ≤ score (small A r) J l + score (hit A (M/2+1)) J l ∨
    Real.sqrt ((2:ℝ)^r) / 4 ≤ energy X (finish J l) - energy X K := by
  induction l generalizing J with
  | nil => exact Or.inl le_rfl
  | cons x xs ih =>
    have hx : len K x = M := hm x (by simp)
    have hlen := (len_mono hl x).trans hx.le
    by_cases hbad : 2^r ≤ len J x ∧ 2 * len J x ≤ M
    · right
      have hgain := energy_gain hl (x := x) (hbad.2.trans hx.ge)
      rw [finish]
      have hl' : finish (cut J x) xs ≤ J := (finish_le _ _).trans inf_le_left
      have ht : (2:ℝ)^r ≤ len J x := by exact_mod_cast hbad.1
      exact le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ht) (by norm_num))
        (hgain.trans (sub_le_sub (energy_le hl') le_rfl))
    have hpt : mark A J x ≤ small A r J x + hit A (M/2+1) J x := by
      unfold small mark hit
      split_ifs <;> omega
    rcases ih (J := cut J x) (inf_le_left.trans hl) (fun y hy => hm y (by simp [hy])) with h|h
    · left
      rw [score,score,score]
      omega
    · exact Or.inr h

def band (A : Subgroup G) (q r : ℕ) (e : ℝ) (K : Subgroup G) (l : List X) : Prop :=
  (score (mark A) K l : ℝ) + score (small A q) K l ≤
    score (small A r) K l + e * mass K l

theorem band_cat {A K : Subgroup G} {q r : ℕ} {e : ℝ} {l m : List X}
    (h : band A q r e K l) (h' : band A q r e (finish K l) m) :
    band A q r e K (l ++ m) := by
  unfold band at *
  simp only [score_cat, Nat.cast_add, mass_cat, mul_add]
  linarith

theorem band_local {A K : Subgroup G} {q r : ℕ} {e c : ℝ} {l : List X}
    (hh : homogeneous K l) (hpos : 0 < l.length) (he : 0 ≤ e)
    (hc : ∀ t : ℕ, (score (hit A t) K l : ℝ) ≤ c)
    (hlow : ((q : ℝ) + 1) * c ≤ e * l.length)
    (hhi : (l.length : ℝ) ≤ e * (Real.sqrt ((2:ℝ)^r) / 4)) :
    band A q r e K l := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos hpos)
  let M := len K x
  have hm : ∀ y ∈ l, len K y = M := fun y hy => hh y hy x hx
  have hs := small_score hc q
  have hen := sub_nonneg.mpr (energy_le (X := X) (finish_le K l))
  unfold band mass
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans (hc 0)
  rcases high_score (A := A) le_rfl hm r with h|h
  · have h' := Nat.cast_le (α := ℝ) |>.mpr h
    rw [Nat.cast_add] at h'
    linarith [hc (M/2+1), mul_nonneg he hen]
  · have hx' := mul_le_mul_of_nonneg_left h he
    have hlen : (score (mark A) K l : ℝ) ≤ l.length := by
      exact_mod_cast score_le_length (mark_le A) K l
    linarith [Nat.cast_nonneg (α := ℝ) (score (small A r) K l)]

theorem band_grid {A K : Subgroup G} {p k n q r : ℕ} {e : ℝ} {l : List X}
    (h : Grid A p k K l) (hne : n ≤ k)
    (hb : ∀ (J : Subgroup G) (w : List X), Grid A p n J w → band A q r e J w) :
    band A q r e K l := by
  induction h with
  | leaf K x =>
    have he : n = 0 := by omega
    subst n
    exact hb _ _ (.leaf K x)
  | @node k K b hs hh ht ih =>
    rcases hne.eq_or_lt with heq|hlt
    · subst n
      exact hb _ _ (.node b hs hh ht)
    · suffices ∀ j ≤ p, band A q r e K (pack b j) from this p le_rfl
      intro j hj
      induction j with
      | zero => simp [pack, band, score, mass, finish]
      | succ j hi =>
        exact band_cat (hi (by omega)) (ih j (by omega) (by omega))

def Bounds (p n q r : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X}, Grid A p n K l → band A q r e K l

theorem exists_band {p : ℕ} (hp : 2 ≤ p) (q : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ n r : ℕ, Bounds p n q r e := by
  have hp' : 0 < p := by omega
  obtain ⟨n,hn⟩ := grid_thin hp (show 0 < e / ((q : ℝ) + 1) by positivity)
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((4 * (p : ℝ)^n / e)^2)
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨n,r,?_⟩
  intro G X _ _ _ _ A K l h
  apply band_local h.flat (by rw [h.size]; positivity) he.le (hn n le_rfl h)
  · exact le_of_eq (by field_simp)
  · rw [h.size, Nat.cast_pow]
    have hh : 4 * (p : ℝ)^n / e ≤ Real.sqrt ((2:ℝ)^r) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hr.le
    linarith [(div_le_iff₀ he).mp hh]

def LayerCost (p n r j : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → n ≤ k →
      (j : ℝ) * score (mark A) K l ≤ score (small A r) K l + j * (e * mass K l)

theorem reach_layer {p : ℕ} (hp : 2 ≤ p) {e : ℝ} (he : 0 < e) (j : ℕ) :
    ∃ n r : ℕ, LayerCost p n r j e := by
  induction j with
  | zero =>
    refine ⟨0,0,?_⟩
    intro G X _ _ _ _ A K l k h hk
    simp
  | succ j ih =>
    obtain ⟨n,q,hq⟩ := ih
    obtain ⟨m,r,hr⟩ := exists_band hp q he
    refine ⟨max n m,r,?_⟩
    intro G X _ _ _ _ A K l k h hk
    have h₁ := hq h ((le_max_left _ _).trans hk)
    have h₂ := band_grid h ((le_max_right _ _).trans hk) (A := A) (q := q) (r := r)
      (e := e) (fun _ _ h' => hr h')
    unfold band at h₂
    rw [Nat.cast_succ]
    linarith

def Sparse (p n : ℕ) (e : ℝ) : Prop :=
  ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → n ≤ k →
      (score (mark A) K l : ℝ) ≤ e * mass K l

theorem sparse_fixed {p : ℕ} (hp : 2 ≤ p) {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, Sparse p n e := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2 / e)
  obtain ⟨n,r,hr⟩ := reach_layer hp (show 0 < e / 2 by positivity) j
  refine ⟨n,?_⟩
  intro G X _ _ _ _ A K l k h hk
  have h₁ := hr h hk
  have h₂ : (score (small A r) K l : ℝ) ≤ mass K l :=
    le_trans (by exact_mod_cast (small_le A K r l).trans (score_le_length (mark_le A) K l))
      (mass_ge K l)
  have h₃ := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hj).le (mass_nonneg K l)
  have hj' : 0 < (j : ℝ) := lt_trans (by positivity) hj
  apply le_of_mul_le_mul_left _ hj'
  linarith

end OMA.Lane
end

/- A single orbit cutoff for every prime -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem square_log_aux (k : ℕ) : (k + 1)^2 ≤ 4 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases k with _|_|k
    · decide
    · decide
    · calc
        _ ≤ 2 * (k + 1 + 1 + 1)^2 := by nlinarith [Nat.zero_le (k^2), Nat.zero_le k]
        _ ≤ 2 * (4 * 2 ^ (k+1+1)) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ 2 (k+1+1)]; ring

theorem log_est {p : ℕ} (hp : 0 < p) :
    (Nat.log 2 p : ℝ) + 1 ≤ 2 * Real.sqrt p := by
  have h := (square_log_aux (Nat.log 2 p)).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hp.ne'))
  have h' : ((Nat.log 2 p : ℝ) + 1)^2 ≤ 4 * p := by exact_mod_cast h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]

theorem sparse_big {e : ℝ} (he : 0 < e) (p : ℕ) (hp : 2 ≤ p)
    (hbig : 9 / e ≤ Real.sqrt p) : Sparse p 1 e := by
  have hp' : 0 < p := by omega
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp'
  let q := 4 * (Nat.log 2 p + 1)
  have hs : 1 ≤ Real.sqrt p := by
    have hh : (1:ℝ) ≤ p := by exact_mod_cast hp'
    simpa using Real.sqrt_le_sqrt hh
  have hmul : 9 ≤ Real.sqrt p * e := (div_le_iff₀ he).mp hbig
  have hsq := Real.sq_sqrt hp0.le
  have h9 : 9 * Real.sqrt p ≤ e * p := by
    have := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (p : ℝ))
    linarith [congrArg (fun z : ℝ => e * z) hsq]
  have hlo : ((q : ℝ) + 1) * 1 ≤ e * p := by
    unfold q
    push_cast
    linarith [log_est hp']
  have hhi : (p : ℝ) ≤ e * (Real.sqrt ((2:ℝ)^q) / 4) := by
    have e4 : (4 : ℝ) ≤ e * p := by linarith
    have h2 : (p : ℝ)^2 ≤ Real.sqrt ((2:ℝ)^q) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      have hp2 : (p : ℝ) ≤ 2 ^ (Nat.log 2 p + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
      unfold q
      rw [Nat.mul_comm 4, pow_mul, ← pow_mul]
      exact pow_le_pow_left₀ hp0.le hp2 4
    linarith [mul_le_mul_of_nonneg_left h2 he.le, mul_le_mul_of_nonneg_right e4 hp0.le]
  intro G X _ _ _ _ A K l k h hk
  have hb : band A q q e K l := by
    apply band_grid h hk
    intro J w hw
    have hl : w.length = p := by simpa using hw.size
    refine band_local hw.flat (by omega) he.le (c := 1) (fun t => ?_) (by rw [hl]; exact hlo)
      (by rw [hl]; exact hhi)
    exact_mod_cast (show score (hit A t) J w ≤ 1 by simpa using grid_one_layer hw hp' t)
  unfold band at hb
  linarith

theorem uniform_grid {e : ℝ} (he : 0 < e) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (p : ℕ), 2 ≤ p →
      ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
      ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → C ≤ l.length →
      (score (mark A) K l : ℝ) ≤ e * mass K l := by
  obtain ⟨P,hP⟩ := exists_nat_gt ((9/e)^2)
  have all (p : ℕ) : ∃ n, 2 ≤ p → Sparse p n e := by
    by_cases hp : 2 ≤ p
    · obtain ⟨n, hn⟩ := sparse_fixed hp he
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose n hn using all
  let C := max 2 ((range P).sup fun p => p ^ n p)
  refine ⟨C,le_max_left _ _,?_⟩
  intro p hp G X _ _ _ _ A K l k h hlen
  by_cases hl : p < P
  · have hh : p ^ n p ≤ p ^ k := by
      rw [← h.size]
      exact le_trans (Finset.le_sup (f := fun p => p ^ n p) (mem_range.mpr hl))
        ((le_max_right _ _).trans hlen)
    exact hn p hp h ((pow_le_pow_iff_right₀ (by omega : 1 < p)).mp hh)
  · have hk : 1 ≤ k := by
      have he' : 2 ≤ p ^ k := (le_max_left _ _).trans (hlen.trans h.size.le)
      by_contra! h0
      rw [show k = 0 by omega, pow_zero] at he'
      omega
    have hbig : 9 / e ≤ Real.sqrt p := (Real.le_sqrt (by positivity) (by positivity)).mpr
      (hP.le.trans (by exact_mod_cast le_of_not_gt hl))
    exact sparse_big he p hp hbig h hk

end OMA.Lane
end

/- Splitting a transitive p-group action along an index p subgroup -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem cover_prime_index {p : ℕ} [hp : Fact p.Prime] (R : Subgroup G)
    [R.Normal] (hi : R.index = p) :
    ∃ g : G, ∀ u : G, ∃ i < p, (g ^ i)⁻¹ * u ∈ R := by
  classical
  have hc : Nat.card (G ⧸ R) = p := by rw [← R.index_eq_card,hi]
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ R) p (by rw [hc])
  let f (i : Fin p) := v ^ (i : ℕ)
  have hf : Function.Injective f := by
    intro i j he
    have hi' : (i : ℕ) ∈ Set.Iio (orderOf v) := by rw [hv]; exact i.isLt
    have hj' : (j : ℕ) ∈ Set.Iio (orderOf v) := by rw [hv]; exact j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hi' hj' he)
  have hs := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [Nat.card_fin, hc]⟩).2
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective R v
  refine ⟨g,fun u => ?_⟩
  obtain ⟨i,h⟩ := hs (QuotientGroup.mk' R u)
  refine ⟨i,i.isLt,?_⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' R _ = 1
  rw [map_mul,map_inv,map_pow, show (QuotientGroup.mk' R g) ^ i.val = _ from h, inv_mul_cancel]

theorem split_orbit {p k : ℕ} [hp : Fact p.Prime] {P : Subgroup G} (hP : IsPGroup p P)
    (x : X) (ho : len P x = p ^ (k+1)) :
    ∃ (Q : Subgroup G) (g : G), Q ≤ P ∧ IsPGroup p Q ∧ len Q x = p ^ k ∧
      (∀ u ∈ P, carries u Q Q) ∧ g ∈ P ∧
      ∀ y ∈ orbit P x, ∃ i < p, (g^i)⁻¹ • y ∈ orbit Q x := by
  classical
  let H := stabilizer P x
  obtain ⟨d,hd⟩ := (hP.to_subgroup H).exists_card_eq
  have hix : H.index = p ^ (k+1) := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (orbitEquivQuotientStabilizer P x)]
    exact ho
  have hcard : Nat.card P = p ^ (k+d+1) := by
    rw [← H.index_mul_card, hix, hd, ← pow_add, show k+1+d=k+d+1 by omega]
  have hdv : p^(k+d) ∣ Nat.card P := hcard ▸ pow_dvd_pow p (Nat.le_succ _)
  obtain ⟨R,hR,hHR⟩ := Sylow.exists_subgroup_card_pow_prime_le p hdv H hd (by omega)
  have hi : R.index = p := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R))
    rw [Subgroup.index_mul_card, hcard, hR, pow_succ']
  have hnorm : R.Normal := Subgroup.normal_of_index_eq_minFac_card (by
    rw [hi,hcard,hp.out.pow_minFac (Nat.succ_ne_zero _)])
  obtain ⟨g,hg⟩ := cover_prime_index R hi
  let Q := R.map P.subtype
  have hqp : Q ≤ P := Subgroup.map_subtype_le _
  have he : cut Q x = cut P x := by
    refine le_antisymm (inf_le_inf hqp le_rfl) ?_
    rintro u ⟨hu,hux⟩
    exact ⟨⟨⟨u,hu⟩,hHR hux,rfl⟩,hux⟩
  have hq : len Q x = p ^ k := by
    have hpq : Nat.card P = p * Nat.card Q := by
      rw [← R.index_mul_card, hi, show Nat.card Q = Nat.card R from
        Subgroup.card_map_of_injective P.subtype_injective]
    have hlen : p * len Q x = len P x := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := cut P x))
      rw [card_cut P, mul_assoc, ← he, card_cut Q, hpq]
    rw [ho, pow_succ'] at hlen
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos hlen
  refine ⟨Q,g,hqp,(hP.to_subgroup R).map P.subtype,hq,?_,g.2,?_⟩
  · intro u hu
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_, hnorm.conj_mem a ha (⟨u,hu⟩ : P), rfl⟩
  · rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi',hmem⟩ := hg a
    refine ⟨i,hi',⟨(P.subtype ((g^i)⁻¹ * a)), ⟨_,hmem,rfl⟩⟩,?_⟩
    change P.subtype ((g^i)⁻¹ * a) • x = ((g : G)^i)⁻¹ • ((a : G) • x)
    rw [map_mul,map_inv,map_pow,mul_smul]
    rfl

end OMA.Lane
end

/- Construction of the recursive orders and their transporters -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

def guarded (P K : Subgroup G) (a : G) : Prop :=
  ∀ u ∈ P, carries (a * u * a⁻¹) K K

theorem carries_finish {g : G} {J K : Subgroup G} (h : carries g J K) {s t : List X}
    (hh : ∀ y ∈ t, g⁻¹ • y ∈ s) : carries g (finish J s) (finish K t) := by
  intro u hu
  apply mem_finish.mpr
  obtain ⟨hu',hi⟩ := mem_finish.mp hu
  refine ⟨h _ hu',fun y hy => ?_⟩
  rw [mul_smul,mul_smul,hi _ (hh y hy),smul_inv_smul]

theorem len_of_guarded {P K : Subgroup G} {a : G} (h : guarded P K a) (x : X)
    (u : G) (hu : u ∈ P) : len K ((a*u) • x) = len K (a • x) := by
  have h₁ := carries_len (h u hu) (a • x)
  have h₂ := carries_len (h u⁻¹ (P.inv_mem hu)) ((a*u) • x)
  rw [← mul_smul, show a * u * a⁻¹ * a = a * u by group] at h₁
  rw [← mul_smul, show a * u⁻¹ * a⁻¹ * (a*u) = a by group] at h₂
  exact le_antisymm h₂ h₁

theorem mem_shift {a : G} {y : X} {l : List X} :
    y ∈ shift a l ↔ a⁻¹ • y ∈ l := by
  unfold shift
  rw [List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa
  · exact fun h => ⟨_, h, smul_inv_smul _ _⟩

theorem mem_shift_orbit {a : G} {P : Subgroup G} {x : X} {l : List X}
    (hl : ∀ y, y ∈ l ↔ y ∈ orbit P x) (y : X) :
    y ∈ shift a l ↔ ∃ u ∈ P, (a * u) • x = y := by
  rw [mem_shift, hl]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,u.2, by rw [mul_smul]; exact (eq_inv_smul_iff.mp hu)⟩
  · rintro ⟨u,hu,rfl⟩
    rw [mul_smul,inv_smul_smul]
    exact ⟨⟨u,hu⟩,rfl⟩

theorem shift_pack (a : G) (b : ℕ → List X) (n : ℕ) :
    shift a (pack b n) = pack (fun i => shift a (b i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, ← ih]
    exact List.map_append

theorem shift_shift (a b : G) (l : List X) :
    shift a (shift b l) = shift (a*b) l := by
  simp [shift, List.map_map, Function.comp_def, mul_smul]

theorem links_powers {A P K : Subgroup G} (hPA : P ≤ A) {a g : G} (ha : a ∈ A)
    (hg : g ∈ P) (h : guarded P K a) (l : List X) (p : ℕ) :
    links A K (fun i => shift (a * g^i) l) p := by
  let v := a * g⁻¹ * a⁻¹
  have he (i : ℕ) : shift v (shift (a*g^(i+1)) l) = shift (a*g^i) l := by
    rw [shift_shift, pow_succ']
    congr 1
    unfold v
    group
  intro i _
  refine ⟨v,A.mul_mem (A.mul_mem ha (A.inv_mem (hPA hg))) (A.inv_mem ha),he i,?_⟩
  apply carries_finish (h g⁻¹ (P.inv_mem hg))
  intro y hy
  obtain ⟨j,hj,hmem⟩ := mem_pack.mp hy
  refine mem_pack.mpr ⟨j+1, by omega, ?_⟩
  rw [← he j, mem_shift] at hmem
  exact hmem

theorem inner_guard {P Q K : Subgroup G} {a g : G} (hg : g ∈ P)
    (h : guarded P K a) (hqp : Q ≤ P) (hn : ∀ v ∈ P, carries v Q Q)
    {l : List X} {x : X} (hl : ∀ y, y ∈ l ↔ y ∈ orbit Q x) (i : ℕ) :
    guarded Q (finish K (pack (fun j => shift (a * g^j) l) i)) (a*g^i) := by
  intro u hu
  let w := g^i * u * (g^i)⁻¹
  have hw : w ∈ Q := hn _ (P.pow_mem hg i) _ hu
  rw [show a * g^i * u * (a*g^i)⁻¹ = a * w * a⁻¹ by unfold w; group]
  apply carries_finish (h w (hqp hw))
  intro y hy
  obtain ⟨j,hj,hmem⟩ := mem_pack.mp hy
  refine mem_pack.mpr ⟨j,hj,?_⟩
  obtain ⟨v,hv,rfl⟩ := (mem_shift_orbit hl _).mp hmem
  let z := (g^j)⁻¹ * w⁻¹ * ((g^j)⁻¹)⁻¹
  have hz : z ∈ Q := hn _ (P.inv_mem (P.pow_mem hg j)) _ (Q.inv_mem hw)
  refine (mem_shift_orbit hl _).mpr ⟨z*v,Q.mul_mem hz hv,?_⟩
  rw [← mul_smul]
  congr 1
  unfold z
  group

theorem orbit_word {p : ℕ} [hp : Fact p.Prime] (A : Subgroup G) (x : X) (k : ℕ)
    (P : Subgroup G) (hP : IsPGroup p P) (hPA : P ≤ A) (ho : len P x = p ^ k) :
    ∃ l : List X, (∀ y, y ∈ l ↔ y ∈ orbit P x) ∧
      ∀ a ∈ A, ∀ K : Subgroup G, guarded P K a → Grid A p k K (shift a l) := by
  induction k generalizing P with
  | zero =>
    refine ⟨[x],?_,fun a _ K _ => .leaf K (a • x)⟩
    intro y
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact mem_orbit_self _
    · intro hy
      have hh : Nat.card (orbit P x) = 1 := by simpa [len] using ho
      haveI := (Nat.card_eq_one_iff_unique.mp hh).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨y,hy⟩ : orbit P x)
        ⟨x,mem_orbit_self _⟩)
  | succ k ih =>
    obtain ⟨Q,g,hqp,hQ,hq,hn,hg,hcover⟩ := split_orbit hP x ho
    obtain ⟨l,hl,hgrid⟩ := ih Q hQ (hqp.trans hPA) hq
    let b (i : ℕ) := shift (g^i) l
    have he (y : X) : y ∈ pack b p ↔ y ∈ orbit P x := by
      rw [mem_pack]
      constructor
      · rintro ⟨i,hi,hy⟩
        obtain ⟨u,hu,rfl⟩ := (mem_shift_orbit hl _).mp hy
        exact ⟨⟨_,P.mul_mem (P.pow_mem hg i) (hqp hu)⟩,rfl⟩
      · intro hy
        obtain ⟨i,hi,h⟩ := hcover y hy
        exact ⟨i,hi,mem_shift.mpr ((hl _).mpr h)⟩
    refine ⟨pack b p,he,?_⟩
    intro a ha K h
    have hhom : homogeneous K (shift a (pack b p)) := by
      intro y hy z hz
      obtain ⟨v,hv,rfl⟩ := (mem_shift_orbit he _).mp hy
      obtain ⟨w,hw,rfl⟩ := (mem_shift_orbit he _).mp hz
      rw [len_of_guarded h x v hv,len_of_guarded h x w hw]
    have heq : shift a (pack b p) = pack (fun i => shift (a*g^i) l) p := by
      rw [shift_pack]
      simp only [b,shift_shift]
    rw [heq] at hhom ⊢
    refine Grid.node _ (fun i _ => ?_) hhom (links_powers hPA ha hg h l p)
    exact hgrid _ (A.mul_mem ha (hPA (P.pow_mem hg i))) _ (inner_guard hg h hqp hn hl i)

end OMA.Lane
end

/- Averaging to find elements that enlarge short orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem code_count {U V : Type} [Finite U] [Finite V] (T : V → Type)
    [∀ v, Finite (T v)] (decode : ∀ v, T v → U) {c d : ℕ}
    (h : ∀ x : U, ∃ v t, decode v t = x)
    (hc : ∀ v, c * Nat.card (T v) ≤ d) :
    c * Nat.card U ≤ Nat.card V * d := by
  classical
  letI := Fintype.ofFinite V
  let f : (Σ v, T v) → U := fun z => decode z.1 z.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v,t,ht⟩ := h x
    exact ⟨⟨v,t⟩,ht⟩
  refine (Nat.mul_le_mul_left _ (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma, Finset.mul_sum]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := univ) (fun v _ => hc v)

theorem enumerate {U : Type} [Finite U] [Nonempty U] {n : ℕ} (h : Nat.card U ≤ n) :
    ∃ f : Fin n → U, Function.Surjective f := by
  classical
  haveI := Fintype.ofFinite U
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := U) (β := Fin n)
    (by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h)
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

theorem trapped_card (x : X) {C : ℕ} (h : 2*C ≤ Nat.card (orbit G x)) (f : Fin C → X) :
    2 * Nat.card {g : G // g • x ∈ Set.range f} ≤ Nat.card G := by
  classical
  let Z := {g : G // g • x ∈ Set.range f}
  let rep (i : Fin C) := Function.invFun (fun g : G => g • x) (f i)
  have hr (g : Z) : ∃ i, f i = g.val • x := g.2
  choose j hj using hr
  have hs (g : Z) : (rep (j g))⁻¹ * g.val ∈ stabilizer G x := by
    have hrep : rep (j g) • x = f (j g) :=
      Function.invFun_eq (f := fun u : G => u • x) ⟨g.val,(hj g).symm⟩
    rw [mem_stabilizer_iff, mul_smul, ← hj g, ← hrep, inv_smul_smul]
  let e (g : Z) : Fin C × stabilizer G x := (j g,⟨_,hs g⟩)
  have he : Function.Injective e := by
    intro a b eq
    have ej : j a = j b := congrArg Prod.fst eq
    have ee : (rep (j a))⁻¹ * a.val = (rep (j b))⁻¹ * b.val :=
      congrArg (fun z : Fin C × stabilizer G x => z.2.val) eq
    rw [ej] at ee
    exact Subtype.ext (mul_left_cancel ee)
  refine (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective e he)).trans ?_
  rw [Nat.card_prod, Nat.card_fin, ← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), ← Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem many_moves (C k : ℕ) (hk : (Fintype.card X)^(C+1) < 2^k) :
    ∃ u : Fin k → G, ∀ x : X, 2*C ≤ Nat.card (orbit G x) →
      ∀ f : Fin C → X, ∃ i, u i • x ∉ Set.range f := by
  classical
  let B := {x : X // 2*C ≤ Nat.card (orbit G x)}
  let V := B × (Fin C → X)
  let T (v : V) := Fin k → {g : G // g • v.1.val ∈ Set.range v.2}
  let dec (v : V) (w : T v) (i : Fin k) := (w i).val
  have hc (v : V) : 2^k * Nat.card (T v) ≤ Nat.card G ^ k := by
    unfold T
    rw [Nat.card_fun, Nat.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left (trapped_card _ v.1.2 v.2) _
  by_contra! hn
  have h (u : Fin k → G) : ∃ v w, dec v w = u := by
    obtain ⟨x,hx,f,hf⟩ := hn u
    exact ⟨(⟨x,hx⟩,f),fun i => ⟨u i,hf i⟩,rfl⟩
  have count := code_count T dec h hc
  rw [Nat.card_fun,Nat.card_fin] at count
  have hv : Nat.card V < 2^k := by
    unfold V
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
    apply lt_of_le_of_lt _ hk
    rw [pow_succ']
    have hb : Nat.card B ≤ Nat.card X :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := X)] at hb ⊢
    exact Nat.mul_le_mul_right _ hb
  exact (not_lt_of_ge count) (Nat.mul_lt_mul_of_pos_right hv (pow_pos Nat.card_pos k))

theorem grow {P : Subgroup G} (C k : ℕ) (hk : (Fintype.card X)^(C+1) < 2^k) :
    ∃ u : Fin k → G, (∀ i, u i ∈ P) ∧
      ∀ x : X, 2*C ≤ len P x → C ≤ len (Subgroup.closure (Set.range u)) x := by
  classical
  obtain ⟨u,hu⟩ := many_moves (G := P) C k hk
  let w (i : Fin k) := (u i : G)
  let L := Subgroup.closure (Set.range w)
  refine ⟨w,fun i => (u i).2,?_⟩
  intro x hx
  change C ≤ Nat.card (orbit L x)
  by_contra! hc
  let _ : Nonempty (orbit L x) := ⟨⟨x,mem_orbit_self _⟩⟩
  obtain ⟨f,hf⟩ := enumerate hc.le
  obtain ⟨i,hi⟩ := hu x hx (fun j => (f j : X))
  have hl : w i ∈ L := Subgroup.subset_closure ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := hf ⟨w i • x, ⟨⟨w i,hl⟩,rfl⟩⟩
  exact hi ⟨j,congrArg Subtype.val hj⟩

end OMA.Lane
end

/- Choosing small generating sets inside Sylow subgroups -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem full_card (G : Type) [Group G] [Finite G] [MulAction G X] (x : X) :
    Nat.card (orbit G x) * Nat.card (stabilizer G x) = Nat.card G := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer G x), ← Subgroup.index_eq_card,
    Subgroup.index_mul_card]

theorem sylow_orbit_dvd {p a : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (x : X)
    (h : p^a ∣ Nat.card (orbit G x)) : p^a ∣ len (P : Subgroup G) x := by
  let J : Subgroup G := P
  have hd : Nat.card (orbit G x) ∣ J.index * len J x := by
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos (α := cut J x))
    rw [mul_assoc J.index, card_cut, Subgroup.index_mul_card]
    exact (Nat.mul_dvd_mul_left _ (Subgroup.card_dvd_of_le
      (show cut J x ≤ stabilizer G x from inf_le_right))).trans (dvd_of_eq (full_card G x))
  exact (hp.out.coprime_pow_of_not_dvd P.not_dvd_index).symm.dvd_of_dvd_mul_left (h.trans hd)

theorem large_prime_power {m N : ℕ} (hm : N.factorial < m) :
    ∃ p a : ℕ, p.Prime ∧ p^a ∣ m ∧ N < p^a := by
  by_contra! h
  have hd : m ∣ N.factorial := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp ha
    exact Nat.dvd_factorial (pow_pos hp.pos _) (h p a hp ha)
  exact (not_le_of_gt hm) (Nat.le_of_dvd N.factorial_pos hd)

def ready (A : Subgroup G) (C : ℕ) (x : X) : Prop :=
  ∃ (p : ℕ) (P : Subgroup G), p.Prime ∧ IsPGroup p P ∧ P ≤ A ∧
    ∀ y ∈ orbit G x, C ≤ len P y

theorem starting_moves (C k q : ℕ) (hC : 1 ≤ C)
    (hk : (Fintype.card X)^(C+1) < 2^k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ q)
    (hlarge : ∀ x : X, (2*C).factorial < Nat.card (orbit G x)) :
    ∃ w : Fin (q+1) × Fin k → G, ∀ x : X, ready (Subgroup.closure (Set.range w)) C x := by
  classical
  let S (i : Fin (q+1)) := (default : Sylow i.val G)
  choose u hu hu' using fun i : Fin (q+1) => grow (P := (S i : Subgroup G)) C k hk
  let w (z : Fin (q+1) × Fin k) := u z.1 z.2
  refine ⟨w, fun x => ?_⟩
  obtain ⟨p,a,hp,hd,ha⟩ := large_prime_power (hlarge x)
  have _ : Fact p.Prime := ⟨hp⟩
  have ha' : a ≠ 0 := by
    rintro rfl
    rw [pow_zero] at ha
    omega
  have hq : p ≤ q := hs p hp ((dvd_pow_self _ ha').trans
    (hd.trans (dvd_of_mul_right_eq _ (full_card G x))))
  let i : Fin (q+1) := ⟨p,by omega⟩
  let P := Subgroup.closure (Set.range (u i))
  have hP : P ≤ S i := (Subgroup.closure_le _).mpr (by
    rintro _ ⟨j,rfl⟩
    exact hu i j)
  have hgp : IsPGroup p P :=
    (S i).isPGroup'.of_injective (Subgroup.inclusion hP) (Subgroup.inclusion_injective _)
  refine ⟨p,P,hp,hgp,Subgroup.closure_mono ?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨(i,j),rfl⟩
  · intro y hy
    have hd' : p^a ∣ Nat.card (orbit G y) := by rw [orbit_eq_iff.mpr hy]; exact hd
    exact hu' i y (ha.le.trans (Nat.le_of_dvd (len_pos _ _)
      (sylow_orbit_dvd (p := p) (S i) y hd')))

end OMA.Lane
end

/- Combining the orders and paying for the stabilizer chain -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

open scoped Classical

def nice (A K : Subgroup G) (s : Finset X) (e : ℝ) : Prop :=
  ∃ l : List X, (∀ x, x ∈ l ↔ x ∈ s) ∧ l.length = s.card ∧
    (score (mark A) K l : ℝ) ≤ e * mass K l

def stable (P : Subgroup G) (s : Finset X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ orbit P x, y ∈ s

theorem stable_orbit (P : Subgroup G) (x : X) : stable P (orbit P x).toFinset := by
  intro y hy z hz
  rw [Set.mem_toFinset] at hy ⊢
  rwa [← orbit_eq_iff.mpr hy]

theorem stable_step {P K : Subgroup G} {s : Finset X} (hs : stable P s)
    (hK : guarded P K 1) {l : List X} (hl : ∀ x, x ∈ l ↔ x ∈ s) :
    guarded P (finish K l) 1 := by
  intro u hu
  apply carries_finish (hK u hu)
  intro y hy
  rw [hl,one_mul,inv_one,mul_one]
  exact hs y ((hl _).mp hy) _ ⟨⟨_,P.inv_mem hu⟩,rfl⟩

theorem stable_plan {A P : Subgroup G} {e : ℝ} (s : Finset X) (K : Subgroup G)
    (hs : stable P s) (hK : guarded P K 1)
    (hgood : ∀ x ∈ s, ∀ J : Subgroup G, guarded P J 1 →
       nice A J (orbit P x).toFinset e) : nice A K s e := by
  classical
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨[], by simp, by simp, by simp [score,mass,finish]⟩
    let t := (orbit P x).toFinset
    have ht : t ⊆ s := fun y hy => hs x hx y (Set.mem_toFinset.mp hy)
    have hxt : x ∈ t := Set.mem_toFinset.mpr (mem_orbit_self x)
    obtain ⟨l,hl,hc,hb⟩ := hgood x hx K hK
    have hsub : s \ t ⊂ s := ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' hx)).2 hxt⟩
    have hs' : stable P (s \ t) := by
      intro u hu v hv
      obtain ⟨hu',hut⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hs u hu' v hv,fun hvt =>
        hut (stable_orbit P x v hvt u (mem_orbit_symm.mp hv))⟩
    obtain ⟨m,hm,hc',hb'⟩ := ih (s \ t) hsub (finish K l) hs'
      (stable_step (stable_orbit P x) hK hl) (fun z hz => hgood z (mem_sdiff.mp hz).1)
    refine ⟨l ++ m,?_,?_,?_⟩
    · intro z
      rw [List.mem_append, hl, hm, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun hh => ht hh) And.left,
        fun hh => or_iff_not_imp_left.mpr fun h => ⟨hh,h⟩⟩
    · rw [List.length_append,hc,hc',Finset.card_sdiff_of_subset ht]
      exact Nat.add_sub_of_le (Finset.card_le_card ht)
    · rw [score_cat, Nat.cast_add, mass_cat, mul_add]
      exact add_le_add hb hb'

def cutoff (C : ℕ) (e : ℝ) : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X],
    ∀ {A K : Subgroup G} {l : List X} {k : ℕ}, Grid A p k K l → C ≤ l.length →
    (score (mark A) K l : ℝ) ≤ e * mass K l

theorem good_orbit {A K P : Subgroup G} {p C : ℕ} {e : ℝ} (h : cutoff C e)
    [hp : Fact p.Prime] (hP : IsPGroup p P) (hPA : P ≤ A)
    (hK : guarded P K 1) (x : X) (hx : C ≤ len P x) :
    nice A K (orbit P x).toFinset e := by
  obtain ⟨k,hk⟩ := hP.card_orbit x
  obtain ⟨l,hl,hw⟩ := orbit_word A x k P hP hPA hk
  have hg : Grid A p k K l := by simpa [shift] using hw 1 A.one_mem K hK
  have he : l.length = len P x := hg.size.trans hk.symm
  refine ⟨l,fun y => by simpa using hl y,?_,h _ hp.out.two_le hg (hx.trans he.ge)⟩
  simp [he,len,Nat.card_eq_fintype_card]

theorem top_orb (G : Type) [Group G] [MulAction G X] (x : X) :
    orbit (⊤ : Subgroup G) x = orbit G x := by
  refine le_antisymm (orbit_subgroup_subset _ _) ?_
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a,trivial⟩,rfl⟩

theorem good_plan {A : Subgroup G} {C : ℕ} {e : ℝ} (h : cutoff C e)
    (hA : ∀ x : X, ready A C x) : nice A ⊤ (univ : Finset X) e := by
  apply stable_plan (P := ⊤) _ _ (fun _ _ _ _ => mem_univ _) (by intro u hu v hv; trivial)
  intro x _ J hJ
  obtain ⟨p,P,hp,hP,hPA,hbig⟩ := hA x
  letI : Fact p.Prime := ⟨hp⟩
  rw [top_orb]
  have hs : stable P (orbit G x).toFinset := by
    intro y hy z hz
    rw [Set.mem_toFinset] at hy ⊢
    rw [← orbit_eq_iff.mpr hy]
    exact orbit_subgroup_subset _ _ hz
  apply stable_plan _ _ hs (fun g _ => hJ g trivial)
  intro y hy L hL
  exact good_orbit h hP hPA hL y (hbig y (Set.mem_toFinset.mp hy))

def inert (G X : Type) [Group G] [MulAction G X] : Subgroup G :=
  fixingSubgroup G (Set.univ : Set X)

theorem inert_mem (x : G) : x ∈ inert G X ↔ ∀ u : X, x • u = u := by
  simp [inert,mem_fixingSubgroup_iff]

theorem plan_to_menu {C k q : ℕ} (h : cutoff C (1 / 65536)) (hC : 1 ≤ C)
    (hk : (Fintype.card X)^(C+1) < 2^k)
    (hs : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ q)
    (hlarge : ∀ x : X, (2*C).factorial < Nat.card (orbit G x)) :
    ∃ (w : Fin (q+1) × Fin k → G) (P : ∀ p : ℕ, Sylow p G) (S : Finset G),
      (S : Set G) ⊆ {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ (P p : Subgroup G)} ∧
      32 * S.card ≤ Fintype.card X ∧
      Subgroup.closure (Set.range w) ⊔ inert G X ⊔ Subgroup.closure (S : Set G) = ⊤ := by
  obtain ⟨w,hw⟩ := starting_moves C k q hC hk hs hlarge
  let A := Subgroup.closure (Set.range w)
  obtain ⟨l,hl,hc,hb⟩ := good_plan h hw
  rw [Finset.card_univ] at hc
  have htop : finish (⊤ : Subgroup G) l = inert G X := by
    ext g
    simp [mem_finish,hl,inert_mem]
  have hs' : smooth q (⊤ : Subgroup G) := by simpa [smooth,Subgroup.card_top]
  obtain ⟨R,S,hS,hsize,hgen⟩ := pay_word (T := 128) (by decide) A ⊤ l hs'
  choose P hP using fun p => ((R p).isPGroup'.map (⊤ : Subgroup G).subtype).exists_le_sylow
  refine ⟨w,P,S,?_,?_,?_⟩
  · intro g hg
    obtain ⟨p,hp,hq,hg'⟩ := hS hg
    exact ⟨p,hp,hq,hP p hg'⟩
  · have hm : mass (⊤ : Subgroup G) l ≤ 2 * (Fintype.card X : ℝ) := by
      unfold mass
      rw [hc]
      linarith [energy_nonneg (X := X) (⊤ : Subgroup G), energy_card (X := X) (finish (⊤ : Subgroup G) l)]
    have hR : 32 * (S.card : ℝ) ≤ Fintype.card X := by
      norm_num at hsize
      dsimp [A] at hsize
      linarith [pot_card (X := X) (finish (⊤ : Subgroup G) l) 128,
        pot_nonneg (X := X) (⊤ : Subgroup G) 128, Nat.cast_nonneg (α := ℝ) (Fintype.card X)]
    exact_mod_cast hR
  · rw [htop] at hgen
    exact top_le_iff.mp hgen

end OMA.Lane
end

/- Reduction to a solvable subgroup when all orbits have bounded size -/

noncomputable section
namespace OMA.Lane
open Subgroup
variable {G T : Type} [Group G] [Finite G] [Group T]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H2.R1.lean (via repo)
private theorem solvable_subgroupOf {G : Type} [Group G] (Q A : Subgroup G)
    [Group.IsSolvable Q] : Group.IsSolvable (Q.subgroupOf A) := by
  let f : Q.subgroupOf A →* Q :=
    { toFun := fun x => ⟨x.1.1,x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact Group.isSolvable_of_isSolvable_injective (f := f)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : Q => (y : G)) h)))

private theorem solvable_sup_normal {G : Type} [Group G] (A Q : Subgroup G)
    [Q.Normal] [Group.IsSolvable A] [Group.IsSolvable Q] :
    Group.IsSolvable (A ⊔ Q : Subgroup G) := by
  have e := QuotientGroup.quotientInfEquivProdNormalQuotient A Q
  let _ : Group.IsSolvable (Q.subgroupOf (A ⊔ Q)) := solvable_subgroupOf Q _
  let _ : Group.IsSolvable ((A ⊔ Q : Subgroup G) ⧸ Q.subgroupOf (A ⊔ Q)) :=
    Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  exact (Group.isSolvable_iff_subgroup_quotient (Q.subgroupOf (A ⊔ Q))).mpr
    ⟨inferInstance,inferInstance⟩


def detected (G T : Type) [Group G] [Group T] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ f : G →* T, f g ≠ 1

def reduced (G T : Type) [Group G] : Prop :=
  ∃ (S : Subgroup G) (z : T → G), Group.IsSolvable S ∧
    ∀ L : Subgroup G, S ≤ L → (∀ t, z t ∈ L) → L = ⊤

theorem choose_conjugators {M Q R : Subgroup G} [M.Normal] (f : G →* T)
    (hker : M ⊓ f.ker ≤ R) (hQ : Q ≤ M)
    (hn : normalizer (Q : Set G) ⊔ M = ⊤) (hc : normalClosure (Q : Set G) = M) :
    ∃ v : T → G, (∀ t, v t ∈ M) ∧ ∀ L : Subgroup G, R ≤ L →
      (∀ t, ∀ q ∈ Q, v t * q * (v t)⁻¹ ∈ L) → M ≤ L := by
  classical
  have hv (t : T) : ∃ v ∈ M, (∃ x ∈ M, ∃ q ∈ Q, f (x * q * x⁻¹) = t) →
      ∃ q ∈ Q, f (v * q * v⁻¹) = t := by
    by_cases h : ∃ x ∈ M, ∃ q ∈ Q, f (x * q * x⁻¹) = t
    · obtain ⟨x,hx,h⟩ := h
      exact ⟨x,hx,fun _ => h⟩
    · exact ⟨1,M.one_mem,fun he => (h he).elim⟩
  choose v hm hv' using hv
  refine ⟨v,hm,?_⟩
  intro L hR hL
  have hall (x : G) (hx : x ∈ M) (q : G) (hq : q ∈ Q) : x * q * x⁻¹ ∈ L := by
    let t := f (x*q*x⁻¹)
    obtain ⟨r,hr,he⟩ := hv' t ⟨x,hx,q,hq,rfl⟩
    have h1 := hL t r hr
    have h2 : (v t * r * (v t)⁻¹)⁻¹ * (x * q * x⁻¹) ∈ L := by
      apply hR
      refine hker ⟨M.mul_mem (M.inv_mem (M.mul_mem (M.mul_mem (hm t) (hQ hr)) (M.inv_mem (hm t))))
        (M.mul_mem (M.mul_mem hx (hQ hq)) (M.inv_mem hx)), ?_⟩
      change f ((v t * r * (v t)⁻¹)⁻¹ * (x * q * x⁻¹)) = 1
      rw [map_mul, map_inv, he]
      exact inv_mul_cancel _
    simpa only [mul_inv_cancel_left] using L.mul_mem h1 h2
  rw [← hc]
  apply (Subgroup.closure_le L).mpr
  intro y hy
  obtain ⟨q,hq,hqy⟩ := Group.mem_conjugatesOfSet_iff.mp hy
  obtain ⟨u,rfl⟩ := isConj_iff.mp hqy
  have hu : u ∈ M ⊔ normalizer (Q : Set G) := by rw [sup_comm,hn]; trivial
  obtain ⟨x,hx,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hu
  have h' := hall x hx _ ((Subgroup.mem_normalizer_iff.mp hz q).mp hq)
  simpa only [mul_inv_rev, mul_assoc] using! h'

theorem reduced_step {M Q R : Subgroup G} [Qsub : Group.IsSolvable Q]
    [R.Normal] [Group.IsSolvable R] (hN : normalizer (Q : Set G) ⊔ M = ⊤)
    (v : T → G) (hv : ∀ t, v t ∈ M)
    (gen : ∀ L : Subgroup G, R ≤ L →
      (∀ t, ∀ q ∈ Q, v t * q * (v t)⁻¹ ∈ L) → M ≤ L)
    (ih : reduced (normalizer (Q : Set G)) T) : reduced G T := by
  let N := normalizer (Q : Set G)
  obtain ⟨S,z,hS,hs⟩ := ih
  let W := Q.subgroupOf N
  let B := (S ⊔ W).map N.subtype
  have hW : Group.IsSolvable W := solvable_subgroupOf Q N
  have hWn : W.Normal := Subgroup.normal_in_normalizer
  have hSW := solvable_sup_normal S W
  have hB : Group.IsSolvable B := by
    let e := (S ⊔ W : Subgroup N).equivMapOfInjective N.subtype N.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨B ⊔ R,fun t => v t * (z t : G),solvable_sup_normal B R,?_⟩
  intro L hle hz
  have hBL := (sup_le_iff.mp hle).1
  have hQL : Q ≤ L := by
    have hW' : W.map N.subtype = Q := by
      rw [show W = Q.subgroupOf N from rfl, Subgroup.subgroupOf_map_subtype,
        inf_of_le_left Subgroup.le_normalizer]
    rw [← hW']
    exact (Subgroup.map_mono le_sup_right).trans hBL
  have hML : M ≤ L := by
    apply gen L (sup_le_iff.mp hle).2
    intro t q hq
    have hin : ((z t : G)⁻¹) ∈ normalizer (Q : Set G) := N.inv_mem (z t).2
    have hq' := hQL ((Subgroup.mem_normalizer_iff.mp hin q).mp hq)
    have hh := L.mul_mem (L.mul_mem (hz t) hq') (L.inv_mem (hz t))
    change v t * (z t : G) * ((z t : G)⁻¹ * q * ((z t : G)⁻¹)⁻¹) *
      (v t * (z t : G))⁻¹ ∈ L at hh
    convert hh using 1
    group
  have hNL : N ≤ L := by
    have hSL : S ≤ L.subgroupOf N := fun x hx =>
      hBL ⟨x,Subgroup.mem_sup_left hx,rfl⟩
    have hzL (t : T) : z t ∈ L.subgroupOf N := by
      change (z t : G) ∈ L
      simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (hML (hv t))) (hz t)
    have htop := hs _ hSL hzL
    intro x hx
    have : (⟨x,hx⟩ : N) ∈ L.subgroupOf N := by rw [htop]; trivial
    exact this
  exact top_le_iff.mp (hN ▸ sup_le hNL hML)

theorem local_reduced (T : Type) [Group T] :
    ∀ n : ℕ, ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      detected G T → reduced G T := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hn hdet
    by_cases hs : Group.IsSolvable G
    · exact ⟨⊤,fun _ => 1,inferInstance,fun L hl _ => top_le_iff.mp hl⟩
    have hns : ¬ Group.IsSolvable (⊤ : Subgroup G) := by
      intro h
      exact hs (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
        (fun x => ⟨⟨x,trivial⟩,rfl⟩))
    obtain ⟨M,hM⟩ := exists_minimal_of_wellFoundedLT
      (fun H : Subgroup G => H.Normal ∧ ¬ Group.IsSolvable H) ⟨⊤,inferInstance,hns⟩
    let _ : M.Normal := hM.1.1
    obtain ⟨R,hR⟩ := exists_maximal_of_wellFoundedGT
      (fun H : Subgroup G => H.Normal ∧ H ≤ M ∧ Group.IsSolvable H)
      ⟨⊥,inferInstance,bot_le,inferInstance⟩
    have hRn : R.Normal := hR.1.1
    have hRs : Group.IsSolvable R := hR.1.2.2
    have hRM : R < M := lt_of_le_of_ne hR.1.2.1 (by
      intro he
      exact hM.1.2 (he ▸ hRs))
    have large (U : Subgroup G) [U.Normal] (hu : U ≤ M) (hR' : ¬ U ≤ R) : U = M := by
      by_cases hsol : Group.IsSolvable U
      · have hle : R ⊔ U ≤ R := hR.2
          ⟨inferInstance,sup_le hRM.le hu,solvable_sup_normal R U⟩ le_sup_left
        exact (hR' (le_sup_right.trans hle)).elim
      exact le_antisymm hu (hM.2 ⟨inferInstance,hsol⟩ hu)
    obtain ⟨x,hx,hxr⟩ := SetLike.exists_of_lt hRM
    obtain ⟨f,hf⟩ := hdet x (fun he => hxr (he.symm ▸ R.one_mem))
    have hker : M ⊓ f.ker ≤ R := by
      by_contra h
      have he := large (M ⊓ f.ker) inf_le_left h
      exact hf (MonoidHom.mem_ker.mp ((show M ≤ f.ker from he.ge.trans inf_le_right) hx))
    have hsm : smooth (Nat.card M) M := fun _ _ h => Nat.le_of_dvd Nat.card_pos h
    obtain ⟨y,⟨p,hp,_,hy⟩,_,hyr⟩ := menu_source hsm (fun p => default) R hRM
    let _ : Fact p.Prime := ⟨hp⟩
    let P : Sylow p M := default
    let Q := (P : Subgroup M).map M.subtype
    let N := normalizer (Q : Set G)
    have hQ : Q ≤ M := Subgroup.map_subtype_le _
    have hQ' : ¬ Q ≤ R := fun h => hyr (h hy)
    let _ : Group.IsNilpotent Q := (P.isPGroup'.map M.subtype).isNilpotent
    have hc : normalClosure (Q : Set G) = M :=
      large _ (Subgroup.normalClosure_le_normal hQ) (fun h => hQ' (le_normalClosure.trans h))
    have hnM : N ⊔ M = ⊤ := Sylow.normalizer_sup_eq_top P
    have hnlt : N ≠ ⊤ := by
      intro he
      have : Q.Normal := Subgroup.normalizer_eq_top_iff.mp he
      have heq := large Q hQ hQ'
      exact hM.1.2 (heq ▸ (inferInstance : Group.IsSolvable Q))
    have hncard : Nat.card N < n := by
      rw [← hn, ← N.index_mul_card]
      exact lt_mul_of_one_lt_left Nat.card_pos (Subgroup.one_lt_index_of_ne_top hnlt)
    have hdN : detected N T := by
      intro a ha
      obtain ⟨ψ,hψ⟩ := hdet a (fun h => ha (Subtype.ext h))
      exact ⟨ψ.comp N.subtype,hψ⟩
    obtain ⟨v,hv,hgen⟩ := choose_conjugators f hker hQ hnM hc
    exact reduced_step hnM v hv hgen (ih _ hncard N rfl hdN)

end OMA.Lane
end

/- The nilpotent seed lemma for solvable groups with bounded orbits -/

namespace OMA.Lane

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.lean (via repo)
def SeedBound : Prop :=
  ∀ C : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
      (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
      ∃ k : ℕ, (k : ℝ) ≤ B * Real.sqrt n ∧
        ∀ S : Subgroup D, ∃ (A : Subgroup D) (x : Fin k → D),
          Group.IsNilpotent A ∧ A ⊔ Subgroup.closure (Set.range x) = S

end OMA.Lane

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H1.lean (via repo)
-- Theorem 7 for solvable subgroups with bounded orbits, with the target restated locally.
namespace Erdos1162H1Proof

open scoped BigOperators
open Finset Subgroup

/- Section 1: Elementary Finite Group Helpers -/

lemma orderOf_eq_prime_pow_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨n, hn⟩ := hP g
  have hdvd : orderOf g ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

lemma exists_finset_sup_closure_eq_top {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ X : Finset G, X.card ≤ Nat.log 2 H.index ∧ H ⊔ Subgroup.closure (X : Set G) = ⊤ := by
  classical
  suffices ∀ m : ℕ, ∀ K : Subgroup G, K.index = m →
      ∃ X : Finset G, X.card ≤ Nat.log 2 m ∧ K ⊔ Subgroup.closure (X : Set G) = ⊤ by
    exact this H.index H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hKm
    by_cases htop : K = ⊤
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      simp [htop]
    · have hne : ∃ g : G, g ∉ K := by
        by_contra hall
        push Not at hall
        apply htop
        ext g
        simp [hall g]
      obtain ⟨g, hg⟩ := hne
      let K' : Subgroup G := K ⊔ Subgroup.closure {g}
      have hle : K ≤ K' := le_sup_left
      have hlt : K < K' := lt_of_le_of_ne hle (fun heq => by
        have hmem : g ∈ K' := Subgroup.mem_sup_right (subset_closure (Set.mem_singleton g))
        exact hg (heq ▸ hmem))
      have hcard_lt : Nat.card K < Nat.card K' := by
        have hsub : (K : Set G) ⊂ (K' : Set G) := hlt
        change Nat.card (K : Set G) < Nat.card (K' : Set G)
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hle
      have hposK : 0 < Nat.card K := Nat.card_pos
      have h2le : 2 * Nat.card K ≤ Nat.card K' := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hqlt
          have hq1 : q = 0 ∨ q = 1 := by omega
          rcases hq1 with rfl | rfl
          · simp at hq; omega
          · simp at hq; omega
        nlinarith
      have hmul1 : K.index * Nat.card K = Nat.card G := K.index_mul_card
      have hmul2 : K'.index * Nat.card K' = Nat.card G := K'.index_mul_card
      have hidx_pos : 0 < K'.index := by
        have hposG : 0 < Nat.card G := Nat.card_pos
        by_contra h0
        have h0' : K'.index = 0 := by omega
        rw [h0', zero_mul] at hmul2
        omega
      have h2idx : 2 * K'.index ≤ K.index := by nlinarith
      have hlt_idx : K'.index < m := by omega
      obtain ⟨X', hX'card, hX'eq⟩ := ih K'.index hlt_idx K' rfl
      refine ⟨insert g X', ?_, ?_⟩
      · have hlog : Nat.log 2 K'.index + 1 ≤ Nat.log 2 m := by
          have hle2 : 2 * K'.index ≤ m := by omega
          calc Nat.log 2 K'.index + 1 = Nat.log 2 (K'.index * 2) := by
                rw [Nat.log_mul_base (by norm_num) (by omega)]
            _ = Nat.log 2 (2 * K'.index) := by rw [mul_comm]
            _ ≤ Nat.log 2 m := Nat.log_mono_right hle2
        exact (Finset.card_insert_le g X').trans (by omega)
      · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
        exact hX'eq

lemma isNilpotent_sup_of_commute {G : Type*} [Group G] (A B : Subgroup G)
    [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  let f : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2)
        (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun p q => by
        ext
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc p.1.1 * q.1.1 * (p.2.1 * q.2.1)
            = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hcomm q.1.1 q.1.2 p.2.1 p.2.2]
          _ = p.1.1 * p.2.1 * (q.1.1 * q.2.1) := by group }
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hle : (⊤ : Subgroup (A ⊔ B : Subgroup G)) ≤ f.range := by
      have hmap : (A ⊔ B : Subgroup G) ≤ f.range.map (A ⊔ B).subtype := by
        refine sup_le ?_ ?_
        · intro a ha
          refine ⟨⟨a, Subgroup.mem_sup_left ha⟩, ⟨(⟨a, ha⟩, 1), ?_⟩, rfl⟩
          ext; simp [f]
        · intro b hb
          refine ⟨⟨b, Subgroup.mem_sup_right hb⟩, ⟨(1, ⟨b, hb⟩), ?_⟩, rfl⟩
          ext; simp [f]
      intro x _
      have hx := hmap x.2
      rw [Subgroup.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact (Subtype.ext hyx) ▸ hy
    exact top_unique hle
  have : Group.IsNilpotent (A × B) := Group.isNilpotent_prod
  exact Group.nilpotent_of_surjective f hsurj

lemma commute_of_coprime_order_nilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {a b : G} (hcop : Nat.Coprime (orderOf a) (orderOf b)) :
    a * b = b * a := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp ‹_›
  have hcomm_prod : e.symm a * e.symm b = e.symm b * e.symm a := by
    funext q Q
    have hqprime : Nat.Prime (q : ℕ) := Nat.prime_of_mem_primeFactors q.2
    let proj : G →* (Q : Subgroup G) :=
      (Pi.evalMonoidHom _ Q).comp ((Pi.evalMonoidHom _ q).comp e.symm.toMonoidHom)
    have ha_dvd : orderOf (proj a) ∣ orderOf a := orderOf_map_dvd proj a
    have hb_dvd : orderOf (proj b) ∣ orderOf b := orderOf_map_dvd proj b
    have hcop_q : Nat.Coprime (orderOf (proj a)) (orderOf (proj b)) :=
      (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
    obtain ⟨ka, hka⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj a)
    obtain ⟨kb, hkb⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj b)
    have hcases : ka = 0 ∨ kb = 0 := by
      by_contra hboth
      push Not at hboth
      have hpa : (q : ℕ) ∣ orderOf (proj a) := by
        rw [hka]; exact dvd_pow_self _ hboth.1
      have hpb : (q : ℕ) ∣ orderOf (proj b) := by
        rw [hkb]; exact dvd_pow_self _ hboth.2
      have hdvd1 : (q : ℕ) ∣ 1 := by
        rw [← hcop_q.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
      exact hqprime.not_dvd_one hdvd1
    change proj a * proj b = proj b * proj a
    rcases hcases with h0 | h0
    · rw [h0, pow_zero] at hka
      have h1 : proj a = 1 := orderOf_eq_one_iff.mp hka
      simp [h1]
    · rw [h0, pow_zero] at hkb
      have h1 : proj b = 1 := orderOf_eq_one_iff.mp hkb
      simp [h1]
  calc a * b = e (e.symm a * e.symm b) := by simp
    _ = e (e.symm b * e.symm a) := by rw [hcomm_prod]
    _ = b * a := by simp

lemma derivedSeries_eq_bot_of_card_le {G : Type*} [Group G] [Finite G] [hS : Group.IsSolvable G]
    {M : ℕ} (hM : Nat.card G ≤ M) : derivedSeries G M = ⊥ := by
  have hstep : ∀ k : ℕ, derivedSeries G k ≠ ⊥ →
      Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    intro k hk
    have hle : derivedSeries G (k + 1) ≤ derivedSeries G k :=
      derivedSeries_antitone (G := G) (Nat.le_succ k)
    have hlt : derivedSeries G (k + 1) < derivedSeries G k := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hconst : ∀ j : ℕ, derivedSeries G (k + j) = derivedSeries G k := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, ih,
            ← derivedSeries_succ, heq]
      obtain ⟨m, hm⟩ := hS
      have hbot : derivedSeries G (k + m) = ⊥ := by
        have hle2 : derivedSeries G (k + m) ≤ derivedSeries G m :=
          derivedSeries_antitone (G := G) (by omega)
        rw [hm] at hle2
        exact le_bot_iff.mp hle2
      rw [hconst m] at hbot
      exact hk hbot
    have hsub : (derivedSeries G (k + 1) : Set G) ⊂ (derivedSeries G k : Set G) := hlt
    change Nat.card (derivedSeries G (k + 1) : Set G) < Nat.card (derivedSeries G k : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hdec : ∀ k : ℕ, derivedSeries G k = ⊥ ∨ Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
    intro k
    induction k with
    | zero =>
      right
      simp [derivedSeries_zero]
    | succ k ih =>
      rcases ih with hbot | hle
      · left
        have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
          derivedSeries_antitone (G := G) (Nat.le_succ k)
        rw [hbot] at h2
        exact le_bot_iff.mp h2
      · by_cases hbot : derivedSeries G k = ⊥
        · left
          have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
            derivedSeries_antitone (G := G) (Nat.le_succ k)
          rw [hbot] at h2
          exact le_bot_iff.mp h2
        · right
          have hlt := hstep k hbot
          omega
  rcases hdec M with hbot | hle
  · exact hbot
  · have hpos : 0 < Nat.card (derivedSeries G M) := Nat.card_pos
    omega

/- Section 2: Elementary Abelian `p`-Group as `ZMod p`-Vector Space and Coprime Action -/

section ZModModule

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def zmodModuleOfExp {V : Type*} [AddCommGroup V] (hexp : ∀ v : V, p • v = 0) :
    Module (ZMod p) V :=
  { smul := fun a v => a.val • v
    one_smul := fun v => by
      change (1 : ZMod p).val • v = v
      haveI : NeZero p := ⟨hp.out.ne_zero⟩
      rw [ZMod.val_one, one_smul]
    mul_smul := fun a b v => by
      change (a * b).val • v = a.val • (b.val • v)
      rw [← mul_smul, ZMod.val_mul]
      have hdiv : a.val * b.val = p * ((a.val * b.val) / p) + (a.val * b.val) % p :=
        (Nat.div_add_mod _ _).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_comm p, mul_nsmul, hexp, zero_add]
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a v w => nsmul_add v w a.val
    add_smul := fun a b v => by
      change (a + b).val • v = a.val • v + b.val • v
      rw [← add_nsmul, ZMod.val_add]
      have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
        (Nat.div_add_mod _ _).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_comm p, mul_nsmul, hexp, zero_add]
    zero_smul := fun v => by
      change (0 : ZMod p).val • v = 0
      simp }

def linearMapOfAddMonoidHom {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W]
    (hsmulV : ∀ (a : ZMod p) (v : V), a • v = a.val • v)
    (hsmulW : ∀ (a : ZMod p) (w : W), a • w = a.val • w)
    (f : V →+ W) : V →ₗ[ZMod p] W :=
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a v => by
      rw [RingHom.id_apply, hsmulV, hsmulW]
      exact map_nsmul f a.val v }

lemma zmod_cast_ne_zero_of_coprime {m : ℕ} (hcop : Nat.Coprime p m) : (m : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
  have hd1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  exact hp.out.not_dvd_one hd1

/-- Coprime action 1-cocycle lifting: `C_P(K) · V = P` when `V ⊲ H` is elementary abelian
of exponent `p`, `V ≤ P`, `K` is a `p'`-subgroup, and `[K, P] ≤ V`. -/
lemma coprime_lift_centralizer {H : Type*} [Group H] [Finite H]
    (V P K : Subgroup H) [hVn : V.Normal]
    (hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVexp : ∀ a ∈ V, a ^ p = 1)
    (hKcop : Nat.Coprime p (Nat.card K))
    (hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V)
    (x : H) (hx : x ∈ P) :
    ∃ w ∈ V, ∀ k ∈ K, k * (x * w) * k⁻¹ = x * w := by
  classical
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExp hexpAdd
  have hsmul : ∀ (a : ZMod p) (v : Additive V), a • v = a.val • v := fun _ _ => rfl
  letI : Fintype K := Fintype.ofFinite K
  let conjV : K → (Additive V →ₗ[ZMod p] Additive V) := fun k =>
    linearMapOfAddMonoidHom hsmul hsmul
      { toFun := fun v => Additive.ofMul ⟨k.1 * (Additive.toMul v).1 * k.1⁻¹,
          hVn.conj_mem _ (Additive.toMul v).2 k.1⟩
        map_zero' := by
          change Additive.ofMul (⟨k.1 * 1 * k.1⁻¹, _⟩ : V) = Additive.ofMul 1
          congr 1; ext; simp
        map_add' := fun u v => by
          change Additive.ofMul (⟨k.1 * ((Additive.toMul u).1 * (Additive.toMul v).1) * k.1⁻¹, _⟩ : V) =
            Additive.ofMul (⟨k.1 * (Additive.toMul u).1 * k.1⁻¹ * (k.1 * (Additive.toMul v).1 * k.1⁻¹), _⟩ : V)
          congr 1; ext; group }
  let f : K → Additive V := fun k => Additive.ofMul ⟨x⁻¹ * (k.1 * x * k.1⁻¹), hKP k.1 k.2 x hx⟩
  have hcocycle : ∀ k₁ k₂ : K, f (k₁ * k₂) = f k₁ + conjV k₁ (f k₂) := by
    intro k₁ k₂
    change Additive.ofMul (⟨x⁻¹ * (k₁.1 * k₂.1 * x * (k₁.1 * k₂.1)⁻¹), _⟩ : V) =
      Additive.ofMul (⟨x⁻¹ * (k₁.1 * x * k₁.1⁻¹) * (k₁.1 * (x⁻¹ * (k₂.1 * x * k₂.1⁻¹)) * k₁.1⁻¹), _⟩ : V)
    congr 1; ext; group
  let s : Additive V := ∑ k : K, f k
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hKcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let wAdd : Additive V := c • s
  have hshift : ∀ k₁ : K, conjV k₁ wAdd + f k₁ = wAdd := by
    intro k₁
    have hsum : conjV k₁ s = ∑ k₂ : K, conjV k₁ (f k₂) := map_sum (conjV k₁) f Finset.univ
    have hreidx : (∑ k₂ : K, f (k₁ * k₂)) = s :=
      Fintype.sum_equiv (Equiv.mulLeft k₁) _ _ (fun _ => rfl)
    have hadd_sum : ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) =
        (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hsum,
        Nat.card_eq_fintype_card]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    have hrel : s = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      calc s = ∑ k₂ : K, f (k₁ * k₂) := hreidx.symm
        _ = ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) :=
            Finset.sum_congr rfl (fun k₂ _ => hcocycle k₁ k₂)
        _ = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := hadd_sum
    calc conjV k₁ wAdd + f k₁
        = c • conjV k₁ s + (c * (Nat.card K : ZMod p)) • f k₁ := by
          have hc1 : c * (Nat.card K : ZMod p) = 1 := inv_mul_cancel₀ hc_ne
          rw [hc1, one_smul]
          exact congrArg (· + f k₁) (map_smul (conjV k₁) c s)
      _ = c • conjV k₁ s + c • ((Nat.card K : ZMod p) • f k₁) := by rw [mul_smul]
      _ = c • ((Nat.card K : ZMod p) • f k₁ + conjV k₁ s) := by rw [smul_add, add_comm]
      _ = c • s := by rw [← hrel]
      _ = wAdd := rfl
  let w : V := Additive.toMul wAdd
  refine ⟨w.1, w.2, fun k hk => ?_⟩
  have h1 := hshift ⟨k, hk⟩
  have h2 : (k * w.1 * k⁻¹) * (x⁻¹ * (k * x * k⁻¹)) = w.1 := by
    have h3 := congrArg (fun z : Additive V => (Additive.toMul z).1) h1
    simpa [conjV, linearMapOfAddMonoidHom, f, w] using h3
  have h4 : (x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹) = w.1 := by
    rw [hVcomm _ (hKP k hk x hx) _ (hVn.conj_mem _ w.2 k), h2]
  calc k * (x * w.1) * k⁻¹
      = x * ((x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹)) := by group
    _ = x * w.1 := by rw [h4]

end ZModModule

/- Section 3: Self-Contained `𝔽_p[K]`-Module Theory (Maschke, Schur, Iterative Kernel Descent) -/

section RepTheory

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

structure LinAction (p : ℕ) (G V : Type*) [Group G] [AddCommGroup V] [Module (ZMod p) V] where
  act : G → (V →ₗ[ZMod p] V)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ g₁ g₂ : G, act (g₁ * g₂) = (act g₁).comp (act g₂)

namespace LinAction

variable (ρ : LinAction p G V)

lemma act_mul_apply (g₁ g₂ : G) (v : V) : ρ.act (g₁ * g₂) v = ρ.act g₁ (ρ.act g₂ v) := by
  rw [ρ.act_mul]; rfl

lemma act_inv_act (g : G) (v : V) : ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← ρ.act_mul_apply, inv_mul_cancel, ρ.act_one]; rfl

lemma act_act_inv (g : G) (v : V) : ρ.act g (ρ.act g⁻¹ v) = v := by
  rw [← ρ.act_mul_apply, mul_inv_cancel, ρ.act_one]; rfl

def IsInv (K : Subgroup G) (U : Submodule (ZMod p) V) : Prop :=
  ∀ k ∈ K, ∀ v ∈ U, ρ.act k v ∈ U

def IsIrred (K : Subgroup G) (W : Submodule (ZMod p) V) : Prop :=
  W ≠ ⊥ ∧ ρ.IsInv K W ∧ ∀ U ≤ W, ρ.IsInv K U → U = ⊥ ∨ U = W

def fixedSubspace (K : Subgroup G) : Submodule (ZMod p) V where
  carrier := {v : V | ∀ k ∈ K, ρ.act k v = v}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero _
  smul_mem' := fun c {a} ha k hk => by rw [map_smul, ha k hk]

lemma isInv_fixedSubspace (K : Subgroup G) : ρ.IsInv K (ρ.fixedSubspace K) := by
  intro k hk v hv k' hk'
  rw [hv k hk, hv k' hk']

lemma isInv_top (K : Subgroup G) : ρ.IsInv K ⊤ := fun _ _ _ _ => trivial

lemma isInv_bot (K : Subgroup G) : ρ.IsInv K ⊥ := by
  intro k _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

lemma isInv_inf {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊓ W) :=
  fun k hk v hv => ⟨hU k hk v hv.1, hW k hk v hv.2⟩

lemma isInv_sup {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊔ W) := by
  intro k hk v hv
  rw [Submodule.mem_sup] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  rw [map_add]
  exact Submodule.add_mem_sup (hU k hk u hu) (hW k hk w hw)

lemma isInv_iSup {ι : Type*} {K : Subgroup G} {U : ι → Submodule (ZMod p) V}
    (hU : ∀ i, ρ.IsInv K (U i)) : ρ.IsInv K (⨆ i, U i) := by
  intro k hk v hv
  induction hv using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hU i k hk x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

def actionKer (K : Subgroup G) (W : Submodule (ZMod p) V) : Subgroup G where
  carrier := {k : G | k ∈ K ∧ ∀ w ∈ W, ρ.act k w = w}
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, fun w hw => by
    rw [ρ.act_mul_apply, hb.2 w hw, ha.2 w hw]⟩
  one_mem' := ⟨K.one_mem, fun w _ => by rw [ρ.act_one]; rfl⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, fun w hw => by
    calc ρ.act a⁻¹ w = ρ.act a⁻¹ (ρ.act a w) := by rw [ha.2 w hw]
      _ = w := ρ.act_inv_act a w⟩

lemma actionKer_le (K : Subgroup G) (W : Submodule (ZMod p) V) : ρ.actionKer K W ≤ K :=
  fun _ h => h.1

def IsEquiv (K : Subgroup G) (W₁ W₂ : Submodule (ZMod p) V) : Prop :=
  ∃ e : W₁ ≃ₗ[ZMod p] W₂, ∀ k ∈ K, ∀ (w₁ w₁' : W₁), w₁'.1 = ρ.act k w₁.1 →
    (e w₁' : V) = ρ.act k (e w₁).1

lemma isEquiv_refl {K : Subgroup G} {W : Submodule (ZMod p) V} : ρ.IsEquiv K W W :=
  ⟨LinearEquiv.refl (ZMod p) W, fun _ _ _ _ h => h⟩

lemma isEquiv_symm {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (h : ρ.IsEquiv K W₁ W₂) : ρ.IsEquiv K W₂ W₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun k hk w₂ w₂' hw => ?_⟩
  let u : W₁ := e.symm w₂
  let u' : W₁ := ⟨ρ.act k u.1, hW₁ k hk u.1 u.2⟩
  have heu' : (e u' : V) = w₂'.1 := by
    rw [he k hk u u' rfl, hw]
    simp [u]
  have heq : e u' = w₂' := Subtype.ext heu'
  have : e.symm w₂' = u' := by rw [← heq, LinearEquiv.symm_apply_apply]
  rw [this]

lemma isEquiv_trans {K : Subgroup G} {W₁ W₂ W₃ : Submodule (ZMod p) V}
    (hW₂ : ρ.IsInv K W₂) (h12 : ρ.IsEquiv K W₁ W₂) (h23 : ρ.IsEquiv K W₂ W₃) :
    ρ.IsEquiv K W₁ W₃ := by
  obtain ⟨e₁, he₁⟩ := h12
  obtain ⟨e₂, he₂⟩ := h23
  refine ⟨e₁.trans e₂, fun k hk w₁ w₁' hw => ?_⟩
  have hmid : (e₁ w₁' : V) = ρ.act k (e₁ w₁).1 := he₁ k hk w₁ w₁' hw
  exact he₂ k hk (e₁ w₁) (e₁ w₁') hmid

lemma actionKer_eq_of_isEquiv {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (heq : ρ.IsEquiv K W₁ W₂) :
    ρ.actionKer K W₁ = ρ.actionKer K W₂ := by
  obtain ⟨e, he⟩ := heq
  ext k
  simp only [actionKer, Subgroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₂ hw₂ => ?_⟩
    let w₁ : W₁ := e.symm ⟨w₂, hw₂⟩
    have hfix : ρ.act k w₁.1 = w₁.1 := hact w₁.1 w₁.2
    have h1 := he k hk w₁ w₁ hfix.symm
    have hew : (e w₁ : V) = w₂ := by simp [w₁]
    rw [hew] at h1
    exact h1.symm
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₁ hw₁ => ?_⟩
    let u : W₁ := ⟨w₁, hw₁⟩
    let u' : W₁ := ⟨ρ.act k w₁, hW₁ k hk w₁ hw₁⟩
    have h1 := he k hk u u' rfl
    have h2 : ρ.act k (e u).1 = (e u).1 := hact (e u).1 (e u).2
    have h3 : e u' = e u := Subtype.ext (h1.trans h2)
    have h4 : u' = u := e.injective h3
    exact congrArg Subtype.val h4

/-- Maschke's theorem for `K`-invariant subspaces when `p ∤ |K|`. -/
lemma maschke {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {U W : Submodule (ZMod p) V} (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) (hUW : U ≤ W) :
    ∃ U' ≤ W, ρ.IsInv K U' ∧ U ⊔ U' = W ∧ U ⊓ U' = ⊥ := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let U0 : Submodule (ZMod p) W := U.comap W.subtype
  obtain ⟨Q0, hQ0⟩ := Submodule.exists_isCompl U0
  let projW : W →ₗ[ZMod p] W := U0.subtype.comp (Submodule.linearProjOfIsCompl U0 Q0 hQ0)
  have hproj_mem : ∀ w : W, (projW w : V) ∈ U := fun w =>
    (Submodule.linearProjOfIsCompl U0 Q0 hQ0 w).2
  have hproj_id : ∀ u : W, (u : V) ∈ U → projW u = u := by
    intro u hu
    change (U0.subtype (Submodule.linearProjOfIsCompl U0 Q0 hQ0 u)) = u
    have hu0 : u ∈ U0 := hu
    have h1 : Submodule.linearProjOfIsCompl U0 Q0 hQ0 u = ⟨u, hu0⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hQ0 ⟨u, hu0⟩
    rw [h1]; rfl
  let actW : K → (W →ₗ[ZMod p] W) := fun k =>
    { toFun := fun w => ⟨ρ.act k.1 w.1, hW k.1 k.2 w.1 w.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
  have hactW_mul : ∀ k₁ k₂ : K, ∀ w : W, actW (k₁ * k₂) w = actW k₁ (actW k₂ w) :=
    fun k₁ k₂ w => Subtype.ext (ρ.act_mul_apply k₁.1 k₂.1 w.1)
  have hactW_inv : ∀ k : K, ∀ w : W, actW k (actW k⁻¹ w) = w :=
    fun k w => Subtype.ext (ρ.act_act_inv k.1 w.1)
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let avg : W →ₗ[ZMod p] W := c • ∑ k : K, (actW k).comp (projW.comp (actW k⁻¹))
  have havg_apply : ∀ w : W, avg w = c • ∑ k : K, actW k (projW (actW k⁻¹ w)) := fun w => by
    simp [avg]
  have havg_mem : ∀ w : W, (avg w : V) ∈ U := by
    intro w
    rw [havg_apply, Submodule.coe_smul_of_tower]
    refine U.smul_mem c ?_
    rw [AddSubmonoidClass.coe_finset_sum]
    exact U.sum_mem (fun k _ => hU k.1 k.2 _ (hproj_mem _))
  have havg_id : ∀ u : W, (u : V) ∈ U → avg u = u := by
    intro u hu
    have hterm : ∀ k : K, actW k (projW (actW k⁻¹ u)) = u := by
      intro k
      have h1 : (actW k⁻¹ u : V) ∈ U := hU k⁻¹.1 k⁻¹.2 u.1 hu
      rw [hproj_id _ h1, hactW_inv]
    rw [havg_apply]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have havg_equiv : ∀ k₀ : K, ∀ w : W, avg (actW k₀ w) = actW k₀ (avg w) := by
    intro k₀ w
    rw [havg_apply, havg_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k₀⁻¹) _ _ (fun k => ?_)
    change actW k (projW (actW k⁻¹ (actW k₀ w))) =
      actW k₀ (actW (k₀⁻¹ * k) (projW (actW (k₀⁻¹ * k)⁻¹ w)))
    rw [← hactW_mul, ← hactW_mul, mul_inv_cancel_left]
    congr 2
    rw [mul_inv_rev, inv_inv]
  let U' : Submodule (ZMod p) V := (LinearMap.ker avg).map W.subtype
  refine ⟨U', ?_, ?_, ?_, ?_⟩
  · rintro v ⟨w, -, rfl⟩
    exact w.2
  · intro k hk v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨actW ⟨k, hk⟩ w, ?_, rfl⟩
    change avg (actW ⟨k, hk⟩ w) = 0
    have hw0 : avg w = 0 := hw
    rw [havg_equiv ⟨k, hk⟩ w, hw0, map_zero]
  · refine le_antisymm (sup_le hUW (by rintro v ⟨w, -, rfl⟩; exact w.2)) ?_
    intro v hv
    let w : W := ⟨v, hv⟩
    have h1 : (avg w : V) ∈ U := havg_mem w
    have h2 : (w - avg w : V) ∈ U' := by
      refine ⟨w - avg w, ?_, rfl⟩
      change avg (w - avg w) = 0
      rw [map_sub, havg_id (avg w) (havg_mem w), sub_self]
    have hsum : (avg w : V) + (w - avg w : V) = v := by simp [w]
    rw [← hsum]
    exact Submodule.add_mem_sup h1 h2
  · rw [eq_bot_iff]
    intro v ⟨hvU, hvU'⟩
    rcases hvU' with ⟨w, hw, rfl⟩
    have hw0 : avg w = 0 := hw
    have hid := havg_id w hvU
    rw [hw0] at hid
    exact Submodule.mem_bot (ZMod p) |>.mpr (congrArg Subtype.val hid.symm)

/-- Every `K`-invariant subspace decomposes as an independent finite direct sum of irreducibles. -/
lemma exists_irred_decomp {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    (W : Submodule (ZMod p) V) (hW : ρ.IsInv K W) :
    ∃ (m : ℕ) (U : Fin m → Submodule (ZMod p) V),
      (∀ i, ρ.IsIrred K (U i)) ∧ (⨆ i, U i) = W ∧ iSupIndep U := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  suffices ∀ d : ℕ, ∀ W : Submodule (ZMod p) V, ρ.IsInv K W → Module.finrank (ZMod p) W = d →
      ∃ (m : ℕ) (U : Fin m → Submodule (ZMod p) V),
        (∀ i, ρ.IsIrred K (U i)) ∧ (⨆ i, U i) = W ∧ iSupIndep U by
    exact this (Module.finrank (ZMod p) W) W hW rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hW hd
    by_cases hbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
      · simp [hbot]
      · rw [iSupIndep_def]; intro i; exact i.elim0
    · by_cases hirr : ρ.IsIrred K W
      · refine ⟨1, fun _ => W, fun _ => hirr, ?_, ?_⟩
        · simp
        · rw [iSupIndep_def]; intro i
          have h0 : (⨆ j ≠ i, (fun _ : Fin 1 => W) j) = ⊥ := by
            rw [eq_bot_iff]
            exact iSup_le fun j => iSup_le fun hji => (hji (Subsingleton.elim j i)).elim
          rw [h0]; exact disjoint_bot_right
      · have hprop : ∃ U₀ ≤ W, ρ.IsInv K U₀ ∧ U₀ ≠ ⊥ ∧ U₀ ≠ W := by
          unfold IsIrred at hirr
          push Not at hirr
          obtain ⟨U₀, hle, hinv, h1, h2⟩ := hirr hbot hW
          exact ⟨U₀, hle, hinv, h1, h2⟩
        obtain ⟨U₀, hU₀W, hU₀inv, hU₀ne, hU₀neW⟩ := hprop
        obtain ⟨U₁, hU₁W, hU₁inv, hsup, hinf⟩ := ρ.maschke hcop hU₀inv hW hU₀W
        have hpos0 : 0 < Module.finrank (ZMod p) U₀ := by
          by_contra h0
          have h0' : Module.finrank (ZMod p) U₀ = 0 := by omega
          exact hU₀ne (Submodule.finrank_eq_zero.mp h0')
        have hpos1 : 0 < Module.finrank (ZMod p) U₁ := by
          by_contra h0
          have h0' : Module.finrank (ZMod p) U₁ = 0 := by omega
          have hU₁bot : U₁ = ⊥ := Submodule.finrank_eq_zero.mp h0'
          rw [hU₁bot, sup_bot_eq] at hsup
          exact hU₀neW hsup
        have hsum_dim : Module.finrank (ZMod p) U₀ + Module.finrank (ZMod p) U₁ = d := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₀ U₁
          rw [hsup, hinf, finrank_bot, add_zero, hd] at h1
          exact h1.symm
        obtain ⟨m₀, A, hAirr, hAsup, hAind⟩ := ih _ (by omega) U₀ hU₀inv rfl
        obtain ⟨m₁, B, hBirr, hBsup, hBind⟩ := ih _ (by omega) U₁ hU₁inv rfl
        let U : Fin (m₀ + m₁) → Submodule (ZMod p) V := Fin.append A B
        refine ⟨m₀ + m₁, U, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [U] using hAirr j
          · simpa [U] using hBirr j
        · have hUeq : (⨆ i, U i) = (⨆ j, A j) ⊔ (⨆ j, B j) := by
            apply le_antisymm
            · refine iSup_le (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)
              · rw [show U (Fin.castAdd m₁ j) = A j from Fin.append_left A B j]
                exact (le_iSup A j).trans le_sup_left
              · rw [show U (Fin.natAdd m₀ j) = B j from Fin.append_right A B j]
                exact (le_iSup B j).trans le_sup_right
            · refine sup_le (iSup_le fun j => ?_) (iSup_le fun j => ?_)
              · exact le_iSup_of_le (Fin.castAdd m₁ j) (by simp [U])
              · exact le_iSup_of_le (Fin.natAdd m₀ j) (by simp [U])
          rw [hUeq, hAsup, hBsup, hsup]
        · rw [iSupIndep_def]
          intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [U, Fin.append_left]
            have hle_rest : (⨆ k ≠ Fin.castAdd m₁ j, U k) ≤ (⨆ k ≠ j, A k) ⊔ U₁ := by
              refine iSup_le fun k => ?_
              refine Fin.addCases (fun a => ?_) (fun b => ?_) k
              · refine iSup_le fun hk => ?_
                have haj : a ≠ j := fun h => hk (by rw [h])
                have h1 : U (Fin.castAdd m₁ a) = A a := Fin.append_left A B a
                rw [h1]
                have h2 : A a ≤ ⨆ k ≠ j, A k := le_iSup_of_le a (le_iSup_of_le haj le_rfl)
                exact h2.trans le_sup_left
              · refine iSup_le fun _ => ?_
                have h1 : U (Fin.natAdd m₀ b) = B b := Fin.append_right A B b
                rw [h1, ← hBsup]
                exact (le_iSup B b).trans le_sup_right
            have hdisj : Disjoint (A j) ((⨆ k ≠ j, A k) ⊔ U₁) := by
              rw [disjoint_iff, eq_bot_iff]
              intro x ⟨hxA, hxR⟩
              have hxR' : x ∈ (⨆ k ≠ j, A k) ⊔ U₁ := hxR
              rw [Submodule.mem_sup] at hxR'
              obtain ⟨y, hy, z, hz, rfl⟩ := hxR'
              have hxy : y + z - y ∈ U₀ ⊓ U₁ := by
                refine ⟨U₀.sub_mem (hAsup ▸ Submodule.mem_iSup_of_mem j hxA)
                  (hAsup ▸ (iSup_le fun k => iSup_le fun _ => le_iSup A k) hy), by simpa using hz⟩
              have hz0 : z = 0 := by
                have hbot_mem : y + z - y ∈ (⊥ : Submodule (ZMod p) V) := hinf ▸ hxy
                have h0 : y + z - y = 0 := (Submodule.mem_bot (ZMod p)).mp hbot_mem
                simpa using h0
              rw [hz0, add_zero] at hxA ⊢
              exact (iSupIndep_def.mp hAind j).le_bot ⟨hxA, hy⟩
            exact hdisj.mono_right hle_rest
          · simp only [U, Fin.append_right]
            have hle_rest : (⨆ k ≠ Fin.natAdd m₀ j, U k) ≤ U₀ ⊔ (⨆ k ≠ j, B k) := by
              refine iSup_le fun k => ?_
              refine Fin.addCases (fun a => ?_) (fun b => ?_) k
              · refine iSup_le fun _ => ?_
                have h1 : U (Fin.castAdd m₁ a) = A a := Fin.append_left A B a
                rw [h1, ← hAsup]
                exact (le_iSup A a).trans le_sup_left
              · refine iSup_le fun hk => ?_
                have hbj : b ≠ j := fun h => hk (by rw [h])
                have h1 : U (Fin.natAdd m₀ b) = B b := Fin.append_right A B b
                rw [h1]
                have h2 : B b ≤ ⨆ k ≠ j, B k := le_iSup_of_le b (le_iSup_of_le hbj le_rfl)
                exact h2.trans le_sup_right
            have hdisj : Disjoint (B j) (U₀ ⊔ (⨆ k ≠ j, B k)) := by
              rw [disjoint_iff, eq_bot_iff]
              intro x ⟨hxB, hxR⟩
              have hxR' : x ∈ U₀ ⊔ (⨆ k ≠ j, B k) := hxR
              rw [Submodule.mem_sup] at hxR'
              obtain ⟨y, hy, z, hz, rfl⟩ := hxR'
              have hxz : y + z - z ∈ U₀ ⊓ U₁ := by
                refine ⟨by simpa using hy, U₁.sub_mem (hBsup ▸ Submodule.mem_iSup_of_mem j hxB)
                  (hBsup ▸ (iSup_le fun k => iSup_le fun _ => le_iSup B k) hz)⟩
              have hy0 : y = 0 := by
                have hbot_mem : y + z - z ∈ (⊥ : Submodule (ZMod p) V) := hinf ▸ hxz
                have h0 : y + z - z = 0 := (Submodule.mem_bot (ZMod p)).mp hbot_mem
                simpa using h0
              rw [hy0, zero_add] at hxB ⊢
              exact (iSupIndep_def.mp hBind j).le_bot ⟨hxB, hz⟩
            exact hdisj.mono_right hle_rest

/-- Schur's Lemma: a nonzero `K`-equivariant linear map between irreducibles is an isomorphism. -/
lemma schur {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (h₁ : ρ.IsIrred K W₁) (h₂ : ρ.IsIrred K W₂)
    (f : W₁ →ₗ[ZMod p] W₂)
    (heq : ∀ k ∈ K, ∀ (w₁ w₁' : W₁), w₁'.1 = ρ.act k w₁.1 → (f w₁' : V) = ρ.act k (f w₁).1)
    (hne : f ≠ 0) :
    ρ.IsEquiv K W₁ W₂ := by
  have hker_inv : ρ.IsInv K ((LinearMap.ker f).map W₁.subtype) := by
    intro k hk v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩, ?_, rfl⟩
    change f ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩ = 0
    have hw0 : f w = 0 := hw
    apply Subtype.ext
    rw [heq k hk w ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩ rfl, hw0]
    simp
  have hker_bot : LinearMap.ker f = ⊥ := by
    have hle : (LinearMap.ker f).map W₁.subtype ≤ W₁ := by rintro v ⟨w, -, rfl⟩; exact w.2
    rcases h₁.2.2 _ hle hker_inv with hbot | htop
    · rw [eq_bot_iff]
      intro w hw
      have hmem : (w : V) ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨w, hw, rfl⟩
      exact (Submodule.mem_bot (ZMod p)).mpr (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hmem))
    · exfalso
      apply hne
      ext w
      have hmem : (w : V) ∈ (LinearMap.ker f).map W₁.subtype := htop.symm ▸ w.2
      rcases hmem with ⟨u, hu, huw⟩
      have heq_u : u = w := Subtype.ext huw
      have hu0 : f u = 0 := hu
      rw [← heq_u, hu0]; rfl
  have hran_inv : ρ.IsInv K ((LinearMap.range f).map W₂.subtype) := by
    intro k hk v hv
    rcases hv with ⟨y, ⟨w, rfl⟩, rfl⟩
    let w' : W₁ := ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩
    refine ⟨f w', ⟨w', rfl⟩, heq k hk w w' rfl⟩
  have hran_top : LinearMap.range f = ⊤ := by
    have hle : (LinearMap.range f).map W₂.subtype ≤ W₂ := by rintro v ⟨y, -, rfl⟩; exact y.2
    rcases h₂.2.2 _ hle hran_inv with hbot | htop
    · exfalso
      apply hne
      ext w
      have hmem : (f w : V) ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨f w, ⟨w, rfl⟩, rfl⟩
      exact (Submodule.mem_bot (ZMod p)).mp hmem
    · rw [eq_top_iff]
      intro y _
      have hmem : (y : V) ∈ (LinearMap.range f).map W₂.subtype := htop.symm ▸ y.2
      rcases hmem with ⟨z, hz, hzy⟩
      exact (Subtype.ext hzy) ▸ hz
  have hbij : Function.Bijective f :=
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩
  exact ⟨LinearEquiv.ofBijective f hbij, heq⟩

/-- Cyclic generation of a direct sum of pairwise non-isomorphic irreducibles by a single vector
with nonzero component in every summand. -/
lemma cyclic_gen_distinct_irred {K : Subgroup G} {m : ℕ}
    (U : Fin m → Submodule (ZMod p) V)
    (hirr : ∀ i, ρ.IsIrred K (U i))
    (hind : iSupIndep U)
    (hnoniso : ∀ i j, i ≠ j → ¬ ρ.IsEquiv K (U i) (U j))
    (w : Fin m → V) (hw_mem : ∀ i, w i ∈ U i) (hw_ne : ∀ i, w i ≠ 0)
    (M : Submodule (ZMod p) V) (hMinv : ρ.IsInv K M) (hsum : (∑ i, w i) ∈ M) :
    (⨆ i, U i) ≤ M := by
  induction m generalizing M with
  | zero =>
    simp
  | succ m ih =>
    let U' : Fin m → Submodule (ZMod p) V := fun i => U i.castSucc
    let Wlast : Submodule (ZMod p) V := U (Fin.last m)
    let S' : Submodule (ZMod p) V := ⨆ i, U' i
    have hS'inv : ρ.IsInv K S' := ρ.isInv_iSup (fun i => (hirr i.castSucc).2.1)
    have hdisj : Disjoint S' Wlast := by
      have h1 := iSupIndep_def.mp hind (Fin.last m)
      have hle : S' ≤ ⨆ i ≠ Fin.last m, U i := by
        refine iSup_le fun i => le_iSup_of_le i.castSucc (le_iSup_of_le (Fin.castSucc_ne_last i) le_rfl)
      exact (h1.mono_right hle).symm
    have hsum_split : (∑ i : Fin (m + 1), w i) = (∑ i : Fin m, w i.castSucc) + w (Fin.last m) :=
      Fin.sum_univ_castSucc w
    have hWlast_in_M : Wlast ≤ M := by
      by_contra hnot
      have hinf_bot : M ⊓ Wlast = ⊥ := by
        rcases (hirr (Fin.last m)).2.2 (M ⊓ Wlast) inf_le_right (ρ.isInv_inf hMinv (hirr _).2.1) with h0 | h1
        · exact h0
        · exfalso
          apply hnot
          calc Wlast = M ⊓ Wlast := h1.symm
            _ ≤ M := inf_le_left
      let N : Submodule (ZMod p) V := M ⊓ (S' ⊔ Wlast)
      have hNinv : ρ.IsInv K N := ρ.isInv_inf hMinv (ρ.isInv_sup hS'inv (hirr _).2.1)
      have hN_sum : (∑ i : Fin m, w i.castSucc) + w (Fin.last m) ∈ N := by
        refine ⟨hsum_split ▸ hsum, Submodule.add_mem_sup ?_ (hw_mem (Fin.last m))⟩
        exact S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))
      let S0 : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := S'.comap (S' ⊔ Wlast).subtype
      let W0 : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := Wlast.comap (S' ⊔ Wlast).subtype
      have hcompl : IsCompl S0 W0 := by
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          intro x ⟨hx1, hx2⟩
          exact (Submodule.mem_bot (ZMod p)).mpr
            (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp (hdisj.le_bot ⟨hx1, hx2⟩)))
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
          have h1 : (⟨a, Submodule.mem_sup_left ha⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) ∈ S0 := ha
          have h2 : (⟨b, Submodule.mem_sup_right hb⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) ∈ W0 := hb
          have h3 : (⟨a, Submodule.mem_sup_left ha⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) +
              ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
          rw [← h3]
          exact Submodule.add_mem_sup h1 h2
      let projS : (S' ⊔ Wlast : Submodule (ZMod p) V) →ₗ[ZMod p] S' :=
        { toFun := fun x => ⟨(Submodule.linearProjOfIsCompl S0 W0 hcompl x).1.1,
            (Submodule.linearProjOfIsCompl S0 W0 hcompl x).2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      let projW : (S' ⊔ Wlast : Submodule (ZMod p) V) →ₗ[ZMod p] Wlast :=
        { toFun := fun x => ⟨(Submodule.linearProjOfIsCompl W0 S0 hcompl.symm x).1.1,
            (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm x).2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      have hdecomp : ∀ x : (S' ⊔ Wlast : Submodule (ZMod p) V), (projS x : V) + (projW x : V) = x.1 := by
        intro x
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
        let xa : (S' ⊔ Wlast : Submodule (ZMod p) V) := ⟨a, Submodule.mem_sup_left ha⟩
        let xb : (S' ⊔ Wlast : Submodule (ZMod p) V) := ⟨b, Submodule.mem_sup_right hb⟩
        have hx_eq : x = xa + xb := Subtype.ext hab.symm
        have hpa : projS xa = ⟨a, ha⟩ := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl S0 W0 hcompl xa).1.1 = a
          have h1 : Submodule.linearProjOfIsCompl S0 W0 hcompl xa = ⟨xa, ha⟩ :=
            Submodule.linearProjOfIsCompl_apply_left hcompl ⟨xa, ha⟩
          rw [h1]
        have hpb : projS xb = 0 := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl S0 W0 hcompl xb).1.1 = 0
          have h1 : Submodule.linearProjOfIsCompl S0 W0 hcompl xb = 0 :=
            Submodule.linearProjOfIsCompl_apply_right hcompl ⟨xb, hb⟩
          rw [h1]; rfl
        have hqa : projW xa = 0 := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xa).1.1 = 0
          have h1 : Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xa = 0 :=
            Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨xa, ha⟩
          rw [h1]; rfl
        have hqb : projW xb = ⟨b, hb⟩ := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xb).1.1 = b
          have h1 : Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xb = ⟨xb, hb⟩ :=
            Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨xb, hb⟩
          rw [h1]
        rw [hx_eq, map_add, map_add, hpa, hpb, hqa, hqb]
        simpa [xa, xb] using hab
      have huniq : ∀ (a : S') (b : Wlast) (x : (S' ⊔ Wlast : Submodule (ZMod p) V)),
          (a : V) + (b : V) = x.1 → projS x = a ∧ projW x = b := by
        intro a b x hx
        have h1 := hdecomp x
        rw [← hx] at h1
        have hdiff : (projS x : V) - a.1 = b.1 - (projW x : V) := by
          apply sub_eq_of_eq_add
          rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm (b : V) (a : V)]
          exact h1
        have hmem : (projS x : V) - a.1 ∈ S' ⊓ Wlast :=
          ⟨S'.sub_mem (projS x).2 a.2, hdiff ▸ Wlast.sub_mem b.2 (projW x).2⟩
        have h0 : (projS x : V) - a.1 = 0 := (Submodule.mem_bot (ZMod p)).mp (hdisj.le_bot hmem)
        have h0' : b.1 - (projW x : V) = 0 := hdiff ▸ h0
        exact ⟨Subtype.ext (sub_eq_zero.mp h0), Subtype.ext (sub_eq_zero.mp h0').symm⟩
      let Nsub : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := N.comap (S' ⊔ Wlast).subtype
      let M' : Submodule (ZMod p) V := (Nsub.map projS).map S'.subtype
      have hM'inv : ρ.IsInv K M' := by
        intro k hk v hv
        rcases hv with ⟨a, ⟨x, hxN, rfl⟩, rfl⟩
        let x' : (S' ⊔ Wlast : Submodule (ZMod p) V) :=
          ⟨ρ.act k x.1, (ρ.isInv_sup hS'inv (hirr _).2.1) k hk x.1 x.2⟩
        have hx'N : x' ∈ Nsub := hNinv k hk x.1 hxN
        let a' : S' := ⟨ρ.act k (projS x).1, hS'inv k hk _ (projS x).2⟩
        let b' : Wlast := ⟨ρ.act k (projW x).1, (hirr _).2.1 k hk _ (projW x).2⟩
        have hsum' : (a' : V) + (b' : V) = x'.1 := by
          change ρ.act k (projS x).1 + ρ.act k (projW x).1 = ρ.act k x.1
          rw [← map_add, hdecomp x]
        have hpa := (huniq a' b' x' hsum').1
        exact ⟨projS x', ⟨x', hx'N, rfl⟩, congrArg Subtype.val hpa⟩
      have hM'sum : (∑ i : Fin m, w i.castSucc) ∈ M' := by
        let x0 : (S' ⊔ Wlast : Submodule (ZMod p) V) :=
          ⟨(∑ i : Fin m, w i.castSucc) + w (Fin.last m), hN_sum.2⟩
        let a0 : S' := ⟨∑ i : Fin m, w i.castSucc,
          S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))⟩
        let b0 : Wlast := ⟨w (Fin.last m), hw_mem (Fin.last m)⟩
        have hp0 := (huniq a0 b0 x0 rfl).1
        exact ⟨projS x0, ⟨x0, hN_sum, rfl⟩, congrArg Subtype.val hp0⟩
      have hind' : iSupIndep U' := by
        rw [iSupIndep_def]
        intro i
        have h1 := iSupIndep_def.mp hind i.castSucc
        have hle : (⨆ j ≠ i, U' j) ≤ (⨆ k ≠ i.castSucc, U k) :=
          iSup_le fun j => iSup_le fun hji =>
            le_iSup_of_le j.castSucc (le_iSup_of_le (fun heq => hji (Fin.castSucc_inj.mp heq)) le_rfl)
        exact h1.mono_right hle
      have hS'_le_M' : S' ≤ M' := ih U' (fun i => hirr i.castSucc) hind'
        (fun i j hij => hnoniso i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
        (fun i => w i.castSucc) (fun i => hw_mem i.castSucc) (fun i => hw_ne i.castSucc)
        M' hM'inv hM'sum
      let fS : Nsub →ₗ[ZMod p] S' := projS.comp Nsub.subtype
      have hfS_inj : Function.Injective fS := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        have hps0 : (projS x.1 : V) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
        have hxW : x.1.1 ∈ Wlast := by
          have hd := hdecomp x.1
          rw [hps0, zero_add] at hd
          exact hd ▸ (projW x.1).2
        have hxMW : x.1.1 ∈ M ⊓ Wlast := ⟨x.2.1, hxW⟩
        rw [hinf_bot] at hxMW
        exact (Submodule.mem_bot (ZMod p)).mpr
          (Subtype.ext (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hxMW)))
      have hfS_surj : Function.Surjective fS := by
        intro a
        have ha : (a : V) ∈ M' := hS'_le_M' a.2
        rcases ha with ⟨a', ⟨x, hxN, rfl⟩, haeq⟩
        exact ⟨⟨x, hxN⟩, Subtype.ext haeq⟩
      let eS : S' ≃ₗ[ZMod p] Nsub := (LinearEquiv.ofBijective fS ⟨hfS_inj, hfS_surj⟩).symm
      let φ : S' →ₗ[ZMod p] Wlast := (projW.comp Nsub.subtype).comp eS.toLinearMap
      have hφ_graph : ∀ a : S', (a : V) + (φ a : V) ∈ N := by
        intro a
        have h1 : fS (eS a) = a := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective fS ⟨hfS_inj, hfS_surj⟩) a
        have hd := hdecomp (eS a).1
        have hps : (projS (eS a).1 : V) = a.1 := congrArg Subtype.val h1
        rw [hps] at hd
        exact hd ▸ (eS a).2
      have hφ_equiv : ∀ k ∈ K, ∀ (a a' : S'), a'.1 = ρ.act k a.1 → (φ a' : V) = ρ.act k (φ a).1 := by
        intro k hk a a' ha
        have hmem1 : (a' : V) + (φ a' : V) ∈ N := hφ_graph a'
        have hmem2 : (a' : V) + ρ.act k (φ a).1 ∈ N := by
          have h := hNinv k hk _ (hφ_graph a)
          rw [map_add, ← ha] at h
          exact h
        have hdiff : (φ a' : V) - ρ.act k (φ a).1 ∈ M ⊓ Wlast := by
          have hd := N.sub_mem hmem1 hmem2
          have heq : (a'.1 + (φ a').1) - (a'.1 + ρ.act k (φ a).1) = (φ a').1 - ρ.act k (φ a).1 := by abel
          rw [heq] at hd
          exact ⟨hd.1, Wlast.sub_mem (φ a').2 ((hirr _).2.1 k hk _ (φ a).2)⟩
        rw [hinf_bot] at hdiff
        exact sub_eq_zero.mp ((Submodule.mem_bot (ZMod p)).mp hdiff)
      have hφ_zero_i : ∀ i : Fin m, ∀ (u : V) (hu : u ∈ U' i), φ ⟨u, Submodule.mem_iSup_of_mem i hu⟩ = 0 := by
        intro i
        let incl : U' i →ₗ[ZMod p] S' := Submodule.inclusion (le_iSup U' i)
        let ψ : U' i →ₗ[ZMod p] Wlast := φ.comp incl
        by_cases hψ : ψ = 0
        · intro u hu
          exact LinearMap.congr_fun hψ ⟨u, hu⟩
        · exfalso
          have hiso := ρ.schur (hirr i.castSucc) (hirr (Fin.last m)) ψ
            (fun k hk u u' hu => hφ_equiv k hk (incl u) (incl u') hu) hψ
          exact hnoniso i.castSucc (Fin.last m) (Fin.castSucc_ne_last i) hiso
      let a0 : S' := ⟨∑ i : Fin m, w i.castSucc,
        S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))⟩
      have hφa0 : φ a0 = 0 := by
        have ha0_eq : a0 = ∑ i : Fin m, (⟨w i.castSucc, Submodule.mem_iSup_of_mem i (hw_mem i.castSucc)⟩ : S') := by
          ext; simp [a0]
        rw [ha0_eq, map_sum]
        exact Finset.sum_eq_zero (fun i _ => hφ_zero_i i (w i.castSucc) (hw_mem i.castSucc))
      have hmem_a0 : (a0 : V) ∈ N := by
        have h := hφ_graph a0
        rw [hφa0] at h
        simpa using h
      have hwlast_mem : w (Fin.last m) ∈ M ⊓ Wlast := by
        have hsub := N.sub_mem hN_sum hmem_a0
        have heq : ((∑ i : Fin m, w i.castSucc) + w (Fin.last m)) - a0.1 = w (Fin.last m) := by
          simp [a0]
        rw [heq] at hsub
        exact ⟨hsub.1, hw_mem (Fin.last m)⟩
      rw [hinf_bot] at hwlast_mem
      exact hw_ne (Fin.last m) ((Submodule.mem_bot (ZMod p)).mp hwlast_mem)
    have hsum' : (∑ i : Fin m, w i.castSucc) ∈ M := by
      have h := M.sub_mem hsum (hWlast_in_M (hw_mem (Fin.last m)))
      rw [hsum_split, add_sub_cancel_right] at h
      exact h
    have hind' : iSupIndep U' := by
      rw [iSupIndep_def]
      intro i
      have h1 := iSupIndep_def.mp hind i.castSucc
      have hle : (⨆ j ≠ i, U' j) ≤ (⨆ k ≠ i.castSucc, U k) :=
        iSup_le fun j => iSup_le fun hji =>
          le_iSup_of_le j.castSucc (le_iSup_of_le (fun heq => hji (Fin.castSucc_inj.mp heq)) le_rfl)
      exact h1.mono_right hle
    have hS'_le_M : S' ≤ M := ih U' (fun i => hirr i.castSucc) hind'
      (fun i j hij => hnoniso i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun i => w i.castSucc) (fun i => hw_mem i.castSucc) (fun i => hw_ne i.castSucc)
      M hMinv hsum'
    refine iSup_le fun i => ?_
    refine Fin.lastCases hWlast_in_M (fun j => (le_iSup U' j).trans hS'_le_M) i

def kSpan (K : Subgroup G) (X : Finset V) : Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v : V | ∃ k ∈ K, ∃ x ∈ X, v = ρ.act k x}

lemma isInv_kSpan (K : Subgroup G) (X : Finset V) : ρ.IsInv K (ρ.kSpan K X) := by
  intro k hk v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k', hk', x, hx, rfl⟩
    refine Submodule.subset_span ⟨k * k', K.mul_mem hk hk', x, hx, ?_⟩
    rw [ρ.act_mul_apply]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma mem_kSpan_of_mem (K : Subgroup G) {X : Finset V} {x : V} (hx : x ∈ X) :
    x ∈ ρ.kSpan K X := by
  refine Submodule.subset_span ⟨1, K.one_mem, x, hx, ?_⟩
  rw [ρ.act_one]; rfl

/-- Iterative kernel descent. -/
lemma iterative_kernel_descent {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {M_bound T : ℕ} (hT : 1 ≤ T)
    (hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) V, ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M_bound) :
    ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
      K_star ≤ K ∧ (∀ y ∈ Y, y ∈ K) ∧
      Y.card ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) / T) * Nat.log 2 M_bound ∧
      K_star ⊔ Subgroup.closure (Y : Set G) = K ∧
      X.card ≤ T ∧
      ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  suffices ∀ d : ℕ, ∀ K₀ ≤ K,
      Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) - Module.finrank (ZMod p) (ρ.fixedSubspace K₀) ≤ d →
      ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
        K_star ≤ K₀ ∧ (∀ y ∈ Y, y ∈ K₀) ∧
        Y.card ≤ (d / T) * Nat.log 2 M_bound ∧
        K_star ⊔ Subgroup.closure (Y : Set G) = K₀ ∧
        X.card ≤ T ∧
        ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ by
    exact this _ K le_rfl (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K₀ hK₀K hd
    have hcop₀ : Nat.Coprime p (Nat.card K₀) :=
      hcop.coprime_dvd_right (Subgroup.card_dvd_of_le hK₀K)
    obtain ⟨W_plus, -, hW_inv, hW_sup, hW_inf⟩ :=
      ρ.maschke hcop₀ (ρ.isInv_fixedSubspace K₀) (ρ.isInv_top K₀) le_top
    obtain ⟨m, U, hUirr, hUsup, hUind⟩ := ρ.exists_irred_decomp hcop₀ W_plus hW_inv
    by_cases hbig : ∃ i₀ : Fin m, T ≤ (Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)).card
    · obtain ⟨i₀, hi₀⟩ := hbig
      let C₀ : Finset (Fin m) := Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)
      have hTC₀ : T ≤ C₀.card := hi₀
      let K₁ : Subgroup G := ρ.actionKer K₀ (U i₀)
      have hK₁le : K₁ ≤ K₀ := ρ.actionKer_le K₀ (U i₀)
      have hfix_le : ρ.fixedSubspace K₀ ⊔ (⨆ i ∈ C₀, U i) ≤ ρ.fixedSubspace K₁ := by
        refine sup_le ?_ ?_
        · intro v hv k hk
          exact hv k (hK₁le hk)
        · refine iSup₂_le fun i hi v hv k hk => ?_
          have heq : ρ.IsEquiv K₀ (U i₀) (U i) := (Finset.mem_filter.mp hi).2
          have hker_eq := ρ.actionKer_eq_of_isEquiv (hUirr i₀).2.1 heq
          have hk' : k ∈ ρ.actionKer K₀ (U i) := hker_eq ▸ hk
          exact hk'.2 v hv
      have hdim_C₀ : C₀.card ≤ Module.finrank (ZMod p) (⨆ i ∈ C₀, U i : Submodule (ZMod p) V) := by
        have hstep : ∀ S : Finset (Fin m),
            S.card ≤ Module.finrank (ZMod p) (⨆ i ∈ S, U i : Submodule (ZMod p) V) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.card_insert_of_notMem ha]
            have hsup_eq : (⨆ i ∈ insert a S, U i) = U a ⊔ (⨆ i ∈ S, U i) := by
              apply le_antisymm
              · refine iSup₂_le fun i hi => ?_
                rcases Finset.mem_insert.mp hi with rfl | hiS
                · exact le_sup_left
                · exact (le_iSup₂ (f := fun j (_ : j ∈ S) => U j) i hiS).trans le_sup_right
              · exact sup_le (le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) a (Finset.mem_insert_self a S))
                  (iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) i (Finset.mem_insert_of_mem hi))
            rw [hsup_eq]
            have hdisj_a : Disjoint (U a) (⨆ i ∈ S, U i) := by
              have h1 := iSupIndep_def.mp hUind a
              refine h1.mono_right (iSup₂_le fun j hj => ?_)
              exact le_iSup_of_le j (le_iSup_of_le (fun heq => ha (heq ▸ hj)) le_rfl)
            have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ S, U i)
            rw [disjoint_iff.mp hdisj_a, finrank_bot, add_zero] at hdim_add
            have hpos_a : 1 ≤ Module.finrank (ZMod p) (U a) := by
              by_contra h0
              have h0' : Module.finrank (ZMod p) (U a) = 0 := by omega
              exact (hUirr a).1 (Submodule.finrank_eq_zero.mp h0')
            omega
        exact hstep C₀
      have hdisj_fix : Disjoint (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i) := by
        have hleW : (⨆ i ∈ C₀, U i) ≤ W_plus := by
          rw [← hUsup]; exact iSup₂_le fun i _ => le_iSup U i
        rw [disjoint_iff]
        exact le_bot_iff.mp ((inf_le_inf_left _ hleW).trans hW_inf.le)
      have hdim_fix1 : Module.finrank (ZMod p) (ρ.fixedSubspace K₀) + T ≤
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i)
        rw [disjoint_iff.mp hdisj_fix, finrank_bot, add_zero] at h1
        have h2 := Submodule.finrank_mono hfix_le
        omega
      obtain ⟨Y₀, hY₀card, hY₀eq⟩ := exists_finset_sup_closure_eq_top (K₁.subgroupOf K₀)
      have hidx_le : (K₁.subgroupOf K₀).index ≤ M_bound := hker_bound K₀ hK₀K (U i₀) (hUirr i₀)
      have hY₀log : Y₀.card ≤ Nat.log 2 M_bound := hY₀card.trans (Nat.log_mono_right hidx_le)
      let Y_step : Finset G := Y₀.image Subtype.val
      have hY_step_card : Y_step.card ≤ Nat.log 2 M_bound := Finset.card_image_le.trans hY₀log
      have hY_step_mem : ∀ y ∈ Y_step, y ∈ K₀ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        exact z.2
      have hK₁_sup : K₁ ⊔ Subgroup.closure (Y_step : Set G) = K₀ := by
        apply le_antisymm
        · exact sup_le hK₁le ((Subgroup.closure_le K₀).mpr fun y hy => hY_step_mem y hy)
        · intro g hg
          have hmem : (⟨g, hg⟩ : K₀) ∈ K₁.subgroupOf K₀ ⊔ Subgroup.closure (Y₀ : Set K₀) := by
            rw [hY₀eq]; trivial
          have hmap := Subgroup.mem_map_of_mem K₀.subtype hmem
          rw [Subgroup.map_sup, MonoidHom.map_closure] at hmap
          have hsub_map : (K₁.subgroupOf K₀).map K₀.subtype = K₁ := by
            ext x
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hK₁le hx⟩, hx, rfl⟩⟩
          rw [hsub_map] at hmap
          simpa [Y_step, Finset.coe_image] using hmap
      have hd_pos : T ≤ d := by
        have hle_top := Submodule.finrank_mono (le_top : ρ.fixedSubspace K₁ ≤ ⊤)
        omega
      have hlt_d : d - T < d := by omega
      have hd₁ : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) -
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) ≤ d - T := by omega
      obtain ⟨K_star, Y_rest, X, hKs_le, hYr_mem, hYr_card, hYr_eq, hXcard, hXspan⟩ :=
        ih (d - T) hlt_d K₁ (hK₁le.trans hK₀K) hd₁
      refine ⟨K_star, Y_rest ∪ Y_step, X, hKs_le.trans hK₁le, ?_, ?_, ?_, hXcard, hXspan⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with h1 | h2
        · exact hK₁le (hYr_mem y h1)
        · exact hY_step_mem y h2
      · have hdiv_eq : (d - T) / T + 1 = d / T := by
          have := Nat.div_eq_sub_div (by omega : 0 < T) hd_pos
          omega
        calc (Y_rest ∪ Y_step).card ≤ Y_rest.card + Y_step.card := Finset.card_union_le _ _
          _ ≤ ((d - T) / T) * Nat.log 2 M_bound + Nat.log 2 M_bound := add_le_add hYr_card hY_step_card
          _ = ((d - T) / T + 1) * Nat.log 2 M_bound := by ring
          _ = (d / T) * Nat.log 2 M_bound := by rw [hdiv_eq]
      · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc, hYr_eq, hK₁_sup]
    · push Not at hbig
      let cls (i : Fin m) : Finset (Fin m) :=
        Finset.univ.filter fun j => ρ.IsEquiv K₀ (U i) (U j)
      have hcls_lt : ∀ i : Fin m, (cls i).card < T := hbig
      have hw_ex : ∀ i : Fin m, ∃ v : V, v ∈ U i ∧ v ≠ 0 := by
        intro i
        by_contra hall
        push Not at hall
        apply (hUirr i).1
        rw [eq_bot_iff]
        intro v hv
        exact (Submodule.mem_bot (ZMod p)).mpr (hall v hv)
      choose w hw_mem hw_ne using hw_ex
      let pos (i : Fin m) : Fin T :=
        ⟨((cls i).filter (· < i)).card, by
          calc ((cls i).filter (· < i)).card ≤ (cls i).card := Finset.card_filter_le _ _
            _ < T := hcls_lt i⟩
      have hpos_inj : ∀ i j : Fin m, i ≠ j → ρ.IsEquiv K₀ (U i) (U j) → pos i ≠ pos j := by
        intro i j hij heq
        have hcls_eq : cls i = cls j := by
          ext k
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ρ.isEquiv_trans (hUirr i).2.1 (ρ.isEquiv_symm (hUirr i).2.1 heq) h,
            fun h => ρ.isEquiv_trans (hUirr j).2.1 heq h⟩
        intro hpeq
        have hcard_eq : ((cls i).filter (· < i)).card = ((cls j).filter (· < j)).card :=
          congrArg Fin.val hpeq
        rw [hcls_eq] at hcard_eq
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hss : (cls j).filter (· < i) ⊂ (cls j).filter (· < j) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk => ?_, fun h => ?_⟩
            · simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.trans hlt⟩
            · have hi_in : i ∈ (cls j).filter (· < j) := by
                simp only [Finset.mem_filter, cls, Finset.mem_univ, true_and]
                exact ⟨ρ.isEquiv_symm (hUirr i).2.1 heq, hlt⟩
              rw [← h, Finset.mem_filter] at hi_in
              exact lt_irrefl i hi_in.2
          exact (Finset.card_lt_card hss).ne hcard_eq
        · have hss : (cls j).filter (· < j) ⊂ (cls j).filter (· < i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk => ?_, fun h => ?_⟩
            · simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.trans hgt⟩
            · have hj_in : j ∈ (cls j).filter (· < i) := by
                simp only [Finset.mem_filter, cls, Finset.mem_univ, true_and]
                exact ⟨ρ.isEquiv_refl, hgt⟩
              rw [← h, Finset.mem_filter] at hj_in
              exact lt_irrefl j hj_in.2
          exact (Finset.card_lt_card hss).ne hcard_eq.symm
      let layer (t : Fin T) : Finset (Fin m) := Finset.univ.filter (fun i => pos i = t)
      let xvec (t : Fin T) : V := ∑ i ∈ layer t, w i
      let X : Finset V := Finset.univ.image xvec
      refine ⟨K₀, ∅, X, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, Nat.zero_le _,
        by simp, ?_, ?_⟩
      · calc X.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
          _ = T := by simp
      · rw [eq_top_iff, ← hW_sup]
        refine sup_le le_sup_left ?_
        rw [← hUsup]
        refine iSup_le fun i => ?_
        let t := pos i
        have hi_mem : i ∈ layer t := by simp [layer, t]
        let e_t : Fin (layer t).card ≃ layer t :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (layer t))).symm
        let Ut : Fin (layer t).card → Submodule (ZMod p) V := fun j => U (e_t j).1
        have hUt_irr : ∀ j, ρ.IsIrred K₀ (Ut j) := fun j => hUirr (e_t j).1
        have hUt_ind : iSupIndep Ut := by
          rw [iSupIndep_def]
          intro j
          have h1 := iSupIndep_def.mp hUind (e_t j).1
          refine h1.mono_right (iSup_le fun j' => iSup_le fun hjj' => ?_)
          have hne : (e_t j').1 ≠ (e_t j).1 := fun h => hjj' (e_t.injective (Subtype.ext h))
          exact le_iSup_of_le (e_t j').1 (le_iSup_of_le hne le_rfl)
        have hUt_noniso : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ ρ.IsEquiv K₀ (Ut j₁) (Ut j₂) := by
          intro j₁ j₂ hne heq
          have hne' : (e_t j₁).1 ≠ (e_t j₂).1 := fun h => hne (e_t.injective (Subtype.ext h))
          have hp1 : pos (e_t j₁).1 = t := (Finset.mem_filter.mp (e_t j₁).2).2
          have hp2 : pos (e_t j₂).1 = t := (Finset.mem_filter.mp (e_t j₂).2).2
          exact hpos_inj _ _ hne' heq (hp1.trans hp2.symm)
        have hsum_eq : (∑ j : Fin (layer t).card, w (e_t j).1) = xvec t := by
          calc ∑ j : Fin (layer t).card, w (e_t j).1
              = ∑ a : layer t, w a.1 := Fintype.sum_equiv e_t _ _ (fun _ => rfl)
            _ = ∑ a ∈ layer t, w a := Finset.sum_coe_sort (layer t) w
            _ = xvec t := rfl
        have hx_in : xvec t ∈ ρ.kSpan K₀ X :=
          ρ.mem_kSpan_of_mem K₀ (Finset.mem_image_of_mem xvec (Finset.mem_univ t))
        have hle_span := ρ.cyclic_gen_distinct_irred Ut hUt_irr hUt_ind hUt_noniso
          (fun j => w (e_t j).1) (fun j => hw_mem _) (fun j => hw_ne _)
          (ρ.kSpan K₀ X) (ρ.isInv_kSpan K₀ X) (hsum_eq ▸ hx_in)
        let j0 : Fin (layer t).card := e_t.symm ⟨i, hi_mem⟩
        have hUi_eq : U i = Ut j0 := by simp [Ut, j0]
        rw [hUi_eq]
        exact ((le_iSup Ut j0).trans hle_span).trans le_sup_right

end LinAction

end RepTheory

/- Section 4: Atomic Lemma (Elementary Abelian `p`-Kernel + Nilpotent Quotient) -/

lemma atomic_elem_abelian_step {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Vi : ∀ i, Subgroup (G i)) [∀ i, (Vi i).Normal]
    (hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a)
    (hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1)
    (H : Subgroup (∀ i, G i))
    (V : Subgroup H)
    (hVdef : ∀ h : H, h ∈ V ↔ ∀ i, h.1 i ∈ Vi i)
    [hVn : V.Normal]
    [Group.IsNilpotent (H ⧸ V)] :
    ∃ (A : Subgroup H) (X : Finset H),
      Group.IsNilpotent A ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  classical
  have : Finite H := Subtype.finite
  have hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := fun a ha b hb => by
    ext i; exact hVicomm i (a.1 i) ((hVdef a).mp ha i) (b.1 i) ((hVdef b).mp hb i)
  have hVexp : ∀ a ∈ V, a ^ p = 1 := fun a ha => by
    ext i
    have h1 : ((a ^ p : H).1 i) = (a.1 i) ^ p := by simp
    rw [h1, hViexp i (a.1 i) ((hVdef a).mp ha i)]
    rfl
  let Qbar : Sylow p (H ⧸ V) := Classical.arbitrary (Sylow p (H ⧸ V))
  haveI : Qbar.toSubgroup.Normal := inferInstance
  let π : H →* H ⧸ V := QuotientGroup.mk' V
  let P : Subgroup H := Qbar.toSubgroup.comap π
  haveI : P.Normal := Subgroup.Normal.comap (inferInstance : Qbar.toSubgroup.Normal) π
  have hVP : V ≤ P := fun v hv => by
    change π v ∈ Qbar.toSubgroup
    have h1 : π v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    rw [h1]
    exact Qbar.toSubgroup.one_mem
  have hV_pgroup : IsPGroup p V := by
    intro v
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact Subtype.ext (hVexp v.1 v.2)
  have hP_pgroup : IsPGroup p P := by
    rw [IsPGroup.iff_card]
    obtain ⟨kV, hkV⟩ := IsPGroup.iff_card.mp hV_pgroup
    obtain ⟨kQ, hkQ⟩ := IsPGroup.iff_card.mp Qbar.isPGroup'
    have hVsub : V.subgroupOf P ≃* V := Subgroup.subgroupOfEquivOfLe hVP
    have hquot_equiv : (P ⧸ V.subgroupOf P) ≃* Qbar.toSubgroup := by
      let f : P →* Qbar.toSubgroup :=
        { toFun := fun x => ⟨π x.1, x.2⟩
          map_one' := by ext; simp
          map_mul' := fun a b => by ext; simp }
      have hf_surj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective V q
        exact ⟨⟨h, hq⟩, rfl⟩
      have hf_ker : f.ker = V.subgroupOf P := by
        ext x
        simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
      exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hcardP : Nat.card P = Nat.card Qbar.toSubgroup * Nat.card V := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (V.subgroupOf P)
      rw [h1, Nat.card_congr hquot_equiv.toEquiv, Nat.card_congr hVsub.toEquiv]
    refine ⟨kQ + kV, ?_⟩
    rw [hcardP, hkQ, hkV, pow_add]
  have hP_idx_cop : Nat.Coprime (Nat.card P) P.index := by
    obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp hP_pgroup
    rw [hkP]
    refine Nat.Coprime.pow_left kP ?_
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  obtain ⟨K, hPK⟩ := Subgroup.exists_right_complement'_of_coprime hP_idx_cop
  have hKcard : Nat.card K = P.index := by
    have hbij : Function.Bijective (fun x : P × K => x.1.1 * x.2.1) := hPK
    have hprod : Nat.card P * Nat.card K = Nat.card H := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ hbij)
    have hidx := P.index_mul_card
    have hposP : 0 < Nat.card P := Nat.card_pos
    nlinarith
  have hKcop : Nat.Coprime p (Nat.card K) := by
    rw [hKcard]
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  have hK_nilp : Group.IsNilpotent K := by
    let fK : K →* (H ⧸ P) := (QuotientGroup.mk' P).comp K.subtype
    have hfK_inj : Function.Injective fK := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      have hkP : k.1 ∈ P := (QuotientGroup.eq_one_iff k.1).mp hk
      have hdisj : P ⊓ K = ⊥ := hPK.disjoint.eq_bot
      have hmem : k.1 ∈ P ⊓ K := ⟨hkP, k.2⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      exact Subtype.ext hmem
    have hfK_surj : Function.Surjective fK := by
      intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
      obtain ⟨⟨p0, k0⟩, hpk⟩ := hPK.2 h
      dsimp only at hpk
      refine ⟨k0, ?_⟩
      change QuotientGroup.mk' P k0.1 = QuotientGroup.mk' P h
      have hp1 : QuotientGroup.mk' P p0.1 = 1 := (QuotientGroup.eq_one_iff p0.1).mpr p0.2
      rw [← hpk, map_mul, hp1, one_mul]
    have heK : K ≃* (H ⧸ P) := MulEquiv.ofBijective fK ⟨hfK_inj, hfK_surj⟩
    have hHP_nilp : Group.IsNilpotent (H ⧸ P) := by
      let g : (H ⧸ V) →* (H ⧸ P) := QuotientGroup.map V P (MonoidHom.id H) hVP
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
        exact ⟨QuotientGroup.mk' V h, rfl⟩
      exact Group.nilpotent_of_surjective g hg_surj
    exact Group.nilpotent_of_mulEquiv heK.symm
  have hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V := by
    intro k hk x hx
    rw [← QuotientGroup.eq_one_iff (N := V)]
    change π (x⁻¹ * (k * x * k⁻¹)) = 1
    obtain ⟨kx, hkx⟩ := orderOf_eq_prime_pow_of_isPGroup hp.out Qbar.isPGroup' ⟨π x, hx⟩
    have hord_x : orderOf (π x) = p ^ kx := by
      rw [← hkx]
      exact Subgroup.orderOf_coe (⟨π x, hx⟩ : Qbar.toSubgroup)
    have hord_k_dvd : orderOf (π k) ∣ Nat.card K := by
      have h1 : orderOf (π k) ∣ orderOf (⟨k, hk⟩ : K) :=
        orderOf_map_dvd (π.comp K.subtype) ⟨k, hk⟩
      exact h1.trans (orderOf_dvd_natCard (x := (⟨k, hk⟩ : K)))
    have hcop_xk : Nat.Coprime (orderOf (π x)) (orderOf (π k)) := by
      rw [hord_x]
      exact (hKcop.coprime_dvd_right hord_k_dvd).pow_left kx
    have hcomm := commute_of_coprime_order_nilpotent hcop_xk
    simp only [map_mul, map_inv]
    calc (π x)⁻¹ * (π k * π x * (π k)⁻¹)
        = (π x)⁻¹ * (π x * π k * (π k)⁻¹) := by rw [← hcomm]
      _ = 1 := by group
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExp hexpAdd
  have hsmul : ∀ (a : ZMod p) (v : Additive V), a • v = a.val • v := fun _ _ => rfl
  have hAddFin : Finite (Additive V) := Subtype.finite
  letI : Fintype (Additive V) := Fintype.ofFinite (Additive V)
  let ρ : LinAction p H (Additive V) :=
    { act := fun g =>
        linearMapOfAddMonoidHom hsmul hsmul
          { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹,
              hVn.conj_mem _ (Additive.toMul v).2 g⟩
            map_zero' := by
              change Additive.ofMul (⟨g * 1 * g⁻¹, _⟩ : V) = Additive.ofMul 1
              congr 1; ext; simp
            map_add' := fun u v => by
              change Additive.ofMul (⟨g * ((Additive.toMul u).1 * (Additive.toMul v).1) * g⁻¹, _⟩ : V) =
                Additive.ofMul (⟨g * (Additive.toMul u).1 * g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹), _⟩ : V)
              congr 1; ext; group }
      act_one := by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1
        simp
      act_mul := fun g₁ g₂ => by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
          g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹
        group }
  have hρ_apply : ∀ (g : H) (v : Additive V),
      (Additive.toMul (ρ.act g v)).1 = g * (Additive.toMul v).1 * g⁻¹ := fun _ _ => rfl
  have hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) (Additive V), ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M := by
    intro K' _ W hWirr
    have hne0 : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hWirr.1 (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot (ZMod p)).mpr (hall v hv))
    obtain ⟨v0, hv0W, hv0ne⟩ := hne0
    have hex_coord : ∃ i : Fin n, (Additive.toMul v0).1.1 i ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hv0ne
      change v0 = Additive.ofMul 1
      have h1 : Additive.toMul v0 = 1 := Subtype.ext (Subtype.ext (funext hall))
      simpa using congrArg Additive.ofMul h1
    obtain ⟨i0, hi0⟩ := hex_coord
    let ker_i0 : Submodule (ZMod p) (Additive V) :=
      { carrier := {v : Additive V | (Additive.toMul v).1.1 i0 = 1}
        add_mem' := fun {a b} ha hb => by
          change (Additive.toMul a).1.1 i0 * (Additive.toMul b).1.1 i0 = 1
          rw [ha, hb, mul_one]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha => by
          rw [Set.mem_setOf_eq, hsmul]
          have hpow : (Additive.toMul (c.val • a)).1.1 i0 = ((Additive.toMul a).1.1 i0) ^ c.val := by
            have h1 : Additive.toMul (c.val • a) = (Additive.toMul a) ^ c.val := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow, ha, one_pow] }
    have hker_inv : ρ.IsInv K' ker_i0 := by
      intro k _ v hv
      change (Additive.toMul (ρ.act k v)).1.1 i0 = 1
      rw [hρ_apply]
      have hhv : (Additive.toMul v).1.1 i0 = 1 := hv
      simp [hhv]
    have hinf_bot : W ⊓ ker_i0 = ⊥ := by
      rcases hWirr.2.2 (W ⊓ ker_i0) inf_le_left (ρ.isInv_inf hWirr.2.1 hker_inv) with h0 | h1
      · exact h0
      · exfalso
        have hv0ker : v0 ∈ W ⊓ ker_i0 := h1.symm ▸ hv0W
        exact hi0 hv0ker.2
    let proj_i0 : K' →* G i0 := (Pi.evalMonoidHom G i0).comp (H.subtype.comp K'.subtype)
    have hker_le : proj_i0.ker ≤ (ρ.actionKer K' W).subgroupOf K' := by
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      refine ⟨k.2, fun w hw => ?_⟩
      have hdiff_in_W : ρ.act k.1 w - w ∈ W := W.sub_mem (hWirr.2.1 k.1 k.2 w hw) hw
      have hdiff_in_ker : ρ.act k.1 w - w ∈ ker_i0 := by
        change (Additive.toMul (ρ.act k.1 w - w)).1.1 i0 = 1
        have hsub : Additive.toMul (ρ.act k.1 w - w) = Additive.toMul (ρ.act k.1 w) / Additive.toMul w :=
          toMul_sub _ _
        rw [hsub, div_eq_mul_inv]
        have hki : k.1.1 i0 = 1 := hk
        simp [hρ_apply, hki]
      have h0 : ρ.act k.1 w - w = 0 :=
        (Submodule.mem_bot (ZMod p)).mp (hinf_bot ▸ ⟨hdiff_in_W, hdiff_in_ker⟩)
      exact sub_eq_zero.mp h0
    have hidx_le_ker : ((ρ.actionKer K' W).subgroupOf K').index ≤ proj_i0.ker.index :=
      Subgroup.index_antitone hker_le
    have hker_idx_eq : proj_i0.ker.index = Nat.card proj_i0.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange proj_i0).toEquiv
    calc ((ρ.actionKer K' W).subgroupOf K').index
        ≤ proj_i0.ker.index := hidx_le_ker
      _ = Nat.card proj_i0.range := hker_idx_eq
      _ ≤ Nat.card (G i0) := Subgroup.card_le_card_group _
      _ ≤ M := hGcard i0
  have : Module.Finite (ZMod p) (Additive V) := Module.Finite.of_finite
  have hfinrank_V : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) ≤
      n * (Nat.log 2 M + 1) := by
    have hcard_eq : Nat.card (Additive V) = p ^ Module.finrank (ZMod p) (Additive V) := by
      rw [Nat.card_eq_fintype_card]
      simpa [ZMod.card p] using Module.card_eq_pow_finrank (K := ZMod p) (V := Additive V)
    have hcard_V_le : Nat.card (Additive V) ≤ M ^ n := by
      have h1 : Nat.card (Additive V) = Nat.card V := rfl
      rw [h1]
      have h2 : Nat.card V ≤ Nat.card H := Subgroup.card_le_card_group V
      have h3 : Nat.card H ≤ Nat.card (∀ i : Fin n, G i) := Subgroup.card_le_card_group H
      have h4 : Nat.card (∀ i : Fin n, G i) ≤ M ^ n := by
        rw [Nat.card_pi]
        calc ∏ i : Fin n, Nat.card (G i) ≤ ∏ _i : Fin n, M :=
              Finset.prod_le_prod' (fun i _ => hGcard i)
          _ = M ^ n := by simp
      exact h2.trans (h3.trans h4)
    have hM_le : M ≤ 2 ^ (Nat.log 2 M + 1) := (Nat.lt_pow_succ_log_self (by norm_num) M).le
    have h2pow : 2 ^ Module.finrank (ZMod p) (Additive V) ≤ 2 ^ (n * (Nat.log 2 M + 1)) := by
      calc 2 ^ Module.finrank (ZMod p) (Additive V)
          ≤ p ^ Module.finrank (ZMod p) (Additive V) :=
            Nat.pow_le_pow_left hp.out.two_le _
        _ = Nat.card (Additive V) := hcard_eq.symm
        _ ≤ M ^ n := hcard_V_le
        _ ≤ (2 ^ (Nat.log 2 M + 1)) ^ n := Nat.pow_le_pow_left hM_le n
        _ = 2 ^ (n * (Nat.log 2 M + 1)) := by rw [← pow_mul, mul_comm]
    have hle_fr : Module.finrank (ZMod p) (Additive V) ≤ n * (Nat.log 2 M + 1) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
    simpa [finrank_top] using hle_fr
  let T : ℕ := Nat.sqrt n + 1
  obtain ⟨K_star, Y, X_add, hKs_le, hY_mem, hY_card, hY_eq, hX_card, hX_span⟩ :=
    ρ.iterative_kernel_descent hKcop (by omega : 1 ≤ T) hker_bound
  have hdiv_bound : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T ≤
      (Nat.log 2 M + 1) * (Nat.sqrt n + 1) := by
    have hn_le : n ≤ T * T := (Nat.lt_succ_sqrt n).le
    calc Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T
        ≤ (n * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right hfinrank_V
      _ ≤ (T * T * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right (Nat.mul_le_mul_right _ hn_le)
      _ = ((Nat.log 2 M + 1) * T * T) / T := by ring_nf
      _ = (Nat.log 2 M + 1) * T := Nat.mul_div_cancel _ (by omega)
  let CP : Subgroup H :=
    { carrier := {x : H | x ∈ P ∧ ∀ k ∈ K_star, k * x * k⁻¹ = x}
      mul_mem' := fun {a b} ha hb => ⟨P.mul_mem ha.1 hb.1, fun k hk => by
        calc k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
          _ = a * b := by rw [ha.2 k hk, hb.2 k hk]⟩
      one_mem' := ⟨P.one_mem, fun k _ => by group⟩
      inv_mem' := fun {a} ha => ⟨P.inv_mem ha.1, fun k hk => by
        calc k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [ha.2 k hk]⟩ }
  have hCP_le_P : CP ≤ P := fun _ h => h.1
  have hCP_pgroup : IsPGroup p CP := fun x => by
    obtain ⟨k, hk⟩ := hP_pgroup ⟨x.1, x.2.1⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  have : Group.IsNilpotent CP := hCP_pgroup.isNilpotent
  have : Group.IsNilpotent K_star := by
    have : Group.IsNilpotent (K_star.subgroupOf K) := inferInstance
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hKs_le)
  let A : Subgroup H := CP ⊔ K_star
  have hA_nilp : Group.IsNilpotent A :=
    isNilpotent_sup_of_commute CP K_star (fun a ha b hb => by
      have h1 := ha.2 b hb
      calc a * b = (b * a * b⁻¹) * b := by rw [h1]
        _ = b * a := by group)
  let X_V : Finset H := X_add.image (fun v => (Additive.toMul v).1)
  refine ⟨A, Y ∪ X_V, hA_nilp, ?_, ?_⟩
  · calc (Y ∪ X_V).card ≤ Y.card + X_V.card := Finset.card_union_le _ _
      _ ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T) * Nat.log 2 M +
          X_add.card := add_le_add hY_card Finset.card_image_le
      _ ≤ ((Nat.log 2 M + 1) * T) * Nat.log 2 M + T :=
          add_le_add (Nat.mul_le_mul_right _ hdiv_bound) hX_card
      _ = ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * T := by ring
  · let L : Subgroup H := A ⊔ Subgroup.closure ((Y ∪ X_V : Finset H) : Set H)
    have hCP_le_L : CP ≤ L := le_sup_left.trans le_sup_left
    have hKs_le_L : K_star ≤ L := le_sup_right.trans le_sup_left
    have hY_le_L : Subgroup.closure (Y : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)).trans le_sup_right
    have hXV_le_L : Subgroup.closure (X_V : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_right)).trans le_sup_right
    have hK_le_L : K ≤ L := hY_eq ▸ sup_le hKs_le_L hY_le_L
    have hV_le_L : V ≤ L := by
      intro v hv
      have hv_top : Additive.ofMul (⟨v, hv⟩ : V) ∈ ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X_add := by
        rw [hX_span]; trivial
      rw [Submodule.mem_sup] at hv_top
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := hv_top
      have hu₁_L : (Additive.toMul u₁).1 ∈ L := by
        refine hCP_le_L ⟨hVP (Additive.toMul u₁).2, fun k hk => ?_⟩
        have hfix := hu₁ k hk
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hfix
        rw [hρ_apply] at h1
        exact h1
      have hu₂_L : ∀ z ∈ ρ.kSpan K_star X_add, (Additive.toMul z).1 ∈ L := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨k, hk, x, hx, rfl⟩
          have hx_in : (Additive.toMul x).1 ∈ L :=
            hXV_le_L (subset_closure (Finset.mem_image_of_mem _ hx))
          have hk_in : k ∈ L := hKs_le_L hk
          rw [hρ_apply]
          exact L.mul_mem (L.mul_mem hk_in hx_in) (L.inv_mem hk_in)
        | zero => exact L.one_mem
        | add a b _ _ ha hb =>
          have hadd : (Additive.toMul (a + b)).1 = (Additive.toMul a).1 * (Additive.toMul b).1 := rfl
          rw [hadd]
          exact L.mul_mem ha hb
        | smul c a _ ha =>
          rw [hsmul]
          have hpow : (Additive.toMul (c.val • a)).1 = (Additive.toMul a).1 ^ c.val := by
            have h1 := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow]
          exact L.pow_mem ha c.val
      have hmul : (Additive.toMul u₁).1 * (Additive.toMul u₂).1 = v := by
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hu_sum
        simpa using h1
      rw [← hmul]
      exact L.mul_mem hu₁_L (hu₂_L u₂ hu₂)
    have hKs_cop : Nat.Coprime p (Nat.card K_star) :=
      hKcop.coprime_dvd_right (Subgroup.card_dvd_of_le hKs_le)
    have hP_le_L : P ≤ L := by
      intro x hx
      obtain ⟨w, hwV, hfix⟩ := coprime_lift_centralizer V P K_star hVcomm hVexp hKs_cop
        (fun k hk => hKP k (hKs_le hk)) x hx
      have hxw_CP : x * w ∈ CP := ⟨P.mul_mem hx (hVP hwV), hfix⟩
      have hxw_L : x * w ∈ L := hCP_le_L hxw_CP
      have hw_L : w ∈ L := hV_le_L hwV
      have heq : (x * w) * w⁻¹ = x := by group
      rw [← heq]
      exact L.mul_mem hxw_L (L.inv_mem hw_L)
    rw [eq_top_iff, ← Subgroup.IsComplement'.sup_eq_top hPK]
    exact sup_le hP_le_L hK_le_L

/- Section 5: Abelian Normal Subgroup Lemma (Prime-Power Peeling) -/

def powSubgroup {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : Subgroup G where
  carrier := {x : G | ∃ y ∈ N, y ^ p = x}
  mul_mem' := fun {a b} ⟨y₁, hy₁, hy₁eq⟩ ⟨y₂, hy₂, hy₂eq⟩ =>
    ⟨y₁ * y₂, N.mul_mem hy₁ hy₂, by
      rw [← hy₁eq, ← hy₂eq]
      exact Commute.mul_pow (hcomm y₁ hy₁ y₂ hy₂) p⟩
  one_mem' := ⟨1, N.one_mem, one_pow p⟩
  inv_mem' := fun {a} ⟨y, hy, hyeq⟩ => ⟨y⁻¹, N.inv_mem hy, by rw [inv_pow, hyeq]⟩

lemma powSubgroup_le {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : powSubgroup N p hcomm ≤ N := by
  rintro x ⟨y, hy, rfl⟩
  exact N.pow_mem hy p

lemma powSubgroup_normal {G : Type*} [Group G] (N : Subgroup G) [hNn : N.Normal] (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : (powSubgroup N p hcomm).Normal where
  conj_mem := fun a ⟨y, hy, hyeq⟩ g =>
    ⟨g * y * g⁻¹, hNn.conj_mem y hy g, by rw [conj_pow, hyeq]⟩

lemma card_powSubgroup_lt {G : Type*} [Group G] [Finite G] (N : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hdvd : p ∣ Nat.card N) :
    Nat.card (powSubgroup N p hcomm) < Nat.card N := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype N := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let f : N →* powSubgroup N p hcomm :=
    { toFun := fun a => ⟨a.1 ^ p, ⟨a.1, a.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        exact Commute.mul_pow (hcomm a.1 a.2 b.1 b.2) p }
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hcard_eq : Nat.card N = Nat.card (powSubgroup N p hcomm) * Nat.card f.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [h1, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv]
  have hy_ker : y ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change y.1 ^ p = 1
    have h1 : y ^ p = 1 := by rw [← hy_ord]; exact pow_orderOf_eq_one y
    exact congrArg Subtype.val h1
  have hy_ne1 : y ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hy_ord
    exact hp.ne_one hy_ord.symm
  have hker_ge2 : 2 ≤ Nat.card f.ker := by
    have h1_mem : (1 : N) ∈ f.ker := f.ker.one_mem
    let e : Fin 2 → f.ker := ![⟨1, h1_mem⟩, ⟨y, hy_ker⟩]
    have hinj : Function.Injective e := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [e, hy_ne1.symm]
    simpa using Nat.card_le_card_of_injective e hinj
  have hpos : 0 < Nat.card (powSubgroup N p hcomm) := Nat.card_pos
  nlinarith

lemma peel_one_prime {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Ni : ∀ i, Subgroup (G i)) [hNin : ∀ i, (Ni i).Normal]
    (hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a)
    (H : Subgroup (∀ i, G i))
    (N : Subgroup H)
    (hNdef : ∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i)
    [N.Normal]
    [Group.IsNilpotent (H ⧸ N)] :
    let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
    ∃ (H' : Subgroup (∀ i, G i)) (X : Finset H),
      H' ≤ H ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ ∧
      ∃ (K' : Subgroup H') (_ : K'.Normal),
        (∀ h : H', h ∈ K' ↔ ∀ i, h.1 i ∈ Ki i) ∧
        Group.IsNilpotent (H' ⧸ K') := by
  classical
  let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
  have hKin : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
  letI : ∀ i, (Ki i).Normal := hKin
  let Gbar : Fin n → Type _ := fun i => G i ⧸ Ki i
  let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ki i)
  let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
  let Hbar : Subgroup (∀ i, Gbar i) := H.map q
  let Vi : ∀ i, Subgroup (Gbar i) := fun i => (Ni i).map (q_i i)
  have hVin : ∀ i, (Vi i).Normal := fun i =>
    Subgroup.Normal.map (hNin i) (q_i i) (QuotientGroup.mk'_surjective (Ki i))
  letI : ∀ i, (Vi i).Normal := hVin
  have hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a := by
    intro i a ha b hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hNicomm i x hx y hy]
  have hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1 := by
    intro i a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (x ^ p)).mpr ⟨x, hx, rfl⟩
  have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
    intro i
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ki i)
    have hpos : 0 < Nat.card (Ki i) := Nat.card_pos
    have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
    exact hle.trans (hGcard i)
  let qH : H →* Hbar := q.subgroupMap H
  have hqH_surj : Function.Surjective qH := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let V : Subgroup Hbar :=
    { carrier := {h : Hbar | ∀ i, h.1 i ∈ Vi i}
      mul_mem' := fun {a b} ha hb i => (Vi i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Vi i).one_mem
      inv_mem' := fun {a} ha i => (Vi i).inv_mem (ha i) }
  haveI : V.Normal :=
    { conj_mem := fun a ha g i => (hVin i).conj_mem _ (ha i) (g.1 i) }
  have hN_eq_comap : N = V.comap qH := by
    ext h
    rw [hNdef h]
    change (∀ i, h.1 i ∈ Ni i) ↔ ∀ i, q_i i (h.1 i) ∈ (Ni i).map (q_i i)
    constructor
    · intro hi i; exact ⟨h.1 i, hi i, rfl⟩
    · intro hi i
      rcases hi i with ⟨y, hy, hyq⟩
      have hdiv : y⁻¹ * h.1 i ∈ Ki i := by
        rw [← QuotientGroup.eq_one_iff (N := Ki i)]
        change q_i i (y⁻¹ * h.1 i) = 1
        rw [map_mul, map_inv, hyq, inv_mul_cancel]
      have hmem : y * (y⁻¹ * h.1 i) ∈ Ni i :=
        (Ni i).mul_mem hy (powSubgroup_le (Ni i) p (hNicomm i) hdiv)
      simpa using hmem
  have hHV_nilp : Group.IsNilpotent (Hbar ⧸ V) := by
    let φ : (H ⧸ N) →* (Hbar ⧸ V) :=
      QuotientGroup.map N V qH (by rw [hN_eq_comap])
    have hφ_surj : Function.Surjective φ := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
      obtain ⟨h, rfl⟩ := hqH_surj y
      exact ⟨QuotientGroup.mk' N h, rfl⟩
    exact Group.nilpotent_of_surjective φ hφ_surj
  obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ :=
    atomic_elem_abelian_step hM Gbar hGbar_card Vi hVicomm hViexp Hbar V (fun _ => Iff.rfl)
  let A_H : Subgroup H := Abar.comap qH
  let H' : Subgroup (∀ i, G i) := A_H.map H.subtype
  have hH'le : H' ≤ H := by rintro x ⟨h, -, rfl⟩; exact h.2
  have hsub_eq : H'.subgroupOf H = A_H := by
    ext x
    simp only [Subgroup.mem_subgroupOf, H', Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hlift_ex : ∀ z : Hbar, ∃ h : H, qH h = z := hqH_surj
  choose lift hlift using hlift_ex
  let X : Finset H := Xbar.image lift
  have hXcard : X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
    Finset.card_image_le.trans hXbar_card
  have hXeq : H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ := by
    rw [hsub_eq, eq_top_iff]
    intro h _
    have hmem : qH h ∈ Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by rw [hXbar_eq]; trivial
    have hker_le : qH.ker ≤ A_H := fun x hx => by
      change qH x ∈ Abar
      rw [MonoidHom.mem_ker.mp hx]
      exact Abar.one_mem
    have hmap_eq : (A_H ⊔ Subgroup.closure (X : Set H)).map qH =
        Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqH_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
      · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
    rw [← hmap_eq] at hmem
    rcases hmem with ⟨h', hh', hqeq⟩
    have hdiff : h'⁻¹ * h ∈ qH.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
    have h1 : h' * (h'⁻¹ * h) ∈ A_H ⊔ Subgroup.closure (X : Set H) :=
      (A_H ⊔ Subgroup.closure (X : Set H)).mul_mem hh' (Subgroup.mem_sup_left (hker_le hdiff))
    simpa using h1
  let K' : Subgroup H' :=
    { carrier := {h : H' | ∀ i, h.1 i ∈ Ki i}
      mul_mem' := fun {a b} ha hb i => (Ki i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Ki i).one_mem
      inv_mem' := fun {a} ha i => (Ki i).inv_mem (ha i) }
  have hK'n : K'.Normal :=
    { conj_mem := fun a ha g i => (hKin i).conj_mem _ (ha i) (g.1 i) }
  letI : K'.Normal := hK'n
  let φ' : H' →* Abar :=
    { toFun := fun h => ⟨qH ⟨h.1, hH'le h.2⟩, by
        have hmem : (⟨h.1, hH'le h.2⟩ : H) ∈ A_H := by
          rw [← hsub_eq]; exact h.2
        exact hmem⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i 1 = 1
        exact map_one (q_i i)
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
        exact map_mul (q_i i) _ _ }
  have hφ'_ker : φ'.ker = K' := by
    ext h
    simp only [MonoidHom.mem_ker, K', Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hk i
      have h1 := congrArg (fun z : Abar => z.1.1 i) hk
      exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
    · intro hi
      apply Subtype.ext; apply Subtype.ext; funext i
      exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
  have hK'_nilp : Group.IsNilpotent (H' ⧸ K') := by
    let e : (H' ⧸ K') ≃* φ'.range :=
      (QuotientGroup.quotientMulEquivOfEq hφ'_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ')
    haveI : Group.IsNilpotent Abar := hAbar_nilp
    haveI : Group.IsNilpotent φ'.range := inferInstance
    exact Group.nilpotent_of_mulEquiv e.symm
  exact ⟨H', X, hH'le, hXcard, hXeq, K', hK'n, fun _ => Iff.rfl, hK'_nilp⟩

lemma abelian_normal_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ m : ℕ, 1 ≤ m →
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
    ∀ (Ni : ∀ i, Subgroup (G i)) [∀ i, (Ni i).Normal],
      (∀ i, Nat.card (Ni i) ≤ m) →
      (∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a) →
    ∀ (H : Subgroup (∀ i, G i)) (N : Subgroup H) [N.Normal],
      (∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i) →
      Group.IsNilpotent (H ⧸ N) →
      ∃ (A : Subgroup H) (X : Finset H),
        Group.IsNilpotent A ∧
        X.card ≤ (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) ∧
        A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G _ _ hGcard Ni _ hNicard hNicomm H N _ hNdef hHN_nilp
    classical
    by_cases hm1 : m = 1
    · have hNbot : N = ⊥ := by
        rw [eq_bot_iff]
        intro h hh
        rw [Subgroup.mem_bot]
        ext i
        have hi : h.1 i ∈ Ni i := (hNdef h).mp hh i
        have hcard1 : Nat.card (Ni i) = 1 := by
          have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
          have hle := hNicard i
          omega
        haveI : Subsingleton (Ni i) := (Nat.card_eq_one_iff_unique.mp hcard1).1
        have h1 : (⟨h.1 i, hi⟩ : Ni i) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val h1
      have : Group.IsNilpotent H :=
        Group.nilpotent_of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hNbot).trans
          QuotientGroup.quotientBot)
      exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
    · by_cases hlt : ∀ i, Nat.card (Ni i) ≤ m - 1
      · obtain ⟨A, X, hAnilp, hXcard, hXeq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ni hlt hNicomm H N hNdef hHN_nilp
        refine ⟨A, X, hAnilp, hXcard.trans ?_, hXeq⟩
        exact Nat.mul_le_mul_right _ (by omega)
      · push Not at hlt
        obtain ⟨i0, hi0⟩ := hlt
        have hp_ex : ∃ p, p.Prime ∧ p ∣ m := Nat.exists_prime_and_dvd (by omega)
        obtain ⟨p, hp, hpm⟩ := hp_ex
        haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨H', X₁, hH'le, hX₁card, hX₁eq, K', hK'norm, hK'def, hH'K'_nilp⟩ :=
          peel_one_prime (p := p) hM G hGcard Ni hNicomm H N hNdef
        let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
        haveI : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
        have hKicard : ∀ i, Nat.card (Ki i) ≤ m - 1 := by
          intro i
          by_cases heq : Nat.card (Ni i) = m
          · have hlt_i : Nat.card (Ki i) < Nat.card (Ni i) :=
              card_powSubgroup_lt (Ni i) hp (hNicomm i) (heq.symm ▸ hpm)
            omega
          · have hle_i : Nat.card (Ki i) ≤ Nat.card (Ni i) :=
              Subgroup.card_le_of_le (powSubgroup_le (Ni i) p (hNicomm i))
            have := hNicard i
            omega
        have hKicomm : ∀ i, ∀ a ∈ Ki i, ∀ b ∈ Ki i, a * b = b * a := fun i a ha b hb =>
          hNicomm i a (powSubgroup_le _ _ _ ha) b (powSubgroup_le _ _ _ hb)
        obtain ⟨A', X₂, hA'nilp, hX₂card, hX₂eq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ki hKicard hKicomm H' K' hK'def hH'K'_nilp
        let incl : H' →* H := Subgroup.inclusion hH'le
        let A : Subgroup H := A'.map incl
        have hAnilp : Group.IsNilpotent A := by
          have hsurj : Function.Surjective (incl.subgroupMap A') := by
            rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
          exact Group.nilpotent_of_surjective _ hsurj
        let X₂H : Finset H := X₂.image incl
        refine ⟨A, X₂H ∪ X₁, hAnilp, ?_, ?_⟩
        · have hm_eq : (m - 1 - 1) + 1 = m - 1 := by omega
          calc (X₂H ∪ X₁).card ≤ X₂H.card + X₁.card := Finset.card_union_le _ _
            _ ≤ X₂.card + X₁.card := add_le_add Finset.card_image_le le_rfl
            _ ≤ (m - 1 - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
                ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
                add_le_add hX₂card hX₁card
            _ = ((m - 1 - 1) + 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                ring
            _ = (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                rw [hm_eq]
        · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
          have hA_X2 : A ⊔ Subgroup.closure (X₂H : Set H) = H'.subgroupOf H := by
            have h1 : (A' ⊔ Subgroup.closure (X₂ : Set H')).map incl = (⊤ : Subgroup H').map incl := by
              rw [hX₂eq]
            rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
            have htop_map : (⊤ : Subgroup H').map incl = H'.subgroupOf H := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
              exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
            simpa [A, X₂H, Finset.coe_image, htop_map] using h1
          rw [hA_X2, hX₁eq]

/- Section 6: Derived-Length Induction and Permutation Orbit Embedding -/

lemma derived_length_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ d : ℕ,
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
      (∀ i, derivedSeries (G i) d = ⊥) →
    ∀ (S : Subgroup (∀ i, G i)),
      ∃ (A : Subgroup S) (X : Finset S),
        Group.IsNilpotent A ∧
        X.card ≤ d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) ∧
        A ⊔ Subgroup.closure (X : Set S) = ⊤ := by
  intro d
  induction d with
  | zero =>
    intro G _ _ _ hder S
    have hbot : ∀ i, ∀ g : G i, g = 1 := fun i g => by
      have h1 : g ∈ derivedSeries (G i) 0 := by rw [derivedSeries_zero]; trivial
      rw [hder i, Subgroup.mem_bot] at h1
      exact h1
    haveI : Subsingleton S := ⟨fun a b => Subtype.ext (funext fun i => (hbot i _).trans (hbot i _).symm)⟩
    have : Group.IsNilpotent S := inferInstance
    exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
  | succ d ih =>
    intro G _ _ hGcard hder S
    classical
    let Ni : ∀ i, Subgroup (G i) := fun i => derivedSeries (G i) d
    have hNin : ∀ i, (Ni i).Normal := fun i => derivedSeries_normal (G := G i) d
    letI : ∀ i, (Ni i).Normal := hNin
    have hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a := by
      intro i a ha b hb
      open scoped commutatorElement in
      have hcomm : ⁅a, b⁆ ∈ derivedSeries (G i) (d + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      open scoped commutatorElement in
      rw [hder i, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact hcomm
    have hNicard : ∀ i, Nat.card (Ni i) ≤ M :=
      fun i => (Subgroup.card_le_card_group (Ni i)).trans (hGcard i)
    let Gbar : Fin n → Type _ := fun i => G i ⧸ Ni i
    let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ni i)
    let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
    have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
      intro i
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ni i)
      have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
      have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
      exact hle.trans (hGcard i)
    have hGbar_der : ∀ i, derivedSeries (Gbar i) d = ⊥ := by
      intro i
      have hmap := map_derivedSeries_eq (f := q_i i) (QuotientGroup.mk'_surjective (Ni i)) d
      rw [← hmap, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff x).mpr hx
    let Sbar : Subgroup (∀ i, Gbar i) := S.map q
    obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ := ih Gbar hGbar_card hGbar_der Sbar
    let qS : S →* Sbar := q.subgroupMap S
    have hqS_surj : Function.Surjective qS := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let A_S : Subgroup S := Abar.comap qS
    let H : Subgroup (∀ i, G i) := A_S.map S.subtype
    have hHle : H ≤ S := by rintro x ⟨s, -, rfl⟩; exact s.2
    have hsub_eq : H.subgroupOf S = A_S := by
      ext x
      simp only [Subgroup.mem_subgroupOf, H, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hqS_surj' : ∀ z : Sbar, ∃ s : S, qS s = z := hqS_surj
    choose lift hlift using hqS_surj'
    let X₁ : Finset S := Xbar.image lift
    have hX₁eq : H.subgroupOf S ⊔ Subgroup.closure (X₁ : Set S) = ⊤ := by
      rw [hsub_eq, eq_top_iff]
      intro s _
      have hmem : qS s ∈ Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by rw [hXbar_eq]; trivial
      have hker_le : qS.ker ≤ A_S := fun x hx => by
        change qS x ∈ Abar
        rw [MonoidHom.mem_ker.mp hx]
        exact Abar.one_mem
      have hmap_eq : (A_S ⊔ Subgroup.closure (X₁ : Set S)).map qS =
          Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by
        rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqS_surj,
          MonoidHom.map_closure]
        congr 2
        ext z
        simp only [Set.mem_image, Finset.mem_coe, X₁, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
        · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
      rw [← hmap_eq] at hmem
      rcases hmem with ⟨s', hs', hqeq⟩
      have hdiff : s'⁻¹ * s ∈ qS.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
      have h1 : s' * (s'⁻¹ * s) ∈ A_S ⊔ Subgroup.closure (X₁ : Set S) :=
        (A_S ⊔ Subgroup.closure (X₁ : Set S)).mul_mem hs' (Subgroup.mem_sup_left (hker_le hdiff))
      simpa using h1
    let N : Subgroup H :=
      { carrier := {h : H | ∀ i, h.1 i ∈ Ni i}
        mul_mem' := fun {a b} ha hb i => (Ni i).mul_mem (ha i) (hb i)
        one_mem' := fun i => (Ni i).one_mem
        inv_mem' := fun {a} ha i => (Ni i).inv_mem (ha i) }
    haveI : N.Normal :=
      { conj_mem := fun a ha g i => (hNin i).conj_mem _ (ha i) (g.1 i) }
    let φ : H →* Abar :=
      { toFun := fun h => ⟨qS ⟨h.1, hHle h.2⟩, by
          have hmem : (⟨h.1, hHle h.2⟩ : S) ∈ A_S := by rw [← hsub_eq]; exact h.2
          exact hmem⟩
        map_one' := by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i 1 = 1
          exact map_one (q_i i)
        map_mul' := fun a b => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
          exact map_mul (q_i i) _ _ }
    have hφ_ker : φ.ker = N := by
      ext h
      simp only [MonoidHom.mem_ker, N, Subgroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · intro hk i
        have h1 := congrArg (fun z : Abar => z.1.1 i) hk
        exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
      · intro hi
        apply Subtype.ext; apply Subtype.ext; funext i
        exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
    have hHN_nilp : Group.IsNilpotent (H ⧸ N) := by
      let e : (H ⧸ N) ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
      haveI : Group.IsNilpotent Abar := hAbar_nilp
      haveI : Group.IsNilpotent φ.range := inferInstance
      exact Group.nilpotent_of_mulEquiv e.symm
    obtain ⟨A_H, X₂, hAH_nilp, hX₂card, hX₂eq⟩ :=
      abelian_normal_step hM M hM G hGcard Ni hNicard hNicomm H N (fun _ => Iff.rfl) hHN_nilp
    let incl : H →* S := Subgroup.inclusion hHle
    let A : Subgroup S := A_H.map incl
    have hAnilp : Group.IsNilpotent A := by
      have hsurj : Function.Surjective (incl.subgroupMap A_H) := by
        rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X₂S : Finset S := X₂.image incl
    refine ⟨A, X₂S ∪ X₁, hAnilp, ?_, ?_⟩
    · calc (X₂S ∪ X₁).card ≤ X₂S.card + X₁.card := Finset.card_union_le _ _
        _ ≤ X₂.card + Xbar.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
            d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) :=
            add_le_add hX₂card hXbar_card
        _ = (d + 1) * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) := by
            ring
    · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
      have hA_X2 : A ⊔ Subgroup.closure (X₂S : Set S) = H.subgroupOf S := by
        have h1 : (A_H ⊔ Subgroup.closure (X₂ : Set H)).map incl = (⊤ : Subgroup H).map incl := by
          rw [hX₂eq]
        rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
        have htop_map : (⊤ : Subgroup H).map incl = H.subgroupOf S := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
          exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
        simpa [A, X₂S, Finset.coe_image, htop_map] using h1
      rw [hA_X2, hX₁eq]

end Erdos1162H1Proof

theorem OMA.Lane.seedBound : OMA.Lane.SeedBound := by
  intro C
  classical
  let M : ℕ := max 1 (Nat.factorial C)
  have hM : 1 ≤ M := le_max_left 1 _
  let B_nat : ℕ := 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))
  refine ⟨(B_nat : ℝ), Nat.cast_nonneg B_nat, ?_⟩
  intro n D hDsolv horb
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by simp, fun S => ?_⟩
    haveI : Subsingleton D := by
      refine ⟨fun a b => Subtype.ext (Equiv.ext fun i => i.elim0)⟩
    haveI : Subsingleton S := inferInstance
    have : Group.IsNilpotent S := inferInstance
    exact ⟨S, Fin.elim0, inferInstance, by simp⟩
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let k : ℕ := M * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)))
    have hk_le : (k : ℝ) ≤ (B_nat : ℝ) * Real.sqrt n := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn_pos
      have hnsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      have h1 : (Nat.sqrt n + 1 : ℝ) ≤ 2 * Real.sqrt n := by linarith
      have hk_eq : (k : ℝ) = (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) *
          (Nat.sqrt n + 1 : ℝ) := by
        dsimp [k]; push_cast; ring
      have hB_eq : (B_nat : ℝ) = 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) := by
        dsimp [B_nat]; push_cast; ring
      rw [hk_eq, hB_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))]
    refine ⟨k, hk_le, fun S => ?_⟩
    let actOrb (i : Fin n) : D →* Equiv.Perm (MulAction.orbit D i) :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g * d, by change (g * d) • i = g.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            invFun := fun x => ⟨g⁻¹.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g⁻¹ * d, by change (g⁻¹ * d) • i = g⁻¹.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp }
    let G : Fin n → Type := fun i => (actOrb i).range
    have hGcard : ∀ i, Nat.card (G i) ≤ M := fun i => by
      have h1 : Nat.card (G i) ≤ Nat.card (Equiv.Perm (MulAction.orbit D i)) :=
        Subgroup.card_le_card_group (actOrb i).range
      have h2 : Nat.card (Equiv.Perm (MulAction.orbit D i)) =
          Nat.factorial (Nat.card (MulAction.orbit D i)) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]
      have h3 : Nat.factorial (Nat.card (MulAction.orbit D i)) ≤ Nat.factorial C :=
        Nat.factorial_le (horb i).le
      exact h1.trans (h2 ▸ h3.trans (le_max_right 1 _))
    have hGsolv : ∀ i, Group.IsSolvable (G i) := fun i => by
      have hsurj : Function.Surjective (actOrb i).rangeRestrict := (actOrb i).rangeRestrict_surjective
      exact Group.isSolvable_of_surjective hsurj
    have hGder : ∀ i, derivedSeries (G i) M = ⊥ := fun i => by
      haveI := hGsolv i
      exact Erdos1162H1Proof.derivedSeries_eq_bot_of_card_le (hGcard i)
    let emb : D →* (∀ i : Fin n, G i) :=
      Pi.monoidHom fun i => (actOrb i).rangeRestrict
    have hemb_inj : Function.Injective emb := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have hi := congrArg (fun f : ∀ j : Fin n, G j => (f i).1 ⟨i, MulAction.mem_orbit_self i⟩) hg
      exact congrArg Subtype.val hi
    let S' : Subgroup (∀ i, G i) := S.map emb
    obtain ⟨A', X', hA'nilp, hX'card, hX'eq⟩ :=
      Erdos1162H1Proof.derived_length_step hM M G hGcard hGder S'
    let eS : S ≃* S' := MulEquiv.ofBijective (emb.subgroupMap S)
      ⟨fun a b hab => Subtype.ext (hemb_inj (congrArg Subtype.val hab)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    let A_S : Subgroup S := A'.comap eS.toMonoidHom
    let A : Subgroup D := A_S.map S.subtype
    have hAnilp : Group.IsNilpotent A := by
      haveI : Group.IsNilpotent A_S :=
        Group.nilpotent_of_mulEquiv ((eS.subgroupMap A_S).trans
          (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective eS.surjective A'))).symm
      have hsurj : Function.Surjective (S.subtype.subgroupMap A_S) := by
        rintro ⟨x, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X_S : Finset S := X'.image eS.symm
    have hXS_card : X_S.card ≤ k := Finset.card_image_le.trans hX'card
    let eX : Fin X_S.card ≃ X_S := (Fintype.equivFinOfCardEq (Fintype.card_coe X_S)).symm
    let x : Fin k → D := fun j =>
      if hj : j.val < X_S.card then (eX ⟨j.val, hj⟩).1.1 else 1
    refine ⟨A, x, hAnilp, ?_⟩
    have hAx_le : A ⊔ Subgroup.closure (Set.range x) ≤ S := by
      refine sup_le (by rintro d ⟨s, -, rfl⟩; exact s.2) ?_
      rw [Subgroup.closure_le]
      rintro d ⟨j, rfl⟩
      dsimp only [x]
      split_ifs with hj
      · exact (eX ⟨j.val, hj⟩).1.2
      · exact S.one_mem
    refine le_antisymm hAx_le ?_
    intro d hd
    have hmem' : eS ⟨d, hd⟩ ∈ A' ⊔ Subgroup.closure (X' : Set S') := by rw [hX'eq]; trivial
    have hmap : (A_S ⊔ Subgroup.closure (X_S : Set S)).map eS.toMonoidHom =
        A' ⊔ Subgroup.closure (X' : Set S') := by
      have heS_surj : Function.Surjective eS.toMonoidHom := eS.surjective
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective heS_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X_S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hz; exact ⟨eS.symm z, ⟨z, hz, rfl⟩, by simp⟩
    rw [← hmap] at hmem'
    rcases hmem' with ⟨s, hs, hse⟩
    have hsd : s = ⟨d, hd⟩ := eS.injective hse
    rw [hsd] at hs
    have hsub : (A_S ⊔ Subgroup.closure (X_S : Set S)).map S.subtype ≤
        A ⊔ Subgroup.closure (Set.range x) := by
      rw [Subgroup.map_sup, MonoidHom.map_closure]
      refine sup_le le_sup_left ?_
      refine (Subgroup.closure_mono ?_).trans le_sup_right
      rintro u ⟨t, ht, rfl⟩
      let idx := eX.symm ⟨t, ht⟩
      refine ⟨⟨idx.val, idx.isLt.trans_le hXS_card⟩, ?_⟩
      simp [x, idx]
    exact hsub ⟨⟨d, hd⟩, hs, rfl⟩

/- Applying the seed lemma to arbitrary groups with bounded orbits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical

abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)
variable {n C : ℕ}

def short (C : ℕ) (H : Subgroup (Sym n)) : Prop :=
  ∀ x : Fin n, len H x < C

theorem short_detect {H : Subgroup (Sym n)} (hh : short C H) : detected H (Sym C) := by
  intro g hg
  have hx : ∃ x : Fin n, (g : Sym n) x ≠ x := by
    by_contra! h
    exact hg (Subtype.ext (Equiv.ext h))
  obtain ⟨x,hx⟩ := hx
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := orbit H x) (β := Fin C)
    (by simpa only [Fintype.card_fin,Nat.card_eq_fintype_card,len] using (hh x).le)
  let f := MulAction.toPermHom H (orbit H x)
  refine ⟨(Equiv.Perm.viaEmbeddingHom e).comp f, fun he => ?_⟩
  have he' : f g = 1 :=
    Equiv.Perm.viaEmbeddingHom_injective e (he.trans (map_one _).symm)
  exact hx (congrArg (fun p : Equiv.Perm (orbit H x) => (p ⟨x,mem_orbit_self _⟩).val) he')

theorem short_solvable {H : Subgroup (Sym n)} (hh : short C H) :
    ∃ (D : Subgroup (Sym n)) (v : Sym C → Sym n),
      Group.IsSolvable D ∧ D ≤ H ∧ (∀ i, v i ∈ H) ∧
        H ≤ D ⊔ Subgroup.closure (Set.range v) := by
  obtain ⟨S,z,hS,hs⟩ := local_reduced (Sym C) _ H rfl (short_detect hh)
  let D := S.map H.subtype
  let v : Sym C → Sym n := fun i => z i
  let L := D ⊔ Subgroup.closure (Set.range v)
  have hD : Group.IsSolvable D := by
    let e := S.equivMapOfInjective H.subtype H.subtype_injective
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  refine ⟨D,v,hD,Subgroup.map_subtype_le _,fun i => (z i).2,?_⟩
  have hSL : S ≤ L.subgroupOf H := fun y hy => Subgroup.mem_sup_left
    (show (y : Sym n) ∈ D from ⟨y,hy,rfl⟩)
  have hz (i : Sym C) : z i ∈ L.subgroupOf H := by
    change v i ∈ L
    exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i,rfl⟩)
  have ht := hs _ hSL hz
  intro y hy
  have h : (⟨y,hy⟩ : H) ∈ L.subgroupOf H := by rw [ht]; trivial
  exact h

def SeedAt (C : ℕ) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Subgroup (Sym n)), Group.IsSolvable D → short C D →
    ∃ k : ℕ, (k : ℝ) ≤ B * Real.sqrt n ∧
      ∀ S : Subgroup D, ∃ (A : Subgroup D) (x : Fin k → D),
        Group.IsNilpotent A ∧ A ⊔ Subgroup.closure (Set.range x) = S

theorem short_seed {B : ℝ} (hB : SeedAt C B) {H : Subgroup (Sym n)} (hh : short C H) :
    ∃ (N : Subgroup (Sym n)) (Y : Finset (Sym n)),
      Group.IsNilpotent N ∧ N ≤ H ∧ (Y : Set (Sym n)) ⊆ H ∧
      (Y.card : ℝ) ≤ B * Real.sqrt n + C.factorial ∧
      N ⊔ Subgroup.closure (Y : Set (Sym n)) = H := by
  obtain ⟨D,v,hD,hDH,hv,hle⟩ := short_solvable hh
  obtain ⟨k,hk,hs⟩ := hB n D hD (fun x => (len_mono hDH x).trans_lt (hh x))
  obtain ⟨A,w,hA,eq⟩ := hs ⊤
  let N := A.map D.subtype
  let u : Fin k → Sym n := fun i => w i
  let Y := univ.image u ∪ univ.image v
  have hny : N ≤ H := (Subgroup.map_subtype_le _).trans hDH
  have hy : (Y : Set (Sym n)) ⊆ H := by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hDH (w i).2
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hv i
  have hn : Group.IsNilpotent N :=
    (Group.isNilpotent_congr (A.equivMapOfInjective D.subtype D.subtype_injective)).mp hA
  refine ⟨N,Y,hn,hny,hy,?_,le_antisymm (sup_le hny ((Subgroup.closure_le _).mpr hy)) ?_⟩
  · have hsize : Y.card ≤ k + C.factorial := by
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
        (Finset.card_image_le) (Finset.card_image_le)).trans ?_)
      simp [Sym,Fintype.card_perm]
    exact (show (Y.card : ℝ) ≤ (k : ℝ) + C.factorial by exact_mod_cast hsize).trans
      (add_le_add hk le_rfl)
  · have hmap := congrArg (Subgroup.map D.subtype) eq
    rw [Subgroup.map_sup,MonoidHom.map_closure,← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at hmap
    refine hle.trans (sup_le ?_ ?_)
    · rw [← hmap]
      apply sup_le_sup le_rfl
      apply Subgroup.closure_mono
      rintro _ ⟨a,⟨i,rfl⟩,rfl⟩
      exact mem_union_left _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    · refine le_trans (Subgroup.closure_mono ?_) le_sup_right
      rintro _ ⟨i,rfl⟩
      exact mem_union_right _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)

end OMA.Lane
end

/- Removing large prime divisors by fixing the points of a cycle -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
variable {G X : Type} [Group G] [Finite G] [Fintype X] [MulAction G X]

theorem pay_log {Y : Set G} {K : Subgroup G} (hY : sourceSet Y K) (x : X) :
    ∀ B : Subgroup G, cut K x ≤ B → B ≤ K →
      pays Y B K ((Nat.log 2 (len K x) : ℝ) - Nat.log 2 (len B x)) := by
  classical
  intro B
  induction B using WellFoundedGT.induction with
  | ind B ih =>
    intro hC hB
    rcases hB.eq_or_lt with he | hlt
    · subst B
      exact pays_triv _ le_rfl (by simp)
    obtain ⟨g,hg,hgK,hgB⟩ := hY B hlt
    let J := B ⊔ Subgroup.closure {g}
    have hBJ : B < J := lt_of_le_of_ne le_sup_left (by
      intro he
      exact hgB (he.symm ▸ (Subgroup.mem_sup_right
        (Subgroup.subset_closure (Set.mem_singleton g)) : g ∈ J)))
    have hJK : J ≤ K := sup_le hB ((Subgroup.closure_le K).mpr (Set.singleton_subset_iff.mpr hgK))
    have hd : 2 * len B x ≤ len J x :=
      len_double hBJ (le_trans (inf_le_inf hJK le_rfl : cut J x ≤ cut K x) hC)
    have step := ih J hBJ (hC.trans hBJ.le) hJK
    have one : pays Y B J 1 :=
      ⟨{g}, by simpa using hg, by simp, by simp [J]⟩
    apply pays_mono (pays_step step one (show J ≤ B ⊔ J from le_sup_right)) (Set.Subset.refl _)
    have hs : Nat.log 2 (len B x) + 1 ≤ Nat.log 2 (len J x) := by
      have hlog := Nat.log_mono_right (b := 2) hd
      rw [mul_comm 2, Nat.log_mul_base (by decide) (len_pos B x).ne'] at hlog
      exact hlog
    have hlog' : (Nat.log 2 (len B x) : ℝ) + 1 ≤ Nat.log 2 (len J x) := by exact_mod_cast hs
    linarith

def walk (g : G) : ℕ → X → List X
  | 0, _ => []
  | i+1, x => x :: walk g i (g • x)

theorem walk_mem (g : G) (b : ℕ) (x y : X) :
    y ∈ walk g b x ↔ ∃ i < b, g^i • x = y := by
  induction b generalizing x with
  | zero => simp [walk]
  | succ b ih =>
    rw [walk,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨0, by omega,by simp⟩
      · exact ⟨i+1,by omega,by rw [pow_succ,mul_smul]⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => exact Or.inl (by simp)
      | succ i => exact Or.inr ⟨i,by omega,by rw [pow_succ,mul_smul]⟩

theorem pay_walk_aux {g : G} {H : Subgroup G} (K : Subgroup G) (hk : K ≤ H)
    (x : X) (h : carries g⁻¹ (cut K x) K) (b : ℕ) :
    pays (H : Set G) (Subgroup.zpowers g ⊔ finish K (walk g b x)) K
      (Nat.log 2 (len K x) : ℝ) := by
  induction b generalizing x K with
  | zero => exact pays_triv _ le_sup_right (Nat.cast_nonneg _)
  | succ b ih =>
    have hnext : carries g⁻¹ (cut (cut K x) (g • x)) (cut K x) := by
      simpa only [inv_smul_smul] using carries_cut h (g • x)
    have hpay := ih (cut K x) (inf_le_left.trans hk) (g • x) hnext
    let A := Subgroup.zpowers g
    have hZ : g⁻¹ ∈ A := A.inv_mem (Subgroup.mem_zpowers g)
    have hcar : carries g⁻¹ (cut K x) (base A K x) := by
      have hle : cut K x ≤ cut K (g⁻¹ • g • x) := by rw [inv_smul_smul]
      simpa only [inv_smul_smul] using carries_base hZ h hle
    have hlen := carries_len hcar (g • x)
    rw [inv_smul_smul] at hlen
    have hl : (Nat.log 2 (len (cut K x) (g • x)) : ℝ) ≤ Nat.log 2 (len (base A K x) x) :=
      by exact_mod_cast Nat.log_mono_right hlen
    have hy : sourceSet (H : Set G) K := by
      intro B hb
      obtain ⟨t,ht,ht'⟩ := SetLike.exists_of_lt hb
      exact ⟨t,hk ht,ht,ht'⟩
    have hh := pay_log hy x _ (base_cut A K x) inf_le_left
    have hb : base A K x ≤ (A ⊔ finish (cut K x) (walk g b (g • x))) ⊔ cut K x :=
      inf_le_right.trans (sup_le_sup le_sup_left le_rfl)
    rw [walk,finish]
    exact pays_mono (pays_step hh hpay hb) (Set.Subset.refl _) (by linarith)

theorem pay_cycle {g : G} {H : Subgroup G} (hg : g ∈ H) (x : X) (b : ℕ) :
    pays (H : Set G) (finish H (walk g b x)) H
      ((Nat.log 2 (Fintype.card X) : ℝ) + 1) := by
  classical
  have hc : carries g⁻¹ (cut H x) H := by
    intro u hu
    exact H.mul_mem (H.mul_mem (H.inv_mem hg) hu.1) (H.inv_mem (H.inv_mem hg))
  have hp := pay_walk_aux H le_rfl x hc b
  let L := finish H (walk g b x)
  have hone : pays (H : Set G) L (Subgroup.zpowers g) 1 := by
    refine ⟨{g}, by simpa using hg,by simp,?_⟩
    simp only [Finset.coe_singleton,← Subgroup.zpowers_eq_closure]
    exact le_sup_right
  have hl : len H x ≤ Fintype.card X := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact pays_mono (pays_step hp hone (le_of_eq (sup_comm _ _)))
    (Set.Subset.refl _) (add_le_add (by exact_mod_cast Nat.log_mono_right hl) le_rfl)

open scoped Classical

def frozen {n : ℕ} (H : Subgroup (Sym n)) : Finset (Fin n) := (fixedPoints H (Fin n)).toFinset

theorem mem_frozen {n : ℕ} {H : Subgroup (Sym n)} {x : Fin n} :
    x ∈ frozen H ↔ ∀ g ∈ H, g x = x := by
  simp only [frozen,Set.mem_toFinset,mem_fixedPoints]
  exact ⟨fun h g hg => h ⟨g,hg⟩,fun h g => h _ g.2⟩

theorem frozen_mono {n : ℕ} {H J : Subgroup (Sym n)} (h : J ≤ H) :
    frozen H ⊆ frozen J :=
  fun _ hx => mem_frozen.mpr fun g hg => mem_frozen.mp hx g (h hg)

theorem remove_prime {n p : ℕ} {H : Subgroup (Sym n)} (hp : p.Prime) (hd : p ∣ Nat.card H) :
    ∃ J : Subgroup (Sym n), J ≤ H ∧ (frozen H).card + p ≤ (frozen J).card ∧
      pays (H : Set (Sym n)) J H ((Nat.log 2 n : ℝ)+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := H) p hd
  let g : Sym n := a
  have ho : orderOf g = p := by rw [← ha]; exact (Subgroup.orderOf_mk a.val a.2).symm
  have hmov : ∃ x : Fin n, g x ≠ x := by
    by_contra! h
    have : g = 1 := Equiv.ext h
    rw [this,orderOf_one] at ho
    exact hp.ne_one ho.symm
  obtain ⟨x,hx⟩ := hmov
  let P := Subgroup.zpowers g
  let t := (orbit P x).toFinset
  let J := finish H (walk g p x)
  have hJ : J ≤ H := finish_le _ _
  have ht : t.card = p := by
    have hd' : len P x ∣ p := by
      have hc : Nat.card P = p := (Nat.card_zpowers g).trans ho
      exact dvd_of_mul_right_eq _ ((card_cut P x).trans hc)
    have hn : len P x ≠ 1 := by
      intro h
      haveI := (Nat.card_eq_one_iff_unique.mp h).1
      exact hx (congrArg Subtype.val (Subsingleton.elim
        (⟨g x, ⟨⟨g,Subgroup.mem_zpowers _⟩,rfl⟩⟩ : orbit P x) ⟨x,mem_orbit_self _⟩))
    simpa [t,len,Nat.card_eq_fintype_card] using ((Nat.dvd_prime hp).mp hd').resolve_left hn
  have hdis : Disjoint (frozen H) t := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have : x ∈ orbit P y := mem_orbit_symm.mp (Set.mem_toFinset.mp hy')
    obtain ⟨b,hb⟩ := this
    have hpH : P ≤ H := Subgroup.zpowers_le.mpr a.2
    have hxy : y = x := (mem_frozen.mp hy b (hpH b.2)).symm.trans hb
    exact hx (hxy ▸ mem_frozen.mp hy g a.2)
  have htJ : t ⊆ frozen J := by
    intro y hy
    obtain ⟨b,hb⟩ := Set.mem_toFinset.mp hy
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp
      (show b.val ∈ Subgroup.zpowers g from b.2))
    have hm : y ∈ walk g p x := (walk_mem _ _ _ _).mpr
      ⟨i,by rw [← ho]; exact Finset.mem_range.mp hi, by rw [he]; exact hb⟩
    exact mem_frozen.mpr fun u hu => (mem_finish.mp hu).2 _ hm
  refine ⟨J,hJ,?_,by simpa [J] using pay_cycle (g := g) (H := H) a.2 x p⟩
  rw [← ht,← Finset.card_union_of_disjoint hdis]
  exact Finset.card_le_card (Finset.union_subset (frozen_mono hJ) htJ)

theorem separate {n : ℕ} (H : Subgroup (Sym n)) (q : ℕ) :
    ∃ (J : Subgroup (Sym n)) (d : ℕ),
      J ≤ H ∧ smooth q J ∧ (frozen H).card + d*q ≤ (frozen J).card ∧
      pays (H : Set (Sym n)) J H (d * ((Nat.log 2 n : ℝ)+1)) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hs : smooth q H
    · exact ⟨H,0,le_rfl,hs,by simp,pays_triv _ le_rfl (by simp)⟩
    unfold smooth at hs
    push Not at hs
    obtain ⟨p,hp,hd,hq⟩ := hs
    obtain ⟨L,hL,hcard,hpay⟩ := remove_prime hp hd
    have hlt : L < H := lt_of_le_of_ne hL (fun he => by subst L; omega)
    obtain ⟨J,d,hJ,hsm,hfix,hp'⟩ := ih L hlt
    refine ⟨J,d+1,hJ.trans hL,hsm,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · have hl : (L : Set (Sym n)) ⊆ H := hL
      have hh := pays_step hpay (pays_mono hp' hl le_rfl) (le_sup_right : L ≤ J ⊔ L)
      exact pays_mono hh (Set.Subset.refl _) (by push_cast; exact le_of_eq (by ring))

end OMA.Lane
end

/- Fixing all points in large orbits of the remaining group -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n F C k q : ℕ}

def bigPart (F : ℕ) (J : Subgroup (Sym n)) : SubMulAction J (Fin n) where
  carrier := {x | F < len J x}
  smul_mem' g := by
    intro x hx
    change F < len J (g • x)
    rw [len_eq (mem_orbit x g)]
    exact hx

theorem big_orbit (J : Subgroup (Sym n)) (x : bigPart F J) :
    F < Nat.card (orbit J x) := by
  let r (y : orbit J x) : orbit J (x : Fin n) :=
    ⟨y.val.val,by obtain ⟨g,hg⟩ := y.2; exact ⟨g,congrArg Subtype.val hg⟩⟩
  have hr : Function.Surjective r := by
    rintro ⟨_,g,rfl⟩
    exact ⟨⟨g • x,mem_orbit x g⟩,rfl⟩
  exact lt_of_lt_of_le (show F < len J (x : Fin n) from x.2)
    (Nat.card_le_card_of_surjective r hr)

def kernelOn (F : ℕ) (J : Subgroup (Sym n)) : Subgroup (Sym n) :=
  (inert J (bigPart F J)).map J.subtype

theorem fixed_big (J : Subgroup (Sym n)) {x : Fin n} (hx : F < len J x) :
    x ∈ frozen (kernelOn F J) := by
  apply mem_frozen.mpr
  rintro _ ⟨g,hg,rfl⟩
  exact congrArg Subtype.val ((inert_mem (X := bigPart F J) g).mp hg ⟨x,hx⟩)

theorem fixed_len {J : Subgroup (Sym n)} {x : Fin n} (hx : x ∈ frozen J) : len J x = 1 := by
  have h : orbit J x = {x} := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact mem_frozen.mp hx g g.2
    · rintro rfl
      exact mem_orbit_self _
  rw [len,h]
  simp

theorem kernel_short (J : Subgroup (Sym n)) (hF : 1 ≤ F) : short (F+1) (kernelOn F J) := by
  intro x
  by_cases hx : F < len J x
  · rw [fixed_len (fixed_big J hx)]
    omega
  · exact (len_mono (show kernelOn F J ≤ J from Subgroup.map_subtype_le _) x).trans_lt (by omega)

theorem big_gain (J : Subgroup (Sym n)) (hF : 1 ≤ F) :
    (frozen J).card + Nat.card (bigPart F J) ≤ (frozen (kernelOn F J)).card := by
  let t := ((bigPart F J : Set (Fin n))).toFinset
  have ht : t.card = Nat.card (bigPart F J) := by
    change t.card = Nat.card ((bigPart F J : Set (Fin n)))
    simp [t,Nat.card_eq_fintype_card]
  have hmem (y : Fin n) (hy : y ∈ t) : F < len J y := by
    unfold t at hy
    rw [Set.mem_toFinset] at hy
    exact hy
  have hd : Disjoint (frozen J) t := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    have h1 := hmem y hy'
    rw [fixed_len hy] at h1
    omega
  rw [← ht,← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset
    (frozen_mono (show kernelOn F J ≤ J from Subgroup.map_subtype_le _))
    (fun y hy => fixed_big J (hmem y hy)))

def permitted (q : ℕ) (P : ∀ p : ℕ, Sylow p (Sym n)) : Set (Sym n) :=
  {g | ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ g ∈ (P p : Subgroup (Sym n))}

theorem smooth_extract (h : cutoff C (1 / 65536)) (hC : 1 ≤ C)
    (hk : n^(C+1) < 2^k) (J : Subgroup (Sym n)) (hs : smooth q J) :
    ∃ (K : Subgroup (Sym n)) (W S : Finset (Sym n)) (Q : ∀ p, Sylow p (Sym n)),
      K ≤ J ∧ short ((2*C).factorial+1) K ∧ W.card ≤ (q+1)*k ∧
      (S : Set (Sym n)) ⊆ permitted q Q ∧
      (frozen J).card + 32 * S.card ≤ (frozen K).card ∧
      K ⊔ Subgroup.closure (W : Set (Sym n)) ⊔ Subgroup.closure (S : Set (Sym n)) = J := by
  classical
  let F := (2*C).factorial
  let X := ↥(bigPart F J)
  let _ : Fintype X := Fintype.ofFinite _
  have hx : Fintype.card X ≤ n := by
    exact (Fintype.card_le_of_injective (fun x : X => (x : Fin n)) Subtype.val_injective).trans
      (Fintype.card_fin n).le
  have hk' : (Fintype.card X)^(C+1) < 2^k := lt_of_le_of_lt (Nat.pow_le_pow_left hx _) hk
  obtain ⟨w,P,S,hS,hsize,hgen⟩ := plan_to_menu (G := J) (X := X) h hC hk' hs
    (fun x => big_orbit J x)
  choose Q hQ using fun p => ((P p).isPGroup'.map J.subtype).exists_le_sylow
  let W := univ.image fun i => (w i : Sym n)
  let Y := S.image J.subtype
  refine ⟨kernelOn F J,W,Y,Q,Subgroup.map_subtype_le _,kernel_short J (Nat.factorial_pos _),
    ?_,?_,?_,?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨p,hp,hpq,hp'⟩ := hS hx
    exact ⟨p,hp,hpq,hQ p ⟨x,hp',rfl⟩⟩
  · have hgain := big_gain J (show 1 ≤ F from Nat.factorial_pos _)
    have hy : 32 * Y.card ≤ Nat.card X :=
      le_trans ((Nat.mul_le_mul_left _ Finset.card_image_le).trans hsize) (Nat.card_eq_fintype_card.symm.le)
    exact le_trans (Nat.add_le_add_left hy _) hgain
  · have hm := congrArg (Subgroup.map J.subtype) hgen
    rw [Subgroup.map_sup,Subgroup.map_sup, MonoidHom.map_closure, MonoidHom.map_closure,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype, sup_comm _ ((inert J X).map J.subtype)] at hm
    have he : (W : Set (Sym n)) = J.subtype '' Set.range w := by
      rw [← Set.range_comp]
      simp [W,Function.comp_def]
    rw [he,show (Y : Set (Sym n)) = J.subtype '' (S : Set J) from Finset.coe_image]
    exact hm

end OMA.Lane
end

/- Counting the permitted choices of permutations -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

abbrev Nil (n : ℕ) := {H : Subgroup (Sym n) // Group.IsNilpotent H}

theorem shrink_nil {N : Subgroup (Sym n)} (hN : Group.IsNilpotent N)
    (s : Finset (Fin n)) (hs : s ⊆ frozen N) (hm : s.card = m) :
    ∃ (e : Fin (n-m) ↪ Fin n) (A : Nil (n-m)), A.1.map (Equiv.Perm.viaEmbeddingHom e) = N := by
  let T := {x : Fin n // x ∉ s}
  have ht : Fintype.card T = n-m := by
    change Fintype.card {x : Fin n // x ∉ s} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hm]
  let d : Fin (n-m) ≃ T := (Fintype.equivFinOfCardEq ht).symm
  let e : Fin (n-m) ↪ Fin n := ⟨fun u => (d u).val, Subtype.val_injective.comp d.injective⟩
  let φ := Equiv.Perm.viaEmbeddingHom e
  have hr : N ≤ φ.range := by
    intro g hg
    have hf (x : Fin n) (hx : x ∈ s) := mem_frozen.mp (hs hx) g hg
    have hmem (x : Fin n) : g x ∉ s ↔ x ∉ s := by
      apply not_congr
      constructor
      · intro h
        have hh := g.injective (hf (g x) h)
        rwa [hh] at h
      · intro h
        rwa [hf _ h]
    let u : Sym (n-m) := d.trans ((g.subtypePerm hmem).trans d.symm)
    refine ⟨u,Equiv.ext fun x => ?_⟩
    change u.viaEmbedding e x = g x
    by_cases hx : x ∈ s
    · have hn : x ∉ Set.range e := by
        rintro ⟨j,rfl⟩
        exact (d j).2 hx
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hn,hf _ hx]
    · obtain ⟨j,hj⟩ := d.surjective ⟨x,hx⟩
      have he : e j = x := congrArg Subtype.val hj
      rw [← he, Equiv.Perm.viaEmbedding_apply]
      change (d (d.symm ((g.subtypePerm hmem) (d j)))).val = g (d j).val
      rw [d.apply_symm_apply]
      rfl
  have he : (N.comap φ).map φ = N := Subgroup.map_comap_eq_self hr
  have ha : Group.IsNilpotent (N.comap φ) := by
    apply (Group.isNilpotent_congr
      ((N.comap φ).equivMapOfInjective φ (Equiv.Perm.viaEmbeddingHom_injective e))).mpr
    rw [he]
    exact hN
  exact ⟨e,⟨N.comap φ,ha⟩,he⟩

abbrev Table (n C : ℕ) := Fin n → Fin C → Fin n

def inTable (a : Table n C) : Set (Sym n) :=
  {g | ∀ x, g x ∈ Set.range (a x)}

theorem prepare_table {K : Subgroup (Sym n)} (h : short C K) :
    ∃ a : Table n C, (K : Set (Sym n)) ⊆ inTable a := by
  have h' (x : Fin n) : ∃ f : Fin C → orbit K x, Function.Surjective f := by
    let _ : Nonempty (orbit K x) := ⟨⟨x,mem_orbit_self _⟩⟩
    exact enumerate (h x).le
  choose f hf using h'
  refine ⟨fun x j => (f x j : Fin n), ?_⟩
  intro g hg x
  obtain ⟨i,hi⟩ := hf x ⟨g x,⟨⟨g,hg⟩,rfl⟩⟩
  exact ⟨i,congrArg Subtype.val hi⟩

theorem table_count (a : Table n C) : Nat.card (inTable a) ≤ C^n := by
  choose f hf using fun (g : inTable a) (x : Fin n) => g.2 x
  have hi : Function.Injective f := by
    intro g h hgh
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rw [← hf g x, ← hf h x, hgh]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f hi

theorem two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2^(p-1) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : p = 0
    · subst p; decide
    · have e : (p+1)-1 = p-1+1 := by omega
      rw [e,pow_succ]
      specialize ih (by omega)
      omega

theorem sylow_size {p : ℕ} (hp : p.Prime) (P : Sylow p (Sym n)) :
    Nat.card P ≤ 2^n := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hv : (p-1) * n.factorial.factorization p ≤ n := by
    rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
    exact Nat.sub_le _ _
  rw [Sylow.card_eq_multiplicity, Nat.card_perm,Nat.card_fin]
  refine le_trans (Nat.pow_le_pow_left (two_pow_pred p hp.one_le) _) ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hv

def slot (z : Fin (q+1) → Sym n) (i : Fin (q+1)) : Subgroup (Sym n) :=
  if i.val.Prime then (z i • (default : Sylow i.val (Sym n)) : Sylow i.val (Sym n)).toSubgroup else ⊥

def allowed (z : Fin (q+1) → Sym n) : Set (Sym n) :=
  {g | ∃ i, g ∈ slot z i}

theorem one_allowed (z : Fin (q+1) → Sym n) : (1 : Sym n) ∈ allowed z :=
  ⟨0,(slot z 0).one_mem⟩

theorem choose_allowed (P : ∀ p : ℕ, Sylow p (Sym n)) (q : ℕ) :
    ∃ z : Fin (q+1) → Sym n, permitted q P ⊆ allowed z := by
  have h (i : Fin (q+1)) : ∃ a : Sym n, i.val.Prime → a • (default : Sylow i.val (Sym n)) = P i.val := by
    by_cases hi : i.val.Prime
    · have _ : Fact i.val.Prime := ⟨hi⟩
      obtain ⟨a,ha⟩ := MulAction.exists_smul_eq (Sym n) (default : Sylow i.val (Sym n)) (P i.val)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1,fun h' => (hi h').elim⟩
  choose z hz using h
  refine ⟨z, ?_⟩
  rintro g ⟨p,hp,hq,hg⟩
  let i : Fin (q+1) := ⟨p,by omega⟩
  refine ⟨i,?_⟩
  rw [slot,if_pos (show i.val.Prime from hp), hz i hp]
  exact hg

theorem allowed_count (z : Fin (q+1) → Sym n) : Nat.card (allowed z) ≤ (q+1) * 2^n := by
  let d (i : Fin (q+1)) (g : slot z i) : allowed z := ⟨g, i,g.2⟩
  have hh (g : allowed z) : ∃ i y, d i y = g := by
    obtain ⟨i,hi⟩ := g.2
    exact ⟨i,⟨g,hi⟩,Subtype.ext rfl⟩
  have hc (i : Fin (q+1)) : 1 * Nat.card (slot z i) ≤ 2^n := by
    rw [one_mul,slot]
    split
    · exact sylow_size (p := i.val) (by assumption) _
    · rw [Subgroup.card_bot]
      exact Nat.one_le_pow _ _ (by decide)
  simpa only [Nat.card_fin, one_mul] using code_count (fun i => ↥(slot z i)) d hh hc

end OMA.Lane
end

/- Encoding arbitrary subgroups and proving that decoding recovers them -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

def fromList {G : Type} [Group G] {s : Set G} {l : ℕ} (w : Fin l → s) : Subgroup G :=
  Subgroup.closure (Set.range (fun i => (w i).val))

theorem pad_list {G : Type} [Group G] {s : Set G} (h1 : (1:G) ∈ s)
    (S : Finset G) (hS : (S : Set G) ⊆ s) {l : ℕ} (hl : S.card ≤ l) :
    ∃ w : Fin l → s, fromList w = Subgroup.closure (S : Set G) := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w (i : Fin l) : s :=
    if hi : i.val < S.card then ⟨_, hS (e ⟨i,hi⟩).2⟩ else ⟨1,h1⟩
  refine ⟨w,le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)⟩
  · rintro _ ⟨i,rfl⟩
    dsimp only [w]
    split
    · exact Subgroup.subset_closure (e _).2
    · exact Subgroup.one_mem _
  · intro g hg
    let i := e.symm ⟨g,hg⟩
    refine ⟨⟨i,i.isLt.trans_le hl⟩, ?_⟩
    simp [w,i]

def digit (n : ℕ) : ℕ := Nat.log 2 n + 1

def extra (n m q k : ℕ) : ℕ := (q+1)*k + (m/q)*digit n

abbrev Taped (n C b : ℕ) := Σ a : Table n C, Fin b → inTable a
abbrev Restricted (n q m : ℕ) := Σ z : Fin (q+1) → Sym n, Fin (m/32) → allowed z
abbrev FreeWords (n u : ℕ) := Fin u → (Set.univ : Set (Sym n))

abbrev Descr (n m C b q k : ℕ) :=
  (Fin (n-m) ↪ Fin n) × Nil (n-m) × Taped n C b × Restricted n q m ×
    FreeWords n (extra n m q k)

def decode {b : ℕ} (r : Descr n m C b q k) : Subgroup (Sym n) :=
  let (e,N,a,z,w) := r
  N.val.map (Equiv.Perm.viaEmbeddingHom e) ⊔ fromList a.2 ⊔ fromList z.2 ⊔ fromList w

theorem encode {B : ℝ} {b : ℕ} (h : cutoff C (1/65536)) (hC : 1 ≤ C) (hq : 0 < q)
    (hk : n^(C+1) < 2^k) (hB : SeedAt ((2*C).factorial+1) B)
    (hb : ∀ u : ℕ, (u:ℝ) ≤ B * Real.sqrt n + ((2*C).factorial+1).factorial → u ≤ b)
    (H : Subgroup (Sym n)) :
    ∃ m ≤ n, ∃ r : Descr n m ((2*C).factorial+1) b q k, decode r = H := by
  obtain ⟨J,d,hJ,hsm,hpaid,V,hV,hv,hgen⟩ := separate H q
  obtain ⟨K,W,S,P,hK,hshort,hW,hS,hfix,hall⟩ := smooth_extract h hC hk J hsm
  let m := (frozen K).card
  have hm : m ≤ n := by simpa using Finset.card_le_univ (frozen K)
  have hd : d ≤ m / q := (Nat.le_div_iff_mul_le hq).mpr (by unfold m; omega)
  obtain ⟨N,Y,hN,hNK,hY,hsize,hKY⟩ := short_seed hB hshort
  obtain ⟨e,N',he⟩ := shrink_nil hN (frozen K) (frozen_mono hNK) (rfl : (frozen K).card = m)
  obtain ⟨a,ha⟩ := prepare_table hshort
  obtain ⟨u,hu⟩ := pad_list (ha K.one_mem) Y (hY.trans ha) (hb _ hsize)
  obtain ⟨z,hz⟩ := choose_allowed P q
  have hsc : S.card ≤ m / 32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    (by unfold m; omega)
  obtain ⟨v,hv'⟩ := pad_list (one_allowed z) S (hS.trans hz) hsc
  have hvc : V.card ≤ d * digit n := by unfold digit; exact_mod_cast hv
  have hfree : (W ∪ V).card ≤ extra n m q k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hW (hvc.trans (Nat.mul_le_mul_right _ hd)))
  obtain ⟨w,hw⟩ := pad_list (show (1 : Sym n) ∈ (Set.univ : Set (Sym n)) from Set.mem_univ _)
    (W ∪ V) (Set.subset_univ _) hfree
  refine ⟨m,hm,(e,N',⟨a,u⟩,⟨z,v⟩,w),?_⟩
  change N'.val.map (Equiv.Perm.viaEmbeddingHom e) ⊔ fromList u ⊔ fromList v ⊔ fromList w = H
  rw [he,hu,hv',hw,hKY,Finset.coe_union,Subgroup.closure_union,← sup_assoc,
    sup_right_comm K (Subgroup.closure (S : Set (Sym n))),hall]
  exact le_antisymm (sup_le hJ ((Subgroup.closure_le _).mpr hV)) hgen

end OMA.Lane
end

/- Cardinality of the space of descriptions -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

variable {D b : ℕ}

theorem sigma_bound {α : Type} [Finite α] (T : α → Type) [∀ a, Finite (T a)]
    {u : ℕ} (h : ∀ a, Nat.card (T a) ≤ u) :
    Nat.card (Σ a, T a) ≤ Nat.card α * u := by
  let := Fintype.ofFinite α
  rw [Nat.card_sigma]
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card] using
    Finset.sum_le_sum (s := univ) (fun a _ => h a)

theorem le_two_pow (a : ℕ) : a + 1 ≤ 2^a := by
  simpa using two_pow_pred (a+1) (by omega)

theorem le_digit (a : ℕ) : a ≤ 2 ^ digit a :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le

theorem perm_cost (n : ℕ) : Nat.card (Sym n) ≤ 2^(digit n * n) := by
  rw [Nat.card_perm,Nat.card_fin,pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (le_digit _) _)

theorem embed_cost : Nat.card (Fin (n-m) ↪ Fin n) ≤ 2^(digit n * n) := by
  let f (e : Fin (n-m) ↪ Fin n) : Fin (n-m) → Fin n := fun a => e a
  have hf : Function.Injective f := fun _ _ h => Function.Embedding.ext fun a => congrFun h a
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_mul]
  exact (Nat.pow_le_pow_left (le_digit _) _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _))

theorem taped_cost : Nat.card (Taped n D b) ≤ 2^(digit n * D * n + D*n*b) := by
  rw [pow_add]
  refine (sigma_bound (fun a : Table n D => Fin b → inTable a) (u := 2^(D*n*b)) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro a
    rw [Nat.card_fun,Nat.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left ((table_count a).trans
      (Nat.pow_le_pow_left ((Nat.le_succ _).trans (le_two_pow _)) _)) _
  · rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_digit _) _) _

theorem restricted_cost : Nat.card (Restricted n q m) ≤
    2^((digit n * n) * (q+1) + (q+n) * (m/32)) := by
  rw [pow_add]
  refine (sigma_bound (fun z : Fin (q+1) → Sym n => Fin (m/32) → allowed z)
    (u := 2^((q+n)*(m/32))) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro z
    rw [Nat.card_fun,Nat.card_fin,pow_mul,pow_add]
    exact Nat.pow_le_pow_left ((allowed_count z).trans
      (Nat.mul_le_mul_right _ (le_two_pow _))) _
  · rw [Nat.card_fun,Nat.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (perm_cost n) _

theorem free_cost (u : ℕ) : Nat.card (FreeWords n u) ≤ 2^((digit n * n) * u) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_congr (Equiv.Set.univ (Sym n)),pow_mul]
  exact Nat.pow_le_pow_left (perm_cost n) _

def bits (n m D b q k : ℕ) : ℕ :=
  digit n * n + (digit n * D * n + D*n*b) +
    ((digit n * n) * (q+1) + (q+n) * (m/32)) + (digit n * n) * extra n m q k

theorem descr_cost :
    Nat.card (Descr n m D b q k) ≤ Nat.card (Nil (n-m)) * 2^bits n m D b q k := by
  unfold Descr
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod]
  refine (Nat.mul_le_mul embed_cost (Nat.mul_le_mul (le_refl _) (Nat.mul_le_mul taped_cost
    (Nat.mul_le_mul restricted_cost (free_cost _))))).trans ?_
  unfold bits
  rw [pow_add 2 (_ + _ + _) _,pow_add 2 (_ + _) _,pow_add 2 (digit n * n) _]
  exact le_of_eq (by ac_rfl)

theorem total_cost (h : ∀ H : Subgroup (Sym n), ∃ m ≤ n,
    ∃ r : Descr n m D b q k, decode r = H) :
    ∃ m ≤ n, Nat.card (Subgroup (Sym n)) ≤ Nat.card (Nil (n-m)) * 2^(n+bits n m D b q k) := by
  let T (i : Fin (n+1)) := Descr n i.val D b q k
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (fun j => Nat.card (T j)) univ_nonempty
  have hs (H : Subgroup (Sym n)) : ∃ j, ∃ t : T j, decode t = H := by
    obtain ⟨m,hm,t,ht⟩ := h H
    exact ⟨⟨m,Nat.lt_succ_of_le hm⟩,t,ht⟩
  have hc (j : Fin (n+1)) : 1 * Nat.card (T j) ≤ Nat.card (T i) := by
    rw [one_mul]
    exact hi j (mem_univ _)
  have ht := code_count T (fun _ r => decode r) hs hc
  rw [one_mul,Nat.card_fin] at ht
  refine ⟨i.val,Nat.le_of_lt_succ i.isLt,ht.trans ?_⟩
  refine (Nat.mul_le_mul (le_two_pow _) (descr_cost (m := i.val))).trans ?_
  rw [pow_add 2 n]
  exact le_of_eq (by ac_rfl)

end OMA.Lane
end

/- Choosing the prime cutoff and bounding the number of bits -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

theorem eighth_bound (k : ℕ) : (k+1)^8 ≤ 16^8 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k+1+1 ≤ 16
    · exact (Nat.pow_le_pow_left h _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have hratio : (k+1+1)^8 ≤ 2*(k+1)^8 := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^8)
        calc
          _ = (16 * (k+1+1))^8 := (mul_pow _ _ _).symm
          _ ≤ (17 * (k+1))^8 := Nat.pow_le_pow_left (by omega) _
          _ = 17^8 * (k+1)^8 := mul_pow _ _ _
          _ ≤ 16^8 * 2 * (k+1)^8 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := mul_assoc _ _ _
      refine hratio.trans ((Nat.mul_le_mul_left 2 ih).trans ?_)
      rw [pow_succ 2 k]
      exact le_of_eq (by ac_rfl)

theorem digit_bound (hn : 0 < n) {i : ℕ} (hi : i ≤ 4) :
    (digit n : ℝ)^i ≤ 65536 * Real.sqrt n := by
  have h := (eighth_bound (Nat.log 2 n)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne'))
  have h' : (digit n : ℝ)^8 ≤ 16^8 * n := by unfold digit; exact_mod_cast h
  have hl : (1 : ℝ) ≤ digit n := by exact_mod_cast (show 1 ≤ digit n by unfold digit; omega)
  refine (pow_le_pow_right₀ hl hi).trans ?_
  have hz : 0 ≤ (digit n : ℝ)^4 := by positivity
  have hs : 0 ≤ 65536 * Real.sqrt n := by positivity
  have hsq : ((digit n : ℝ)^4)^2 ≤ (65536 * Real.sqrt n)^2 := by
    rw [← pow_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
    norm_num at h'
    exact h'
  nlinarith only [hsq,hz,hs]

def limit (n : ℕ) : ℕ := 32 * digit n ^ 2

def lengthBound (n C : ℕ) : ℕ := digit n * (C+1)

theorem limit_pos (n : ℕ) : 0 < limit n := by unfold limit digit; positivity

theorem length_big (n C : ℕ) : n^(C+1) < 2^lengthBound n C := by
  rw [lengthBound,pow_mul]
  exact pow_lt_pow_left₀ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    (Nat.zero_le _) (Nat.succ_ne_zero C)

def overhead (L C D b : ℕ) : ℕ :=
  1 + (D+2)*L + D*b + 32*L^3 + 32*L^2 + (C+1)*(32*L^4 + L^2)

theorem budget {D b : ℕ} (hm : m ≤ n) :
    16 * (n+bits n m D b (limit n) (lengthBound n C)) ≤
      16*n*overhead (digit n) C D b + n*m := by
  have h₁ := Nat.mul_le_mul_left n (Nat.div_mul_le_self m 32)
  have h₂ := Nat.mul_le_mul_left n (Nat.div_mul_le_self m (limit n))
  have h₃ := Nat.mul_le_mul_left (limit n) ((Nat.div_le_self m 32).trans hm)
  unfold bits overhead extra lengthBound
  unfold limit at *
  linarith only [h₁,h₂,h₃]

def constantCost (C D : ℕ) (B : ℝ) : ℝ :=
  1 + (D+2:ℝ)*65536 + D*(B+D.factorial) + 32*65536 + 32*65536 +
    (C+1:ℝ)*(32*65536 + 65536)

theorem overhead_le {D b : ℕ} {B : ℝ} (hn : 0 < n) (_hB : 0 ≤ B)
    (hb : (b:ℝ) ≤ B * Real.sqrt n + D.factorial) :
    (overhead (digit n) C D b : ℝ) ≤ constantCost C D B * Real.sqrt n := by
  have hs : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hb' : (b:ℝ) ≤ (B+D.factorial) * Real.sqrt n := by
    rw [add_mul]
    exact hb.trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs))
  have h1 : (digit n : ℝ) ≤ 65536 * Real.sqrt n := by
    simpa using digit_bound hn (i:=1) (by decide)
  have h2 := digit_bound hn (i:=2) (by decide)
  have h3 := digit_bound hn (i:=3) (by decide)
  have h4 := digit_bound hn (i:=4) (by decide)
  unfold overhead
  push_cast
  calc
    _ ≤ Real.sqrt n + (D+2:ℝ)*(65536 * Real.sqrt n) + D*((B+D.factorial) * Real.sqrt n) +
        32*(65536 * Real.sqrt n) + 32*(65536 * Real.sqrt n) +
        (C+1:ℝ)*(32*(65536 * Real.sqrt n) + 65536 * Real.sqrt n) := by gcongr
    _ = _ := by unfold constantCost; ring

end OMA.Lane
end

/- Combining the count with the assumed nilpotent bound -/

noncomputable section
namespace OMA.Lane
open MulAction Subgroup Finset
open scoped Classical
variable {n m C k q : ℕ}

theorem nil_small (hm : m ≤ 1) : Nat.card (Nil m) ≤ 1 := by
  let _ : Subsingleton (Fin m) := Finite.card_le_one_iff_subsingleton.mp (by simpa using hm)
  let _ : Subsingleton (Sym m) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
  let _ : Subsingleton (Subgroup (Sym m)) := Subgroup.subsingleton_iff.mpr inferInstance
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

theorem nil_est_mono {g : ℕ → ℝ} (hg : Monotone g)
    (hnil : ∀ j : ℕ, (Nat.card (Nil j) : ℝ) ≤ (2:ℝ)^((j:ℝ)^2/16 + g j)) (hs : m ≤ n) :
    (Nat.card (Nil m) : ℝ) ≤ (2:ℝ)^((m:ℝ)^2/16 + g n) := by
  refine (hnil m).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  exact add_le_add le_rfl (hg hs)

theorem exponents_mono {D b : ℕ} {B : ℝ} {g : ℕ → ℝ} (hn : 1 < n) (hm : m ≤ n) (hB : 0 ≤ B)
    (hb : (b:ℝ) ≤ B * Real.sqrt n + D.factorial) :
    ((n-m:ℕ):ℝ)^2/16 + g n +
        (↑(n+bits n m D b (limit n) (lengthBound n C)) : ℝ) ≤
    (n:ℝ)^2/16 + g n + constantCost C D B * ((n:ℝ) * Real.sqrt n) := by
  have hn' : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hbu : (16:ℝ) * (↑(n+bits n m D b (limit n) (lengthBound n C)) : ℝ) ≤
      16*n*(overhead (digit n) C D b : ℝ) + n*m := by
    exact_mod_cast budget (C:=C) (D:=D) (b:=b) hm
  have ho := mul_le_mul_of_nonneg_left (overhead_le (C:=C) hn' hB hb) hn0.le
  rw [Nat.cast_sub hm]
  linarith only [hbu,ho,mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m)]

theorem finalBound_mono (seed : SeedBound) :
    ∃ κ : ℝ, ∀ g : ℕ → ℝ, Monotone g →
    (∀ n : ℕ, (Nat.card (Nil n) : ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + g n)) →
    ∀ n : ℕ, (Nat.card (Subgroup (Sym n)) : ℝ) ≤
      (2:ℝ)^((n:ℝ)^2/16 + g n + κ * ((n:ℝ) * Real.sqrt n)) := by
  obtain ⟨C,hC,h⟩ := uniform_grid (e:=1/65536) (by norm_num)
  let D := (2*C).factorial+1
  obtain ⟨B,hB,hs⟩ := seed D
  have hκ0 : 0 ≤ constantCost C D B := by unfold constantCost; positivity
  refine ⟨constantCost C D B, fun g hg hnil n => ?_⟩
  by_cases hn : 1 < n
  · let b := ⌊B * Real.sqrt n + D.factorial⌋₊
    have hfloor : ∀ u : ℕ, (u:ℝ) ≤ B * Real.sqrt n + D.factorial → u ≤ b :=
      fun _ hu => Nat.le_floor hu
    have henc := encode (C:=C) h (by omega) (limit_pos n) (length_big n C) hs hfloor
    obtain ⟨m,hm,hcount⟩ := total_cost henc
    let r := n + bits n m D b (limit n) (lengthBound n C)
    have hcount' : (Nat.card (Subgroup (Sym n)) : ℝ) ≤
        (Nat.card (Nil (n-m)) : ℝ) * (2:ℝ)^r := by exact_mod_cast hcount
    refine hcount'.trans ((mul_le_mul_of_nonneg_right
      (nil_est_mono hg hnil (Nat.sub_le n m)) (by positivity : 0 ≤ (2:ℝ)^r)).trans ?_)
    rw [← Real.rpow_natCast (2:ℝ) r,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (exponents_mono (C:=C) (b:=b) hn hm hB (Nat.floor_le (by positivity)))
  · have hle : n ≤ 1 := Nat.le_of_not_lt hn
    have hsub : Subsingleton (Fin n) := Finite.card_le_one_iff_subsingleton.mp (by simpa using hle)
    have hsym : Subsingleton (Sym n) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
    have hcard_eq : Nat.card (Subgroup (Sym n)) ≤ Nat.card (Nil n) := by
      refine Nat.card_le_card_of_injective (fun H => ⟨H, ?_⟩) (fun _ _ h => congrArg Subtype.val h)
      have : Subsingleton H := ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
      infer_instance
    have h1 : (Nat.card (Subgroup (Sym n)) : ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + g n) :=
      (show (Nat.card (Subgroup (Sym n)) : ℝ) ≤ (Nat.card (Nil n) : ℝ) by exact_mod_cast hcard_eq).trans (hnil n)
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hterm : 0 ≤ constantCost C D B * ((n : ℝ) * Real.sqrt n) := by positivity
    linarith

end OMA.Lane
end

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.H2 := by
  exact OMA.Lane.finalBound_mono OMA.Lane.seedBound
