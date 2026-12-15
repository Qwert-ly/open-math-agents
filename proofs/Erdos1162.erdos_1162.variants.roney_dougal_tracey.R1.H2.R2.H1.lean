import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2
-- Adapted from proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds.R1.H2.R1.H1.lean (same author, adding n <= 1).
import Mathlib

/-!
Nilpotent subgroups of the symmetric group

We prove the bound of Roney-Dougal and Tracey, Theorem 3 at p = 2
(arXiv 2503.05416). The main estimate, prime_bound, is uniform over finite
p-groups with faithful permutation actions. It is proved here by counting
quotients on individual orbits, using central sections to control the large
orbits and the number of homomorphisms between projections.

For a nilpotent ambient group, intersections with its Sylow factors
determine a subgroup. Faithful degrees for those factors can be chosen
with sum at most n. Finally the covering by partitions and conjugation
costs at most two more units in the coefficient of n log₂ n.
-/

noncomputable section
open Equiv Subgroup
open scoped Classical
namespace PermEstimate

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [Finite G]
  {D : Type} [Group D] [Finite D] {X : Type} [Finite X]

/-!
Weights and commutators

Write w(A) for the exponent of p in the order of a p-group A. All the
bookkeeping for kernels and images can then be done in the natural numbers.
Legendre's formula gives (p - 1) w(G) ≤ n for a faithful action on n points.
-/

section Weights

def wt (p : ℕ) (A : Type) := Nat.log p (Nat.card A)

lemma card_wt (pg : IsPGroup p G) : Nat.card G = p ^ wt p G := by
  obtain ⟨k, hk⟩ := pg.exists_card_eq
  simp only [wt, hk, Nat.log_pow hp.out.one_lt]

omit hp in
lemma wt_le_of_inj {A B : Type} [Finite B] (f : A → B) (hf : Function.Injective f) :
    wt p A ≤ wt p B := Nat.log_mono_right (Nat.card_le_card_of_injective f hf)

omit hp in
lemma wle {A B : Subgroup G} (h : A ≤ B) : wt p A ≤ wt p B :=
  wt_le_of_inj (Subgroup.inclusion h) (Subgroup.inclusion_injective h)

omit hp in
lemma wsub (A : Subgroup G) : wt p A ≤ wt p G := wt_le_of_inj A.subtype A.subtype_injective

lemma wlt (pg : IsPGroup p G) {A B : Subgroup G} (h : A < B) : wt p A < wt p B := by
  have h' : Nat.card A < Nat.card B := lt_of_not_ge fun he =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le he)
  rw [card_wt (pg.to_subgroup A), card_wt (pg.to_subgroup B)] at h'
  exact (pow_lt_pow_iff_right₀ hp.out.one_lt).mp h'

omit hp in
lemma wtop (G : Type) [Group G] : wt p (⊤ : Subgroup G) = wt p G := by
  simp only [wt, Subgroup.card_top]

omit hp in
lemma wbot (G : Type) [Group G] : wt p (⊥ : Subgroup G) = 0 := by simp [wt]

lemma wmul {A B E : Type} [Group A] [Group B] [Group E] [Finite A] [Finite B] [Finite E]
    (pa : IsPGroup p A) (pb : IsPGroup p B) (pe : IsPGroup p E)
    (h : Nat.card A = Nat.card B * Nat.card E) :
    wt p A = wt p B + wt p E := by
  rw [card_wt pa, card_wt pb, card_wt pe, ← pow_add] at h
  exact Nat.pow_right_injective hp.out.one_lt h

omit hp [Finite G] [Finite D] in
lemma wmap_inj (A : Subgroup G) (f : G →* D) (hf : Function.Injective f) :
    wt p (A.map f) = wt p A := by rw [wt, wt, Subgroup.card_map_of_injective hf]

omit hp [Finite G] in
lemma wof {A T : Subgroup G} (h : A ≤ T) : wt p (A.subgroupOf T) = wt p A := by
  rw [← wmap_inj _ _ T.subtype_injective, Subgroup.map_subgroupOf_eq_of_le h]

lemma wof_inf (A T : Subgroup G) : wt p (A.subgroupOf T) = wt p (A ⊓ T : Subgroup G) := by
  rw [← wof (inf_le_right : A ⊓ T ≤ T)]
  congr 2
  ext x
  exact ⟨fun h => ⟨h, x.property⟩, fun h => h.1⟩

lemma wmap (pg : IsPGroup p G) (f : G →* D) (A : Subgroup G) :
    wt p A = wt p (A.map f) + wt p (A ⊓ f.ker : Subgroup G) := by
  refine wmul (pg.to_subgroup A) ((pg.to_subgroup A).map f) (pg.to_subgroup _) ?_
  rw [← Subgroup.relIndex_ker, ← Subgroup.map_subgroupOf_eq_of_le
    (inf_le_left : A ⊓ f.ker ≤ A), Subgroup.card_map_of_injective A.subtype_injective]
  have h : (A ⊓ f.ker).subgroupOf A = f.ker.subgroupOf A := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩
  rw [h, relIndex, Subgroup.index_mul_card]

lemma wrange (pg : IsPGroup p G) (f : G →* D) :
    wt p G = wt p f.range + wt p f.ker := by
  have hh : (⊤ : Subgroup G).map f = f.range := by ext; simp [MonoidHom.mem_range]
  simpa only [wtop, hh, top_inf_eq] using wmap pg f ⊤

lemma wquot (pg : IsPGroup p G) (B : Subgroup G) [B.Normal] :
    wt p G = wt p (G ⧸ B) + wt p B :=
  wmul pg (pg.to_quotient B) (pg.to_subgroup B) (B.card_eq_card_quotient_mul_card_subgroup)

lemma wpre (pg : IsPGroup p G) (f : G →* D) (hf : Function.Surjective f) (B : Subgroup D) :
    wt p (B.comap f) = wt p B + wt p f.ker := by
  rw [wmap pg f, Subgroup.map_comap_eq_self_of_surjective hf, inf_eq_right.mpr
    (show f.ker ≤ B.comap f from fun x hx => show f x ∈ B by rw [f.mem_ker.mp hx]; exact B.one_mem)]

lemma wperm (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    (p - 1) * wt p G ≤ Nat.card X ∧
    (0 < Nat.card X → (p - 1) * wt p G < Nat.card X) := by
  let := Fintype.ofFinite X
  have h : Nat.card G ∣ Nat.card (Perm X) := by
    have := (⊤ : Subgroup G).map ρ |>.card_subgroup_dvd_card
    rwa [Subgroup.card_map_of_injective hi, Subgroup.card_top] at this
  rw [card_wt pg, Nat.card_eq_fintype_card (α := Perm X), Fintype.card_perm,
      ← Nat.card_eq_fintype_card] at h
  have hw := Nat.mul_le_mul_left (p - 1)
    ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp h)
  constructor
  · exact hw.trans ((sub_one_mul_padicValNat_factorial (p := p) (Nat.card X)).le.trans
      (Nat.sub_le _ _))
  · exact fun hpos => hw.trans_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hpos.ne')

lemma wperm_le (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    wt p G ≤ Nat.card X :=
  (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.out.one_lt)).trans (wperm pg ρ hi).1

section
omit [Finite G] [Finite D]

def ModComm (A B C : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x * y * x⁻¹ * y⁻¹ ∈ C

lemma ModComm.symm {A B C : Subgroup G} (h : ModComm A B C) : ModComm B A C := by
  intro x hx y hy
  convert C.inv_mem (h y hy x hx) using 1
  group

lemma ModComm.mono {A B C A' B' C' : Subgroup G} (h : ModComm A B C)
    (ha : A' ≤ A) (hb : B' ≤ B) (hc : C ≤ C') : ModComm A' B' C' :=
  fun x hx y hy => hc (h x (ha hx) y (hb hy))

lemma ModComm.restrict {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) :
    ModComm (A.subgroupOf T) (B.subgroupOf T) (C.subgroupOf T) :=
  fun x hx y hy => h x hx y hy

lemma ModComm.map {A B C : Subgroup G} (h : ModComm A B C) (f : G →* D) :
    ModComm (A.map f) (B.map f) (C.map f) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_, h x hx y hy, by simp⟩

lemma ModComm.cut {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) [T.Normal] :
    ModComm (A ⊓ T) B (C ⊓ T) := by
  intro x hx y hy
  refine ⟨h x hx.1 y hy, ?_⟩
  rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
  exact T.mul_mem hx.2 (Subgroup.Normal.conj_mem inferInstance _ (T.inv_mem hx.2) y)

lemma ModComm.both {A B C : Subgroup G} (h : ModComm A B C) (T : Subgroup G) [T.Normal] :
    ModComm (A ⊓ T) (B ⊓ T) (C ⊓ T) :=
  (h.cut T).mono le_rfl inf_le_left le_rfl
end

lemma coatom_index (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T) :
    T.Normal ∧ T.index = p := by
  have := pg.isNilpotent
  have nt := NormalizerCondition.normal_of_coatom T Group.normalizerCondition_of_isNilpotent ht
  refine ⟨nt, ?_⟩
  have hd : p ∣ Nat.card (G ⧸ T) :=
    (pg.to_quotient T).card_eq_or_dvd.resolve_left (by
      rw [← T.index_eq_card, Subgroup.index_eq_one]
      exact ht.ne_top)
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hx' : ⊥ < Subgroup.zpowers x := by
    rw [bot_lt_iff_ne_bot, ← Subgroup.one_lt_card_iff_ne_bot, Nat.card_zpowers, hx]
    exact hp.out.one_lt
  have hle := (Subgroup.comap_lt_comap_of_surjective (QuotientGroup.mk'_surjective T)).mpr hx'
  have hb : (⊥ : Subgroup (G ⧸ T)).comap (QuotientGroup.mk' T) = T := QuotientGroup.ker_mk' T
  rw [hb] at hle
  have he := ht.2 _ hle
  have hxt : Subgroup.zpowers x = ⊤ := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective T)
    rw [he, Subgroup.comap_top]
  rw [T.index_eq_card, ← hx, ← Nat.card_zpowers, hxt, card_top]

lemma coatom_ab (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T) :
    ModComm ⊤ ⊤ T := by
  obtain ⟨nt, hi⟩ := coatom_index pg ht
  let q := QuotientGroup.mk' T
  have : IsCyclic (G ⧸ T) :=
    isCyclic_of_prime_card (by rw [← T.index_eq_card, hi])
  intro x _ y _
  rw [← QuotientGroup.ker_mk' T, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    IsMulCommutative.is_comm.comm (q x) (q y)]
  dsimp only [q]
  group

lemma w_inter (pg : IsPGroup p G) {T : Subgroup G} (ht : IsCoatom T)
    (A : Subgroup G) :
    wt p A = wt p (A.subgroupOf T) + if A ≤ T then 0 else 1 := by
  obtain ⟨nt, hi⟩ := coatom_index pg ht
  split_ifs with h
  · rw [wof h, add_zero]
  let q := QuotientGroup.mk' T
  have he : A.map q ≠ ⊥ := by
    intro he
    apply h
    rw [← QuotientGroup.ker_mk' T]
    intro x hx
    exact (show q x ∈ (⊥ : Subgroup (G ⧸ T)) from he ▸ Subgroup.mem_map_of_mem q hx)
  have h1 := wlt (pg.to_quotient T) (bot_lt_iff_ne_bot.mpr he)
  rw [wbot] at h1
  have h2 := wsub (p := p) (A.map q)
  have h3 : wt p (G ⧸ T) = 1 := by rw [wt, ← T.index_eq_card, hi, show Nat.log p p = 1 by simpa using Nat.log_pow hp.out.one_lt 1]
  have h4 := wmap pg q A
  rw [show q.ker = T from QuotientGroup.ker_mk' T] at h4
  rw [wof_inf]
  omega

end Weights

/-!
Invariant sets and blocks

We keep the permutation representation explicit, since later several actions
of the same group occur together. For a nontrivial transitive action, a
maximal subgroup containing a point stabilizer has p equal orbits. A Frame
stores this subgroup together with a distinguished point.
-/

section Actions

section
omit [Finite G] [Finite D] [Finite X]

def Reach (ρ : G →* Perm X) (x : X) : Set X := {y | ∃ g : G, ρ g x = y}

def TransitiveOn (ρ : G →* Perm X) : Prop := ∀ x y : X, y ∈ Reach ρ x

def Pres (ρ : G →* Perm X) (s : Set X) : Prop := ∀ g : G, ∀ x ∈ s, ρ g x ∈ s

variable {ρ : G →* Perm X} {s : Set X}

lemma reach_self (ρ : G →* Perm X) (x : X) : x ∈ Reach ρ x := ⟨1, by simp⟩

lemma pres_reach (ρ : G →* Perm X) (x : X) : Pres ρ (Reach ρ x) := by
  rintro g _ ⟨h,rfl⟩
  exact ⟨g*h, by simp⟩

lemma Pres.iff (h : Pres ρ s) (g : G) (x : X) : ρ g x ∈ s ↔ x ∈ s := by
  refine ⟨fun hx => ?_, h g x⟩
  simpa using h g⁻¹ _ hx

lemma Pres.compl (h : Pres ρ s) : Pres ρ sᶜ :=
  fun g x hx => mt (h.iff g x).mp hx

def cut (h : Pres ρ s) : G →* Perm s where
  toFun g := (ρ g).subtypePerm (h.iff g)
  map_one' := by ext x; simp
  map_mul' g k := by ext x; simp; rfl

lemma cut_apply (h : Pres ρ s) (g : G) (x : s) : (cut h g x).val = ρ g x.val := rfl

def proj (h : Pres ρ s) := (cut h).rangeRestrict

lemma onto_proj (h : Pres ρ s) : Function.Surjective (proj h) :=
  (cut h).rangeRestrict_surjective

lemma proj_apply (h : Pres ρ s) (g : G) (x : s) : ((proj h g).val x).val = ρ g x.val := rfl

lemma proj_ker (h : Pres ρ s) {g : G} : g ∈ (proj h).ker ↔ ∀ x ∈ s, ρ g x = x := by
  constructor
  · intro hg x hx
    have hh : proj h g = 1 := hg
    exact congrArg (fun u : (cut h).range => (u.val ⟨x,hx⟩).val) hh
  · intro hg
    apply (proj h).mem_ker.mpr
    exact Subtype.ext (Equiv.ext fun x => Subtype.ext (hg x.val x.property))

lemma cuts_inj (hi : Function.Injective ρ) (h : Pres ρ s) :
    (proj h).ker ⊓ (proj h.compl).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  change g = 1
  apply hi
  rw [map_one]
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · exact (proj_ker h).mp hg.1 x hx
  · exact (proj_ker h.compl).mp hg.2 x hx

lemma transitive_reach (ρ : G →* Perm X) (x : X) :
    TransitiveOn (cut (pres_reach ρ x)).range.subtype := by
  rintro ⟨_,a,ha⟩ ⟨_,b,hb⟩
  subst_vars
  refine ⟨proj (pres_reach ρ x) (b*a⁻¹), ?_⟩
  apply Subtype.ext
  change ρ (b*a⁻¹) (ρ a x) = ρ b x
  simp

lemma transitive_all (ht : TransitiveOn ρ) (x : X) : Reach ρ x = Set.univ :=
  Set.eq_univ_of_forall (ht x)

lemma reach_iff (ρ : G →* Perm X) {x y : X} (hy : y ∈ Reach ρ x) :
    Reach ρ y = Reach ρ x := by
  obtain ⟨g,rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*g, by simp⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u*g⁻¹, by simp⟩

lemma reach_proj (h : Pres ρ s) (x : s) :
    Nat.card (Reach (cut h).range.subtype x) = Nat.card (Reach ρ x.val) := by
  let f : Reach (cut h).range.subtype x → Reach ρ x.val := fun z => by
    refine ⟨z.val.val, ?_⟩
    obtain ⟨g,hg⟩ := z.property
    obtain ⟨a,rfl⟩ := onto_proj h g
    exact ⟨a, congrArg Subtype.val hg⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Reach ρ x.val => z.val) he))
  · rintro ⟨_,g,rfl⟩
    exact ⟨⟨_,proj h g,rfl⟩,rfl⟩

end

lemma cut_weights {ρ : G →* Perm X} {s : Set X} (pg : IsPGroup p G)
    (hi : Function.Injective ρ) (h : Pres ρ s) (A : Subgroup G) :
    wt p A = wt p (A.map (proj h)) +
      wt p ((A ⊓ (proj h).ker).map (proj h.compl)) := by
  rw [wmap pg (proj h) A, wmap pg (proj h.compl) (A ⊓ _),
    inf_assoc, cuts_inj hi h, inf_bot_eq, wbot, add_zero]

lemma size_add (s : Set X) : Nat.card s + Nat.card (sᶜ : Set X) = Nat.card X :=
  Set.ncard_add_ncard_compl s

lemma size_pos {s : Set X} {x : X} (hx : x ∈ s) : 0 < Nat.card s :=
  Finite.card_pos_iff.mpr ⟨⟨x,hx⟩⟩

omit [Finite G] in
lemma intransitive {ρ : G →* Perm X} (ht : ¬TransitiveOn ρ) :
    ∃ s : Set X, Pres ρ s ∧ 0 < Nat.card s ∧ 0 < Nat.card (sᶜ : Set X) := by
  unfold TransitiveOn at ht
  push Not at ht
  obtain ⟨x,y,hy⟩ := ht
  exact ⟨Reach ρ x, pres_reach ρ x, size_pos (reach_self ρ x), size_pos (s := (Reach ρ x)ᶜ)
    (x := y) hy⟩

section
variable {ρ : G →* Perm X}

def fixSub (ρ : G →* Perm X) (x : X) : Subgroup G :=
  letI := MulAction.compHom X ρ
  MulAction.stabilizer G x

omit [Finite G] [Finite X] in
lemma reach_card_mul (ρ : G →* Perm X) (x : X) :
    Nat.card (Reach ρ x) * Nat.card (fixSub ρ x) = Nat.card G := by
  let := MulAction.compHom X ρ
  have hc : Nat.card (Reach ρ x) = (fixSub ρ x).index :=
    (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)).trans
      (Subgroup.index_eq_card _).symm
  rw [hc, Subgroup.index_mul_card]

lemma reach_size (ρ : G →* Perm X) (x : X) {T : Subgroup G} (h : fixSub ρ x ≤ T) :
    Nat.card (Reach ρ x) = T.index * Nat.card (Reach (ρ.comp T.subtype) x) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := fixSub ρ x))
  have hh : Nat.card (fixSub (ρ.comp T.subtype) x) = Nat.card (fixSub ρ x) := by
    change Nat.card ((fixSub ρ x).subgroupOf T) = _
    rw [← T.card_subtype, Subgroup.map_subgroupOf_eq_of_le h]
  rw [reach_card_mul, mul_assoc, ← hh, reach_card_mul, Subgroup.index_mul_card]

structure Frame (ρ : G →* Perm X) (p : ℕ) where
  T : Subgroup G
  maxT : IsCoatom T
  normal : T.Normal
  idx : T.index = p
  stabilizers : ∀ x, fixSub ρ x ≤ T
  trans : TransitiveOn ρ
  faithful : Function.Injective ρ
  point : X

lemma frame_exists (pg : IsPGroup p G) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (hn : 1 < Nat.card X) : Nonempty (Frame ρ p) := by
  have := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := ht x y
  have hfix : fixSub ρ x ≠ ⊤ := by
    intro he
    have h : g ∈ fixSub ρ x := he.symm ▸ Subgroup.mem_top g
    exact hxy ((show ρ g x = x from h).symm.trans hg)
  obtain ⟨T,hT,hle⟩ := (eq_top_or_exists_le_coatom (fixSub ρ x)).resolve_left hfix
  obtain ⟨nt,it⟩ := coatom_index pg hT
  refine ⟨⟨T,hT,nt,it,?_,ht,hi,x⟩⟩
  intro z k hk
  obtain ⟨a,rfl⟩ := ht x z
  change ρ k (ρ a x) = ρ a x at hk
  have hka : a⁻¹*k*a ∈ fixSub ρ x := by
    change ρ (a⁻¹*k*a) x = x
    simp [hk]
  have hm := nt.conj_mem _ (hle hka) a
  rwa [show a * (a⁻¹ * k * a) * a⁻¹ = k by group] at hm

namespace Frame
variable (b : Frame ρ p)

abbrev action := ρ.comp b.T.subtype
abbrev block := Reach b.action b.point

omit hp [Finite G] [Finite X] in
lemma invariant : Pres b.action b.block := pres_reach _ _

omit hp in
lemma block_size (x : X) : Nat.card X = p * Nat.card (Reach b.action x) := by
  have h := reach_size ρ x (b.stabilizers x)
  rw [transitive_all b.trans, Nat.card_univ, b.idx] at h
  exact h

lemma size : Nat.card X = p * Nat.card b.block := b.block_size _

omit hp [Finite G] in
lemma pos : 0 < Nat.card b.block := size_pos (reach_self _ _)

lemma small : Nat.card b.block < Nat.card X := by
  rw [b.size]
  exact lt_mul_of_one_lt_left b.pos hp.out.one_lt

omit hp [Finite G] [Finite X] in
lemma out (t : G) (ht : t ∉ b.T) (x : X) (hx : x ∈ b.block) :
    ρ t x ∈ (b.blockᶜ : Set X) := by
  obtain ⟨g,rfl⟩ := hx
  rintro ⟨k,hk⟩
  change ρ k.val b.point = ρ t (ρ g.val b.point) at hk
  have hkg : k.val⁻¹ * (t * g.val) ∈ fixSub ρ b.point := by
    change ρ (k.val⁻¹ * (t * g.val)) b.point = b.point
    simp [← hk]
  apply ht
  have hm := b.T.mul_mem (b.T.mul_mem k.property (b.stabilizers _ hkg))
    (b.T.inv_mem g.property)
  simpa [mul_assoc] using hm

omit hp [Finite G] [Finite X] in
lemma shift (t : G) (ht : t ∉ b.T) (x : X) : ∃ (i : ℤ) (y : X), y ∈ b.block ∧
    ρ (t^i) y = x := by
  have nt := b.normal
  have he : b.T ⊔ Subgroup.zpowers t = ⊤ := by
    apply b.maxT.2
    exact lt_of_le_not_ge le_sup_left (fun h => ht (h ((show Subgroup.zpowers t ≤ b.T ⊔ Subgroup.zpowers t from le_sup_right) (Subgroup.mem_zpowers t))))
  obtain ⟨g,hg⟩ := b.trans b.point x
  obtain ⟨a,⟨i,rfl⟩,k,hk,rfl⟩ :=
    (Subgroup.mem_sup_of_normal_right (s := Subgroup.zpowers t) (t := b.T)).mp
      (show g ∈ Subgroup.zpowers t ⊔ b.T by rw [sup_comm, he]; trivial)
  exact ⟨i,ρ k b.point,⟨⟨k,hk⟩,rfl⟩,by simpa using hg⟩

end Frame
end

end Actions

/-!
Projections of normal subgroups

On a distinguished block, part is the image of the intersection with the
block kernel. The subgroup single comes from elements fixing all other
blocks pointwise. An element moving the blocks relates these projections
through its commutators.
-/

section Frames

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

abbrev F := (cut b.invariant).range
abbrev first := proj b.invariant
abbrev rest := proj b.invariant.compl
abbrev part (A : Subgroup G) := (A.subgroupOf b.T).map b.first
abbrev single (A : Subgroup G) := (A.subgroupOf b.T ⊓ b.rest.ker).map b.first

omit hp [Finite G] [Finite X] in
lemma sub_inj : Function.Injective b.action := b.faithful.comp b.T.subtype_injective

lemma trans_F : TransitiveOn b.F.subtype := transitive_reach b.action b.point

lemma pg_F (pg : IsPGroup p G) : IsPGroup p b.F :=
  (pg.to_subgroup b.T).of_surjective b.first (onto_proj b.invariant)

lemma F_bound (pg : IsPGroup p G) : (p - 1) * wt p b.F < Nat.card b.block :=
  (wperm (b.pg_F pg) _ b.F.subtype_injective).2 b.pos

lemma F_top : b.part ⊤ = ⊤ :=
  Subgroup.map_top_of_surjective _ (onto_proj b.invariant)

lemma part_normal (A : Subgroup G) [A.Normal] : (b.part A).Normal :=
  Subgroup.Normal.map inferInstance _ (onto_proj b.invariant)

lemma single_normal (A : Subgroup G) [A.Normal] : (b.single A).Normal :=
  Subgroup.Normal.map inferInstance _ (onto_proj b.invariant)

lemma part_comm {A B C : Subgroup G} (h : ModComm A B C) :
    ModComm (b.part A) (b.part B) (b.part C) :=
  (h.restrict b.T).map b.first

lemma single_comm {A B C : Subgroup G} (h : ModComm A B C) :
    ModComm (b.single A) (b.part B) (b.single C) :=
  ((h.restrict b.T).cut b.rest.ker).map b.first

lemma single_le (A : Subgroup G) : b.single A ≤ b.part A := Subgroup.map_mono inf_le_left

lemma single_weight (pg : IsPGroup p G) (A : Subgroup G) :
    wt p (b.single A) = wt p (A.subgroupOf b.T ⊓ b.rest.ker : Subgroup b.T) := by
  have h := wmap (pg.to_subgroup b.T) b.first (A.subgroupOf b.T ⊓ b.rest.ker)
  rw [inf_assoc, inf_comm b.rest.ker, cuts_inj b.sub_inj b.invariant, inf_bot_eq, wbot,
    add_zero] at h
  exact h.symm

omit hp [Finite G] [Finite X] in
lemma outside {H : Subgroup G} (h : ¬ H ≤ b.T) : ∃ t ∈ H, t ∉ b.T := by
  by_contra! hn
  exact h (fun x hx => hn x hx)

lemma single_killed {A H B : Subgroup G} (h : ModComm A H B) (hm : ¬ H ≤ b.T) :
    b.single A ≤ b.part B := by
  obtain ⟨t,ht,hto⟩ := b.outside hm
  rintro _ ⟨g,⟨hg,hk⟩,rfl⟩
  have ht' : t⁻¹ ∉ b.T := fun he => hto (b.T.inv_mem_iff.mp he)
  have hc : g.val*t*g.val⁻¹*t⁻¹ ∈ b.T := by
    rw [mul_assoc, mul_assoc, ← mul_assoc t]
    exact b.T.mul_mem g.property (b.normal.conj_mem _ (b.T.inv_mem g.property) t)
  refine ⟨⟨_,hc⟩, h g.val hg t ht, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change ρ (g.val*t*g.val⁻¹*t⁻¹) x.val = ρ g.val x.val
  have hfix := (proj_ker b.invariant.compl).mp (b.rest.ker.inv_mem hk)
    _ (b.out t⁻¹ ht' x.val x.property)
  change ρ g.val⁻¹ (ρ t⁻¹ x.val) = ρ t⁻¹ x.val at hfix
  simp only [map_mul, Perm.mul_apply, hfix]
  simp

lemma comm_bound (pg : IsPGroup p G) {A H B : Subgroup G}
    (h : ModComm A H B) (hm : ¬ H ≤ b.T) :
    wt p (A.subgroupOf b.T) ≤ wt p b.F + wt p B := by
  obtain ⟨t,ht,hto⟩ := b.outside hm
  let code : A.subgroupOf b.T → b.F × B := fun x =>
    (b.first x.val, ⟨_, h x.val.val x.property t ht⟩)
  have hinj : Function.Injective code := by
    intro x y he
    have hpj : b.first x.val = b.first y.val := congrArg Prod.fst he
    have hc : x.val.val*t*x.val.val⁻¹*t⁻¹ = y.val.val*t*y.val.val⁻¹*t⁻¹ :=
      congrArg (fun u : b.F × B => u.2.val) he
    let z : b.T := y.val⁻¹*x.val
    have hz : z ∈ b.first.ker := by
      rw [MonoidHom.mem_ker, show z = y.val⁻¹*x.val from rfl, map_mul, map_inv, hpj, inv_mul_cancel]
    have hc' : Commute z.val t := by
      change y.val.val⁻¹ * x.val.val * t = t * (y.val.val⁻¹ * x.val.val)
      calc
        _ = y.val.val⁻¹ * (x.val.val*t*x.val.val⁻¹*t⁻¹) * t * x.val.val := by group
        _ = _ := by rw [hc]; group
    have hfix : ρ z.val = ρ 1 := by
      rw [map_one]
      apply Equiv.ext
      intro v
      obtain ⟨i,u,hu,rfl⟩ := b.shift t hto v
      change ρ z.val (ρ (t^i) u) = ρ (t^i) u
      have he' : ρ z.val u = u := (proj_ker b.invariant).mp hz u hu
      rw [← Perm.mul_apply, ← map_mul, (hc'.zpow_right i).eq, map_mul, Perm.mul_apply, he']
    exact Subtype.ext (Subtype.ext (inv_mul_eq_one.mp (b.faithful hfix)).symm)
  have hle := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod, card_wt ((pg.to_subgroup b.T).to_subgroup _),
      card_wt (b.pg_F pg), card_wt (pg.to_subgroup B), ← pow_add] at hle
  exact (pow_le_pow_iff_right₀ hp.out.one_lt).mp hle

lemma double_swap (h2 : p = 2) (t : G) (ht : t ∉ b.T) :
    ∀ x ∈ (b.blockᶜ : Set X), ρ t x ∈ b.block := by
  have ht' : t⁻¹ ∉ b.T := fun he => ht (b.T.inv_mem_iff.mp he)
  have he : ρ t⁻¹ '' b.block = b.blockᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact b.out _ ht' x hx
    · rw [Set.ncard_image_of_injective _ (ρ t⁻¹).injective, ← Nat.card_coe_set_eq,
        ← Nat.card_coe_set_eq]
      have hsize := b.size
      subst p
      have := size_add b.block
      omega
  rw [← he]
  rintro _ ⟨x,hx,rfl⟩
  simpa using hx

lemma two_weights (pg : IsPGroup p G) (h2 : p = 2) (A : Subgroup G) [na : A.Normal] :
    wt p (A.subgroupOf b.T) = wt p (b.part A) + wt p (b.single A) := by
  rw [b.single_weight pg, wmap (pg.to_subgroup b.T) b.first (A.subgroupOf b.T)]
  congr 1
  obtain ⟨t,_,ht⟩ := SetLike.exists_of_lt b.maxT.lt_top
  have ht' : t⁻¹ ∉ b.T := fun he => ht (b.T.inv_mem_iff.mp he)
  have aux (s u : Set X) (hs : Pres b.action s) (hu : Pres b.action u)
      (hsu : ∀ x ∈ u, ρ t⁻¹ x ∈ s) :
      wt p (A.subgroupOf b.T ⊓ (proj hs).ker : Subgroup b.T) ≤
      wt p (A.subgroupOf b.T ⊓ (proj hu).ker : Subgroup b.T) := by
    let f : (A.subgroupOf b.T ⊓ (proj hs).ker : Subgroup b.T) →
        (A.subgroupOf b.T ⊓ (proj hu).ker : Subgroup b.T) := fun g =>
      ⟨⟨_, b.normal.conj_mem _ g.val.property t⟩, na.conj_mem _ g.property.1 t,
        (proj_ker hu).mpr (by
          intro x hx
          have he := (proj_ker hs).mp g.property.2 _ (hsu x hx)
          change ρ g.val.val (ρ t⁻¹ x) = ρ t⁻¹ x at he
          change ρ (t*g.val.val*t⁻¹) x = x
          simp only [map_mul, Perm.mul_apply, he]
          simp)⟩
    apply wt_le_of_inj f
    intro a c he
    have hq : t * a.val.val * t⁻¹ = t * c.val.val * t⁻¹ :=
      congrArg (fun g => g.val.val) he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel hq)))
  exact le_antisymm (aux _ _ b.invariant b.invariant.compl (b.double_swap h2 _ ht'))
    (aux _ _ b.invariant.compl b.invariant (b.out _ ht'))

end Frame

end Frames

/-!
Two simultaneous bounds for p equal to two or three

If normal subgroups A and K commute modulo B, their weights sum to at most
2n/p + 2w(B). In particular an abelian quotient has weight at most n/p.
For a transitive group a quotient of weight greater than n/p has center of
weight at most n/(2p). In the two-block case the second assertion uses both
assertions on the smaller action.
-/

section CD

/-- Bound on two subgroups which commute modulo a third one. -/
def ComBound (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (A K B : Subgroup G), A.Normal → K.Normal → B.Normal → ModComm A K B →
    p * (wt p A + wt p K) ≤ 2*n + 2*p*wt p B

def UpBound (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (K B : Subgroup G), K.Normal → B.Normal → ModComm K ⊤ B →
    n + p*wt p B < p*wt p G → 2*p*wt p K ≤ n + 2*p*wt p B

def Bounds (p n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (X : Type) [Finite X] (ρ : G →* Perm X),
    Nat.card X = n → IsPGroup p G → Function.Injective ρ →
    ComBound p n G ∧ (TransitiveOn ρ → UpBound p n G)

lemma split_comm (pg : IsPGroup p G) (ρ : G →* Perm X)
    (hi : Function.Injective ρ) (s : Set X) (hs : Pres ρ s)
    (c1 : ComBound p (Nat.card s) (cut hs).range)
    (c2 : ComBound p (Nat.card (sᶜ : Set X)) (cut hs.compl).range) :
    ComBound p (Nat.card X) G := by
  intro A K B na nk nb h
  have h1 := c1 _ _ _ (na.map _ (onto_proj hs)) (nk.map _ (onto_proj hs))
    (nb.map _ (onto_proj hs)) (h.map (proj hs))
  have h2 := c2 _ _ _ ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((Subgroup.normal_inf_normal _ _).map _ (onto_proj hs.compl))
    ((h.both (proj hs).ker).map (proj hs.compl))
  rw [cut_weights pg hi hs A, cut_weights pg hi hs K, cut_weights pg hi hs B,
    ← size_add s]
  nlinarith only [h1,h2]

lemma proper_split_comm (pg : IsPGroup p G) (ρ : G →* Perm X)
    (hi : Function.Injective ρ) (s : Set X) (hs : Pres ρ s)
    (hs1 : 0 < Nat.card s) (hs2 : 0 < Nat.card (sᶜ : Set X))
    (ih : ∀ m < Nat.card X, Bounds p m) :
    ComBound p (Nat.card X) G := by
  have h := size_add s
  exact split_comm pg ρ hi s hs
    (ih _ (by omega : Nat.card s < Nat.card X) _ _ (cut hs).range.subtype rfl
      (pg.of_surjective _ (onto_proj hs)) (cut hs).range.subtype_injective).1
    (ih _ (by omega : Nat.card (sᶜ : Set X) < Nat.card X) _ _ (cut hs.compl).range.subtype rfl
      (pg.of_surjective _ (onto_proj hs.compl)) (cut hs.compl).range.subtype_injective).1

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

lemma heavy_comm (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (A K B : Subgroup G) [na : A.Normal] [nk : K.Normal] [nb : B.Normal]
    (h : ModComm A K B) (hm : ¬A ≤ b.T) :
    p * (wt p A + wt p K) ≤ 2 * Nat.card X + 2*p*wt p B := by
  have sz := b.size
  have hF := b.F_bound pg
  have wa : wt p A ≤ wt p (A.subgroupOf b.T) + 1 := by
    rw [w_inter pg b.maxT A, if_neg hm]
  have wk : wt p K ≤ wt p (K.subgroupOf b.T) + 1 := by
    rw [w_inter pg b.maxT K]; split <;> omega
  have wb : wt p (B.subgroupOf b.T) ≤ wt p B := by rw [wof_inf]; exact wle inf_le_left
  rcases hp23 with rfl | rfl
  · have ta := b.two_weights pg rfl A
    have tk := b.two_weights pg rfl K
    have tb := b.two_weights pg rfl B
    have ua : wt 2 (b.part A) ≤ wt 2 b.F := wsub _
    have uk : wt 2 (b.part K) ≤ wt 2 b.F := wsub _
    have vk := wle (p := 2) (b.single_killed h.symm hm)
    by_cases hk : K ≤ b.T
    · have hu := c _ _ _ (b.single_normal A) (b.part_normal K)
        (b.single_normal B) (b.single_comm h)
      have wk' := wof (p := 2) hk
      have hu' : 2 * (wt 2 (b.single A) + wt 2 (b.part K)) ≤
          2 * Nat.card b.block + 2*2*wt 2 (b.single B) := hu
      omega
    · have va := wle (p := 2) (b.single_killed h hk)
      omega
  · have hg := (wperm pg ρ b.faithful).2 (by have := b.pos; omega)
    have ua := wsub (p := 3) A
    have uk := b.comm_bound pg h.symm hm
    omega

lemma all_comm (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (ct : ComBound p (Nat.card X) b.T) : ComBound p (Nat.card X) G := by
  intro A K B na nk nb h
  by_cases ha : A ≤ b.T
  · by_cases hk : K ≤ b.T
    · have ht := ct _ _ _ (na.subgroupOf _) (nk.subgroupOf _) (nb.subgroupOf _) (h.restrict b.T)
      rw [wof ha, wof hk, wof_inf] at ht
      exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (wle inf_le_left)) _)
    · rw [add_comm (wt p A)]
      exact b.heavy_comm pg hp23 c K A B h.symm hk
  · exact b.heavy_comm pg hp23 c A K B h ha

lemma all_center (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (c : ComBound p (Nat.card b.block) b.F)
    (u : UpBound p (Nat.card b.block) b.F) : UpBound p (Nat.card X) G := by
  intro K B nk nb h hq
  have sz := b.size
  have hF := b.F_bound pg
  have hm : ¬(⊤ : Subgroup G) ≤ b.T :=
    fun hh => b.maxT.ne_top (top_unique hh)
  have wg := w_inter pg b.maxT ⊤
  rw [wtop, if_neg hm] at wg
  have hk : K ≤ b.T := by
    by_contra hn
    have hb := b.comm_bound pg h.symm hn
    rcases hp23 with rfl | rfl <;> omega
  have wk := wof (p := p) hk
  rcases hp23 with rfl | rfl
  · have tg := b.two_weights pg rfl ⊤
    rw [b.F_top, wtop] at tg
    have tg' : wt 2 ((⊤ : Subgroup G).subgroupOf b.T) =
        wt 2 b.F + wt 2 (b.single ⊤) := tg
    have tk := b.two_weights pg rfl K
    have tb := b.two_weights pg rfl B
    have wb := w_inter pg b.maxT B
    have vk := wle (p := 2) (b.single_killed h hm)
    have vb := wle (p := 2) (b.single_le B)
    have cz := c _ _ _ (b.single_normal ⊤) (b.part_normal K)
      (b.single_normal B) (b.single_comm h.symm)
    have cz' : 2 * (wt 2 (b.single ⊤) + wt 2 (b.part K)) ≤
          2 * Nat.card b.block + 2*2*wt 2 (b.single B) := cz
    by_cases hj : Nat.card b.block + 2*wt 2 (b.single B) ≤ 2*wt 2 (b.single ⊤)
    · omega
    · have k1 := b.part_comm h
      have k2 := b.single_comm h
      rw [b.F_top] at k1 k2
      have w1 : Nat.card b.block + 2*wt 2 (b.part B) < 2*wt 2 b.F := by omega
      have w2 : Nat.card b.block + 2*wt 2 (b.single B) < 2*wt 2 b.F := by omega
      have h1 : 2*2*wt 2 (b.part K) ≤ Nat.card b.block + 2*2*wt 2 (b.part B) :=
        u _ _ (b.part_normal K) (b.part_normal B) k1 w1
      have h2 : 2*2*wt 2 (b.single K) ≤ Nat.card b.block + 2*2*wt 2 (b.single B) :=
        u _ _ (b.single_normal K) (b.single_normal B) k2 w2
      omega
  · have h1 := b.comm_bound pg h hm
    omega

end Frame

theorem both_bounds (hp23 : p = 2 ∨ p = 3) (n : ℕ) : Bounds p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ X _ ρ hn pg hi
    subst n
    by_cases ht : TransitiveOn ρ
    · by_cases hX : 1 < Nat.card X
      · obtain ⟨b⟩ := frame_exists pg hi ht hX
        obtain ⟨c,u⟩ := ih _ b.small _ _ _ rfl (b.pg_F pg) b.F.subtype_injective
        have hs : 0 < Nat.card (b.blockᶜ : Set X) := by
          have := b.small
          have := size_add b.block
          omega
        have ct := proper_split_comm (pg.to_subgroup b.T) b.action b.sub_inj
          b.block b.invariant b.pos hs ih
        exact ⟨b.all_comm pg hp23 c ct, fun _ => b.all_center pg hp23 c (u b.trans_F)⟩
      · have hw : wt p G = 0 := by
          have hw := wperm pg ρ hi
          rcases hp23 with rfl | rfl <;> omega
        constructor
        · intro A K B _ _ _ _
          have ha := wsub (p := p) A
          have hk := wsub (p := p) K
          rw [show wt p A = 0 by omega, show wt p K = 0 by omega]
          simp
        · intro _ K B _ _ _ hq
          simp [hw] at hq
    · obtain ⟨s,hs,h1,h2⟩ := intransitive ht
      exact ⟨proper_split_comm pg ρ hi s hs h1 h2 ih, fun h => (ht h).elim⟩

lemma ab_bound (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (B : Subgroup G) [nb : B.Normal]
    (h : ModComm ⊤ ⊤ B) : p * wt p G ≤ Nat.card X + p*wt p B := by
  have c := (both_bounds hp23 (Nat.card X) G X ρ rfl pg hi).1
    ⊤ ⊤ B inferInstance inferInstance nb h
  rw [wtop] at c
  nlinarith only [c]

lemma center_bound (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (f : G →* D) (hf : Function.Surjective f)
    (h : Nat.card X < p * wt p D) : 2*p*wt p (Subgroup.center D) ≤ Nat.card X := by
  have hg := wrange pg f
  rw [MonoidHom.range_eq_top.mpr hf, wtop] at hg
  let K := (Subgroup.center D).comap f
  have hm : ModComm K ⊤ f.ker := by
    intro x hx y _
    have hx' := Subgroup.mem_center_iff.mp (show f x ∈ Subgroup.center D from hx) (f y)
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hx']
    group
  have hu := (both_bounds hp23 (Nat.card X) G X ρ rfl pg hi).2 ht
    K f.ker inferInstance inferInstance hm (by rw [hg]; nlinarith only [h])
  dsimp only [K] at hu
  rw [wpre pg f hf] at hu
  nlinarith only [hu]

end CD

/-!
Successive kernels on the blocks

Conjugate the first projection by a block mover, killing the previous
projections at each step. The resulting two or three weights add up to
the weight in the block kernel.
-/

section Twists

namespace Frame
variable {ρ : G →* Perm X} (b : Frame ρ p)

def twist (t : G) : b.T →* b.T where
  toFun x := ⟨_,b.normal.conj_mem _ x.property t⟩
  map_one' := by apply Subtype.ext; change t * 1 * t⁻¹ = 1; group
  map_mul' x y := by
    apply Subtype.ext
    change t * (x.val*y.val) * t⁻¹ = (t*x.val*t⁻¹)*(t*y.val*t⁻¹)
    group

abbrev side (t : G) := b.first.comp (b.twist t)

lemma onto_side (t : G) : Function.Surjective (b.side t) := by
  intro a
  obtain ⟨x,rfl⟩ := onto_proj b.invariant a
  refine ⟨b.twist t⁻¹ x, congrArg b.first ?_⟩
  apply Subtype.ext
  change t * (t⁻¹*x.val*(t⁻¹)⁻¹) * t⁻¹ = x.val
  group

lemma killed_side (t : G) {A B : Subgroup G} (h : ModComm A ⊤ B) :
    (A.subgroupOf b.T ⊓ b.first.ker).map (b.side t) ≤ b.part B := by
  rintro _ ⟨g,⟨hg,hk⟩,rfl⟩
  refine ⟨b.twist t g * g⁻¹, h.symm t trivial g.val hg, ?_⟩
  rw [map_mul, map_inv, b.first.mem_ker.mp hk, inv_one, mul_one]
  rfl

lemma side_kill {t : G} {g : b.T} (h : g ∈ (b.side t).ker)
    (x : X) (hx : x ∈ b.block) :
    ρ g.val (ρ t⁻¹ x) = ρ t⁻¹ x := by
  have he := (proj_ker b.invariant).mp (show b.twist t g ∈ b.first.ker from h) x hx
  change ρ (t*g.val*t⁻¹) x = x at he
  apply (ρ t).injective
  simpa using he

lemma ker_joint (hp23 : p = 2 ∨ p = 3) (t : G) (ht : t ∉ b.T) (g : b.T)
    (hg : g ∈ b.first.ker) (hk : g ∈ (b.side t).ker)
    (hl : p = 3 → g ∈ (b.side (t^2)).ker) : g = 1 := by
  have nt := b.normal
  have htp : t ^ p ∈ b.T := by
    have he : Nat.card (G ⧸ b.T) = p := b.T.index_eq_card.symm.trans b.idx
    rw [← QuotientGroup.ker_mk' b.T, MonoidHom.mem_ker, map_pow]
    have hz : ((QuotientGroup.mk' b.T) t) ^ Nat.card (G ⧸ b.T) = 1 := pow_card_eq_one'
    rwa [he] at hz
  apply Subtype.ext
  apply b.faithful
  change ρ g.val = ρ 1
  rw [map_one]
  apply Equiv.ext
  intro z
  obtain ⟨i,y,hy,rfl⟩ := b.shift t⁻¹ (fun hh => ht (b.T.inv_mem_iff.mp hh)) z
  let j := i % (p : ℤ)
  let k := i / (p : ℤ)
  have hj : 0 ≤ j ∧ j < (p : ℤ) :=
    ⟨Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero),
      Int.emod_lt_of_pos _ (by exact_mod_cast hp.out.pos)⟩
  have he : (t⁻¹)^i = (t^j)⁻¹ * ((t^p)⁻¹)^k := by
    have hz : i = j + (p : ℤ)*k := (Int.emod_add_mul_ediv _ _).symm
    calc
      _ = (t⁻¹)^(j + (p : ℤ)*k) := congrArg (fun a : ℤ => (t⁻¹)^a) hz
      _ = _ := by rw [zpow_add, zpow_mul, inv_zpow, inv_zpow, zpow_natCast]
  rw [he, map_mul, Perm.mul_apply]
  have hu : ρ (((t^p)⁻¹)^k) y ∈ b.block :=
    b.invariant ⟨_,b.T.zpow_mem (b.T.inv_mem htp) k⟩ y hy
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∧ p = 3) with h0|h1|⟨h2,hp3⟩
  · rw [h0,zpow_zero,inv_one,map_one,Perm.one_apply]
    exact (proj_ker b.invariant).mp hg _ hu
  · rw [h1,zpow_one]
    exact b.side_kill hk _ hu
  · rw [h2,show t ^ (2:ℤ) = t^2 by simp]
    exact b.side_kill (hl hp3) _ hu

abbrev mid (t : G) (A : Subgroup G) :=
  (A.subgroupOf b.T ⊓ b.first.ker).map (b.side t)
abbrev lastP (t : G) (A : Subgroup G) :=
  (A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker).map (b.side (t^2))

lemma three_weights (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3) (t : G) (ht : t ∉ b.T)
    (A : Subgroup G) : wt p (A.subgroupOf b.T) =
      wt p (b.part A) + wt p (b.mid t A) + wt p (b.lastP t A) := by
  have he : A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker ⊓ (b.side (t^2)).ker = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun g hg => b.ker_joint hp23 t ht g hg.1.1.2 hg.1.2 (fun _ => hg.2)
  have pt := pg.to_subgroup b.T
  rw [wmap pt b.first (A.subgroupOf b.T), wmap pt (b.side t) (A.subgroupOf b.T ⊓ _),
    wmap pt (b.side (t^2)) (A.subgroupOf b.T ⊓ _ ⊓ _), he, wbot, add_zero, ← add_assoc]

lemma two_last (h2 : p = 2) (t : G) (ht : t ∉ b.T) (A : Subgroup G) :
    wt p (b.lastP t A) = 0 := by
  have he : A.subgroupOf b.T ⊓ b.first.ker ⊓ (b.side t).ker = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun g hg => b.ker_joint (.inl h2) t ht g hg.1.2 hg.2 (fun h => by omega)
  unfold lastP
  rw [he, Subgroup.map_bot, wbot]
end Frame

end Twists

/-!
An estimate for large transitive orbits

For a central section, normalize the two subgroup weights by the degree.
If their difference is large, the first denominator and second numerator
after splitting into blocks force a deviation from the mean. The quadratic
terms in the score turn this into a uniform gain on at least one block.
-/

section Pot

def energy (x y : ℝ) := 1000 * (x-y) + x^2 + y^2
def score (n a b : ℕ) := energy ((a : ℝ) / n) ((b : ℝ) / n)
def gain : ℝ := 1 / 1000000

lemma score_bdd {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    score n a b ≤ 1002 := by
  have hx : (a : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) (by positivity)
  have hy : (b : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)
  have hx' : 0 ≤ (a : ℝ) / n := by positivity
  have hy' : 0 ≤ (b : ℝ) / n := by positivity
  unfold score energy
  nlinarith only [hx,hx',hy,hy']

lemma score_large {n a b : ℕ} (hn : 0 < n) (h : n + 36*b < 36*a) :
    20 < score n a b := by
  have h' : (n : ℝ) + 36*b < 36*a := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := by positivity
  have h'' : (1:ℝ) < 36*((a:ℝ)/n - (b:ℝ)/n) := by
    rw [← sub_div, ← mul_div_assoc, lt_div_iff₀ hn']
    linarith
  unfold score energy
  nlinarith only [h'',sq_nonneg ((a:ℝ)/n), sq_nonneg ((b:ℝ)/n)]

lemma energy_secant (x y u v : ℝ) :
    energy u v = energy x y + (1000 + 2*x)*(u-x) + (2*y-1000)*(v-y) +
      (u-x)^2 + (v-y)^2 := by unfold energy; ring

lemma energy_gap {x y a b c d e f : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : 20 < energy x y) (hc : c ≤ b)
    (h1 : 3*x - 1/100000000 ≤ a + c + e) (h2 : b + d + f ≤ 3*y) :
    energy x y + gain ≤ energy a b ∨ energy x y + gain ≤ energy c d ∨
    energy x y + gain ≤ energy e f := by
  have ht : (1:ℝ)/100 < x-y := by unfold energy at h; nlinarith
  have hh : (1:ℝ)/10000 < (x-y)^2 := by nlinarith only [ht]
  have hm : (x-y)^2 ≤ 2*((c-x)^2+(b-y)^2) := by
    nlinarith only [ht,hc,sq_nonneg (c-x+(b-y)), mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ x-y by linarith only [ht]), sq_nonneg (b-c)]
  have hx1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1000+2*x by linarith)
  have hy1 := mul_le_mul_of_nonpos_left h2 (show 2*y-1000 ≤ 0 by linarith)
  by_contra! hn
  unfold gain at hn
  linarith only [hn.1,hn.2.1,hn.2.2,hx',hx1,hy1,hh,hm, energy_secant x y a b,
    energy_secant x y c d, energy_secant x y e f,sq_nonneg (a-x),sq_nonneg (d-y),
    sq_nonneg (e-x),sq_nonneg (f-y)]

lemma score_gain {m n a b a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hs : n = 2*m ∧ a₃ = 0 ∧ b₃ = 0 ∨ n = 3*m)
    (hm : 100000000 ≤ m) (ha : a ≤ n) (hb : b ≤ n)
    (h : 20 < score n a b)
    (h1 : a ≤ a₁+a₂+a₃+1) (h2 : b₁+b₂+b₃ ≤ b) (hc : a₂ ≤ b₁) :
    score n a b + gain ≤ score m a₁ b₁ ∨
    score n a b + gain ≤ score m a₂ b₂ ∨
    score n a b + gain ≤ score m a₃ b₃ := by
  have hm' : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have h1' : (a:ℝ) ≤ a₁+a₂+a₃+1 := by exact_mod_cast h1
  have h2' : (b₁:ℝ)+b₂+b₃ ≤ b := by exact_mod_cast h2
  have hx := div_le_one_of_le₀ (show (a:ℝ) ≤ n by exact_mod_cast ha) (by positivity)
  have hy := div_le_one_of_le₀ (show (b:ℝ) ≤ n by exact_mod_cast hb) (by positivity)
  have hca : (a₂:ℝ)/m ≤ (b₁:ℝ)/m := by gcongr
  unfold score at h ⊢
  have eg (e f : ℝ) := energy_gap (e := e) (f := f) (by positivity) hx (by positivity) hy h hca
    (a := (a₁:ℝ)/m) (d := (b₂:ℝ)/m)
  rcases hs with ⟨rfl,rfl,rfl⟩ | rfl
  · have e := eg (e := (a:ℝ) / (↑(2*m : ℕ) : ℝ)) (f := (b:ℝ) / (↑(2*m : ℕ) : ℝ))
      (by push_cast at h1' h2' ⊢; field_simp; linarith) (by push_cast at h1' h2' ⊢; field_simp; linarith)
    rcases e with e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · unfold gain at e
      linarith
  · exact eg (e := (a₃:ℝ)/m) (f := (b₃:ℝ)/m)
      (by push_cast; field_simp; linarith) (by push_cast; field_simp; linarith)

end Pot

/-!
Iteration and passage to general actions

The score is bounded by 1002. Iterating the gain therefore rules out a
central section of weight greater than n/36 once every orbit exceeds an
absolute threshold. Each orbit contributes additively to this bound.
-/

section Long

def Sections (p n : ℕ) (G : Type) [Group G] : Prop :=
  ∀ (A B : Subgroup G), A.Normal → B.Normal → ModComm A ⊤ B →
    36 * wt p A ≤ n + 36 * wt p B

lemma frame_gain {ρ : G →* Perm X} (b : Frame ρ p) (pg : IsPGroup p G)
    (hp23 : p = 2 ∨ p = 3) (hm : 100000000 ≤ Nat.card b.block)
    (A B : Subgroup G) (na : A.Normal) (nb : B.Normal) (h : ModComm A ⊤ B)
    (hsc : 20 < score (Nat.card X) (wt p A) (wt p B)) :
    ∃ U V : Subgroup b.F, U.Normal ∧ V.Normal ∧ ModComm U ⊤ V ∧
      score (Nat.card X) (wt p A) (wt p B) + gain ≤
        score (Nat.card b.block) (wt p U) (wt p V) := by
  obtain ⟨t,_,ht⟩ := SetLike.exists_of_lt b.maxT.lt_top
  have hs : Nat.card X = 2 * Nat.card b.block ∧ wt p (b.lastP t A) = 0 ∧ wt p (b.lastP t B) = 0 ∨
      Nat.card X = 3 * Nat.card b.block := by
    rcases hp23 with h2|h3
    · exact .inl ⟨b.size.trans (congrArg (· * Nat.card b.block) h2),
        b.two_last h2 t ht A, b.two_last h2 t ht B⟩
    · exact .inr (b.size.trans (congrArg (· * Nat.card b.block) h3))
  have ha := w_inter pg b.maxT A
  have hb := w_inter pg b.maxT B
  rw [b.three_weights pg hp23 t ht] at ha hb
  have hk : wt p (b.mid t A) ≤ wt p (b.part B) := wle (b.killed_side t h)
  have hw := wperm_le pg ρ b.faithful
  have hx := (wsub (p := p) A).trans hw
  have hy := (wsub (p := p) B).trans hw
  have h1 : wt p A ≤ wt p (b.part A) + wt p (b.mid t A) + wt p (b.lastP t A) + 1 := by
    split at ha <;> omega
  have h2 : wt p (b.part B) + wt p (b.mid t B) + wt p (b.lastP t B) ≤ wt p B := by omega
  rcases score_gain hs hm hx hy hsc h1 h2 hk with he | he | he
  · refine ⟨_,_,b.part_normal A,b.part_normal B,?_,he⟩
    simpa only [b.F_top] using b.part_comm h
  · refine ⟨b.mid t A,b.mid t B,
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side t),
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side t),?_,he⟩
    have hc := ((h.restrict b.T).cut b.first.ker).map (b.side t)
    change ModComm (b.mid t A) ((⊤ : Subgroup b.T).map (b.side t)) (b.mid t B) at hc
    rwa [Subgroup.map_top_of_surjective _ (b.onto_side t)] at hc
  · refine ⟨b.lastP t A,b.lastP t B,
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side (t^2)),
      (Subgroup.normal_inf_normal ..).map _ (b.onto_side (t^2)),?_,he⟩
    have hc := (((h.restrict b.T).cut b.first.ker).cut (b.side t).ker).map (b.side (t^2))
    change ModComm (b.lastP t A) ((⊤ : Subgroup b.T).map (b.side (t^2))) (b.lastP t B) at hc
    rwa [Subgroup.map_top_of_surjective _ (b.onto_side (t^2))] at hc

lemma score_iterations (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) (ht : TransitiveOn ρ)
    (A B : Subgroup G) (na : A.Normal) (nb : B.Normal) (h : ModComm A ⊤ B)
    (hsc : 20 < score (Nat.card X) (wt p A) (wt p B))
    (k : ℕ) (hn : 100000000 * 3^k ≤ Nat.card X) :
    score (Nat.card X) (wt p A) (wt p B) + k*gain ≤ 1002 := by
  induction k generalizing G X with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have hw := wperm_le pg ρ hi
    exact score_bdd ((wsub A).trans hw) ((wsub B).trans hw)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hn
    have he : 100000000 ≤ 100000000 * 3^k := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨b⟩ := frame_exists pg hi ht (by omega)
    have hm : 100000000 * 3^k ≤ Nat.card b.block := by
      have hs := b.size
      rcases hp23 with rfl | rfl <;> omega
    obtain ⟨U,V,nu,nv,hc,hg⟩ := frame_gain b pg hp23 (he.trans hm) A B na nb h hsc
    have hg0 : 0 < gain := by unfold gain; norm_num
    have hnew : 20 < score (Nat.card b.block) (wt p U) (wt p V) := by linarith
    have hstep := ih (b.pg_F pg) b.F.subtype b.F.subtype_injective b.trans_F U V nu nv hc hnew hm
    push_cast
    linarith

def LongAction (ρ : G →* Perm X) (C : ℕ) := ∀ x, C ≤ Nat.card (Reach ρ x)

lemma all_sections (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ)
    (hl : LongAction ρ (100000000 * 3^k)) :
    Sections p (Nat.card X) G := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing G X with
  | h n ih =>
    subst n
    intro A B na nb h
    by_cases ht : TransitiveOn ρ
    · by_contra! he
      have hu := (wsub (p := p) A).trans (wperm_le pg ρ hi)
      have hpos : 0 < Nat.card X := by omega
      obtain ⟨x⟩ := Finite.card_pos_iff.mp hpos
      have hh := hl x
      rw [transitive_all ht, Nat.card_univ] at hh
      have hsc := score_large hpos he
      have := score_iterations pg hp23 ρ hi ht A B na nb h hsc k hh
      linarith
    obtain ⟨s,hs,h1,h2⟩ := intransitive ht
    have su := size_add s
    have aux (u : Set X) (hu : Pres ρ u) (hu' : Nat.card u < Nat.card X) :
        Sections p (Nat.card u) (cut hu).range := by
      apply ih _ hu' (pg.of_surjective _ (onto_proj hu)) (cut hu).range.subtype
        (cut hu).range.subtype_injective _ rfl
      intro x
      rw [reach_proj hu]
      exact hl x.val
    have hq := h.map (proj hs)
    rw [Subgroup.map_top_of_surjective _ (onto_proj hs)] at hq
    have hq' := ((h.cut (proj hs).ker).map (proj hs.compl))
    rw [Subgroup.map_top_of_surjective _ (onto_proj hs.compl)] at hq'
    have h3 := aux s hs (by omega) _ _ (na.map _ (onto_proj hs)) (nb.map _ (onto_proj hs)) hq
    have h4 := aux sᶜ hs.compl (by omega) _ _ ((Subgroup.normal_inf_normal ..).map _ (onto_proj hs.compl))
      ((Subgroup.normal_inf_normal ..).map _ (onto_proj hs.compl)) hq'
    rw [cut_weights pg hi hs A, cut_weights pg hi hs B]
    linarith only [su,h3,h4]

end Long

/-!
Finite counting

The lemma tally counts a family by a label and its fibers. Formulating
both bounds for indexed families lets us restrict to the realized labels.
-/

section Counting

def cnt (I : Type) : ℝ := Nat.card I

variable {I J : Type} [Finite I] [Finite J]

lemma cnt_nonneg (I : Type) : 0 ≤ cnt I := Nat.cast_nonneg _

omit [Finite I] in
lemma cnt_inj (f : I → J) (hf : Function.Injective f) : cnt I ≤ cnt J :=
  Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)

omit [Finite I] in
lemma cnt_empty [IsEmpty I] : cnt I = 0 := by simp [cnt]

lemma cnt_prod (I J : Type) : cnt (I × J) = cnt I * cnt J := by simp [cnt, Nat.card_prod]

lemma cnt_fun (I J : Type) [Finite I] [Finite J] : cnt (I → J) = cnt J ^ Nat.card I := by
  simp [cnt, Nat.card_fun]

lemma cnt_wt (pg : IsPGroup p G) : cnt G = (p:ℝ) ^ (wt p G : ℝ) := by
  rw [cnt,card_wt pg,Nat.cast_pow,Real.rpow_natCast]

lemma ppos (p : ℕ) [h : Fact p.Prime] : 0 < (p:ℝ) := by exact_mod_cast h.out.pos
lemma pone (p : ℕ) [h : Fact p.Prime] : 1 ≤ (p:ℝ) := by exact_mod_cast h.out.pos
lemma ptwo (p : ℕ) [h : Fact p.Prime] : 2 ≤ (p:ℝ) := by exact_mod_cast h.out.two_le

lemma cnt_fibers (f : I → J) {v : ℝ}
    (hv : ∀ j : J, cnt {i // f i = j} ≤ v) : cnt I ≤ cnt J * v := by
  let := Fintype.ofFinite J
  unfold cnt
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hv j)).trans ?_
  simp [Nat.card_eq_fintype_card]

lemma tally {Y : Type} (f : I → Y) {u v : ℝ} (hv : 0 ≤ v)
    (tags : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective (f ∘ g) → cnt S ≤ u)
    (fiber : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective g →
      (∀ a b, f (g a) = f (g b)) → cnt S ≤ v) :
    cnt I ≤ u * v := by
  let tag : I → Set.range f := Set.rangeFactorization f
  have ht : cnt (Set.range f) ≤ u := by
    have ht : Function.Surjective tag := Set.rangeFactorization_surjective
    apply tags _ (Function.surjInv ht)
    intro a b he
    have hh : tag (Function.surjInv ht a) = tag (Function.surjInv ht b) := Subtype.ext he
    simpa only [Function.rightInverse_surjInv ht _] using hh
  refine (cnt_fibers tag ?_).trans (mul_le_mul_of_nonneg_right ht hv)
  intro j
  apply fiber _ Subtype.val Subtype.val_injective
  intro a b
  exact congrArg Subtype.val (a.property.trans b.property.symm)

lemma pack {Y : Type} [Finite Y] (B : I → Type) [∀ i, Finite (B i)]
    (f : (i : I) → B i → Y)
    (hi : ∀ i j a b, f i a = f j b → i = j)
    (hf : ∀ i, Function.Injective (f i)) {v : ℝ} (hv : ∀ i, v ≤ cnt (B i)) :
    cnt I * v ≤ cnt Y := by
  let := Fintype.ofFinite I
  have h : Function.Injective (fun s : Σ i, B i => f s.1 s.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    obtain rfl := hi i j a b he
    exact congrArg (Sigma.mk i) (hf i he)
  refine le_trans ?_ (cnt_inj _ h)
  unfold cnt
  rw [Nat.card_sigma,Nat.cast_sum]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  simp [Nat.card_eq_fintype_card]

lemma cnt_one [Subsingleton I] : cnt I ≤ 1 := by
  unfold cnt
  exact_mod_cast (Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton I))

lemma cnt_of_unique (h : ∀ i j : I, i = j) : cnt I ≤ 1 :=
  have := Subsingleton.intro h
  cnt_one

omit [Finite J] in
lemma cnt_range (f : I → J) : cnt (Set.range f) ≤ cnt I :=
  Nat.cast_le.mpr (Finite.card_range_le f)

end Counting

/-!
Generating tuples

A tuple of length k suffices when k is at least the missing weight.
At each necessary extension at least half the group is available.
For a group of weight w this gives a bound with exponent w²/4 + 2w
on the total number of subgroups.
-/

section Gen

variable {I : Type} [Finite I]

def Enough (A : Subgroup G) {k : ℕ} (f : Fin k → G) : Prop :=
  ∀ L : Subgroup G, A ≤ L → (∀ i, f i ∈ L) → L = ⊤

lemma many_generators (pg : IsPGroup p G) (A : Subgroup G) (k : ℕ)
    (hk : wt p G ≤ wt p A + k) :
    (cnt G / 2)^k ≤ cnt {f : Fin k → G // Enough A f} := by
  have hc : 0 ≤ cnt G := cnt_nonneg _
  induction k generalizing A with
  | zero =>
    have ha : A = ⊤ := by
      by_contra hn
      have := wlt pg (lt_top_iff_ne_top.mpr hn)
      rw [wtop] at this
      omega
    have : Nonempty {f : Fin 0 → G // Enough A f} :=
      ⟨⟨fun _ => 1, fun L h _ => top_unique (ha ▸ h)⟩⟩
    rw [pow_zero, cnt]
    exact_mod_cast (Nat.card_pos (α := {f : Fin 0 → G // Enough A f}))
  | succ k ih =>
    by_cases ha : A = ⊤
    · have he : ∀ f : Fin (k+1) → G, Enough A f := fun f L h _ => top_unique (ha ▸ h)
      refine le_trans ?_ (cnt_inj (fun f => (⟨f,he f⟩ : {f : Fin (k+1) → G // Enough A f}))
        (fun _ _ h => congrArg Subtype.val h))
      rw [cnt_fun,Nat.card_fin]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    let S := (A : Set G)ᶜ
    have hs : cnt G / 2 ≤ cnt S := by
      have hidx : 2 ≤ A.index := by
        have h1 : A.index ≠ 0 := by rw [A.index_eq_card]; exact Nat.card_pos.ne'
        have h2 := mt Subgroup.index_eq_one.mp ha
        omega
      have hm := Nat.mul_le_mul_left (Nat.card A) hidx
      rw [Subgroup.card_mul_index] at hm
      have hcard : Nat.card A + Nat.card S = Nat.card G := size_add (A : Set G)
      have hu : Nat.card G ≤ 2 * Nat.card S := by omega
      unfold cnt
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hu
    let L (a : S) := A ⊔ Subgroup.zpowers a.val
    have hlt (a : S) : A < L a :=
      lt_of_le_not_ge le_sup_left fun h => a.property
        (Subgroup.zpowers_le.mp ((show Subgroup.zpowers a.val ≤ L a from le_sup_right).trans h))
    let B (a : S) := {f : Fin k → G // Enough (L a) f}
    let f (a : S) (u : B a) : {f : Fin (k+1) → G // Enough A f} :=
      ⟨Fin.cons a.val u.val, fun H hA hmem => u.property H
        (sup_le hA (Subgroup.zpowers_le.mpr (by simpa using hmem 0)))
        (fun i => by simpa using hmem i.succ)⟩
    rw [pow_succ']
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (cnt G / 2)^k)).trans ?_
    refine pack B f ?_ ?_ ?_
    · intro i j a b he
      exact Subtype.ext (by simpa [f] using congrFun (congrArg Subtype.val he) 0)
    · intro i a b he
      apply Subtype.ext
      funext j
      simpa [f] using congrFun (congrArg Subtype.val he) j.succ
    · exact fun a => ih (L a) (by have := wlt pg (hlt a); omega)

lemma long_generators (pg : IsPGroup p G) {n : ℕ} (hs : Sections p n G) :
    ∃ f : Fin (n / 36) → G, Enough ⊥ f := by
  let A : Subgroup G := ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
  have h : ModComm ⊤ ⊤ A := fun x hx y hy => Subgroup.commutator_mem_commutator hx hy
  have ha := hs ⊤ A inferInstance inferInstance h
  rw [wtop] at ha
  have hpos : 0 < cnt G := by rw [cnt]; exact_mod_cast Nat.card_pos
  have hu := many_generators pg A (n/36) (by omega)
  have hp' : 0 < cnt {f : Fin (n/36) → G // Enough A f} :=
    lt_of_lt_of_le (by positivity) hu
  rw [cnt,Nat.cast_pos,Finite.card_pos_iff] at hp'
  obtain ⟨f,hf⟩ := hp'.some
  refine ⟨f, fun L _ hm => ?_⟩
  rcases eq_top_or_exists_le_coatom L with he | ⟨T,ht,hle⟩
  · exact he
  · have hc : A ≤ T := Subgroup.commutator_le.mpr (coatom_ab pg ht)
    exact (ht.ne_top (hf T hc fun i => hle (hm i))).elim

lemma same_order (pg : IsPGroup p G) (H : I → Subgroup G) (hi : Function.Injective H)
    (k : ℕ) (hk : ∀ i, wt p (H i) = k) :
    cnt I ≤ (p:ℝ) ^ ((wt p G : ℝ)^2 / 4 + wt p G) := by
  have hp0 := ppos p
  have hp1 := pone p
  have hp2 := ptwo p
  let B (i : I) := {f : Fin k → H i // Enough ⊥ f}
  let f (i : I) (a : B i) (j : Fin k) := (a.val j).val
  have recover (i : I) (a : B i) :
      Subgroup.closure (Set.range (f i a)) = H i := by
    let L := Subgroup.closure (Set.range (f i a))
    have he : L.subgroupOf (H i) = ⊤ :=
      a.property _ bot_le fun j => Subgroup.subset_closure (Set.mem_range_self j)
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨j,rfl⟩
      exact (a.val j).property
    · intro x hx
      exact (show (⟨x,hx⟩ : H i) ∈ L.subgroupOf (H i) by rw [he]; trivial)
  have hh : cnt I * (((p:ℝ)^k / 2)^k) ≤ cnt (Fin k → G) := by
    refine pack B f (fun i j a b he => hi (by rw [← recover i a, ← recover j b, he])) ?_ ?_
    · intro i a b he
      exact Subtype.ext (funext fun j => Subtype.ext (congrFun he j))
    · intro i
      have hw := many_generators (pg.to_subgroup (H i)) ⊥ k (by rw [wbot,hk]; omega)
      rw [cnt, card_wt (pg.to_subgroup (H i)), hk, Nat.cast_pow] at hw
      exact hw
  rw [cnt_fun,Nat.card_fin,cnt_wt pg,div_pow,← pow_mul] at hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have hle : (k:ℝ) ≤ wt p G ∨ IsEmpty I := by
    by_cases he : Nonempty I
    · left
      have h := wsub (p := p) (H he.some)
      rw [hk] at h
      exact_mod_cast h
    · exact .inr (not_nonempty_iff.mp he)
  rcases hle with hle | he
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (p:ℝ)^(k*k))
    refine hh.trans ?_
    calc
      _ ≤ ((p:ℝ) ^ (wt p G : ℝ))^k * (p:ℝ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp2 _) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast (x := (p:ℝ)) (n := k),
          ← Real.rpow_natCast (x := (p:ℝ)) (n := k*k),
          ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        apply Real.rpow_le_rpow_of_exponent_le hp1
        push_cast
        nlinarith only [hle,sq_nonneg ((wt p G:ℝ) - 2*k)]
  · rw [cnt_empty]
    positivity

lemma subgroup_count (pg : IsPGroup p G) :
    cnt (Subgroup G) ≤ (p:ℝ)^((wt p G:ℝ)^2/4+2*wt p G) := by
  have hp0 := ppos p
  let f : Subgroup G → Fin (wt p G + 1) := fun A => ⟨wt p A, Nat.lt_succ_of_le (wsub A)⟩
  calc
    _ ≤ cnt (Fin (wt p G + 1)) * (p:ℝ)^((wt p G:ℝ)^2/4+wt p G) := by
      apply cnt_fibers f
      intro j
      exact same_order pg Subtype.val Subtype.val_injective j.val
        (fun i => congrArg Fin.val i.property)
    _ ≤ (p:ℝ)^(wt p G:ℝ) * (p:ℝ)^((wt p G:ℝ)^2/4+wt p G) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [cnt, Nat.card_fin, Real.rpow_natCast]
      exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := wt p G))).trans
        (Nat.pow_le_pow_left hp.out.two_le _)
    _ = _ := by rw [← Real.rpow_add hp0]; congr 1; ring

end Gen

/-!
Counting homomorphisms with common lifts

Use the upper central series to enlarge a subgroup inside N by one element
at a time. Agreement on the preceding subgroup makes the possible images of
this element differ by members of the center of the target.
-/

section Refine

variable {I : Type} [Finite I]

lemma central_step (pg : IsPGroup p G) (N B : Subgroup G) [N.Normal] (hb : B < N) :
    ∃ x ∈ N, x ∉ B ∧ ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ B := by
  have hmain : ∀ k : ℕ, ¬N ⊓ Subgroup.upperCentralSeries G k ≤ B →
      ∃ x ∈ N, x ∉ B ∧ ∀ y : G, x*y*x⁻¹*y⁻¹ ∈ B := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      by_cases hm : N ⊓ Subgroup.upperCentralSeries G k ≤ B
      · obtain ⟨x,hx,hxb⟩ := Set.not_subset.mp (show ¬(↑(N ⊓ Subgroup.upperCentralSeries G (k+1)) :
          Set G) ⊆ B from hk)
        refine ⟨x,hx.1,hxb,fun y => hm ⟨?_,Subgroup.mem_upperCentralSeries_succ_iff.mp hx.2 y⟩⟩
        rw [show x*y*x⁻¹*y⁻¹ = x*(y*x⁻¹*y⁻¹) by group]
        exact N.mul_mem hx.1 (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hx.1) y)
      · exact ih hm
  obtain ⟨k,hk⟩ := pg.isNilpotent.nilpotent'
  exact hmain k (by rw [hk,inf_top_eq]; exact hb.not_ge)

lemma cnt_pos (A : Type) [Finite A] [Nonempty A] : 0 < cnt A := by
  unfold cnt
  exact_mod_cast Nat.card_pos

lemma cnt_ge_one (A : Type) [Finite A] [Nonempty A] : 1 ≤ cnt A := by
  unfold cnt
  exact_mod_cast Nat.card_pos

def DistOn (f : I → G →* D) (N : Subgroup G) : Prop :=
  ∀ i j : I, N ≤ (f i).eqLocus (f j) → i = j

def AgreeOn (f : I → G →* D) (B : Subgroup G) : Prop :=
  ∀ i j : I, B ≤ (f i).eqLocus (f j)

def Lifts (f : I → G →* D) (s : D → G) : Prop := ∀ i d, f i (s d) = d

omit [Finite D] in
lemma twist_eq {u v d : D} (he : u*d*u⁻¹*d⁻¹ = v*d*v⁻¹*d⁻¹) :
    d * (v⁻¹*u) = (v⁻¹*u) * d := by
  calc
    _ = v⁻¹ * (v*d*v⁻¹*d⁻¹) * d * u := by group
    _ = _ := by rw [← he]; group

omit [Finite G] in
lemma central_choices (f : I → G →* D) {s : D → G} (hs : Lifts f s) (x : G)
    (hx : ∀ i j : I, ∀ g : G, f i (x*g*x⁻¹*g⁻¹) = f j (x*g*x⁻¹*g⁻¹))
    (hi : Function.Injective (fun i => f i x)) : cnt I ≤ cnt (Subgroup.center D) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact cnt_nonneg _
  let b := ht.some
  have h (i : I) : (f b x)⁻¹ * f i x ∈ Subgroup.center D := by
    apply Subgroup.mem_center_iff.mpr
    intro d
    apply twist_eq
    simpa only [map_mul,map_inv,hs i,hs b] using hx i b (s d)
  exact cnt_inj (fun i => (⟨_, h i⟩ : Subgroup.center D))
    (fun _ _ he => hi (mul_left_cancel (congrArg Subtype.val he)))

lemma refine_central (pg : IsPGroup p G) (N : Subgroup G) [N.Normal] (k : ℕ)
    (B : Subgroup G) (hb : B ≤ N) (hk : wt p N ≤ wt p B + k)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (ha : AgreeOn f B) : cnt I ≤ cnt (Subgroup.center D) ^ k := by
  have hc := cnt_ge_one (Subgroup.center D)
  induction k generalizing I B with
  | zero =>
    rw [pow_zero]
    have he : B = N := by
      by_contra hn
      have := wlt pg (lt_of_le_of_ne hb hn)
      omega
    exact cnt_of_unique (fun i j => hi i j (he ▸ ha i j))
  | succ k ih =>
    by_cases he : B = N
    · exact (cnt_of_unique (fun i j => hi i j (he ▸ ha i j))).trans (one_le_pow₀ hc)
    obtain ⟨x,hx,hxb,hc'⟩ := central_step pg N B (lt_of_le_of_ne hb he)
    let A := B ⊔ Subgroup.zpowers x
    have hlt : B < A := lt_of_le_not_ge le_sup_left fun h => hxb
      (Subgroup.zpowers_le.mp ((show Subgroup.zpowers x ≤ A from le_sup_right).trans h))
    rw [pow_succ']
    refine tally (fun i => f i x) (pow_nonneg (cnt_nonneg _) _) ?_ ?_
    · intro S _ g hg
      exact central_choices (f ∘ g) (fun i => hs (g i)) x
        (fun i j y => ha (g i) (g j) (hc' y)) hg
    · intro S _ g hg heq
      have := wlt pg hlt
      refine ih A (sup_le hb (Subgroup.zpowers_le.mpr hx)) (by omega) (f ∘ g)
        (fun i j h => hg (hi _ _ h)) (fun i => hs (g i)) ?_
      exact fun i j => sup_le (ha _ _) (Subgroup.zpowers_le.mpr (heq i j))

end Refine

/-!
Removing an orbit

When the image of the kernel does not shrink, comparing conjugation on it
shows that two extensions agree on the commutator subgroup. The abelian
section bound now controls the number of steps in the refinement.
-/

section Changes

variable {I : Type} [Finite I]

section
omit [Finite G] [Finite D] [Finite I]

lemma agree_comm (N K : Subgroup G) [K.Normal] (f g : G →* D)
    (h : K ≤ f.eqLocus g) (hf : N.map f ≤ K.map f) (hg : N.map g ≤ K.map g) :
    ⁅N,N⁆ ≤ f.eqLocus g := by
  have ch (x : G) (d : D) (hd : d ∈ K.map f) :
      f x * d * (f x)⁻¹ * d⁻¹ = g x * d * (g x)⁻¹ * d⁻¹ := by
    obtain ⟨k,hk,rfl⟩ := hd
    have h1 : f (x*k*x⁻¹) = g (x*k*x⁻¹) := h (Subgroup.Normal.conj_mem inferInstance k hk x)
    have h2 : f k = g k := h hk
    rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,← h2] at h1
    rw [h1]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change f (x*y*x⁻¹*y⁻¹) = g (x*y*x⁻¹*y⁻¹)
  have he : g x ∈ K.map f := by
    obtain ⟨k,hk,he⟩ := hg (Subgroup.mem_map_of_mem g hx)
    exact ⟨k,hk,(show f k = g k from h hk).trans he⟩
  simp only [map_mul,map_inv]
  rw [ch x _ (hf (Subgroup.mem_map_of_mem f hy))]
  convert congrArg Inv.inv (ch y _ he) using 1 <;> group

omit [Finite X] in
lemma dist_lifts (N K : Subgroup G) (a : G →* Perm X) (hker : N ⊓ a.ker ≤ K)
    (f : I → G →* D) (hi : DistOn f N) (ha : AgreeOn f K) :
    ∃ t : I → (N.map a → D), Function.Injective t := by
  choose u hu he using fun z : N.map a => (Subgroup.mem_map.mp z.property)
  refine ⟨fun i z => f i (u z), ?_⟩
  intro i j hij
  apply hi
  intro x hx
  let z : N.map a := ⟨a x,Subgroup.mem_map_of_mem a hx⟩
  have hk : x*(u z)⁻¹ ∈ K := hker ⟨N.mul_mem hx (N.inv_mem (hu z)),
    a.mem_ker.mpr (by rw [map_mul,map_inv,he]; exact mul_inv_cancel _)⟩
  have hf : f i (x*(u z)⁻¹) = f j (x*(u z)⁻¹) := ha i j hk
  change f i x = f j x
  simpa only [map_mul,map_inv,(show f i (u z) = f j (u z) from congrFun hij z),
    mul_left_inj] using hf
end

lemma relative_ab (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    (N B : Subgroup G) (a : G →* Perm X) (hb : B ≤ N)
    (hc : ModComm N N B) (hk : N ⊓ a.ker ≤ B) :
    p * (wt p N - wt p B) ≤ Nat.card X := by
  let F := N.map a
  let T := (B.map a).subgroupOf F
  have hm : ModComm ⊤ ⊤ T := fun x _ y _ => hc.map a x.val x.property y.val y.property
  have : T.Normal := Subgroup.Normal.of_commutator_le F (Subgroup.commutator_le.mpr hm)
  have h := ab_bound ((pg.to_subgroup N).map a) hp23 F.subtype F.subtype_injective T hm
  have hw : wt p T = wt p (B.map a) := wof (Subgroup.map_mono hb)
  have he : B ⊓ a.ker = N ⊓ a.ker := le_antisymm (inf_le_inf_right _ hb) (le_inf hk inf_le_right)
  rw [hw] at h
  rw [wmap pg a N,wmap pg a B,he,Nat.add_sub_add_right,Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.mpr h

lemma unchanged (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    (N : Subgroup G) [N.Normal] (a : G →* Perm X)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (ha : AgreeOn f (N ⊓ a.ker)) (hu : ∀ i, N.map (f i) ≤ (N ⊓ a.ker).map (f i)) :
    cnt I ≤ (p:ℝ)^((wt p (Subgroup.center D):ℝ) * Nat.card X / p) := by
  let B := N ⊓ a.ker ⊔ ⁅N,N⁆
  have hb : B ≤ N := sup_le inf_le_left (Subgroup.commutator_le_self N)
  have hc : ModComm N N B := fun x hx y hy =>
    (show ⁅N,N⁆ ≤ B from le_sup_right) (Subgroup.commutator_mem_commutator hx hy)
  have he : AgreeOn f B := fun i j =>
    sup_le (ha i j) (agree_comm _ _ _ _ (ha i j) (hu i) (hu j))
  have h := relative_ab pg hp23 N B a hb hc le_sup_left
  refine (refine_central pg N (wt p N - wt p B) B hb (by omega) f hi hs he).trans ?_
  have hp0 := ppos p
  rw [cnt_wt (pd.to_subgroup _), ← Real.rpow_mul_natCast hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ hp0,mul_comm]
  exact_mod_cast h

end Changes

/-!
Polynomial factors for bounded orbits

The integer M bounds both the size of the target and the factorial of the
orbit bound. A strict decrease in the image can pay for the extra choices
by lowering the exponent of the polynomial cost.
-/

section Costs

variable {I : Type} [Finite I]

def ShortAction (ρ : G →* Perm X) (C : ℕ) : Prop := ∀ x, Nat.card (Reach ρ x) ≤ C

def grid (n : ℕ) : ℝ := (n:ℝ) + 2

def cost (M n : ℕ) : ℝ := ((n:ℝ) + 1) * (2:ℝ)^(M + M*M)

lemma grid_two (n : ℕ) : 2 ≤ grid n := by unfold grid; simp
lemma grid_one (n : ℕ) : 1 ≤ grid n := le_trans (by norm_num) (grid_two n)
lemma grid_pos (n : ℕ) : 0 < grid n := lt_of_lt_of_le zero_lt_one (grid_one n)

lemma cost_ge (M n : ℕ) : 1 ≤ cost M n := by
  unfold cost
  exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

lemma cnt_set (X : Type) [Finite X] : cnt (Set X) = 2 ^ Nat.card X := by
  let := Fintype.ofFinite X
  simp [cnt,Nat.card_eq_fintype_card,Fintype.card_set]

lemma cnt_subgroups_crude (G : Type) [Group G] [Finite G] {M : ℕ} (h : Nat.card G ≤ M) :
    cnt (Subgroup G) ≤ 2^M := by
  calc
    _ ≤ cnt (Set G) := cnt_inj (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    _ ≤ _ := by rw [cnt_set]; exact pow_le_pow_right₀ (by norm_num) h

omit [Finite I] in
lemma cnt_power {M : ℕ} (h : Nat.card I ≤ M) : cnt I ≤ 2^M := by
  unfold cnt
  exact_mod_cast h.trans Nat.lt_two_pow_self.le

lemma cnt_power_fun {M : ℕ} (h : Nat.card I ≤ M) (h' : Nat.card X ≤ M) :
    cnt (I → X) ≤ 2^(M*M) := by
  rw [cnt_fun,pow_mul]
  exact (pow_le_pow_left₀ (cnt_nonneg _) (cnt_power h') _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h)

lemma perm_card (X : Type) [Finite X] : Nat.card (Perm X) = (Nat.card X).factorial := by
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card (α := Perm X), Fintype.card_perm, ← Nat.card_eq_fintype_card]

lemma cost_step {n r u M : ℕ} (hr : r < n) (hu : 0 < u) :
    cost M r ^ u + 2^(M+M*M) * cost M r ^ (u-1) ≤ cost M n ^ u := by
  have h : cost M r + 2^(M+M*M) ≤ cost M n := by
    unfold cost
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (r:ℝ)+1 ≤ n := by exact_mod_cast hr
    linarith
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [Nat.succ_sub_one,pow_succ',← add_mul,pow_succ']
  have h1 : 0 ≤ cost M r := zero_le_one.trans (cost_ge M r)
  exact mul_le_mul h (pow_le_pow_left₀ h1 (le_trans (le_add_of_nonneg_right
    (by positivity)) h) _) (by positivity) (zero_le_one.trans (cost_ge M n))

lemma cost_bound {r n M u : ℕ} (hr : r ≤ n) (hu : u ≤ M) :
    cost M r ^ u ≤ grid n ^ ((1+M+M*M)*M) := by
  have h : cost M r ≤ grid n ^ (1+M+M*M) := by
    rw [add_assoc,pow_add,pow_one]
    unfold cost
    have h' : (r:ℝ) ≤ n := by exact_mod_cast hr
    exact mul_le_mul (by unfold grid; linarith) (pow_le_pow_left₀ (by norm_num)
      (grid_two n) _) (by positivity) (grid_pos n).le
  rw [pow_mul]
  exact (pow_le_pow_left₀ (zero_le_one.trans (cost_ge M r)) h _).trans
    (pow_le_pow_right₀ (one_le_pow₀ (grid_one n)) hu)

omit [Finite G] in
lemma short_cut {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C)
    {s : Set X} (hs : Pres ρ s) : ShortAction (cut hs) C := by
  intro x
  refine le_trans ?_ (h x.val)
  let u : Reach (cut hs) x → Reach ρ x.val := fun z => by
    refine ⟨z.val.val, ?_⟩
    obtain ⟨g,hg⟩ := z.property
    exact ⟨g, congrArg Subtype.val hg⟩
  exact Nat.card_le_card_of_injective u (fun _ _ he => Subtype.ext
    (Subtype.ext (congrArg (fun z : Reach ρ x.val => z.val) he)))

omit [Finite G] [Finite X] in
lemma cut_joint {ρ : G →* Perm X} {s : Set X} (hs : Pres ρ s) :
    (cut hs).ker ⊓ (cut hs.compl).ker = ρ.ker := by
  ext g
  constructor
  · intro h
    apply ρ.mem_ker.mpr
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · exact (proj_ker hs).mp (show proj hs g = 1 from Subtype.ext h.1) x hx
    · exact (proj_ker hs.compl).mp (show proj hs.compl g = 1 from Subtype.ext h.2) x hx
  · intro h
    have h1 : ∀ x, ρ g x = x := fun x => by rw [ρ.mem_ker.mp h]; rfl
    exact ⟨Equiv.ext fun x => Subtype.ext (h1 x.val),
      Equiv.ext fun x => Subtype.ext (h1 x.val)⟩

end Costs

/-!
Induction on the remaining degree

For fixed lifts, count distinct restrictions to a normal subgroup N.
Removing one orbit replaces N by the kernel of its action on that orbit.
Separate the cases of equal and strictly smaller image in the target.
-/

section EpiInd

variable {I : Type} [Finite I]

def expZ (p : ℕ) (D : Type) [Group D] (n : ℕ) : ℝ :=
  (p:ℝ)^((wt p (Subgroup.center D):ℝ) * n / p)

omit [Finite D] in
lemma expZ_ge (n : ℕ) : 1 ≤ expZ p D n :=
  Real.one_le_rpow (pone p) (by positivity)

omit [Finite D] in
lemma expZ_pos (n : ℕ) : 0 < expZ p D n :=
  lt_of_lt_of_le zero_lt_one (expZ_ge n)

lemma expZ_add (p : ℕ) [Fact p.Prime] (D : Type) [Group D] (n m : ℕ) :
    expZ p D (n+m) = expZ p D n * expZ p D m := by
  unfold expZ
  rw [Nat.cast_add,mul_add,add_div,Real.rpow_add (ppos p)]

lemma cnt_decomp (R : I → Prop) :
    cnt I = cnt {i // R i} + cnt {i // ¬ R i} := by
  unfold cnt
  exact_mod_cast (size_add {i | R i}).symm

omit [Finite G] [Finite D] in
lemma tally_restrict (K : Subgroup G) (f : I → G →* D) {u v : ℝ} (hv : 0 ≤ v)
    (tags : ∀ (S : Type) [Finite S] (g : S → I), DistOn (f ∘ g) K → cnt S ≤ u)
    (fiber : ∀ (S : Type) [Finite S] (g : S → I), Function.Injective g →
      AgreeOn (f ∘ g) K → cnt S ≤ v) :
    cnt I ≤ u * v := by
  refine tally (fun i => (f i).comp K.subtype) hv ?_ ?_
  · intro S _ g hg
    exact tags S g (fun i j h => hg (MonoidHom.ext fun x => h x.property))
  · intro S _ g hg he
    exact fiber S g hg fun i j x hx => DFunLike.congr_fun (he i j) (⟨x,hx⟩ : K)

omit [Finite G] [Finite D] [Finite I] in
lemma DistOn.comp {N : Subgroup G} {f : I → G →* D} (hi : DistOn f N)
    {S : Type} {g : S → I} (hg : Function.Injective g) : DistOn (f ∘ g) N :=
  fun _ _ he => hg (hi _ _ he)

omit [Finite G] [Finite D] [Finite I] in
lemma Lifts.comp {s : D → G} {f : I → G →* D} (hs : Lifts f s)
    {S : Type} (g : S → I) : Lifts (f ∘ g) s := fun i => hs (g i)

lemma subgroup_card_lt {A B : Subgroup G} (h : A < B) : Nat.card A < Nat.card B :=
  lt_of_not_ge fun he => h.ne (Subgroup.eq_of_le_of_card_ge h.le he)

set_option maxHeartbeats 900000 in
lemma epi_ind (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    {M C : ℕ} (hd : Nat.card D ≤ M) (hc : C.factorial ≤ M)
    (n : ℕ) (ρ : G →* Perm X) (hn : Nat.card X = n) (hshort : ShortAction ρ C)
    (N : Subgroup G) [N.Normal] (hk : N ⊓ ρ.ker = ⊥)
    (f : I → G →* D) (hi : DistOn f N) {s : D → G} (hs : Lifts f s)
    (U : Subgroup D) (hu : ∀ i, N.map (f i) = U) :
    cnt I ≤ cost M n ^ Nat.card U * expZ p D n := by
  induction n using Nat.strong_induction_on generalizing X N I U with
  | h n ih =>
    by_cases hx : Nonempty X
    case neg =>
      have := not_nonempty_iff.mp hx
      have hker : ρ.ker = ⊤ := eq_top_iff.mpr (fun x _ =>
        ρ.mem_ker.mpr (Equiv.ext fun a => isEmptyElim a))
      rw [hker,inf_top_eq] at hk
      refine (cnt_of_unique (fun i j => hi i j (by rw [hk]; exact bot_le))).trans ?_
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (cost_ge _ _)) (expZ_ge _)
    let x := hx.some
    let A := Reach ρ x
    have hA := pres_reach ρ x
    let a := cut hA
    let b := cut hA.compl
    let d := Nat.card A
    let r := Nat.card (Aᶜ : Set X)
    have hsum : d+r = n := (size_add A).trans hn
    have hr : r < n := by have : 0 < d := size_pos (reach_self ρ x); omega
    let K := N ⊓ a.ker
    have hkb : K ⊓ b.ker = ⊥ := by
      dsimp only [K,a,b]
      rw [inf_assoc,cut_joint,hk]
    have ek (S : Type) [Finite S] (g : S → I) (hg : DistOn (f ∘ g) K)
        (W : Subgroup D) (hw : ∀ j, K.map (f (g j)) = W) :
        cnt S ≤ cost M r ^ Nat.card W * expZ p D r :=
      ih r hr b rfl (short_cut hshort hA.compl) K hkb (f ∘ g) hg (hs.comp g) W hw
    have he : expZ p D n = expZ p D r * expZ p D d := by
      rw [← expZ_add,add_comm,hsum]
    let R (i : I) := K.map (f i) = U
    have hz := expZ_pos (p := p) (D := D) d
    have hy := expZ_pos (p := p) (D := D) r
    have hnz := expZ_pos (p := p) (D := D) n
    have hgood : cnt {i // R i} ≤ cost M r ^ Nat.card U * expZ p D n := by
      rw [he,← mul_assoc]
      refine tally_restrict K (f ∘ Subtype.val) hz.le ?_ ?_
      · intro S _ g hg
        exact ek S (Subtype.val ∘ g) hg U (fun j => (g j).property)
      · intro S _ g hg ha
        refine unchanged pg pd hp23 N a _ (hi.comp (Subtype.val_injective.comp hg))
          (hs.comp (Subtype.val ∘ g)) ha ?_
        intro j
        change N.map (f (g j).val) ≤ K.map (f (g j).val)
        rw [hu,show K.map (f (g j).val) = U from (g j).property]
    have hbad : cnt {i // ¬ R i} ≤
        2^(M+M*M) * cost M r ^ (Nat.card U-1) * expZ p D n := by
      have ht := zero_le_one.trans (cost_ge M r)
      have hm : Nat.card (N.map a) ≤ M := calc
        _ ≤ Nat.card (Perm A) := Nat.card_le_card_of_injective _
          (N.map a).subtype_injective
        _ ≤ M := by rw [perm_card]; exact (Nat.factorial_le (hshort x)).trans hc
      have hle : expZ p D r ≤ expZ p D n := by
        rw [he]
        exact le_mul_of_one_le_right hy.le (expZ_ge _)
      let q (i : {i // ¬ R i}) := K.map (f i.val)
      calc
        _ ≤ cnt (Subgroup D) * ((cost M r ^ (Nat.card U-1) * expZ p D r) * 2^(M*M)) := by
          apply cnt_fibers q
          intro W
          let g : {i // q i = W} → I := fun i => i.val.val
          by_cases hj : Nonempty {i // q i = W}
          case neg =>
            have := not_nonempty_iff.mp hj
            rw [cnt_empty]
            positivity
          have hlt : W < U := by
            let j := hj.some
            rw [← j.property]
            exact lt_of_le_of_ne ((Subgroup.map_mono (show K ≤ N from inf_le_left)).trans
              (hu (g j)).le) j.val.property
          refine tally_restrict K (f ∘ g) (by positivity) ?_ ?_
          · intro S _ l hl
            refine (ek S (g ∘ l) hl W (fun i => (l i).property)).trans ?_
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cost_ge _ _)
              (by have := subgroup_card_lt hlt; omega)) hy.le
          · intro S _ l hl ha
            have hgi : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
            obtain ⟨t,ht'⟩ := dist_lifts N K a le_rfl (f ∘ (g ∘ l)) (hi.comp (hgi.comp hl)) ha
            exact (cnt_inj t ht').trans (cnt_power_fun hm hd)
        _ ≤ 2^M * ((cost M r ^ (Nat.card U-1) * expZ p D n) * 2^(M*M)) := by
          gcongr
          exact cnt_subgroups_crude D hd
        _ = _ := by rw [pow_add]; ring
    rw [cnt_decomp R]
    refine (add_le_add hgood hbad).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (cost_step hr Nat.card_pos) hnz.le

end EpiInd

/-!
Averaging over lifts

Pair each epimorphism with an arbitrary function from its target to the
source. Record a section of the epimorphism and a self-map of the target.
The arbitrary function can be recovered from these data and the epimorphism,
so the cost of imposing common lifts is bounded independently of the degree.
-/

section Epi

variable {I : Type} [Finite I]

def epiCost (M : ℕ) := M*M + (1+M+M*M)*M

omit [Finite G] [Finite I] [Finite D] in
lemma top_dist {f : I → G →* D} (hi : Function.Injective f) :
    DistOn f ⊤ := fun _ _ h => hi (MonoidHom.ext fun x => h (Subgroup.mem_top x))

lemma epi_bound (pg : IsPGroup p G) (pd : IsPGroup p D) (hp23 : p = 2 ∨ p = 3)
    {M C n : ℕ} (hd : Nat.card D ≤ M) (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ n) (hin : Function.Injective ρ)
    (hshort : ShortAction ρ C)
    (f : I → G →* D) (hi : Function.Injective f) (he : ∀ i, Function.Surjective (f i)) :
    cnt I ≤ grid n ^ epiCost M * expZ p D (Nat.card X) := by
  choose u hu using fun i d => he i d
  let J := I × (D → G)
  let Y := (D → G) × (D → D)
  let t (j : J) : Y :=
    (fun d => j.2 d * (u j.1 (f j.1 (j.2 d)))⁻¹ * u j.1 d,fun d => f j.1 (j.2 d))
  have lift (j : J) (d : D) : f j.1 ((t j).1 d) = d := by simp [t,hu]
  have unique (j k : J) (h : t j = t k) (heq : j.1 = k.1) : j = k := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext heq (funext fun d => ?_)
    have h3 : j.2 d * (u j.1 (f j.1 (j.2 d)))⁻¹ * u j.1 d =
        k.2 d * (u k.1 (f k.1 (k.2 d)))⁻¹ * u k.1 d := congrFun h1 d
    rw [show f j.1 (j.2 d) = f k.1 (k.2 d) from congrFun h2 d,heq] at h3
    exact mul_right_cancel (mul_right_cancel h3)
  have h : cnt J ≤ cnt Y * (cost M (Nat.card X) ^ Nat.card D * expZ p D (Nat.card X)) := by
    apply cnt_fibers t
    intro y
    let g (j : {j // t j = y}) := j.val.1
    have hgi : Function.Injective g := fun j k hj =>
      Subtype.ext (unique _ _ (j.property.trans k.property.symm) hj)
    have hs : Lifts (f ∘ g) y.1 := fun j d => by
      rw [← show (t j.val).1 = y.1 from congrArg Prod.fst j.property]
      exact lift _ d
    rw [← Subgroup.card_top (G := D)]
    refine epi_ind pg pd hp23 hd hc _ ρ rfl hshort ⊤ ?_ _ (top_dist (hi.comp hgi)) hs ⊤ ?_
    · rw [top_inf_eq]
      exact eq_bot_iff.mpr fun x hx => hin ((ρ.mem_ker.mp hx).trans ρ.map_one.symm)
    · intro i
      ext d
      exact iff_of_true (by obtain ⟨x,hx⟩ := he (g i) d; exact ⟨x,trivial,hx⟩) trivial
  dsimp only [J,Y] at h
  rw [cnt_prod,cnt_prod,mul_comm (cnt (D → G)),mul_right_comm (cnt (D → D))] at h
  have h' := le_of_mul_le_mul_right h (cnt_pos (D → G))
  have hz := expZ_pos (p := p) (D := D) (Nat.card X)
  refine h'.trans ?_
  rw [← mul_assoc,epiCost,pow_add]
  apply mul_le_mul_of_nonneg_right _ hz.le
  exact mul_le_mul ((cnt_power_fun hd hd).trans (pow_le_pow_left₀ (by norm_num) (grid_two n) _))
    (cost_bound hn hd) (pow_nonneg (zero_le_one.trans (cost_ge _ _)) _)
    (pow_nonneg (grid_pos _).le _)

end Epi

/-!
Subgroups of a product of two groups

With both projections and the subgroup supported on the first coordinate
fixed, a subdirect product determines an epimorphism from the second image
onto a quotient of the first. The epimorphism recovers the subgroup.
-/

section Glue

variable {I : Type} [Finite I]

variable {E : Type} [Group E] [Finite E]

section
omit [Finite G] [Finite D] [Finite E] [Finite I]

def joint (a : G →* D) (b : G →* E) (H : Subgroup G) : Subgroup D :=
  (H ⊓ b.ker).map a

lemma joint_normal {a : G →* D} (b : G →* E) {H : Subgroup G}
    (ha : H.map a = ⊤) : (joint a b H).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ y
  obtain ⟨g,hg,rfl⟩ := (show y ∈ H.map a by rw [ha]; trivial)
  exact ⟨g*x*g⁻¹, ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg),
    Subgroup.Normal.conj_mem inferInstance x hx.2 g⟩, by simp⟩

lemma glue_single (a : G →* D) (b : G →* E)
    {K : Subgroup D} [K.Normal] {L : Subgroup E} {H : Subgroup G}
    (ha : H.map a = ⊤) (hb : H.map b = L) (hk : joint a b H = K) :
    ∃ φ : L →* D ⧸ K, Function.Surjective φ ∧
      ∀ x ∈ H, ∀ l : L, b x = l.val → φ l = QuotientGroup.mk' K (a x) := by
  let q := QuotientGroup.mk' K
  have he : ∀ l : L, ∃ g ∈ H, b g = l.val :=
    fun l => Subgroup.mem_map.mp (show l.val ∈ H.map b by rw [hb]; exact l.property)
  choose t ht ht' using he
  have heq (x y : G) (hx : x ∈ H) (hy : y ∈ H) (h : b x = b y) : q (a x) = q (a y) := by
    have h1 : a (x*y⁻¹) ∈ K := by
      rw [← hk]
      exact ⟨_, ⟨H.mul_mem hx (H.inv_mem hy),b.mem_ker.mpr
        (by rw [map_mul,map_inv,h,mul_inv_cancel])⟩,rfl⟩
    have h2 : q (a (x*y⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).mpr h1
    simpa only [map_mul,map_inv,mul_inv_eq_one] using h2
  let φ : L →* D ⧸ K :=
    { toFun := fun l => q (a (t l))
      map_one' := (heq _ 1 (ht 1) H.one_mem (by rw [ht',map_one]; rfl)).trans (by simp)
      map_mul' := fun i j => (heq _ _ (ht (i*j)) (H.mul_mem (ht i) (ht j))
        (by rw [ht',map_mul,ht',ht']; rfl)).trans (by simp) }
  have hg (x : G) (hx : x ∈ H) (l : L) (hl : b x = l.val) : φ l = q (a x) :=
    heq _ _ (ht l) hx ((ht' l).trans hl.symm)
  refine ⟨φ, ?_, hg⟩
  intro d
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K d
  obtain ⟨x,hx,rfl⟩ := (show y ∈ H.map a by rw [ha]; trivial)
  exact ⟨⟨b x, by rw [← hb]; exact Subgroup.mem_map_of_mem b hx⟩, hg x hx _ rfl⟩

lemma glue_mem {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {K : Subgroup D} [K.Normal] {L : Subgroup E} {H : Subgroup G}
    (hb : H.map b = L) (hk : joint a b H = K) (φ : L →* D ⧸ K)
    (hφ : ∀ x ∈ H, ∀ l : L, b x = l.val → φ l = QuotientGroup.mk' K (a x))
    (x : G) (l : L) (hl : b x = l.val) (he : φ l = QuotientGroup.mk' K (a x)) :
    x ∈ H := by
  obtain ⟨y,hy,hy'⟩ := (show b x ∈ H.map b by rw [hb,hl]; exact l.property)
  have h1 : QuotientGroup.mk' K (a (x*y⁻¹)) = 1 := by
    rw [map_mul,map_inv,map_mul,map_inv,← he,← hφ y hy l (hy'.trans hl),mul_inv_cancel]
  have h2 : a (x*y⁻¹) ∈ joint a b H := by
    rw [hk]
    exact (QuotientGroup.eq_one_iff _).mp h1
  obtain ⟨z,hz,hz'⟩ := h2
  have ht : z*(x*y⁻¹)⁻¹ ∈ a.ker ⊓ b.ker := by
    refine ⟨a.mem_ker.mpr ?_,b.mem_ker.mpr ?_⟩
    · rw [map_mul,map_inv,hz',mul_inv_cancel]
    · rw [map_mul,map_inv,b.mem_ker.mp hz.2,map_mul,map_inv,hy']
      simp
  rw [hin,Subgroup.mem_bot,mul_inv_eq_one] at ht
  have hxy := hz.1
  rw [ht] at hxy
  simpa using H.mul_mem hxy hy

lemma glue_family {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {K : Subgroup D} [K.Normal] {L : Subgroup E}
    (H : I → Subgroup G) (hi : Function.Injective H)
    (ha : ∀ i, (H i).map a = ⊤) (hb : ∀ i, (H i).map b = L)
    (hk : ∀ i, joint a b (H i) = K) :
    ∃ φ : I → L →* D ⧸ K, Function.Injective φ ∧ ∀ i, Function.Surjective (φ i) := by
  choose φ hf hg using fun i => glue_single a b (ha i) (hb i) (hk i)
  have hle (i j : I) (he : φ i = φ j) : H i ≤ H j := by
    intro x hx
    let l : L := ⟨b x,by rw [← hb i]; exact Subgroup.mem_map_of_mem b hx⟩
    exact glue_mem hin (hb j) (hk j) _ (hg j) x l rfl (by rw [← he]; exact hg i x hx l rfl)
  exact ⟨φ,fun i j h => hi (le_antisymm (hle i j h) (hle j i h.symm)),hf⟩

end

end Glue

/-!
Small orbit quotients

If the sum of quotient weights is at most n/p, map into the product of the
quotients. The kernel is contained in every subgroup under consideration,
as the elements supported on individual coordinates can be combined.
-/

section Products

variable {I : Type} [Finite I]

variable {J : Type} [Fintype J] {F : J → Type} [∀ j, Group (F j)] [∀ j, Finite (F j)]

lemma product_weight (pf : ∀ j, IsPGroup p (F j)) :
    IsPGroup p (∀ j, F j) ∧ wt p (∀ j, F j) = ∑ j, wt p (F j) := by
  have he : Nat.card (∀ j, F j) = p ^ (∑ j, wt p (F j)) := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ => card_wt (pf j)
  exact ⟨IsPGroup.of_card he, by rw [wt,he,Nat.log_pow hp.out.one_lt]⟩

omit [Finite G] [∀ j, Finite (F j)] in
lemma isolated_product (a : ∀ j, G →* F j) (ha : Function.Injective (MonoidHom.pi a))
    (H : Subgroup G) (x : G)
    (hx : ∀ j, ∃ y ∈ H, a j y = a j x ∧ ∀ k, k ≠ j → a k y = 1) : x ∈ H := by
  have extend (s : Finset J) :
      ∃ y ∈ H, (∀ j ∈ s, a j y = a j x) ∧ ∀ j ∉ s, a j y = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp,fun j _ => map_one _⟩
    | @insert i s hi ih =>
      obtain ⟨y,hy,hy1,hy2⟩ := ih
      obtain ⟨z,hz,hz1,hz2⟩ := hx i
      refine ⟨y*z,H.mul_mem hy hz,?_,?_⟩
      · intro j hj
        rw [map_mul]
        by_cases h : j = i
        · rw [h,hy2 i hi,hz1,one_mul]
        · rw [hy1 j ((Finset.mem_insert.mp hj).resolve_left h),hz2 j h,mul_one]
      · intro j hj
        rw [map_mul,hy2 j (fun h => hj (Finset.mem_insert_of_mem h)),
          hz2 j (fun h => hj (Finset.mem_insert.mpr (.inl h))),one_mul]
  obtain ⟨y,hy,hy1,_⟩ := extend Finset.univ
  have he : y = x := ha (funext fun j => hy1 j (Finset.mem_univ _))
  exact he ▸ hy

omit [Finite G] in
lemma small_product (pf : ∀ j, IsPGroup p (F j))
    (a : ∀ j, G →* F j) (ha : Function.Injective (MonoidHom.pi a))
    (K : ∀ j, Subgroup (F j)) [∀ j, (K j).Normal]
    (H : I → Subgroup G) (hi : Function.Injective H)
    (hk : ∀ i j x, a j x ∈ K j → ∃ y ∈ H i, a j y = a j x ∧ ∀ k, k ≠ j → a k y = 1)
    {n : ℕ} (hs : p * (∑ j, wt p (F j ⧸ K j)) ≤ n) :
    cnt I ≤ (p:ℝ)^(((n:ℝ)/p)^2/4 + 2*n) := by
  let q : G →* (∀ j, F j ⧸ K j) := MonoidHom.pi fun j => (QuotientGroup.mk' (K j)).comp (a j)
  have hq (i : I) : q.ker ≤ H i := fun x hx =>
    isolated_product a ha _ x fun j => hk i j x ((QuotientGroup.eq_one_iff _).mp
      (congrFun (q.mem_ker.mp hx) j))
  have hin : Function.Injective (fun i => (H i).map q) :=
    fun i j h => hi (Subgroup.map_injective_of_ker_le q (hq i) (hq j) h)
  obtain ⟨pg,hw⟩ := product_weight (p := p) (F := fun j => F j ⧸ K j)
    (fun j => (pf j).to_quotient _)
  refine (cnt_inj _ hin).trans ((subgroup_count pg).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  rw [hw]
  have hp0 := ppos p
  have h : (↑(∑ j, wt p (F j ⧸ K j)) : ℝ) ≤ n / (p:ℝ) := by
    rw [le_div_iff₀ hp0,mul_comm]
    exact_mod_cast hs
  have h' : (↑(∑ j, wt p (F j ⧸ K j)) : ℝ) ≤ n :=
    h.trans (div_le_self (by positivity) (pone p))
  gcongr

lemma cnt_coords {A : J → Type} [∀ j, Finite (A j)] {M : ℕ}
    (h : ∀ j, Nat.card (A j) ≤ M) [∀ j, Group (A j)] :
    cnt (∀ j, Subgroup (A j)) ≤ (2:ℝ)^(M*Nat.card J) := by
  unfold cnt
  rw [Nat.card_pi,Nat.cast_prod,pow_mul]
  have hh : ∀ j ∈ (Finset.univ : Finset J), (Nat.card (Subgroup (A j)) : ℝ) ≤ 2^M :=
    fun j _ => cnt_subgroups_crude (A j) (h j)
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hh).trans ?_
  simp [Nat.card_eq_fintype_card]

end Products

/-!
Orbit coordinates

Full means surjectivity on every individual orbit projection. For each
orbit the subgroup localK comes from elements fixing its complement.
Light means that every corresponding quotient has weight at most the
orbit size divided by p.
-/

section Orbits

variable {I : Type} [Finite I]

section
omit [Finite G] [Finite X]

def Full (ρ : G →* Perm X) (H : Subgroup G) : Prop :=
  ∀ x, H.map (proj (pres_reach ρ x)) = ⊤

def localK (ρ : G →* Perm X) (H : Subgroup G) (x : X) :=
  joint (proj (pres_reach ρ x)) (proj (pres_reach ρ x).compl) H

def Light (p : ℕ) (ρ : G →* Perm X) (H : Subgroup G) : Prop :=
  ∀ x, p * wt p (cut (pres_reach ρ x)).range ≤ Nat.card (Reach ρ x) + p * wt p (localK ρ H x)

lemma full_iff {ρ : G →* Perm X} {H : Subgroup G} :
    Full ρ H ↔ ∀ x g, ∃ h ∈ H, ∀ y ∈ Reach ρ x, ρ h y = ρ g y := by
  constructor
  · intro hf x g
    obtain ⟨h,hh,he⟩ := (show proj (pres_reach ρ x) g ∈ H.map (proj (pres_reach ρ x)) by
      rw [hf x]; trivial)
    exact ⟨h,hh,fun y hy => congrArg (fun u : (cut (pres_reach ρ x)).range =>
      (u.val ⟨y,hy⟩).val) he⟩
  · intro hf x
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨g,rfl⟩ := onto_proj (pres_reach ρ x) z
    obtain ⟨h,hh,he⟩ := hf x g
    exact ⟨h,hh,Subtype.ext (Equiv.ext fun y => Subtype.ext (he y.val y.property))⟩

lemma Full.proj {ρ : G →* Perm X} {H : Subgroup G} (hf : Full ρ H)
    {s : Set X} (hs : Pres ρ s) :
    Full (cut hs).range.subtype (H.map (PermEstimate.proj hs)) := by
  apply full_iff.mpr
  intro x g
  obtain ⟨u,rfl⟩ := onto_proj hs g
  obtain ⟨v,hv,he⟩ := full_iff.mp hf x.val u
  refine ⟨PermEstimate.proj hs v, Subgroup.mem_map_of_mem _ hv, ?_⟩
  rintro _ ⟨k,rfl⟩
  obtain ⟨w,rfl⟩ := onto_proj hs k
  exact Subtype.ext (he (ρ w x.val) ⟨w,rfl⟩)

abbrev Orbs (ρ : G →* Perm X) := Set.range (Reach ρ)

def rep {ρ : G →* Perm X} (o : Orbs ρ) := Classical.choose o.property

lemma rep_spec {ρ : G →* Perm X} (o : Orbs ρ) : Reach ρ (rep o) = o.val :=
  Classical.choose_spec o.property

def orbitOf (ρ : G →* Perm X) (x : X) : Orbs ρ := ⟨Reach ρ x,x,rfl⟩

lemma orb_unique {ρ : G →* Perm X} (o : Orbs ρ) (x : X) (hx : x ∈ Reach ρ (rep o)) :
    orbitOf ρ x = o :=
  Subtype.ext ((reach_iff ρ hx).trans (rep_spec o))

lemma orb_self (ρ : G →* Perm X) (x : X) : x ∈ Reach ρ (rep (orbitOf ρ x)) := by
  rw [rep_spec]
  exact reach_self ρ x

lemma orb_sum [Finite X] (ρ : G →* Perm X) [Fintype (Orbs ρ)] :
    (∑ o : Orbs ρ, Nat.card (Reach ρ (rep o))) = Nat.card X := by
  let e : (Σ o : Orbs ρ, Reach ρ (rep o)) ≃ X :=
    { toFun := fun z => z.2.val
      invFun := fun x => ⟨orbitOf ρ x,x,orb_self ρ x⟩
      right_inv := fun _ => rfl
      left_inv := by
        rintro ⟨o,x,hx⟩
        have := orb_unique o x hx
        subst o
        rfl }
  rw [← Nat.card_congr e,Nat.card_sigma]

lemma orb_faithful {ρ : G →* Perm X} (hi : Function.Injective ρ) :
    Function.Injective (MonoidHom.pi (fun o : Orbs ρ => proj (pres_reach ρ (rep o)))) := by
  intro g h he
  apply hi
  apply Equiv.ext
  intro x
  exact congrArg (fun u : (cut (pres_reach ρ (rep (orbitOf ρ x)))).range =>
    (u.val ⟨x,orb_self ρ x⟩).val) (congrFun he (orbitOf ρ x))

lemma orb_supported (ρ : G →* Perm X) (o : Orbs ρ) (y : G)
    (hy : y ∈ (proj (pres_reach ρ (rep o)).compl).ker) (k : Orbs ρ) (hk : k ≠ o) :
    proj (pres_reach ρ (rep k)) y = 1 := by
  apply (proj_ker _).mpr
  intro x hx
  exact (proj_ker _).mp hy x (fun h => hk ((orb_unique k x hx).symm.trans (orb_unique o x h)))
end

omit [Finite G] [Finite X] in
lemma short_range {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C)
    {s : Set X} (hs : Pres ρ s) : ShortAction (cut hs).range.subtype C :=
  fun x => (reach_proj hs x).le.trans (h x.val)

omit [Finite G] [Finite D] in
lemma short_sub {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C) (a : D →* G) :
    ShortAction (ρ.comp a) C := by
  intro x
  refine le_trans ?_ (h x)
  have he : Reach (ρ.comp a) x ⊆ Reach ρ x := by
    rintro _ ⟨d,rfl⟩
    exact ⟨a d,rfl⟩
  exact Nat.card_le_card_of_injective (Set.inclusion he) (Set.inclusion_injective he)

omit [Finite G] in
lemma local_card {ρ : G →* Perm X} {C : ℕ} (h : ShortAction ρ C) (x : X) :
    Nat.card (cut (pres_reach ρ x)).range ≤ C.factorial := by
  refine (Nat.card_le_card_of_injective _ (cut (pres_reach ρ x)).range.subtype_injective).trans ?_
  rw [perm_card]
  exact Nat.factorial_le (h x)

lemma small_fixed (pg : IsPGroup p G) {ρ : G →* Perm X} (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, Light p ρ (H i)) (hk : ∀ i j, localK ρ (H i) = localK ρ (H j)) :
    cnt I ≤ (p:ℝ)^(((Nat.card X:ℝ)/p)^2/4 + 2*Nat.card X) := by
  have hp0 := ppos p
  by_cases hu : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp hu
    rw [cnt_empty]
    positivity
  let b := hu.some
  let := Fintype.ofFinite (Orbs ρ)
  let F (o : Orbs ρ) := (cut (pres_reach ρ (rep o))).range
  let a (o : Orbs ρ) : G →* F o := proj (pres_reach ρ (rep o))
  have pf (o : Orbs ρ) : IsPGroup p (F o) :=
    pg.of_surjective _ (onto_proj (pres_reach ρ (rep o)))
  let K (o : Orbs ρ) : Subgroup (F o) := localK ρ (H b) (rep o)
  have kn (o : Orbs ρ) : (K o).Normal :=
    joint_normal (proj (pres_reach ρ (rep o)).compl) (hf b (rep o))
  refine small_product pf a (orb_faithful hin) K H hi ?_ ?_
  · intro i o g hg
    have hmem : a o g ∈ localK ρ (H i) (rep o) := by rw [hk i b]; exact hg
    obtain ⟨y,hy,he⟩ := hmem
    exact ⟨y,hy.1,he,orb_supported ρ o y hy.2⟩
  · rw [Finset.mul_sum,← orb_sum ρ]
    apply Finset.sum_le_sum
    intro o _
    have he : p * wt p (F o) ≤ Nat.card (Reach ρ (rep o)) + p * wt p (K o) :=
      hl b (rep o)
    rw [wquot (pf o) (K o),mul_add] at he
    exact Nat.le_of_add_le_add_right he

end Orbits

/-!
Quadratic exponents

A quotient on d points with weight greater than d/p has center of weight
at most d/(2p). Thus the epimorphism count costs at most rd/(2p²) in the
exponent for r remaining points. This fits the difference of squares.
-/

section Budget

variable {I : Type} [Finite I]

def qbase (p n : ℕ) := (p:ℝ)^(((n:ℝ)/p)^2/4 + 2*n)

def bd (p N n t : ℕ) := grid N ^ t * qbase p n

def fullCost (M : ℕ) := M + epiCost M + 3

lemma qbase_pos (p n : ℕ) [Fact p.Prime] : 0 < qbase p n :=
  Real.rpow_pos_of_pos (ppos _) _

lemma bd_pos (p N n t : ℕ) [Fact p.Prime] : 0 < bd p N n t :=
  mul_pos (pow_pos (grid_pos _) _) (qbase_pos _ _)

lemma bd_mono {N n k t : ℕ} (h : k ≤ t) : bd p N n k ≤ bd p N n t :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (grid_one N) h) (qbase_pos _ _).le

lemma bd_mul (p N n k t : ℕ) : grid N ^ k * bd p N n t = bd p N n (k+t) := by
  unfold bd
  rw [pow_add,mul_assoc]

lemma bd_two {N n k t : ℕ} (h : k+1 ≤ t) : bd p N n k + bd p N n k ≤ bd p N n t := by
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (grid_two N) (bd_pos _ _ _ _).le).trans ?_
  rw [← pow_one (grid N),bd_mul]
  exact bd_mono (by omega)

lemma bd_grid {N n k t : ℕ} (h : k+1 ≤ t) : grid N * bd p N n k ≤ bd p N n t := by
  rw [← pow_one (grid N),bd_mul]
  exact bd_mono (by omega)

lemma bd_pow {N n k t m : ℕ} (h : k + m ≤ t) : 2^m * bd p N n k ≤ bd p N n t := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (grid_two N) m)
    (bd_pos _ _ _ _).le).trans ?_
  rw [bd_mul]
  exact bd_mono (by omega)

lemma full_alloc {n M : ℕ} (hn : 0 < n) : M*n + 1 ≤ fullCost M*n := by
  unfold fullCost
  rw [add_mul,add_mul]
  omega

lemma full_add {r n M : ℕ} (hr : r < n) :
    fullCost M * r + epiCost M + M + 3 ≤ fullCost M * n := by
  refine le_trans ?_ (Nat.mul_le_mul_left (fullCost M) (show r+1 ≤ n from hr))
  rw [mul_add,mul_one]
  unfold fullCost
  omega

omit [Finite D] in
lemma qbase_merge {r d n : ℕ} (h : 2*p*wt p (Subgroup.center D) ≤ d)
    (hn : r+d = n) : qbase p r * expZ p D r ≤ qbase p n := by
  have hp0 := ppos p
  subst n
  unfold qbase expZ
  rw [← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  have h1 : 2*(p:ℝ)*wt p (Subgroup.center D) ≤ d := by exact_mod_cast h
  push_cast
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r),
    sq_nonneg (d:ℝ), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg (p:ℝ))]

lemma bd_merge {N r d n k t e : ℕ} (h : 2*p*wt p (Subgroup.center D) ≤ d)
    (hn : r+d = n) (hk : k+e ≤ t) :
    bd p N r k * (grid N ^ e * expZ p D r) ≤ bd p N n t := by
  refine le_trans ?_ (bd_mono (p := p) (N := N) (n := n) hk)
  unfold bd
  rw [mul_mul_mul_comm,pow_add]
  exact mul_le_mul_of_nonneg_left (qbase_merge h hn)
    (mul_nonneg (pow_nonneg (grid_pos _).le _) (pow_nonneg (grid_pos _).le _))

end Budget

/-!
Counting with a fixed orbit and quotient
-/

section Fixed

variable {I : Type} [Finite I]

lemma light_count (pg : IsPGroup p G) {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, Light p ρ (H i)) :
    cnt I ≤ bd p N (Nat.card X) (M * Nat.card X) := by
  let := Fintype.ofFinite X
  let A (x : X) := (cut (pres_reach ρ x)).range
  have hm (x : X) : Nat.card (A x) ≤ M := (local_card hshort x).trans hc
  refine tally (fun i => localK ρ (H i)) (qbase_pos _ _).le ?_ ?_
  · intro S _ g hg
    exact (cnt_inj _ hg).trans ((cnt_coords hm).trans
      (pow_le_pow_left₀ (by norm_num) (grid_two N) _))
  · intro S _ g hg he
    exact small_fixed pg hin (H ∘ g) (hi.comp hg) (fun i => hf _) (fun i => hl _) he

lemma glue_cost (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (x : X) (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (K : Subgroup (cut (pres_reach ρ x)).range) [K.Normal]
    (hk : ∀ i, localK ρ (H i) x = K)
    (L : Subgroup (cut (pres_reach ρ x).compl).range)
    (hl : ∀ i, (H i).map (proj (pres_reach ρ x).compl) = L) :
    cnt I ≤ grid N ^ epiCost M * expZ p ((cut (pres_reach ρ x)).range ⧸ K)
        (Nat.card ((Reach ρ x)ᶜ : Set X)) := by
  let h := pres_reach ρ x
  obtain ⟨φ,hφ,hs⟩ := glue_family (cuts_inj hin h) H hi (fun i => hf i x) hl hk
  have pd := pg.of_surjective _ (onto_proj h)
  have pe := pg.of_surjective _ (onto_proj h.compl)
  have hd := (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective K)).trans
    ((local_card hshort x).trans hc)
  exact epi_bound (pe.to_subgroup L) (pd.to_quotient K) hp23 hd hc
    ((cut h.compl).range.subtype.comp L.subtype) (by have := size_add (Reach ρ x); omega)
    ((cut h.compl).range.subtype_injective.comp L.subtype_injective)
    (short_sub (short_range hshort h.compl) L.subtype) φ hφ hs

def FullBound (p N M : ℕ) (ρ : G →* Perm X) : Prop :=
  ∀ (I : Type) [Finite I] (H : I → Subgroup G), Function.Injective H →
    (∀ i, Full ρ (H i)) → cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card X)

lemma heavy_fixed (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (x : X) (ih : FullBound p N M (cut (pres_reach ρ x).compl).range.subtype)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (K : Subgroup (cut (pres_reach ρ x)).range)
    (hk : ∀ i, localK ρ (H i) x = K)
    (hu : ∀ i, Nat.card (Reach ρ x) + p * wt p (localK ρ (H i) x) <
        p * wt p (cut (pres_reach ρ x)).range) :
    cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card ((Reach ρ x)ᶜ : Set X) + epiCost M) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact (bd_pos _ _ _ _).le
  let i := ht.some
  have kn : K.Normal := by
    rw [← hk i]
    exact joint_normal _ (hf i x)
  let h := pres_reach ρ x
  let b := proj h.compl
  have pd := pg.of_surjective _ (onto_proj h)
  have hq : Nat.card (Reach ρ x) < p * wt p ((cut h).range ⧸ K) := by
    have hu' := hu i
    rw [hk i,wquot pd K,mul_add] at hu'
    exact Nat.lt_of_add_lt_add_right hu'
  have hcent := center_bound pd hp23 _ (cut h).range.subtype_injective (transitive_reach ρ x)
    _ (QuotientGroup.mk'_surjective K) hq
  have hx : Nat.card ((Reach ρ x)ᶜ : Set X) + Nat.card (Reach ρ x) = Nat.card X :=
    (Nat.add_comm _ _).trans (size_add _)
  refine le_trans ?_ (bd_merge (p := p) (N := N) (k := fullCost M * Nat.card ((Reach ρ x)ᶜ : Set X))
    (e := epiCost M) hcent hx le_rfl)
  refine tally (fun j => (H j).map b) (mul_nonneg (pow_nonneg (grid_pos N).le _) (expZ_pos _).le)
    ?_ ?_
  · intro S _ g hg
    exact ih S (fun j => (H (g j)).map b) hg (fun j => (hf (g j)).proj h.compl)
  · intro S _ g hg he
    by_cases hs : Nonempty S
    case neg =>
      have := not_nonempty_iff.mp hs
      rw [cnt_empty]
      exact mul_nonneg (pow_nonneg (grid_pos N).le _) (expZ_pos _).le
    exact glue_cost pg hp23 hin hshort hc hn x (H ∘ g) (hi.comp hg) (fun j => hf (g j)) K
      (fun j => hk (g j)) _ (fun j => he j hs.some)

end Fixed

/-!
Counting subgroups surjective on the orbit projections

When some orbit quotient is large, choose one such orbit and its kernel
and recurse on the other orbits. Otherwise use the product estimate once.
-/

section FullCount

variable {I : Type} [Finite I]

omit [Finite X] in
lemma cnt_grid {N : ℕ} (hn : Nat.card X ≤ N) : cnt X ≤ grid N :=
  (Nat.cast_le (α := ℝ) |>.mpr hn).trans (by unfold grid; linarith)

omit hp [Finite G] [Finite X] in
lemma nonlight_choice {ρ : G →* Perm X} {H : Subgroup G} (h : ¬Light p ρ H) :
    ∃ x, Nat.card (Reach ρ x) + p * wt p (localK ρ H x) <
      p * wt p (cut (pres_reach ρ x)).range := by
  obtain ⟨x,hx⟩ := not_forall.mp h
  exact ⟨x,lt_of_not_ge hx⟩

lemma heavy_count (pg : IsPGroup p G) (hp23 : p = 2 ∨ p = 3)
    {ρ : G →* Perm X} (hin : Function.Injective ρ)
    {M N C : ℕ} (hshort : ShortAction ρ C) (hc : C.factorial ≤ M) (hn : Nat.card X ≤ N)
    (ih : ∀ x : X, FullBound p N M (cut (pres_reach ρ x).compl).range.subtype)
    (H : I → Subgroup G) (hi : Function.Injective H) (hf : ∀ i, Full ρ (H i))
    (hl : ∀ i, ¬ Light p ρ (H i)) (hpos : 0 < Nat.card X) :
    cnt I ≤ bd p N (Nat.card X) (fullCost M * Nat.card X - 1) := by
  choose a ha using fun i => nonlight_choice (hl i)
  have h1 := full_alloc (M := M) hpos
  have h2 : 2 ≤ fullCost M * Nat.card X := by unfold fullCost; rw [add_mul]; omega
  refine le_trans ?_ (bd_grid (p := p) (N := N) (n := Nat.card X)
    (k := fullCost M * Nat.card X - 2) (by omega))
  refine (cnt_fibers a ?_).trans (mul_le_mul_of_nonneg_right (cnt_grid hn) (bd_pos _ _ _ _).le)
  intro x
  let t (i : {i // a i = x}) := localK ρ (H i.val) x
  have hm := cnt_subgroups_crude _ ((local_card hshort x).trans hc)
  let r := Nat.card ((Reach ρ x)ᶜ : Set X)
  have hr : r < Nat.card X := by
    have := size_pos (reach_self ρ x)
    have hs := size_add (Reach ρ x)
    unfold r
    omega
  have e := full_add (M := M) hr
  refine le_trans ?_ (bd_pow (p := p) (N := N) (n := Nat.card X)
    (k := fullCost M * r + epiCost M) (m := M) (by omega))
  refine (cnt_fibers t ?_).trans (mul_le_mul_of_nonneg_right hm (bd_pos _ _ _ _).le)
  intro K
  let g (j : {j // t j = K}) := j.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  refine heavy_fixed pg hp23 hin hshort hc hn x (ih x) (H ∘ g) (hi.comp hg)
    (fun j => hf (g j)) K (fun j => j.property) ?_
  intro j
  have hx := ha (g j)
  rw [show a (g j) = x from j.val.property] at hx
  exact hx

lemma full_count (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (n : ℕ) (ρ : G →* Perm X) (heq : Nat.card X = n) (hn : Nat.card X ≤ N)
    (pg : IsPGroup p G) (hin : Function.Injective ρ) (hshort : ShortAction ρ C) :
    FullBound p N M ρ := by
  induction n using Nat.strong_induction_on generalizing G X with
  | h n ih =>
    have rest (x : X) : FullBound p N M (cut (pres_reach ρ x).compl).range.subtype := by
      have h := pres_reach ρ x
      have := size_pos (reach_self ρ x)
      have hs := size_add (Reach ρ x)
      have ht : Nat.card ((Reach ρ x)ᶜ : Set X) < n := by omega
      exact ih _ ht _ rfl (by omega) (pg.of_surjective _ (onto_proj h.compl))
        (cut h.compl).range.subtype_injective (short_range hshort h.compl)
    intro I _ H hi hf
    by_cases ha : ∀ i, Light p ρ (H i)
    · exact (light_count pg hin hshort hc H hi hf ha).trans
        (bd_mono (Nat.mul_le_mul_right _ (by unfold fullCost; omega)))
    obtain ⟨i,hi'⟩ := not_forall.mp ha
    obtain ⟨x,_⟩ := nonlight_choice hi'
    have hpos : 0 < Nat.card X := Finite.card_pos_iff.mpr ⟨x⟩
    have h1 := full_alloc (M := M) hpos
    rw [cnt_decomp (fun i => Light p ρ (H i))]
    refine le_trans ?_ (bd_two (p := p) (N := N) (n := Nat.card X)
      (k := fullCost M * Nat.card X - 1) (by omega))
    apply add_le_add
    · exact (light_count pg hin hshort hc (H ∘ Subtype.val) (hi.comp Subtype.val_injective)
        (fun j => hf j.val) (fun j => j.property)).trans (bd_mono (by omega))
    · exact heavy_count pg hp23 hin hshort hc hn rest (H ∘ Subtype.val)
        (hi.comp Subtype.val_injective) (fun j => hf j.val) (fun j => j.property) hpos

end FullCount

/-!
Arbitrary subgroups with bounded orbits

An orbit partition can be recorded by a function from points to points.
Once the individual projection images are also fixed, each subgroup
projects fully on the orbits of the group generated by the family.
-/

section Short

variable {I : Type} [Finite I]

section
omit [Finite X] [Finite G] [Finite I]

lemma family_of {H : I → Subgroup G} (hi : Function.Injective H)
    {T : Subgroup G} (ht : ∀ i, H i ≤ T) :
    Function.Injective fun i => (H i).subgroupOf T := by
  intro i j h
  apply hi
  simpa only [Subgroup.map_subgroupOf_eq_of_le (ht i),Subgroup.map_subgroupOf_eq_of_le (ht j)]
    using congrArg (Subgroup.map T.subtype) (show (H i).subgroupOf T = (H j).subgroupOf T from h)

def colorSub {Y : Type} (ρ : G →* Perm X) (u : X → Y) : Subgroup G where
  carrier := {g | ∀ x, u (ρ g x) = u x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [map_mul,Perm.mul_apply,ha,hb]
  inv_mem' := by
    intro g hg x
    simpa using (hg (ρ g⁻¹ x)).symm

def sample (A : Set X) (ha : A.Nonempty) : X := ha.choose

def coloring (ρ : G →* Perm X) (x : X) : X :=
  sample (Reach ρ x) ⟨x,reach_self ρ x⟩

lemma coloring_iff (ρ : G →* Perm X) (x y : X) : coloring ρ y = coloring ρ x ↔ y ∈ Reach ρ x := by
  have ht (x : X) : coloring ρ x ∈ Reach ρ x := Exists.choose_spec
    (show (Reach ρ x).Nonempty from ⟨x,reach_self ρ x⟩)
  constructor
  · intro he
    have h := reach_iff ρ (ht y)
    rw [he,reach_iff ρ (ht x)] at h
    rw [h]
    exact reach_self _ _
  · intro h
    unfold coloring
    congr 1
    exact reach_iff ρ h

def labels (ρ : G →* Perm X) (H : Subgroup G) (x : X) := H.map (proj (pres_reach ρ x))

lemma full_generated (ρ : G →* Perm X) (H : I → Subgroup G)
    (he : ∀ i j, labels ρ (H i) = labels ρ (H j)) (i : I) :
    Full (ρ.comp (⨆ j, H j).subtype) ((H i).subgroupOf (⨆ j, H j)) := by
  let T := ⨆ j, H j
  have ht (j : I) : H j ≤ T := le_iSup H j
  apply full_iff.mpr
  intro x g
  let a := proj (pres_reach ρ x)
  have hle : T ≤ (labels ρ (H i) x).comap a := by
    refine iSup_le fun j => (Subgroup.map_le_iff_le_comap).mp ?_
    exact (congrFun (he j i) x).le
  obtain ⟨h,hh,hh'⟩ := (show a g.val ∈ (H i).map a from hle g.property)
  refine ⟨⟨h,ht i hh⟩,hh,?_⟩
  rintro _ ⟨k,rfl⟩
  exact congrArg (fun v : (cut (pres_reach ρ x)).range =>
    (v.val ⟨ρ k.val x,k.val,rfl⟩).val) hh'

end

def shortCost (M : ℕ) := 1 + (M + fullCost M)

lemma short_ambient (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (hshort : ShortAction ρ C) (H : I → Subgroup G) (hi : Function.Injective H) :
    cnt I ≤ bd p N (Nat.card X) ((M + fullCost M) * Nat.card X) := by
  let := Fintype.ofFinite X
  let A (x : X) := (cut (pres_reach ρ x)).range
  have hm (x : X) : Nat.card (A x) ≤ M := (local_card hshort x).trans hc
  rw [add_mul,← bd_mul]
  refine tally (fun i => labels ρ (H i)) (bd_pos _ _ _ _).le ?_ ?_
  · intro S _ g hg
    exact (cnt_inj _ hg).trans ((cnt_coords hm).trans
      (pow_le_pow_left₀ (by norm_num) (grid_two N) _))
  · intro S _ g hg he
    let T := ⨆ j, H (g j)
    have ht (i : S) : (H ∘ g) i ≤ T := le_iSup (H ∘ g) i
    exact full_count hp23 hc _ (ρ.comp T.subtype) rfl hn (pg.to_subgroup T)
      (hin.comp T.subtype_injective) (short_sub hshort T.subtype)
      S _ (family_of (hi.comp hg) ht) (full_generated ρ (H ∘ g) he)

lemma short_colored (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hshort : ∀ i, ShortAction (ρ.comp (H i).subtype) C)
    (u : X → X) (hu : ∀ i, coloring (ρ.comp (H i).subtype) = u) :
    cnt I ≤ bd p N (Nat.card X) ((M + fullCost M) * Nat.card X) := by
  by_cases ht : Nonempty I
  case neg =>
    have := not_nonempty_iff.mp ht
    rw [cnt_empty]; exact (bd_pos _ _ _ _).le
  let T := colorSub ρ u
  have he (i : I) : H i ≤ T := by
    intro g hg x
    rw [← hu i]
    exact (coloring_iff _ _ _).mpr ⟨⟨g,hg⟩,rfl⟩
  have hs : ShortAction (ρ.comp T.subtype) C := by
    let i := ht.some
    intro x
    have h : Reach (ρ.comp T.subtype) x ⊆ Reach (ρ.comp (H i).subtype) x := by
      rintro _ ⟨g,rfl⟩
      rw [← coloring_iff,hu]
      exact g.property x
    exact (Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)).trans
      (hshort i x)
  exact short_ambient hp23 hc _ hn (pg.to_subgroup T) (hin.comp T.subtype_injective) hs _
    (family_of hi he)

lemma short_count (hp23 : p = 2 ∨ p = 3) {M N C : ℕ} (hc : C.factorial ≤ M)
    (ρ : G →* Perm X) (hn : Nat.card X ≤ N) (pg : IsPGroup p G) (hin : Function.Injective ρ)
    (H : I → Subgroup G) (hi : Function.Injective H) (hshort : ∀ i, ShortAction (ρ.comp (H i).subtype) C) :
    cnt I ≤ bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  rw [shortCost,add_mul,one_mul,← bd_mul]
  let t (i : I) := coloring (ρ.comp (H i).subtype)
  have h : cnt (X → X) ≤ grid N ^ Nat.card X := by
    rw [cnt_fun]
    exact pow_le_pow_left₀ (cnt_nonneg _) (cnt_grid hn) _
  refine (cnt_fibers t ?_).trans (mul_le_mul_of_nonneg_right h (bd_pos _ _ _ _).le)
  exact fun u => short_colored hp23 hc ρ hn pg hin (H ∘ Subtype.val)
    (hi.comp Subtype.val_injective) (fun j => hshort j.val) u (fun j => j.property)

end Short

/-!
Combining short and long orbits

Lift generators of the projection on the long orbits. These lifts and the
kernel determine the subgroup. The cost of the lifts is bounded using
n/36 generators per n long-orbit points.
-/

section Lifting

variable {I : Type} [Finite I]

variable {E : Type} [Group E] [Finite E]

section
omit [Finite G] [Finite D] [Finite E] [Finite X]

def GeneratesImage (b : G →* E) (H : Subgroup G) {m : ℕ} (u : Fin m → G) : Prop :=
  (∀ j, u j ∈ H) ∧ ∀ T : Subgroup G, (∀ j, u j ∈ T) → H.map b ≤ (H ⊓ T).map b

lemma image_choice (b : G →* E) (H : Subgroup G) {m : ℕ}
    (v : Fin m → H.map b) (hv : Enough ⊥ v) :
    ∃ u : Fin m → G, GeneratesImage b H u := by
  choose u hu he using fun j => Subgroup.mem_map.mp (v j).property
  refine ⟨u,hu,fun T h => ?_⟩
  let A := (H ⊓ T).map b
  have hle : A.subgroupOf (H.map b) = ⊤ :=
    hv _ bot_le (fun i => show (v i).val ∈ A from ⟨_,⟨hu i,h i⟩,he i⟩)
  intro x hx
  exact (show (⟨x,hx⟩ : H.map b) ∈ A.subgroupOf (H.map b) by rw [hle]; trivial)

lemma generation_le {a : G →* D} {b : G →* E} (hin : a.ker ⊓ b.ker = ⊥)
    {H T : Subgroup G} {m : ℕ} {u : Fin m → G} (hu : GeneratesImage b H u)
    (ht : ∀ j, u j ∈ T) (he : joint a b H ≤ joint a b T) : H ≤ T := by
  have hj : H ⊓ b.ker ≤ T ⊓ b.ker := by
    have hl : H ⊓ b.ker ≤ (joint a b T).comap a := Subgroup.map_le_iff_le_comap.mp he
    rw [joint,Subgroup.comap_map_eq] at hl
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := (Subgroup.mem_sup_of_normal_right.mp (hl hx))
    have hy' : y ∈ b.ker := (b.ker.mul_mem_cancel_left hz.2).mp hx.2
    have : y ∈ a.ker ⊓ b.ker := ⟨hy,hy'⟩
    rw [hin,Subgroup.mem_bot] at this
    rwa [this,mul_one]
  intro x hx
  obtain ⟨y,hy,he'⟩ := hu.2 T ht (Subgroup.mem_map_of_mem b hx)
  have hm : x*y⁻¹ ∈ H ⊓ b.ker := ⟨H.mul_mem hx (H.inv_mem hy.1),b.mem_ker.mpr
    (by rw [map_mul,map_inv,he',mul_inv_cancel])⟩
  simpa using T.mul_mem (hj hm).1 hy.2

lemma reach_map_proj {ρ : G →* Perm X} {s : Set X} (h : Pres ρ s)
    (H : Subgroup G) (x : s) :
    Nat.card (Reach ((cut h).range.subtype.comp (H.map (proj h)).subtype) x) =
      Nat.card (Reach (ρ.comp H.subtype) x.val) := by
  let u : Reach ((cut h).range.subtype.comp (H.map (proj h)).subtype) x →
      Reach (ρ.comp H.subtype) x.val := fun y => by
    refine ⟨y.val.val, ?_⟩
    obtain ⟨g,hg⟩ := y.property
    obtain ⟨g,hg'⟩ := g
    obtain ⟨k,hk,rfl⟩ := hg'
    exact ⟨⟨k,hk⟩,congrArg Subtype.val hg⟩
  refine Nat.card_congr (Equiv.ofBijective u ⟨?_,?_⟩)
  · intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Reach (ρ.comp H.subtype) x.val => z.val) he))
  · rintro ⟨_,g,rfl⟩
    exact ⟨⟨_,⟨_,Subgroup.mem_map_of_mem (proj h) g.property⟩,rfl⟩,rfl⟩

end

omit [Finite G] in
lemma long_choice (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    (pg : IsPGroup p G) (b : G →* E) (ρ : E →* Perm X) (hi : Function.Injective ρ)
    (H : Subgroup G) (hl : LongAction (ρ.comp (H.map b).subtype) (100000000 * 3^k)) :
    ∃ u : Fin (Nat.card X / 36) → G, GeneratesImage b H u := by
  have ph := (pg.to_subgroup H).map b
  obtain ⟨v,hv⟩ := long_generators ph (all_sections hp23 k hk ph _
    (hi.comp (H.map b).subtype_injective) hl)
  exact image_choice b H v hv

lemma merge_long_short (hp23 : p = 2 ∨ p = 3) {n r d : ℕ} (h : r+d = n) :
    ((p:ℝ)^(n:ℝ)) ^ (d/36 : ℕ) * qbase p r ≤ qbase p n := by
  have hp0 := ppos p
  unfold qbase
  rw [← Real.rpow_mul_natCast hp0.le,← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le (pone p)
  have hdiv : (↑(d/36 : ℕ) : ℝ)*36 ≤ d := by exact_mod_cast Nat.div_mul_le_self d 36
  subst n
  push_cast
  have h1 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (r:ℝ)+d by positivity)
  rcases hp23 with rfl | rfl <;> norm_num <;>
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) d, mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (Nat.cast_nonneg (α := ℝ) d),sq_nonneg (d:ℝ)]

lemma split_cost (hp23 : p = 2 ∨ p = 3) (pg : IsPGroup p G)
    {ρ : G →* Perm X} (hi : Function.Injective ρ) (s : Set X) (M N : ℕ) :
    cnt (Fin (Nat.card (sᶜ : Set X) / 36) → G) *
      bd p N (Nat.card s) (shortCost M * Nat.card s) ≤
      bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  have h := size_add s
  rw [cnt_fun,Nat.card_fin,cnt_wt pg,bd,bd,mul_left_comm]
  have hp0 := ppos p
  have ha : (p:ℝ)^(wt p G:ℝ) ≤ (p:ℝ)^(Nat.card X:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (pone p) (by exact_mod_cast wperm_le pg ρ hi)
  apply mul_le_mul (pow_le_pow_right₀ (grid_one _) (Nat.mul_le_mul_left _ (by omega))) _
    (mul_nonneg (by positivity) (qbase_pos _ _).le) (pow_nonneg (grid_pos _).le _)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _)
    (qbase_pos _ _).le).trans (merge_long_short hp23 h)

end Lifting

/-!
Counting in a faithful permutation p-group for p equal to two or three
-/

section Split

variable {I : Type} [Finite I]

lemma split_fixed (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M N C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) {ρ : G →* Perm X} (hi : Function.Injective ρ) (hn : Nat.card X ≤ N)
    {s : Set X} (hs : Pres ρ s) (H : I → Subgroup G) (hin : Function.Injective H)
    (hshort : ∀ i x, x ∈ s → Nat.card (Reach (ρ.comp (H i).subtype) x) ≤ C)
    (hlong : ∀ i x, x ∉ s → C ≤ Nat.card (Reach (ρ.comp (H i).subtype) x)) :
    cnt I ≤ bd p N (Nat.card X) (shortCost M * Nat.card X) := by
  let a := proj hs
  let b := proj hs.compl
  have ha := pg.of_surjective _ (onto_proj hs)
  have hlong' (i : I) :
      LongAction ((cut hs.compl).range.subtype.comp ((H i).map b).subtype) (100000000 * 3^k) := by
    intro x
    dsimp only [b]
    rw [reach_map_proj,← he]
    exact hlong i x.val x.property
  choose u hu using fun i => long_choice hp23 k hk pg b (cut hs.compl).range.subtype
    (cut hs.compl).range.subtype_injective (H i) (hlong' i)
  have hs' (i : I) : ShortAction ((cut hs).range.subtype.comp (joint a b (H i)).subtype) C := by
    intro x
    change Nat.card (Reach ((cut hs).range.subtype.comp
      (((H i) ⊓ b.ker).map (proj hs)).subtype) x) ≤ C
    rw [reach_map_proj]
    have hsub : Reach (ρ.comp ((H i) ⊓ b.ker).subtype) x.val ⊆
        Reach (ρ.comp (H i).subtype) x.val := by
      rintro _ ⟨g,rfl⟩
      exact ⟨⟨g.val,g.property.1⟩,rfl⟩
    exact (Nat.card_le_card_of_injective (Set.inclusion hsub)
      (Set.inclusion_injective hsub)).trans (hshort i x.val x.property)
  refine le_trans ?_ (split_cost hp23 pg hi s M N)
  apply cnt_fibers u
  intro j
  have hle (i l : {i // u i = j}) (h : joint a b (H i.val) ≤ joint a b (H l.val)) :
      H i.val ≤ H l.val :=
    generation_le (cuts_inj hi hs) (hu i.val) (by rw [i.property.trans l.property.symm]; exact (hu l.val).1) h
  have hin' : Function.Injective (fun i : {i // u i = j} => joint a b (H i.val)) :=
    fun i l h => Subtype.ext (hin (le_antisymm (hle i l h.le) (hle l i h.ge)))
  exact short_count hp23 hc _ (by have := size_add s; omega) ha (cut hs).range.subtype_injective
    _ hin' (fun i => hs' i.val)

def shortSet (ρ : G →* Perm X) (C : ℕ) (H : Subgroup G) : Set X :=
  {x | Nat.card (Reach (ρ.comp H.subtype) x) ≤ C}

omit [Finite G] [Finite X] in
lemma reach_of {ρ : G →* Perm X} {H T : Subgroup G} (h : H ≤ T) (x : X) :
    Reach ((ρ.comp T.subtype).comp (H.subgroupOf T).subtype) x =
      Reach (ρ.comp H.subtype) x := by
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val.val,g.property⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨⟨⟨g.val,h g.property⟩,g.property⟩,rfl⟩

lemma split_color (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) {ρ : G →* Perm X} (hi : Function.Injective ρ)
    (s : Set X) (H : I → Subgroup G) (hin : Function.Injective H)
    (hs : ∀ i, shortSet ρ C (H i) = s) :
    cnt I ≤ bd p (Nat.card X) (Nat.card X) (shortCost M * Nat.card X) := by
  let T := colorSub ρ s
  have hle (i : I) : H i ≤ T := by
    intro g hg x
    rw [← hs i]
    apply propext
    have h : ρ g x ∈ Reach (ρ.comp (H i).subtype) x := ⟨⟨g,hg⟩,rfl⟩
    change Nat.card (Reach (ρ.comp (H i).subtype) (ρ g x)) ≤ C ↔
      Nat.card (Reach (ρ.comp (H i).subtype) x) ≤ C
    rw [reach_iff _ h]
  have hp' : Pres (ρ.comp T.subtype) s :=
    fun g x hx => (iff_of_eq (g.property x)).mpr hx
  refine split_fixed hp23 k hk he hc (pg.to_subgroup T) (hi.comp T.subtype_injective) le_rfl hp'
    _ (family_of hin hle) ?_ ?_
  · intro i x hx
    rw [reach_of (hle i)]
    rw [← hs i] at hx
    exact hx
  · intro i x hx
    rw [reach_of (hle i)]
    rw [← hs i] at hx
    exact le_of_not_ge hx

def permCost (M : ℕ) := 1 + shortCost M

lemma small_prime_count (hp23 : p = 2 ∨ p = 3) (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ bd p (Nat.card X) (Nat.card X) (permCost M * Nat.card X) := by
  rw [permCost,add_mul,one_mul,← bd_mul]
  have h : cnt (Set X) ≤ grid (Nat.card X) ^ Nat.card X := by
    rw [cnt_set]
    exact pow_le_pow_left₀ (by norm_num) (grid_two _) _
  refine (cnt_fibers (shortSet ρ C) ?_).trans (mul_le_mul_of_nonneg_right h (bd_pos _ _ _ _).le)
  exact fun s => split_color hp23 k hk he hc pg hi s Subtype.val Subtype.val_injective
    (fun i => i.property)

end Split

/-!
Uniform prime bound

At primes at least five the general weight bound and Legendre's formula
suffice. The error from the small primes is a power of n + 2 with exponent
linear in n. Choose a common absolute coefficient for n log₂ n.
-/

section Prime

variable {I : Type} [Finite I]

lemma change_base (p : ℕ) [hp : Fact p.Prime] {a : ℝ} (ha : 0 ≤ a) :
    (p:ℝ)^a ≤ (2:ℝ)^(((p:ℝ)-1)*a) := by
  have hnat : p ≤ 2^(p-1) := by
    have h := Nat.lt_two_pow_self (n := p-1)
    have := hp.out.pos
    omega
  have hle : (p:ℝ) ≤ 2^((p:ℝ)-1) := by
    rw [← show ((p-1:ℕ):ℝ) = (p:ℝ)-1 by rw [Nat.cast_sub hp.out.pos,Nat.cast_one],Real.rpow_natCast]
    exact_mod_cast hnat
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  exact Real.rpow_le_rpow (by positivity) hle ha

lemma small_price (hp23 : p = 2 ∨ p = 3) (n : ℕ) :
    qbase p n ≤ (2:ℝ)^((n:ℝ)^2/16 + 4*n) := by
  have hp0 := ppos p
  refine (change_base p (by positivity : 0 ≤ ((n:ℝ)/p)^2/4 + 2*n)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases hp23 with rfl | rfl <;> norm_num <;>
    nlinarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]

lemma large_price (hp5 : 5 ≤ p) (pg : IsPGroup p G)
    (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ (2:ℝ)^((Nat.card X:ℝ)^2/16 + 4*Nat.card X) := by
  have wh := (wperm pg ρ hi).1
  have hm : ((p:ℝ)-1) * wt p G ≤ Nat.card X := by
    rw [← show ((p-1:ℕ):ℝ) = (p:ℝ)-1 by rw [Nat.cast_sub hp.out.pos,Nat.cast_one]]
    exact_mod_cast wh
  have hw : 4*(wt p G:ℝ) ≤ Nat.card X :=
    (mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ p - (1:ℝ) by
      have : (5:ℝ) ≤ p := by exact_mod_cast hp5
      linarith) (Nat.cast_nonneg _)).trans hm
  refine (subgroup_count pg).trans ((change_base _ (by positivity)).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [hm, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (wt p G)),
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) (Nat.card X)),
    Nat.cast_nonneg (α := ℝ) (Nat.card X)]

lemma uniform_count (k : ℕ) (hk : 1002 < (k:ℝ)*gain)
    {M C : ℕ} (he : C = 100000000 * 3^k) (hc : C.factorial ≤ M)
    (pg : IsPGroup p G) (ρ : G →* Perm X) (hi : Function.Injective ρ) :
    cnt (Subgroup G) ≤ grid (Nat.card X) ^ (permCost M * Nat.card X) *
      (2:ℝ)^((Nat.card X:ℝ)^2/16 + 4*Nat.card X) := by
  by_cases hp23 : p = 2 ∨ p = 3
  · exact (small_prime_count hp23 k hk he hc pg ρ hi).trans
      (mul_le_mul_of_nonneg_left (small_price hp23 _) (pow_nonneg (grid_pos _).le _))
  · have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      have : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp.out)
      omega
    exact (large_price hp5 pg ρ hi).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (grid_one _)))

lemma grid_power (n t : ℕ) (hn : 2 ≤ n) :
    grid n ^ (t*n) ≤ (2:ℝ)^(2*(t:ℝ)*n*Real.logb 2 n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : grid n ≤ (n:ℝ)^2 := by unfold grid; nlinarith
  refine (pow_le_pow_left₀ (grid_pos n).le hle _).trans (le_of_eq ?_)
  rw [show 2*(t:ℝ)*n*Real.logb 2 n = Real.logb 2 (n:ℝ) * (↑(2*(t*n) : ℕ) : ℝ)
    by push_cast; ring,Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_logb
    (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ) ≠ 1) hn0, Real.rpow_natCast,← pow_mul]

lemma absorb_grid (n t : ℕ) (hn : 2 ≤ n) :
    grid n ^ (t*n) * (2:ℝ)^((n:ℝ)^2/16 + 4*n) ≤
      (2:ℝ)^((n:ℝ)^2/16 + (2*(t:ℝ)+4)*n*Real.logb 2 n) := by
  have hlog : (1:ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  refine (mul_le_mul_of_nonneg_right (grid_power n t hn) (by positivity :
    0 ≤ (2:ℝ)^((n:ℝ)^2/16 + 4*n))).trans ?_
  rw [← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

def PrimeBudget (γ : ℝ) : Prop :=
  ∀ (p n : ℕ), p.Prime → p ≤ n → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
    ∀ ρ : G →* Perm (Fin n), Function.Injective ρ →
    (Nat.card (Subgroup G):ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + γ*n*Real.logb 2 n)

theorem prime_bound : ∃ γ : ℝ, 0 ≤ γ ∧ PrimeBudget γ := by
  have hpos : 0 < gain := by unfold gain; norm_num
  obtain ⟨k,hk⟩ := exists_nat_gt (1002 / gain)
  let C := 100000000 * 3^k
  let M := C.factorial
  refine ⟨2*(permCost M:ℝ) + 4,by positivity,?_⟩
  intro p n hp hn G _ _ pg ρ hi
  have : Fact p.Prime := ⟨hp⟩
  have h := uniform_count k ((div_lt_iff₀ hpos).mp hk) (C := C) (M := M) rfl le_rfl pg ρ hi
  rw [Nat.card_fin] at h
  exact h.trans (absorb_grid n _ (hp.two_le.trans hn))

end Prime

end PermEstimate
end

/-!
The following nilpotent cover and the Sylow degree lemmas are adapted from the
repository proofs of Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H1
and its sibling H2. The cover count is adapted from the corresponding
reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.
We count subgroups directly in the faithful Sylow actions.
-/

section
open scoped BigOperators Pointwise
open Equiv

namespace NCover

variable {G : Type} [Group G] [Finite G]

-- Project onto one Sylow factor of the finite nilpotent group.
private theorem projection [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card G).primeFactors) :
    ∃ (P : Sylow p G) (f : G →* P), Function.Surjective f ∧ ¬ p ∣ Nat.card f.ker := by
  classical
  let i : (Nat.card G).primeFactors := ⟨p, hp⟩
  let P : Sylow p G := default
  let e := (Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)).symm
  let f := ((Pi.evalMonoidHom (fun Q : Sylow p G => Q) P).comp
    (Pi.evalMonoidHom (fun j : (Nat.card G).primeFactors => ∀ Q : Sylow (j : ℕ) G, Q) i)).comp
    e.toMonoidHom
  have hs : Function.Surjective f := by
    intro x
    exact ⟨e.symm (Pi.mulSingle i (Pi.mulSingle P x)), by simp [f]⟩
  refine ⟨P, f, hs, ?_⟩
  have hi : f.ker.index = Nat.card P := by
    rw [Subgroup.index_ker, f.range_eq_top_of_surjective hs, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hc := f.ker.card_mul_index
  rw [hi, ← P.1.index_mul_card] at hc
  have he : Nat.card f.ker = P.1.index := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  rw [he]
  exact P.not_dvd_index

-- The kernel has order prime to p, also after restriction to H.
-- Thus projecting H preserves the p-part of its order.
private theorem coordSize {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (f : G →* P) (hf : Function.Surjective f) (hk : ¬ p ∣ Nat.card f.ker)
    (H : Subgroup G) :
    (H.map f).index = p ^ H.index.factorization p := by
  classical
  let k := f.ker.subgroupOf H
  have hn : ¬ p ∣ Nat.card k := by
    intro h
    apply hk
    have he : Nat.card k = Nat.card ((H ⊓ f.ker : Subgroup G)) := by
      change Nat.card (f.ker.subgroupOf H) = _
      rw [← Subgroup.inf_subgroupOf_left f.ker H]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [he] at h
    exact h.trans (Subgroup.card_dvd_of_le inf_le_right)
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
  have h2 := k.card_mul_index
  change Nat.card k * f.ker.relIndex H = _ at h2
  rw [Subgroup.relIndex_ker] at h2
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow hp.out).mp
    (P.card_eq_multiplicity ▸ (H.map f).index_dvd_card)
  rw [he, ← Nat.factorization_pow_self hp.out (n := b), ← he]
  congr 1
  have val (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).factorization p = a.factorization p + b.factorization p := by
    simp [Nat.factorization_mul ha hb]
  have eqv := congrArg (fun n : ℕ => n.factorization p)
    (show Nat.card k * Nat.card (H.map f) * H.index =
      Nat.card f.ker * (Nat.card (H.map f) * (H.map f).index) by
        rw [h2, H.card_mul_index, (H.map f).card_mul_index, h1])
  rw [val _ _ (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') H.index_ne_zero_of_finite,
    val _ _ Nat.card_pos.ne' Nat.card_pos.ne',
    val _ _ Nat.card_pos.ne' (mul_ne_zero Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite),
    val _ _ Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd hk] at eqv
  omega

private abbrev Axis (m p : ℕ) := Fin (p ^ m.factorization p)
private abbrev Grid (m : ℕ) := ∀ p : m.primeFactors, Axis m p
private noncomputable def selected (m : ℕ) (p : m.primeFactors) :
    Sylow (p : ℕ) (Perm (Axis m p)) := default
private abbrev Actors (m : ℕ) := ∀ p : m.primeFactors, selected m p

private theorem nilActors (m : ℕ) : Group.IsNilpotent (Actors m) := by
  have (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have (p : m.primeFactors) : Group.IsNilpotent (selected m p) :=
    (selected m p).isPGroup'.isNilpotent
  exact Group.isNilpotent_pi

private def actGrid (m : ℕ) : Actors m →* Perm (Grid m) where
  toFun u := Equiv.piCongrRight fun p => (u p).val
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def cardEquiv {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A = Nat.card B) : A ≃ B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

private theorem fitAxis {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hP : IsPGroup p P)
    {A B : Type} [MulAction P A] [Finite A] [Finite B] (h : Nat.card A = Nat.card B)
    (L : Sylow p (Perm B)) :
    ∃ e : A ≃ B, ∀ g : P, ∃ u : L, ∀ x : A, e (g • x) = u.val (e x) := by
  classical
  let e := cardEquiv h
  let rho := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom P A)
  obtain ⟨Q, hQ⟩ := (hP.of_surjective rho.rangeRestrict rho.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (Perm B) Q L
  refine ⟨e.trans b, fun g => ?_⟩
  have hu : (MulAut.conj b) (rho g) ∈ L := by
    rw [← hb]
    exact ⟨rho g, hQ ⟨g, rfl⟩, rfl⟩
  refine ⟨⟨_, hu⟩, fun x => ?_⟩
  change b (e (g • x)) = b (e (g • e.symm (b.symm (b (e x)))))
  simp

private theorem oneAxis [Group.IsNilpotent G] (H : Subgroup G)
    (p : H.index.primeFactors) :
    ∃ (K : Subgroup G) (c : G ⧸ H → Axis H.index p),
      H ≤ K ∧ K.index = (p : ℕ) ^ H.index.factorization p ∧
      (∀ x y : G, c x = c y ↔ x⁻¹*y ∈ K) ∧
      ∀ g : G, ∃ u : selected H.index p, ∀ z, c (g • z) = u.val (c z) := by
  classical
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd := (Nat.dvd_of_mem_primeFactors p.2).trans H.index_dvd_card
  obtain ⟨P, f, hf, hk⟩ := projection (G := G) (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩)
  let J := H.map f
  have hsize := coordSize P f hf hk H
  obtain ⟨e, he⟩ := fitAxis (A := P ⧸ J) P.isPGroup'
    (by rw [Nat.card_fin]; exact hsize) (selected H.index p)
  let t : G ⧸ H → P ⧸ J := Quotient.map' f (fun a b hab => by
    apply (QuotientGroup.leftRel_apply).2
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f (QuotientGroup.leftRel_apply.mp hab))
  refine ⟨J.comap f, e ∘ t, Subgroup.le_comap_map f H, (J.index_comap_of_surjective hf).trans hsize, ?_, ?_⟩
  · intro x y
    change e (QuotientGroup.mk (f x)) = e (QuotientGroup.mk (f y)) ↔ f (x⁻¹*y) ∈ J
    rw [e.injective.eq_iff, QuotientGroup.eq, map_mul, map_inv]
  · intro g
    obtain ⟨u, hu⟩ := he (f g)
    refine ⟨u, fun z => Quotient.inductionOn' z (fun x => ?_)⟩
    change e (QuotientGroup.mk (f (g*x))) = u.val (e (QuotientGroup.mk (f x)))
    rw [map_mul]
    exact hu (QuotientGroup.mk (f x))

private theorem fitCosets [Group.IsNilpotent G] (H : Subgroup G) :
    ∃ e : G ⧸ H ≃ Grid H.index, ∀ g : G, ∃ u : Actors H.index,
      ∀ z, e (g • z) = actGrid _ u (e z) := by
  classical
  choose K c hle hsize hsame hact using oneAxis H
  let J := iInf K
  have hHJ : H ≤ J := le_iInf hle
  -- Every prime-power factor of the original index divides the intersection index.
  have hJI : H.index ∣ J.index := by
    apply (Nat.factorization_le_iff_dvd H.index_ne_zero_of_finite J.index_ne_zero_of_finite).mp
    intro p
    by_cases hp : p ∈ H.index.primeFactors
    · have hd := Subgroup.index_dvd_of_le (iInf_le K ⟨p, hp⟩)
      rw [hsize] at hd
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization J.index_ne_zero_of_finite).mp hd
    · have hz : H.index.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ H.index.factorization.support by simpa using hp))
      rw [hz]
      exact Nat.zero_le _
  have hEq : H = J := by
    by_contra hn
    exact (not_lt_of_ge (Nat.le_of_dvd J.index_ne_zero_of_finite.bot_lt hJI)) (Subgroup.index_strictAnti (lt_of_le_of_ne hHJ hn))
  let t : G ⧸ H → Grid H.index := fun z p => c p z
  have hinj : Function.Injective t := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ x =>
      induction b using Quotient.inductionOn' with
      | _ y =>
        intro h
        apply QuotientGroup.eq.mpr
        rw [hEq]
        exact Subgroup.mem_iInf.mpr fun p => (hsame p x y).mp (congrFun h p)
  refine ⟨Equiv.ofBijective t ((Nat.bijective_iff_injective_and_card t).mpr ⟨hinj, ?_⟩), ?_⟩
  · change H.index = Nat.card (∀ p : H.index.primeFactors, Axis H.index p)
    rw [Nat.card_pi]
    simpa only [Axis, Nat.card_fin] using Nat.prod_primeFactors_coe_pow_factorization H.index_ne_zero_of_finite
  · intro g
    choose u hu using fun p => hact p g
    exact ⟨u, fun z => funext fun p => hu p z⟩

private abbrev Block {n : ℕ} (a : Nat.Partition n) := ↥a.parts.toEnumFinset
private abbrev degree {n : ℕ} {a : Nat.Partition n} (j : Block a) := j.val.1
private abbrev Model {n : ℕ} (a : Nat.Partition n) := Σ j : Block a, Grid (degree j)
private abbrev BlockActors {n : ℕ} (a : Nat.Partition n) := ∀ j : Block a, Actors (degree j)

private noncomputable def blockAct {n : ℕ} (a : Nat.Partition n) : BlockActors a →* Perm (Model a) :=
  (Perm.sigmaCongrRightHom _).comp (MonoidHom.pi fun j =>
    (actGrid (degree j)).comp (Pi.evalMonoidHom _ j))

private theorem matchIndices {I J : Type} [Fintype I] [Fintype J] (m : I → ℕ) (d : J → ℕ)
    (h : Finset.univ.val.map m = Finset.univ.val.map d) :
    ∃ r : I ≃ J, ∀ i, d (r i) = m i := by
  classical
  have hc {A : Type} [Fintype A] (f : A → ℕ) (k : ℕ) :
      Nat.card {i // f i = k} = (Finset.univ.val.map f).count k := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
      ← Finset.filter_val, eq_comm]
  let v (k : ℕ) : {i // m i = k} ≃ {j // d j = k} := cardEquiv (by rw [hc, hc, h])
  exact ⟨Equiv.ofFiberEquiv v, Equiv.ofFiberEquiv_map v⟩

private theorem fitCosetsOfSize [Group.IsNilpotent G] (H : Subgroup G) (m : ℕ)
    (hm : H.index = m) :
    ∃ e : G ⧸ H ≃ Grid m, ∀ g : G, ∃ u : Actors m, ∀ z, e (g • z) = actGrid m u (e z) := by
  subst m
  exact fitCosets H

private theorem modelAction {n : ℕ} (S : Subgroup (Perm (Fin n))) [Group.IsNilpotent S] :
    ∃ (a : Nat.Partition n) (E : Model a ≃ Fin n),
      ∀ g : S, ∃ u : BlockActors a, ∀ x, E (blockAct a u x) = g.val (E x) := by
  classical
  let I := Quotient (MulAction.orbitRel S (Fin n))
  let : Fintype I := Fintype.ofFinite _
  let H (i : I) := MulAction.stabilizer S i.out
  let m (i : I) := (H i).index
  let E₀ : Fin n ≃ Σ i : I, S ⧸ H i := MulAction.selfEquivSigmaOrbitsQuotientStabilizer S (Fin n)
  let a : Nat.Partition n := {
    parts := Finset.univ.val.map m
    parts_pos := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
      exact (H i).index_ne_zero_of_finite.bot_lt
    parts_sum := by
      change ∑ i, m i = n
      simpa only [Nat.card_sigma, Nat.card_fin, m, Subgroup.index] using Nat.card_congr E₀.symm }
  have hD : Finset.univ.val.map (degree (a := a)) = a.parts := by
    change Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ)) = _
    rw [← Multiset.map_map]
    rw [← Finset.attach_eq_univ, Finset.attach_val, Multiset.attach_map_val]
    exact a.parts.map_toEnumFinset_fst
  -- Match equal-sized orbits to the numbered occurrences of that part.
  obtain ⟨r, hr⟩ := matchIndices m (degree (a := a)) hD.symm
  choose e he using fun j : Block a => fitCosetsOfSize (H (r.symm j)) (degree j)
    (by simpa using (hr (r.symm j)).symm)
  let E : Model a ≃ Fin n := ((Equiv.sigmaCongrRight fun j => (e j).symm).trans
    (Equiv.sigmaCongrLeft (β := fun i => S ⧸ H i) r.symm)).trans E₀.symm
  refine ⟨a, E, fun g => ?_⟩
  choose u hu using fun j => he j g
  refine ⟨u, ?_⟩
  rintro ⟨j, x⟩
  have hx : (e j).symm (actGrid _ (u j) x) = g • (e j).symm x := by
    apply (e j).injective
    simpa using (hu j ((e j).symm x)).symm
  change MulAction.ofQuotientStabilizer S _ ((e j).symm (actGrid _ (u j) x)) =
    g • MulAction.ofQuotientStabilizer S _ ((e j).symm x)
  rw [hx, MulAction.ofQuotientStabilizer_smul]

private noncomputable def cover {n : ℕ} (a : Nat.Partition n) : Subgroup (Perm (Fin n)) := by
  classical
  exact if h : Nonempty (Model a ≃ Fin n) then
    (h.some.permCongrHom.toMonoidHom.comp (blockAct a)).range else ⊥

private theorem nilCover {n : ℕ} (a : Nat.Partition n) : Group.IsNilpotent (cover a) := by
  classical
  have (j : Block a) : Group.IsNilpotent (Actors (degree j)) := nilActors _
  have : Group.IsNilpotent (BlockActors a) := Group.isNilpotent_pi
  by_cases h : Nonempty (Model a ≃ Fin n)
  · let f := h.some.permCongrHom.toMonoidHom.comp (blockAct a)
    have he : cover a = f.range := dif_pos h
    rw [he]
    exact Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  · have he : cover a = ⊥ := dif_neg h
    rw [he]
    infer_instance

end NCover

theorem NCover.covering (n : ℕ) :
    ∃ D : Nat.Partition n → Subgroup (Equiv.Perm (Fin n)),
      (∀ a, Group.IsNilpotent (D a)) ∧
      ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
        ∃ a : Nat.Partition n, ∃ g : Equiv.Perm (Fin n), S ≤ (D a).map (MulAut.conj g).toMonoidHom := by
  classical
  refine ⟨NCover.cover, NCover.nilCover, ?_⟩
  intro S hS
  obtain ⟨a, E, hE⟩ := NCover.modelAction S
  have h : Nonempty (NCover.Model a ≃ Fin n) := ⟨E⟩
  let b := h.some
  let g := b.symm.trans E
  refine ⟨a, g, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := hE ⟨x, hx⟩
  refine ⟨b.permCongrHom (NCover.blockAct a u), ?_, ?_⟩
  · unfold NCover.cover
    rw [dif_pos h]
    exact ⟨u, rfl⟩
  · apply Equiv.ext
    intro y
    change E (b.symm (b (NCover.blockAct a u (b.symm (b (E.symm y)))))) = x y
    simpa using hu (E.symm y)

end

namespace OMAProof.NilpotentSylow

theorem le_of_comap_eq {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (P : (p : (Nat.card G).primeFactors) → Sylow p G) (H K : Subgroup G)
    (h : ∀ p, H.comap (P p).1.subtype = K.comap (P p).1.subtype) : H ≤ K := by
  have key : ∀ p : (Nat.card G).primeFactors, ∀ Q : Subgroup G, Q ≤ H →
      IsPGroup (p : ℕ) Q → Q ≤ K := by
    intro p Q hQH hQ x hx
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨S, hS⟩ := hQ.exists_le_sylow
    let u := Sylow.unique_of_normal (P p) inferInstance
    have hSP : S = P p := Subsingleton.elim _ _
    have hxP : x ∈ ((P p : Sylow (p : ℕ) G) : Subgroup G) := hSP ▸ hS hx
    have hmem : (⟨x, hxP⟩ : ((P p : Sylow (p : ℕ) G) : Subgroup G)) ∈
        H.comap (P p).1.subtype := hQH hx
    rw [h p] at hmem
    exact hmem
  have hLH : H ⊓ K ≤ H := inf_le_left
  suffices hc : Nat.card H ≤ Nat.card (H ⊓ K : Subgroup G) by
    have heq := Subgroup.eq_of_le_of_card_ge hLH hc
    rw [← heq]
    exact inf_le_right
  apply Nat.le_of_dvd Nat.card_pos
  rw [← Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqd : q ∣ Nat.card H
  · have hqG : q ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Subgroup.card_subgroup_dvd_card H),
        Nat.card_pos.ne'⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q H))
    have hQ'H : (Q : Subgroup H).map H.subtype ≤ H := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hQ'p : IsPGroup q ((Q : Subgroup H).map H.subtype) := Q.isPGroup'.map H.subtype
    have hQ'K := key ⟨q, hqG⟩ _ hQ'H hQ'p
    have hle : (Q : Subgroup H).map H.subtype ≤ H ⊓ K := le_inf hQ'H hQ'K
    have hcard : Nat.card ((Q : Subgroup H).map H.subtype) =
        q ^ (Nat.card H).factorization q := by
      rw [Subgroup.card_map_of_injective H.subtype_injective]
      exact Q.card_eq_multiplicity
    have hdvd : q ^ (Nat.card H).factorization q ∣ Nat.card (H ⊓ K : Subgroup G) :=
      hcard ▸ Subgroup.card_dvd_of_le hle
    exact (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
    exact Nat.zero_le _

end OMAProof.NilpotentSylow

namespace OMA.Erdos1162OrbitBudget

open Finset

private theorem product_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (N : ℕ) (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ N) :
    (∏ i ∈ s, f i) ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro i hi
      exact hcop (mem_insert_self a s) (mem_insert_of_mem hi)
        (fun he => ha (he.symm ▸ hi))
    · exact hdvd a (mem_insert_self a s)
    · exact ih (hcop.mono (by
        intro i hi
        exact mem_insert_of_mem hi)) fun i hi => hdvd i (mem_insert_of_mem hi)

private theorem sum_le_product_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (htwo : ∀ i ∈ s, 2 ≤ f i) : (∑ i ∈ s, f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hi' := ih fun j hj => htwo j (mem_insert_of_mem hj)
      have hsum : f i ≤ ∑ j ∈ s, f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      have hp : 2 ≤ ∏ j ∈ s, f j :=
        (htwo i (mem_insert_of_mem hi)).trans (hsum.trans hi')
      exact (Nat.add_le_add_left hi' _).trans (Nat.add_le_mul (htwo a (mem_insert_self a s)) hp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- A set of pairwise coprime divisors of a positive number, all at least two,
has total size at most that number. -/
theorem sum_le_of_pairwise_coprime_divisors {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {N : ℕ} (hN : 0 < N)
    (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hsize : ∀ i ∈ s, 2 ≤ f i ∧ f i ∣ N) :
    (∑ i ∈ s, f i) ≤ N :=
  (sum_le_product_of_two_le s f (fun i hi => (hsize i hi).1)).trans
    (Nat.le_of_dvd hN (product_dvd_of_pairwise_coprime s f N hcop (fun i hi => (hsize i hi).2)))

end OMA.Erdos1162OrbitBudget

namespace OMA.Erdos1162OrbitCard

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of a normal subgroup has cardinality dividing that of the containing orbit. -/
theorem orbit_ncard_dvd_of_normal (N : Subgroup G) [N.Normal] (x : X) :
    (orbit N x).ncard ∣ (orbit G x).ncard := by
  let a : orbit G x := ⟨x, mem_orbit_self x⟩
  have himage : Subtype.val '' orbit N a = orbit N x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_subgroup_orbit_iff.mp hz)
    · intro hy
      exact ⟨⟨y, orbit_subgroup_subset N x hy⟩, mem_subgroup_orbit_iff.mpr hy, rfl⟩
  have hcard : (orbit N a).ncard = (orbit N x).ncard := by
    rw [← himage, Subtype.val_injective.injOn.ncard_image]
  simpa only [hcard, Nat.card_coe_set_eq] using
    (IsBlock.orbit_of_normal (G := G) (N := N) a).ncard_dvd_card
      ⟨a, mem_orbit_self a⟩

/-- Every orbit of a Sylow subgroup is a prime power. -/
theorem sylow_orbit_ncard_eq_pow [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) : ∃ k : ℕ, (orbit (P : Subgroup G) x).ncard = p ^ k := by
  simpa only [Nat.card_coe_set_eq] using P.isPGroup'.card_orbit x

/-- A Sylow orbit in a nilpotent action has size dividing its containing orbit size. -/
theorem sylow_orbit_ncard_dvd [Finite G] [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : X) :
    (orbit (P : Subgroup G) x).ncard ∣ (orbit G x).ncard :=
  orbit_ncard_dvd_of_normal (P : Subgroup G) x

/-- A nontrivial Sylow orbit has at least as many points as its prime. -/
theorem prime_le_sylow_orbit_ncard [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) (h : 1 < (orbit (P : Subgroup G) x).ncard) :
    p ≤ (orbit (P : Subgroup G) x).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun he => by simp [hk, he] at h
  rw [hk]
  exact Nat.le_of_dvd (pow_pos (Fact.out (p := p.Prime)).pos k)
    (dvd_pow_self _ hkpos.ne')

/-- Sylow orbit cardinalities at distinct primes are coprime. -/
theorem sylow_orbit_ncard_coprime [Finite X] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Sylow p G) (Q : Sylow q G) (hpq : p ≠ q) (x y : X) :
    (orbit (P : Subgroup G) x).ncard.Coprime (orbit (Q : Subgroup G) y).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  obtain ⟨l, hl⟩ := sylow_orbit_ncard_eq_pow Q y
  rw [hk, hl]
  exact Nat.coprime_pow_primes k l Fact.out Fact.out hpq

end OMA.Erdos1162OrbitCard

namespace OMA.Erdos1162SylowCentralizer

theorem sylow_sup_centralizer_eq_top {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ := by
  classical
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ((P : Subgroup G) : Set G)
  let K := (P : Subgroup G) ⊔ C
  change K = ⊤
  by_contra hK
  have hIndex : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
  obtain ⟨q, hq, hqIndex⟩ := Nat.exists_prime_and_dvd hIndex
  let _ : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q G := default
  have hQ : (Q : Subgroup G) ≤ K := by
    by_cases hqp : q = p
    · subst q
      exact (Q.isPGroup'.le_sylow_of_normal P).trans le_sup_left
    · have hDisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
        IsPGroup.disjoint_of_ne p q (fun h => hqp h.symm) _ _ P.isPGroup' Q.isPGroup'
      have hCentral : (Q : Subgroup G) ≤ C := by
        intro x hx
        refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
        exact (Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
          hDisj y x hy hx).eq
      exact hCentral.trans le_sup_right
  exact Q.not_dvd_index (hqIndex.trans (Subgroup.index_dvd_of_le hQ))

theorem sylow_mul_centralizer {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) (g : G) :
    ∃ a : P, ∃ b : Subgroup.centralizer ((P : Subgroup G) : Set G),
      g = (a : G) * (b : G) := by
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  have hg : g ∈ (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
    rw [sylow_sup_centralizer_eq_top hG hp P]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩

end OMA.Erdos1162SylowCentralizer

namespace OMA.Erdos1162FaithfulSelected

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

abbrev ActiveOrbit (P : Subgroup G) :=
  {ω : orbitRel.Quotient G X // 1 < Nat.card (orbit P ω.out)}

abbrev SelectedPoints (P : Subgroup G) :=
  Σ ω : ActiveOrbit (X := X) P, orbit P ω.val.out

private theorem fixes_all_of_fixes_representative_orbits (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) (u : P)
    (fix : ∀ w : ActiveOrbit (X := X) P, ∀ y : orbit P w.val.out, u • y = y)
    (x : X) : u • x = x := by
  let w : orbitRel.Quotient G X := Quotient.mk'' x
  have hx : x ∈ w.orbit := (orbitRel.Quotient.mem_orbit).mpr rfl
  rw [orbitRel.Quotient.orbit_eq_orbit_out w Quotient.out_eq'] at hx
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, b, rfl⟩ := factor g
  have ha' : (a : G) * (b : G) = (b : G) * (a : G) :=
    Subgroup.mem_centralizer_iff.mp b.property a a.property
  have hu' : (u : G) * (b : G) = (b : G) * (u : G) :=
    Subgroup.mem_centralizer_iff.mp b.property u u.property
  let y : orbit P w.out := ⟨a • w.out, mem_orbit w.out a⟩
  have hy : u • y = y := by
    by_cases h : 1 < Nat.card (orbit P w.out)
    · exact fix ⟨w, h⟩ y
    · have : Subsingleton (orbit P w.out) := Finite.card_le_one_iff_subsingleton.mp (le_of_not_gt h)
      exact Subsingleton.elim _ _
  have hy' : (u : G) • (y : X) = y := congrArg Subtype.val hy
  have hx' : (b : G) • (y : X) = x := by
    change ((a : G) * (b : G)) • w.out = x at hg
    rw [← hg, ha', mul_smul]
    rfl
  change (u : G) • x = x
  calc
    (u : G) • x = (u : G) • ((b : G) • (y : X)) := by rw [hx']
    _ = (b : G) • ((u : G) • (y : X)) := by rw [← mul_smul, hu', mul_smul]
    _ = x := by rw [hy', hx']

theorem selectedAction_injective [FaithfulSMul G X] (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) :
    Function.Injective (MulAction.toPermHom P (SelectedPoints (X := X) P)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro u hu
  change (MulAction.toPermHom P (SelectedPoints (X := X) P)) u = 1 at hu
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  apply fixes_all_of_fixes_representative_orbits P factor u _ x
  intro w y
  have h := congrArg (fun σ : Equiv.Perm (SelectedPoints (X := X) P) => σ ⟨w, y⟩) hu
  exact heq_iff_eq.mp (Sigma.ext_iff.mp h).2

theorem activeOrbit_nonempty [FaithfulSMul G X] (P : Subgroup G) [Nontrivial P]
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) : Nonempty (ActiveOrbit (X := X) P) := by
  obtain ⟨u, hu⟩ := exists_ne (1 : P)
  by_contra noOrbit
  apply hu
  apply selectedAction_injective (X := X) P factor
  apply Equiv.ext
  intro z
  exact (noOrbit ⟨z.1⟩).elim

end OMA.Erdos1162FaithfulSelected

namespace OMA.Erdos1162SelectedDegree

open Finset MulAction
open scoped BigOperators

variable {D X : Type*} [Group D] [MulAction D X]
  [Fintype (orbitRel.Quotient D X)]

noncomputable def selectedDegree (P : Subgroup D) : ℕ :=
  ∑ w ∈ (univ : Finset (orbitRel.Quotient D X)).filter
    (fun w => 1 < Nat.card (orbit P w.out)), Nat.card (orbit P w.out)

theorem selectedDegree_eq_card [Finite X] (P : Subgroup D) :
    selectedDegree (X := X) P =
      Nat.card (Σ w : {w : orbitRel.Quotient D X // 1 < Nat.card (orbit P w.out)},
        orbit P w.val.out) := by
  classical
  rw [Nat.card_sigma]
  unfold selectedDegree
  exact Finset.sum_subtype
    (p := fun w : orbitRel.Quotient D X => 1 < Nat.card (orbit P w.out))
    ((univ : Finset (orbitRel.Quotient D X)).filter (fun w => 1 < Nat.card (orbit P w.out)))
    (fun w => by simp only [mem_filter, mem_univ, true_and]) (fun w => Nat.card (orbit P w.out))

omit [Fintype (orbitRel.Quotient D X)] in
private theorem orbit_sum_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) (w : orbitRel.Quotient D X) :
    (∑ p : (Nat.card D).primeFactors,
      if 1 < Nat.card (orbit (P p : Subgroup D) w.out) then
        Nat.card (orbit (P p : Subgroup D) w.out) else 0) ≤ Nat.card (orbit D w.out) := by
  classical
  let _ : Group.IsNilpotent D := hD
  let S := (Nat.card D).primeFactors
  let size (p : S) := Nat.card (orbit (P p : Subgroup D) w.out)
  let active := (univ : Finset S).filter (fun p => 1 < size p)
  have hN : 0 < Nat.card (orbit D w.out) := by
    let _ : Nonempty (orbit D w.out) := ⟨⟨w.out, mem_orbit_self _⟩⟩
    exact Nat.card_pos
  change (∑ p : S, if 1 < size p then size p else 0) ≤ _
  calc
    _ = ∑ p ∈ active, size p := by simp only [active, sum_filter]
    _ ≤ _ := by
      apply OMA.Erdos1162OrbitBudget.sum_le_of_pairwise_coprime_divisors active size hN
      · intro p _ q _ hpq
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        let _ : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
        have hne : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_coprime (P p) (P q) hne w.out w.out
      · intro p hp
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        have hActive : 1 < size p := (mem_filter.mp hp).2
        refine ⟨by omega, ?_⟩
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_dvd (P p) w.out

theorem sum_selectedDegree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    (∑ p : (Nat.card D).primeFactors, selectedDegree (X := X) (P p : Subgroup D)) ≤
      Nat.card X := by
  classical
  simp_rw [selectedDegree, sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ w : orbitRel.Quotient D X, Nat.card (orbit D w.out) :=
      sum_le_sum (fun w _ => orbit_sum_le hD P w)
    _ = Nat.card X := Nat.card_sigma.symm.trans
      (Nat.card_congr (selfEquivSigmaOrbits D X).symm)

theorem sum_degree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) {m : ℕ → ℕ}
    (hm : ∀ p : (Nat.card D).primeFactors, m p = selectedDegree (X := X) (P p : Subgroup D)) :
    (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ Nat.card X := by
  rw [← Finset.sum_finset_coe]
  exact (sum_congr rfl (fun p _ => hm p)).le.trans (sum_selectedDegree_le hD P)

end OMA.Erdos1162SelectedDegree

namespace OMA.Erdos1162ActionCore

open Finset MulAction
open OMA.Erdos1162FaithfulSelected OMA.Erdos1162SelectedDegree

private theorem sylow_nontrivial {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (P : Sylow p G) : Nontrivial P := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have h := Nat.dvd_of_mem_primeFactors hp
  rw [← (P : Subgroup G).card_mul_index] at h
  have hdvd : p ∣ Nat.card P := (hprime.dvd_mul.mp h).resolve_right P.not_dvd_index
  exact Finite.one_lt_card_iff_nontrivial.mp (hprime.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hdvd))

private theorem prime_le_selectedDegree {D X : Type*} [Group D] [Finite D]
    [MulAction D X] [Finite X] [FaithfulSMul D X] [Fintype (orbitRel.Quotient D X)]
    (hD : Group.IsNilpotent D) {p : ℕ} (hp : p ∈ (Nat.card D).primeFactors) (P : Sylow p D) :
    p ≤ selectedDegree (X := X) (P : Subgroup D) := by
  classical
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let _ : Nontrivial P := sylow_nontrivial hp P
  obtain ⟨w, hw⟩ := (activeOrbit_nonempty (X := X) (P : Subgroup D)
    (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD hprime P)).some
  have hsize := OMA.Erdos1162OrbitCard.prime_le_sylow_orbit_ncard P w.out
    (by simpa only [Nat.card_coe_set_eq] using hw)
  unfold selectedDegree
  have hwActive : w ∈ (univ : Finset (orbitRel.Quotient D X)).filter (fun j =>
      1 < Nat.card (orbit (P : Subgroup D) j.out)) := mem_filter.mpr ⟨mem_univ w, hw⟩
  have hsum := Finset.single_le_sum (f := fun j : orbitRel.Quotient D X =>
    Nat.card (orbit (P : Subgroup D) j.out)) (fun _ _ => Nat.zero_le _) hwActive
  exact (show p ≤ Nat.card (orbit (P : Subgroup D) w.out) by
    simpa only [Nat.card_coe_set_eq] using hsize).trans hsum

theorem faithful_sylow_degrees (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    ∃ m : ℕ → ℕ, (∀ p ∈ (Nat.card D).primeFactors, p ≤ m p) ∧
      (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ n ∧
      ∀ p, ∃ f : P p →* Equiv.Perm (Fin (m p)), Function.Injective f := by
  classical
  let _ : Fintype (orbitRel.Quotient D (Fin n)) := Fintype.ofFinite _
  let S := (Nat.card D).primeFactors
  let m (p : ℕ) := if hp : p ∈ S then selectedDegree (X := Fin n) (P ⟨p, hp⟩ : Subgroup D) else 0
  have hm (p : S) : m p = selectedDegree (X := Fin n) (P p : Subgroup D) := dif_pos p.property
  refine ⟨m, fun p hp => ?_, ?_, fun p => ?_⟩
  · rw [hm (⟨p, hp⟩ : S)]
    exact prime_le_selectedDegree (X := Fin n) hD hp (P ⟨p, hp⟩)
  · simpa only [Nat.card_fin] using sum_degree_le (X := Fin n) hD P hm
  · let T := SelectedPoints (X := Fin n) (P p : Subgroup D)
    have hT : Nat.card T = m p := by
      rw [hm p, selectedDegree_eq_card]
    let e := Finite.equivFinOfCardEq hT
    refine ⟨e.permCongrHom.toMonoidHom.comp (toPermHom (P p) T),
      e.permCongrHom.injective.comp ?_⟩
    exact selectedAction_injective (P p : Subgroup D)
      (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD
        (Nat.prime_of_mem_primeFactors p.property) (P p))

end OMA.Erdos1162ActionCore

open Finset

namespace NilpotentCover

theorem nilpotent_card_le_cover {G : Type} [Group G] [Finite G]
    (C : Finset (Subgroup G))
    (hCover : ∀ S : Subgroup G, Group.IsNilpotent S →
      ∃ D ∈ C, ∃ g : G, S ≤ D.map (MulAut.conj g).toMonoidHom) :
    Nat.card {S : Subgroup G // Group.IsNilpotent S} ≤
      ∑ D : C, Nat.card G * Nat.card (Subgroup (D.1 : Subgroup G)) := by
  classical
  let I := Σ D : C, G × Subgroup (D.1 : Subgroup G)
  let represent (D : Subgroup G) (g : G) : D →* G :=
    (MulAut.conj g).toMonoidHom.comp D.subtype
  let f (a : I) : Subgroup G := a.2.2.map (represent a.1.1 a.2.1)
  have hRange (S : Subgroup G) (hNil : Group.IsNilpotent S) : S ∈ Set.range f := by
    obtain ⟨D, hD, g, hg⟩ := hCover S hNil
    have hRep : (represent D g).range = D.map (MulAut.conj g).toMonoidHom := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨⟨D, hD⟩, g, S.comap (represent D g)⟩, ?_⟩
    exact Subgroup.map_comap_eq_self (hRep ▸ hg)
  let transport (S : {S : Subgroup G // Group.IsNilpotent S}) : Set.range f :=
    ⟨S.1, hRange S.1 S.2⟩
  have hInj : Function.Injective transport := by
    intro x y h
    exact Subtype.ext (congrArg (fun S : Set.range f => S.val) h)
  calc
    _ ≤ Nat.card (Set.range f) := Nat.card_le_card_of_injective transport hInj
    _ ≤ Nat.card I := Finite.card_range_le f
    _ = _ := by rw [Nat.card_sigma]; simp only [Nat.card_prod]

private theorem perm_factorial_bound (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (n : ℝ)) * (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hPow : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn0,
      Real.rpow_natCast]
  have hFin : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  calc
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hFin]
      exact_mod_cast n.factorial_le_pow
    _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) * Real.logb 2 n) := by
      rw [hPow, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hlog)]

theorem nilpotent_real_cover_bound (n : ℕ) (hn : 2 ≤ n)
    (C : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ))
    (hCover : ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
      ∃ D ∈ C, ∃ g : Equiv.Perm (Fin n), S ≤ D.map (MulAut.conj g).toMonoidHom)
    (q : ℝ) (hBound : ∀ D ∈ C, (Nat.card (Subgroup (D : Subgroup (Equiv.Perm (Fin n)))) : ℝ) ≤
      (2 : ℝ) ^ q) :
    (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} : ℝ) ≤
      (2 : ℝ) ^ (q + 2 * (n : ℝ) * Real.logb 2 n) := by
  have hCast : (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent S} : ℝ) ≤
      ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) *
        (Nat.card (Subgroup (D.1 : Subgroup (Equiv.Perm (Fin n)))) : ℝ) := by
    exact_mod_cast nilpotent_card_le_cover C hCover
  calc
    _ ≤ ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ q := by
      apply hCast.trans
      exact sum_le_sum (fun D _ => mul_le_mul_of_nonneg_left (hBound D.1 D.2) (by positivity))
    _ = ((C.card : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    _ ≤ ((2 : ℝ) ^ (n : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      gcongr
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) * (2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right (perm_factorial_bound n hn) (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

end NilpotentCover

namespace PermEstimate

lemma sum_cost {I : Type} [Fintype I] (m : I → ℕ) (n : ℕ) (γ : ℝ)
    (hm : ∀ i, 2 ≤ m i) (hn : ∑ i, m i ≤ n) (hγ : 0 ≤ γ) :
    (∑ i, ((m i:ℝ)^2/16 + γ*(m i:ℝ)*Real.logb 2 (m i:ℝ))) ≤
      (n:ℝ)^2/16 + γ*(n:ℝ)*Real.logb 2 (n:ℝ) := by
  have hsum : (∑ i, (m i : ℝ)) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hnpos)
  have hsq : ∑ i, (m i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.cast_nonneg (m i)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (m i)) hsum 2)
  calc
    _ ≤ ∑ i, ((m i:ℝ)^2/16 + γ*(m i:ℝ)*Real.logb 2 (n:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm₀ : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i from lt_of_lt_of_le (by decide) (hm i))
      have hmn : (m i:ℝ) ≤ n := (Finset.single_le_sum
        (fun j _ => Nat.cast_nonneg (m j)) hi).trans hsum
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) hm₀ hmn) (mul_nonneg hγ (Nat.cast_nonneg _)))
    _ = (∑ i, (m i:ℝ)^2) / 16 + γ * (∑ i, (m i:ℝ)) * Real.logb 2 (n:ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hsq (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hγ) hlogn)

lemma nilpotent_bound {γ : ℝ} (hγ : 0 ≤ γ) (hcount : PrimeBudget γ)
    (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))) (hD : Group.IsNilpotent D) :
    (Nat.card (Subgroup D) : ℝ) ≤ (2:ℝ)^((n:ℝ)^2/16 + γ*n*Real.logb 2 n) := by
  classical
  let S := (Nat.card D).primeFactors
  let P (p : S) : Sylow p D := default
  obtain ⟨m,hm,hs,hact⟩ := OMA.Erdos1162ActionCore.faithful_sylow_degrees n D hD P
  let e (p : S) : ℝ := (m p:ℝ)^2/16 + γ*(m p:ℝ)*Real.logb 2 (m p:ℝ)
  have hc (p : S) : (Nat.card (Subgroup (P p)):ℝ) ≤ (2:ℝ) ^ e p := by
    obtain ⟨ρ,hi⟩ := hact p
    exact hcount p (m p) (Nat.prime_of_mem_primeFactors p.property) (hm p p.property)
      (P p) (P p).isPGroup' ρ hi
  have hu : (∑ p : S, e p) ≤ (n:ℝ)^2/16 + γ*n*Real.logb 2 n := by
    refine sum_cost (fun p : S => m p) n γ ?_ ?_ hγ
    · exact fun p => (Nat.prime_of_mem_primeFactors p.property).two_le.trans (hm p p.property)
    · exact (Finset.sum_finset_coe m S).le.trans hs
  let f (H : Subgroup D) (p : S) := H.comap (P p).1.subtype
  have hf : Function.Injective f := fun H K h =>
    le_antisymm (OMAProof.NilpotentSylow.le_of_comap_eq P H K fun p => congrFun h p)
      (OMAProof.NilpotentSylow.le_of_comap_eq P K H fun p => (congrFun h p).symm)
  calc
    _ ≤ (Nat.card (∀ p : S, Subgroup (P p)) : ℝ) :=
      Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)
    _ ≤ ∏ p : S, (2:ℝ) ^ e p := by
      rw [Nat.card_pi,Nat.cast_prod]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p _ => hc p)
    _ = (2:ℝ) ^ (∑ p : S, e p) := (Real.rpow_sum_of_pos (by norm_num) e Finset.univ).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hu

end PermEstimate

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2.H1 := by
  classical
  obtain ⟨γ, hγ, hCounts⟩ := PermEstimate.prime_bound
  refine ⟨γ + 2, by positivity, ?_⟩
  intro n
  by_cases hn : 1 < n
  · obtain ⟨D, hD, hFamilyCover⟩ := NCover.covering n
    let C := (Finset.univ : Finset (Nat.Partition n)).image D
    have hC : C.card ≤ 2 ^ n := by
      calc
        _ ≤ Fintype.card (Nat.Partition n) := by
          dsimp only [C]
          simpa only [Finset.card_univ] using Finset.card_image_le (s := Finset.univ) (f := D)
        _ ≤ Fintype.card (Composition n) :=
          Fintype.card_le_of_surjective (Nat.Partition.ofComposition n) Nat.Partition.ofComposition_surj
        _ = 2 ^ (n - 1) := composition_card n
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    have hCN : ∀ U ∈ C, Group.IsNilpotent U := by
      intro U hU
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hU
      exact hD a
    have hCover : ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
        ∃ U ∈ C, ∃ g : Equiv.Perm (Fin n), S ≤ U.map (MulAut.conj g).toMonoidHom := by
      intro S hS
      obtain ⟨a, g, h⟩ := hFamilyCover S hS
      exact ⟨D a, Finset.mem_image_of_mem D (Finset.mem_univ a), g, h⟩
    have hC' : (C.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hC
    let q : ℝ := (n : ℝ)^2 / 16 + γ * (n : ℝ) * Real.logb 2 n
    have hLocal (D : Subgroup (Equiv.Perm (Fin n))) (hD : D ∈ C) :
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ q := by
      exact PermEstimate.nilpotent_bound hγ hCounts n D (hCN D hD)
    have h := NilpotentCover.nilpotent_real_cover_bound n hn C hC' hCover q hLocal
    convert h using 2
    dsimp only [q]
    ring
  · have hle : n ≤ 1 := Nat.le_of_not_lt hn
    have hcard : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} ≤ 1 := by
      have : Subsingleton (Fin n) := ⟨fun x y => Fin.ext (by omega)⟩
      have : Subsingleton (Equiv.Perm (Fin n)) := ⟨fun f g => Equiv.ext fun _ => Subsingleton.elim _ _⟩
      have : Subsingleton (Subgroup (Equiv.Perm (Fin n))) := ⟨fun x y => by
        ext g
        rw [Subsingleton.elim g 1]
        simp⟩
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp
      · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)
    have hexp : 0 ≤ (n : ℝ) ^ 2 / 16 + (γ + 2) * (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
    calc
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + (γ + 2) * (n : ℝ) * Real.logb 2 (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) hexp
