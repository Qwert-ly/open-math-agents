import OMAReductions.R_opg_what_is_the_largest_graph_of_positive_curvature_R1

-- Step opg-what-is-the-largest-graph-of-positive-curvature.R1.H2: hypothesis H2 of reduction opg-what-is-the-largest-graph-of-positive-curvature.R1
-- Credit: @Qwert-ly
-- H2 := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPCC G → n ≤ 208

-- First bound the face sizes by distributing curvature to the boundaries
-- of faces of size at least 42. Then check an integer discharging certificate.
-- A vertex pays its corner charges out of 1000000 times its curvature,
-- keeping 9580. Each face breaks even after transfers across its edges.
-- Since opposite transfers cancel, Gauss–Bonnet gives 9580 * n ≤ 2000000.

open OMA.S_opg_what_is_the_largest_graph_of_positive_curvature
namespace PCC

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-what-is-the-largest-graph-of-positive-curvature.R2.H3.R2.lean (via LTS Wiki)
theorem sum_face_contributions {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (r : Equiv.Perm G.Dart) :
    ∑ d, (faceSize r d : ℚ)⁻¹ = Nat.card (Quot (faceSuccessor r).SameCycle) := by
  classical
  let p := faceSuccessor r
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  let fiber (a : Q) := Finset.univ.filter fun d => q d = a
  have size (d : G.Dart) : faceSize r d = (fiber (q d)).card := by
    unfold faceSize
    have eqv := Equiv.subtypeEquivRight (fun e : G.Dart =>
      show p.SameCycle d e ↔ q e = q d from
        ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩)
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [size]
  rw [← Finset.sum_fiberwise Finset.univ q]
  have one (a : Q) : ∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹ = 1 := by
    have hn : (fiber a).Nonempty := by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
      exact ⟨d, by simp [fiber, q]⟩
    calc
      _ = ∑ _d ∈ fiber a, ((fiber a).card : ℚ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [(Finset.mem_filter.mp hd).2]
      _ = 1 := by
        have hpos : (0 : ℚ) < (fiber a).card := by exact_mod_cast hn.card_pos
        simp [nsmul_eq_mul, ne_of_gt hpos]
  change ∑ a, (∑ d ∈ fiber a, ((fiber (q d)).card : ℚ)⁻¹) = (Nat.card Q : ℚ)
  simp [one, Nat.card_eq_fintype_card]

theorem gaussBonnet {n : ℕ} (G : SimpleGraph (Fin n)) (r : Equiv.Perm G.Dart)
    (h : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2) :
    ∑ v, curvature r v = 2 := by
  classical
  have hand : ∑ v, (Nat.card (G.neighborSet v) : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges :
      ∑ v, Nat.card (G.neighborSet v) = 2 * Nat.card G.edgeSet)
  have euler : (n : ℚ) + Nat.card (Quot (faceSuccessor r).SameCycle) =
      Nat.card G.edgeSet + (2 : ℚ) := by exact_mod_cast h
  simp only [curvature, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_fiberwise, sum_face_contributions, hand]
  linarith

section
variable {α : Type*} [Fintype α]
open Classical
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H4.R1.H3.lean (via LTS Wiki)
lemma exists_pos_pow_eq_of_sameCycle {π : Equiv.Perm α} {a b : α}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨z, rfl⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let m : ℕ := Int.toNat (z % (orderOf π : ℤ) + (orderOf π : ℤ))
  have hm_pos : 0 < m := by
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    dsimp only [m]; omega
  refine ⟨m, hm_pos, ?_⟩
  have hcast : (m : ℤ) = z % (orderOf π : ℤ) + (orderOf π : ℤ) := by
    dsimp only [m]
    have h0 : 0 ≤ z % (orderOf π : ℤ) := Int.emod_nonneg z (by omega)
    omega
  rw [← zpow_natCast, hcast, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one]
  have hdiv : z = (orderOf π : ℤ) * (z / (orderOf π : ℤ)) + z % (orderOf π : ℤ) :=
    (Int.mul_ediv_add_emod z (orderOf π : ℤ)).symm
  conv_rhs => rw [hdiv]
  rw [zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

lemma sameCycle_iff_exists_nat_pow {π : Equiv.Perm α} {a b : α} :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq_of_sameCycle h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩

noncomputable def orbSize (π : Equiv.Perm α) (a : α) : ℕ :=
  Nat.card {x : α // π.SameCycle a x}

lemma pow_orbSize_eq_self (π : Equiv.Perm α) (a : α) :
    (π ^ orbSize π a) a = a ∧
      ∀ i j, i < orbSize π a → j < orbSize π a → (π ^ i) a = (π ^ j) a → i = j := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = a :=
    exists_pos_pow_eq_of_sameCycle (Equiv.Perm.SameCycle.refl π a)
  let m := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_eq : (π ^ m) a = a := (Nat.find_spec hex).2
  have hm_min : ∀ k, 0 < k → k < m → (π ^ k) a ≠ a :=
    fun k h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % m)) a := by
    intro n
    have hdiv : n = n % m + m * (n / m) := by
      have := Nat.div_add_mod n m
      omega
    have hmul : ∀ q : ℕ, (π ^ (m * q)) a = a := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul (n / m)]
  have hinj : ∀ i j, i < m → j < m → (π ^ i) a = (π ^ j) a → i = j := by
    intro i j hi hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
    have hdiff : (π ^ (j - i)) a = a := by
      apply (π ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (by omega), hij]
    exact hm_min (j - i) (by omega) (by omega) hdiff
  let e : Fin m ≃ {x : α // π.SameCycle a x} :=
    { toFun := fun i => ⟨(π ^ i.val) a, sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩⟩
      invFun := fun x =>
        let h := sameCycle_iff_exists_nat_pow.mp x.2
        ⟨(Classical.choose h) % m, Nat.mod_lt _ hm_pos⟩
      left_inv := by
        intro i
        ext
        dsimp only
        have hex_i : ∃ k : ℕ, (π ^ k) a = (π ^ i.val) a :=
          sameCycle_iff_exists_nat_pow.mp (sameCycle_iff_exists_nat_pow.mpr ⟨i.val, rfl⟩)
        have hk : (π ^ Classical.choose hex_i) a = (π ^ i.val) a := Classical.choose_spec hex_i
        rw [hpow_mod] at hk
        exact hinj (Classical.choose hex_i % m) i.val (Nat.mod_lt _ hm_pos) i.isLt hk
      right_inv := by
        rintro ⟨x, hx⟩
        ext
        dsimp only
        rw [← hpow_mod]
        exact Classical.choose_spec (sameCycle_iff_exists_nat_pow.mp hx) }
  have hcard : orbSize π a = m := by
    unfold orbSize
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard]
  exact ⟨hm_eq, hinj⟩

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H1.lean (via LTS Wiki)
variable {n : ℕ} {G : SimpleGraph (Fin n)}

def dartsAt (G : SimpleGraph (Fin n)) (v : Fin n) :
    {d : G.Dart // d.fst = v} ≃ G.neighborSet v where
  toFun := fun ⟨d, hd⟩ => ⟨d.snd, by change G.Adj v _; rw [← hd]; exact d.adj⟩
  invFun w := ⟨⟨(v,w.val),w.property⟩, rfl⟩
  left_inv := by
    rintro ⟨d, hd⟩
    apply Subtype.ext
    apply SimpleGraph.Dart.ext
    exact Prod.ext hd.symm rfl
  right_inv := fun _ => rfl

structure Map (G : SimpleGraph (Fin n)) where
  hp : IsPCC G
  r : Equiv.Perm G.Dart
  hr : ∀ d e, r.SameCycle d e ↔ d.fst = e.fst
  he : n + Nat.card (Quot (faceSuccessor r).SameCycle) = Nat.card G.edgeSet + 2
  hf : ∀ d, 3 ≤ faceSize r d
  hk : ∀ v, 0 < curvature r v

namespace Map
variable (M : Map G)

def p := faceSuccessor M.r
noncomputable def f := faceSize M.r
noncomputable def k := curvature M.r
noncomputable def deg (_M : Map G) (v : Fin n) := Nat.card (G.neighborSet v)

lemma dmin (v : Fin n) : 3 ≤ M.deg v := M.hp.2.1 v
lemma kpos (v : Fin n) : 0 < M.k v := M.hk v
lemma gb : ∑ v, M.k v = 2 := gaussBonnet G M.r M.he
lemma fmin (d : G.Dart) : 3 ≤ M.f d := M.hf d
lemma rfst (d : G.Dart) : (M.r d).fst = d.fst :=
  (M.hr _ _).mp (Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl M.r d))
lemma pfst (d : G.Dart) : (M.p d).fst = d.snd := M.rfst d.symm
lemma fp (d : G.Dart) : M.f (M.p d) = M.f d := by
  have h := Equiv.Perm.SameCycle.apply_left (Equiv.Perm.SameCycle.refl M.p d)
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ =>
    ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩) :
    {e // M.p.SameCycle (M.p d) e} ≃ {e // M.p.SameCycle d e})

lemma pper (d : G.Dart) : (M.p ^ M.f d) d = d := by
  classical
  exact (pow_orbSize_eq_self M.p d).1
lemma pinj (d : G.Dart) {i j : ℕ} (hi : i < M.f d) (hj : j < M.f d)
    (h : (M.p ^ i) d = (M.p ^ j) d) : i = j := by
  classical
  exact (pow_orbSize_eq_self M.p d).2 i j hi hj h

lemma deg_eq (d : G.Dart) [DecidableRel G.Adj] : M.deg d.fst = orbSize M.r d :=
  Nat.card_congr ((dartsAt G d.fst).symm.trans
    (Equiv.subtypeEquivRight (fun e => eq_comm.trans (M.hr d e).symm)))

lemma rper (d : G.Dart) : (M.r ^ M.deg d.fst) d = d := by
  classical
  rw [M.deg_eq]
  exact (pow_orbSize_eq_self M.r d).1

lemma rinj (d : G.Dart) {i j : ℕ} (hi : i < M.deg d.fst) (hj : j < M.deg d.fst)
    (h : (M.r ^ i) d = (M.r ^ j) d) : i = j := by
  classical
  rw [M.deg_eq] at hi hj
  exact (pow_orbSize_eq_self M.r d).2 i j hi hj h

lemma atVertex (M : Map G) (v : Fin n) : ∃ d : G.Dart, d.fst = v := by
  have h : 0 < Nat.card (G.neighborSet v) := lt_of_lt_of_le (by decide : 0 < 3) (M.dmin v)
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨((dartsAt G v).symm x).val, ((dartsAt G v).symm x).property⟩

lemma rpowfst (d : G.Dart) (i : ℕ) : ((M.r ^ i) d).fst = d.fst :=
  (M.hr d _).mp (by exact ⟨(i : ℤ), by rw [zpow_natCast]⟩) |>.symm

lemma rot {d e : G.Dart} (h : d.fst = e.fst) :
    ∃ i : ℕ, i < M.deg d.fst ∧ (M.r ^ i) d = e := by
  classical
  obtain ⟨i, rfl⟩ := sameCycle_iff_exists_nat_pow.mp ((M.hr d e).mpr h)
  refine ⟨i % M.deg d.fst, Nat.mod_lt _ (by have := M.dmin d.fst; omega), ?_⟩
  have hh (q : ℕ) : (M.r ^ (M.deg d.fst * q)) d = d := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, M.rper, ih]
  conv_rhs => rw [← Nat.mod_add_div i (M.deg d.fst), pow_add, Equiv.Perm.mul_apply, hh]

lemma sumAt [DecidableRel G.Adj] (u : G.Dart → ℚ) (d : G.Dart) :
    ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.fst = d.fst), u e =
      ∑ i ∈ Finset.range (M.deg d.fst), u ((M.r ^ i) d) := by
  symm
  refine Finset.sum_bij (fun i _ => (M.r ^ i) d) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.rpowfst d i⟩
  · exact fun _ hi _ hj => M.rinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro e he
    obtain ⟨i, hi, h⟩ := M.rot (Finset.mem_filter.mp he).2.symm
    exact ⟨i, Finset.mem_range.mpr hi, h⟩

lemma kform (d : G.Dart) :
    M.k d.fst = 1 - (M.deg d.fst : ℚ) / 2 +
      ∑ i ∈ Finset.range (M.deg d.fst), (M.f ((M.r ^ i) d) : ℚ)⁻¹ := by
  classical
  rw [← M.sumAt (fun e => (M.f e : ℚ)⁻¹)]
  rfl

lemma dmax (v : Fin n) : M.deg v ≤ 5 := by
  obtain ⟨d, rfl⟩ := M.atVertex v
  have hk := M.kpos d.fst
  rw [M.kform] at hk
  have h : ∑ i ∈ Finset.range (M.deg d.fst), (M.f ((M.r ^ i) d) : ℚ)⁻¹ ≤
      ∑ _i ∈ Finset.range (M.deg d.fst), (3 : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro i _
    apply (inv_anti₀ (by norm_num : (0 : ℚ) < 3))
    exact_mod_cast M.fmin _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have hh : (M.deg d.fst : ℚ) < 6 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

lemma sumrot [DecidableRel G.Adj] (u : G.Dart → ℚ) (w : Fin n → ℚ)
    (h : ∀ d : G.Dart, w d.fst ≤ ∑ i ∈ Finset.range (M.deg d.fst), u ((M.r ^ i) d)) :
    ∑ v, w v ≤ ∑ d, u d := by
  rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
  apply Finset.sum_le_sum
  intro v _
  obtain ⟨d,rfl⟩ := M.atVertex v
  rw [M.sumAt]
  exact h d
end Map

namespace Map

variable {n : ℕ} {G : SimpleGraph (Fin n)} (M : Map G)

-- If two large face boundaries are joined in the pattern below, the
-- local restrictions propagate around both boundaries. Connectedness then
-- forces the whole graph to be a prism or an antiprism.
section Rings

variable {m : ℕ}

def strand (A B : Fin m → Fin n) (u : Fin m × Fin 2) : Fin n :=
  if u.2 = 0 then A u.1 else B u.1

def slot (u : Fin m × Fin 2) : Fin (2 * m) :=
  ⟨2 * u.1.val + u.2.val, by omega⟩

lemma slotBij : Function.Bijective (slot (m := m)) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : 2 * i.val + a.val = 2 * j.val + b.val := congrArg Fin.val h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro i
    refine ⟨(⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩), Fin.ext ?_⟩
    dsimp [slot]
    omega

lemma diffFin {l : ℕ} (i j : Fin l) :
    ((i - j).val : ℤ) = i.val - (j.val : ℤ) + if j.val ≤ i.val then 0 else (l : ℤ) := by
  have h := Fin.intCast_val_sub_eq_sub_add_ite i j
  change ((i - j).val : ℤ) = i.val - (j.val : ℤ) + if j ≤ i then 0 else (l : ℤ)
  split_ifs at h ⊢ <;> omega

variable [NeZero m]

lemma stepFin (hm : 3 ≤ m) (i j : Fin m) :
    j = i + 1 ↔ (j - i).val = 1 := by
  rw [← sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]

lemma prevFin (hm : 3 ≤ m) (i j : Fin m) :
    j = i - 1 ↔ (i - j).val = 1 := by
  rw [eq_sub_iff_add_eq, eq_comm, stepFin hm]

lemma slotSame (hm : 3 ≤ m) (i j : Fin m) (a : Fin 2) :
    (antiprismGraph m).Adj (slot (i,a)) (slot (j,a)) ↔ j = i + 1 ∨ j = i - 1 := by
  rw [antiprismGraph, SimpleGraph.fromRel_adj, stepFin hm, prevFin hm,
    ne_eq, slotBij.1.eq_iff]
  simp only [Prod.mk.injEq, and_true]
  have h := diffFin (slot (i,a)) (slot (j,a))
  have h' := diffFin (slot (j,a)) (slot (i,a))
  have e := diffFin i j
  have e' := diffFin j i
  simp only [slot] at h h' ⊢
  split_ifs at h h' e e' <;> omega

lemma slotAcross (hm : 3 ≤ m) (i j : Fin m) :
    (antiprismGraph m).Adj (slot (i,0)) (slot (j,1)) ↔ j = i ∨ j = i - 1 := by
  rw [antiprismGraph, SimpleGraph.fromRel_adj, prevFin hm, ne_eq, slotBij.1.eq_iff]
  simp only [Prod.mk.injEq, zero_ne_one, and_false, not_false_eq_true, true_and]
  have h := diffFin (slot (i,0)) (slot (j,1))
  have h' := diffFin (slot (j,1)) (slot (i,0))
  have e := diffFin i j
  simp only [slot, Fin.val_zero, Fin.val_one] at h h' ⊢
  split_ifs at h h' e <;> omega

lemma ringsAbsurd (hp : IsPCC G) (hm : 3 ≤ m) (t : ℕ) (A B : Fin m → Fin n)
    (ha : Function.Injective A) (hb : Function.Injective B) (hx : ∀ i j, A i ≠ B j)
    (h0 : ∀ i u, G.Adj (A i) u ↔ u = A (i + 1) ∨ u = A (i - 1) ∨
      u = B i ∨ (t = 3 ∧ u = B (i - 1)))
    (h1 : ∀ i u, G.Adj (B i) u ↔ u = B (i - 1) ∨ u = B (i + 1) ∨
      u = A i ∨ (t = 3 ∧ u = A (i + 1))) : False := by
  have hy : ∀ i j, B i ≠ A j := fun i j => (hx j i).symm
  have cov : ∀ v, (∃ i, A i = v) ∨ (∃ i, B i = v) := by
    intro v
    have w := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hp.1.preconnected (A 0) v)
    induction w with
    | refl => exact Or.inl ⟨0,rfl⟩
    | tail _ hh ih =>
      rcases ih with ⟨i,rfl⟩ | ⟨i,rfl⟩
      · rcases (h0 i _).1 hh with rfl | rfl | rfl | ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
      · rcases (h1 i _).1 hh with rfl | rfl | rfl | ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inr ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
        · exact Or.inl ⟨_,rfl⟩
  have bij : Function.Bijective (strand A B) := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩
      fin_cases a <;> fin_cases b <;> simp [strand, hx, hy, ha.eq_iff, hb.eq_iff]
    · intro v
      rcases cov v with ⟨i,h⟩ | ⟨i,h⟩
      · exact ⟨(i,0),h⟩
      · exact ⟨(i,1),h⟩
  let e := Equiv.ofBijective (strand A B) bij
  by_cases ht : t = 3
  · have adj : ∀ i j : Fin m × Fin 2,
        G.Adj (e i) (e j) ↔ (antiprismGraph m).Adj (slot i) (slot j) := by
      rintro ⟨i,a⟩ ⟨j,b⟩
      have ba : (antiprismGraph m).Adj (slot (i,1)) (slot (j,0)) ↔ i = j ∨ i = j - 1 := by
        rw [SimpleGraph.adj_comm, slotAcross hm]
      fin_cases a <;> fin_cases b
      · change G.Adj (A i) (A j) ↔ (antiprismGraph m).Adj (slot (i,0)) (slot (j,0))
        simp [h0, slotSame hm, ha.eq_iff, hx]
      · change G.Adj (A i) (B j) ↔ (antiprismGraph m).Adj (slot (i,0)) (slot (j,1))
        simp [h0, slotAcross hm, hb.eq_iff, hy, ht]
      · change G.Adj (B i) (A j) ↔ (antiprismGraph m).Adj (slot (i,1)) (slot (j,0))
        simp only [ba, h1, hx, ha.eq_iff, ht, true_and, false_or, eq_sub_iff_add_eq]
        grind
      · change G.Adj (B i) (B j) ↔ (antiprismGraph m).Adj (slot (i,1)) (slot (j,1))
        simp [h1, slotSame hm, hb.eq_iff, hy, or_comm]
    apply (hp.2.2.1 m hm).2
    refine ⟨⟨e.symm.trans (Equiv.ofBijective slot slotBij), ?_⟩⟩
    intro u v
    change (antiprismGraph m).Adj (slot (e.symm u)) (slot (e.symm v)) ↔ G.Adj u v
    rw [← adj, e.apply_symm_apply, e.apply_symm_apply]
  · apply (hp.2.2.1 m hm).1
    refine ⟨SimpleGraph.Iso.symm (G := (SimpleGraph.cycleGraph m).boxProd
      (⊤ : SimpleGraph (Fin 2))) (G' := G) ⟨e,?_⟩⟩
    rintro ⟨i,a⟩ ⟨j,b⟩
    rw [SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_adj', SimpleGraph.top_adj]
    fin_cases a <;> fin_cases b <;>
      simp [e, Equiv.ofBijective_apply, strand, h0, h1, hx, hy, ht, ha.eq_iff, hb.eq_iff,
        stepFin hm, prevFin hm, or_comm, eq_comm]

end Rings

lemma sideUp {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : (a : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ := by
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hb) (by exact_mod_cast h)

lemma trimTriple {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : 1/2 < (42 : ℚ)⁻¹ + (a : ℚ)⁻¹ + (b : ℚ)⁻¹) :
    (a = 3 ∧ b ≤ 6) ∨ (a = 4 ∧ b = 4) ∨ (a ≤ 6 ∧ b = 3) := by
  have l : a ≤ 6 := by
    by_contra! l
    linarith [sideUp (by decide) (show 7 ≤ a by omega), sideUp (by decide) hb]
  have r : b ≤ 6 := by
    by_contra! r
    linarith [sideUp (by decide) (show 7 ≤ b by omega), sideUp (by decide) ha]
  by_cases h1 : a = 3
  · exact Or.inl ⟨h1,r⟩
  by_cases h2 : b = 3
  · exact Or.inr (Or.inr ⟨l,h2⟩)
  have h3 : a ≤ 4 := by
    by_contra! h3
    linarith [sideUp (by decide) (show 5 ≤ a by omega), sideUp (by decide) (show 4 ≤ b by omega)]
  have h4 : b ≤ 4 := by
    by_contra! h4
    linarith [sideUp (by decide) (show 5 ≤ b by omega), sideUp (by decide) (show 4 ≤ a by omega)]
  omega

lemma rim3 {d : G.Dart} (hd : M.deg d.fst = 3) :
    M.r (M.r (M.r d)) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

lemma rim4 {d : G.Dart} (hd : M.deg d.fst = 4) :
    M.r (M.r (M.r (M.r d))) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

lemma rim5 {d : G.Dart} (hd : M.deg d.fst = 5) :
    M.r (M.r (M.r (M.r (M.r d)))) = d := by
  have h := M.rper d
  rw [hd] at h
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

def Huge (d : G.Dart) : Prop := 42 ≤ M.f d

lemma hugeCases {d : G.Dart} (hd : M.Huge d) :
    (M.deg d.fst = 3 ∧
     ((M.f (M.r d) = 3 ∧ M.f (M.r (M.r d)) ≤ 6) ∨
      (M.f (M.r d) = 4 ∧ M.f (M.r (M.r d)) = 4) ∨
      (M.f (M.r d) ≤ 6 ∧ M.f (M.r (M.r d)) = 3))) ∨
    (M.deg d.fst = 4 ∧ M.f (M.r d) = 3 ∧ M.f (M.r (M.r d)) = 3 ∧
      M.f (M.r (M.r (M.r d))) = 3) := by
  have k := M.kpos d.fst
  rw [M.kform d] at k
  have l := M.dmin d.fst
  have u := M.dmax d.fst
  have a := M.fmin (M.r d)
  have b := M.fmin (M.r (M.r d))
  have c := M.fmin (M.r (M.r (M.r d)))
  have p := sideUp (by decide) (show 42 ≤ M.f d from hd)
  have pa := sideUp (by decide) a
  have pb := sideUp (by decide) b
  have pc := sideUp (by decide) c
  rcases (show M.deg d.fst = 3 ∨ M.deg d.fst = 4 ∨ M.deg d.fst = 5 by omega) with h|h|h <;>
    simp [h, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply] at k
  · exact Or.inl ⟨h, trimTriple a b (by linarith)⟩
  · refine Or.inr ⟨h, ?_, ?_, ?_⟩
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r d) by omega)]
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r (M.r d)) by omega)]
    · by_contra ne
      linarith [sideUp (by decide) (show 4 ≤ M.f (M.r (M.r (M.r d))) by omega)]
  · exfalso
    linarith [sideUp (by decide) (M.fmin (M.r (M.r (M.r (M.r d)))))]

lemma hugeUnique {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (h : x.fst = y.fst) : x = y := by
  obtain ⟨i,hi,rfl⟩ := M.rot h
  unfold Huge at hy
  rcases M.hugeCases hx with ⟨e,w⟩ | ⟨e,a,b,c⟩ <;> rw [e] at hi <;>
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at hy ⊢ <;> omega

lemma hugeP {d : G.Dart} (h : M.Huge d) : M.Huge (M.p d) := by
  unfold Huge
  rw [M.fp]
  exact h

lemma bigBack (d : G.Dart) : M.p.symm d = (M.r.symm d).symm := by
  apply M.p.injective
  rw [Equiv.apply_symm_apply]
  change d = M.r ((M.r.symm d).symm.symm)
  simp

lemma hugeBack {d : G.Dart} (h : M.Huge d) : M.Huge (M.p.symm d) := by
  unfold Huge
  rw [← M.fp, Equiv.apply_symm_apply]
  exact h

lemma bigSide (d : G.Dart) : M.f d.symm = M.f (M.r d) := by
  rw [← M.fp]
  change M.f (M.r d.symm.symm) = _
  rw [SimpleGraph.Dart.symm_symm]

lemma bigNo2 {d : G.Dart} (hd : M.Huge d) : ¬ M.Huge (M.r.symm (M.r.symm d)) := by
  intro he
  have h : M.r.symm (M.r.symm d) = d := by
    apply M.hugeUnique he hd
    have e (a : G.Dart) : (M.r.symm a).fst = a.fst := by
      simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm a)).symm
    rw [e, e]
  have t : (M.r ^ (2:ℕ)) d = (M.r ^ (0:ℕ)) d := by
    have q := congrArg (fun a => M.r (M.r a)) h
    simpa [pow_two, Equiv.Perm.mul_apply] using q.symm
  have q := M.rinj d (i := 2) (j := 0) (M.dmin _) (by have := M.dmin d.fst; omega) t
  omega

lemma bigTri {d : G.Dart} (h : M.f d = 3) : M.p (M.p (M.p d)) = d := by
  have t := M.pper d
  rw [h] at t
  simpa [pow_succ', Equiv.Perm.mul_apply] using t

lemma bigQuad {d : G.Dart} (h : M.f d = 4) : M.p (M.p (M.p (M.p d))) = d := by
  have t := M.pper d
  rw [h] at t
  simpa [pow_succ', Equiv.Perm.mul_apply] using t

lemma bigPd (d : G.Dart) : M.p d.symm = M.r d := by
  change M.r d.symm.symm = _
  rw [SimpleGraph.Dart.symm_symm]

lemma bigRev (d : G.Dart) : M.r.symm (M.p d) = d.symm :=
  M.r.symm_apply_apply d.symm

lemma bigThin {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (ht : M.f (M.r x) = 3) (he : (M.r x).symm = M.r.symm (M.r.symm y)) : False := by
  have t := M.bigTri (d := x.symm) ((M.bigSide x).trans ht)
  rw [M.bigPd] at t
  have w : M.p (M.r x) = M.r.symm y := by
    change M.r ((M.r x).symm) = _
    rw [he, Equiv.apply_symm_apply]
  rw [w, ← M.bigRev x] at t
  have u := congrArg M.r.symm t
  change M.r.symm (M.p (M.r.symm y)) = M.r.symm (M.r.symm (M.p x)) at u
  rw [M.bigRev, ← M.bigBack] at u
  exact M.bigNo2 (M.hugeP hx) (u ▸ M.hugeBack hy)

lemma revBig {x y : G.Dart} (e : x.symm = y) : y.symm = x := by
  rw [← e, SimpleGraph.Dart.symm_symm]

lemma rev2Big {x : G.Dart} (h : M.deg x.fst = 3) :
    M.r.symm (M.r.symm x) = M.r x := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply]
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim3 h]

lemma rev3Big {x : G.Dart} (h : M.deg x.fst = 4) :
    M.r.symm (M.r.symm x) = M.r (M.r x) := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply]
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim4 h]

lemma revOneBig {x : G.Dart} (h : M.deg x.fst = 3) :
    M.r.symm x = M.r (M.r x) := by
  apply M.r.injective
  rw [Equiv.apply_symm_apply, M.rim3 h]

lemma bigTurn (y : G.Dart) : M.p (M.r.symm y) = M.r (M.p.symm y) := by
  rw [M.bigBack]
  rfl

lemma backTri {y : G.Dart} (h : M.f (M.r.symm y) = 3) :
    (M.r (M.p.symm y)).symm = M.r.symm ((M.r.symm (M.r.symm y)).symm) := by
  have e := M.bigTri h
  rw [M.bigTurn] at e
  have q := congrArg M.r.symm e
  rw [M.bigRev] at q
  have t := congrArg M.r.symm (revBig q)
  rw [M.bigRev] at t
  exact t.symm

def Weld (x y : G.Dart) : Prop :=
  M.Huge x ∧ M.Huge y ∧ (M.r x).symm = M.r y

lemma weldSwap {x y : G.Dart} (h : M.Weld x y) : M.Weld y x :=
  ⟨h.2.1, h.1, revBig h.2.2⟩

lemma weldType {x y : G.Dart} (h : M.Weld x y) :
    (M.deg x.fst = 4 ∧ M.deg y.fst = 4 ∧ M.f (M.r x) = 3 ∧ M.f (M.r y) = 3) ∨
    (M.deg x.fst = 3 ∧ M.deg y.fst = 3 ∧ M.f (M.r x) = 4 ∧ M.f (M.r y) = 4) := by
  have q : M.f (M.r (M.r x)) = M.f (M.r y) := (M.bigSide (M.r x)).symm.trans
    (congrArg M.f h.2.2)
  have q' : M.f (M.r (M.r y)) = M.f (M.r x) := (M.bigSide (M.r y)).symm.trans
    (congrArg M.f (revBig h.2.2))
  have u : M.deg y.fst ≠ 3 ∨ M.f (M.r x) ≠ 3 := by
    by_contra! a
    exact M.bigThin h.1 h.2.1 a.2 (h.2.2.trans (M.rev2Big a.1).symm)
  have v : M.deg x.fst ≠ 3 ∨ M.f (M.r y) ≠ 3 := by
    by_contra! a
    exact M.bigThin h.2.1 h.1 a.2 ((revBig h.2.2).trans (M.rev2Big a.1).symm)
  have a := M.hugeCases h.1
  have b := M.hugeCases h.2.1
  omega

lemma weldEdge {x y : G.Dart} (h : M.Weld x y) (p : M.f (M.r x) = 3) :
    (M.r (M.r y)).symm = M.r.symm (M.r.symm (M.p x)) := by
  have e := M.bigTri (d := x.symm) ((M.bigSide x).trans p)
  rw [M.bigPd] at e
  have t : M.p (M.r x) = M.r (M.r y) := congrArg M.r h.2.2
  rw [t] at e
  rw [M.bigRev, ← e, M.bigRev]

lemma weldProp {x y : G.Dart} (h : M.Weld x y) :
    M.Weld (M.p x) (M.p.symm y) ∧ M.f (M.r (M.p x)) = M.f (M.r x) := by
  have u := M.hugeP h.1
  have v := M.hugeBack h.2.1
  rcases M.weldType h with ⟨_,dy,t,_⟩ | ⟨_,dy,t,_⟩
  · have e := M.weldEdge h t
    have b := M.hugeCases h.2.1
    have z := M.hugeCases u
    have hy : M.f (M.r (M.r (M.r y))) = 3 := by omega
    have hx : M.f (M.r.symm (M.r.symm (M.p x))) = 3 := by
      rw [← e, M.bigSide, hy]
    have d : M.deg (M.p x).fst = 4 := by
      rcases z with ⟨d,_⟩|⟨d,_⟩
      · rw [M.rev2Big d] at hx e
        exact (M.bigThin u h.2.1 hx ((revBig e).trans (M.rev3Big dy).symm)).elim
      · exact d
    have f : M.f (M.r.symm y) = 3 := by
      have a := congrArg M.r (M.rev3Big dy)
      rw [Equiv.apply_symm_apply] at a
      rw [a,hy]
    have l := M.backTri f
    rw [M.rev3Big dy, e, M.rev3Big d, Equiv.symm_apply_apply] at l
    exact ⟨⟨u,v,revBig l⟩, by omega⟩
  · have e := M.bigQuad (d := x.symm) ((M.bigSide x).trans t)
    have w : M.p (M.r x) = M.r (M.r y) := congrArg M.r h.2.2
    rw [M.bigPd, w, ← M.revOneBig dy, M.bigTurn] at e
    have l : (M.r (M.p.symm y)).symm = M.r.symm (M.r.symm (M.p x)) := by
      rw [M.bigRev, ← e, M.bigRev]
    have q : M.f (M.r.symm (M.p x)) = 4 := by rw [M.bigRev, M.bigSide, t]
    have d : M.deg (M.p x).fst = 3 := by
      rcases M.hugeCases u with ⟨d,_⟩|⟨d,_,_,hh⟩
      · exact d
      · have a := congrArg M.r (M.rev3Big d)
        rw [Equiv.apply_symm_apply] at a
        rw [a,hh] at q
        omega
    rw [M.rev2Big d] at l
    have result : M.Weld (M.p x) (M.p.symm y) := ⟨u,v,revBig l⟩
    have z := M.weldType result
    exact ⟨result, by omega⟩

def joinRim (x : G.Dart) : G.Dart := M.r.symm ((M.r x).symm)

lemma joinEq {x y : G.Dart} (h : M.Weld x y) : M.joinRim x = y := by
  unfold joinRim
  rw [h.2.2, Equiv.symm_apply_apply]

lemma joinOnce {x y : G.Dart} (h : M.Weld x y) : (M.r x).snd = y.fst := by
  change (M.r x).symm.fst = _
  rw [h.2.2, M.rfst]

lemma joinDiag {x y : G.Dart} (h : M.Weld x y) (t : M.f (M.r x) = 3) :
    (M.r (M.r x)).snd = (M.p y).fst := by
  have q := M.weldType h
  have t' : M.f (M.r y) = 3 := by omega
  change (M.r (M.r x)).symm.fst = _
  have e (d : G.Dart) : (M.r.symm d).fst = d.fst := by
    simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm d)).symm
  rw [M.weldEdge (M.weldSwap h) t', e, e]

lemma joinNeighbors {x y : G.Dart} (h : M.Weld x y) (v : Fin n) :
    G.Adj x.fst v ↔ v = (M.p x).fst ∨ v = (M.p.symm x).fst ∨ v = y.fst ∨
      (M.f (M.r x) = 3 ∧ v = (M.p y).fst) := by
  have e : (M.p.symm x).fst = (M.r.symm x).snd := by rw [M.bigBack]; rfl
  rw [e, M.pfst, ← M.joinOnce h]
  constructor
  · intro a
    let d : G.Dart := ⟨(x.fst,v),a⟩
    obtain ⟨i,hi,q⟩ := M.rot (show x.fst = d.fst from rfl)
    have z : v = ((M.r ^ i) x).snd := by rw [q]
    rcases M.weldType h with ⟨dx,_,t,_⟩|⟨dx,_,_,_⟩
    · have u := congrArg M.r (M.rev3Big dx)
      rw [Equiv.apply_symm_apply] at u
      rw [u, ← M.joinDiag h t]
      rw [dx] at hi
      interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at z <;> grind
    · rw [M.revOneBig dx]
      rw [dx] at hi
      interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply] at z <;> grind
  · rintro (rfl|rfl|rfl|⟨t,rfl⟩)
    · exact x.adj
    · have a := (M.r.symm x).adj
      have w : (M.r.symm x).fst = x.fst := by
        simpa only [Equiv.apply_symm_apply] using (M.rfst (M.r.symm x)).symm
      rwa [w] at a
    · simpa only [M.rfst] using (M.r x).adj
    · rw [← M.joinDiag h t]
      simpa only [M.rfst] using (M.r (M.r x)).adj

lemma joinSep (j : ℕ) {x y : G.Dart} (h : M.Weld x y) :
    (M.p ^ j) x ≠ y := by
  match j with
  | 0 =>
    simp only [pow_zero, Equiv.Perm.one_apply]
    intro e
    exact (M.r x).symm_ne (h.2.2.trans (congrArg M.r e.symm))
  | 1 =>
    simp only [pow_one]
    intro e
    have a := M.joinOnce h
    rw [← e, M.pfst] at a
    have b : M.r x = x := SimpleGraph.Dart.ext _ _ (Prod.ext (M.rfst x) a)
    have d := M.dmin x.fst
    have u := M.rinj x (i := 1) (j := 0) (by omega) (by omega) (by simpa using b)
    omega
  | j + 2 =>
    intro e
    apply joinSep j (M.weldProp h).1
    apply M.p.injective
    rw [Equiv.apply_symm_apply, ← e]
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply]
termination_by j

lemma joinRow {x y : G.Dart} (h : M.Weld x y) (i : ℕ) :
    M.Weld ((M.p ^ i) x) (M.joinRim ((M.p ^ i) x)) ∧
      M.f (M.r ((M.p ^ i) x)) = M.f (M.r x) := by
  induction i with
  | zero => simpa [M.joinEq h] using h
  | succ i ih =>
    obtain ⟨q,r⟩ := M.weldProp ih.1
    rw [pow_succ', Equiv.Perm.mul_apply, M.joinEq q]
    exact ⟨q,r.trans ih.2⟩

lemma noWeld {x y : G.Dart} (h : M.Weld x y) : False := by
  let m := M.f x
  have hm : 3 ≤ m := M.fmin x
  let _ : NeZero m := ⟨by omega⟩
  let X (i : Fin m) := (M.p ^ i.val) x
  let Y (i : Fin m) := M.joinRim (X i)
  have w (i : Fin m) : M.Weld (X i) (Y i) := (M.joinRow h i.val).1
  have f (i : Fin m) : M.f (M.r (X i)) = M.f (M.r x) := (M.joinRow h i.val).2
  have g (i : Fin m) : M.f (M.r (Y i)) = M.f (M.r x) := by
    have q := M.weldType (w i)
    have a := f i
    omega
  have xs (i : Fin m) : M.p (X i) = X (i+1) := by
    dsimp only [X]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Fin.val_add_eq_ite, Fin.val_one',
      Nat.mod_eq_of_lt (show 1 < m by omega)]
    split
    · have e : i.val + 1 = m := by omega
      rw [e, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
      exact M.pper x
    · rfl
  have xb (i : Fin m) : M.p.symm (X i) = X (i-1) := by
    apply M.p.injective
    rw [Equiv.apply_symm_apply, xs, sub_add_cancel]
  have yb (i : Fin m) : M.p.symm (Y i) = Y (i+1) := by
    have a := M.joinEq (M.weldProp (w i)).1
    rw [xs] at a
    exact a.symm
  have ys (i : Fin m) : M.p (Y i) = Y (i-1) := by
    apply M.p.symm.injective
    rw [Equiv.symm_apply_apply, yb, sub_add_cancel]
  have xa : Function.Injective (fun i => (X i).fst) := by
    intro i j e
    exact Fin.ext (M.pinj x i.isLt j.isLt (M.hugeUnique (w i).1 (w j).1 e))
  have ya : Function.Injective (fun i => (Y i).fst) := by
    intro i j e
    have a := M.hugeUnique (w i).2.1 (w j).2.1 e
    apply xa
    change (X i).fst = (X j).fst
    rw [← M.joinEq (M.weldSwap (w i)), a, M.joinEq (M.weldSwap (w j))]
  have sep (i j : Fin m) : (X i).fst ≠ (Y j).fst := by
    intro e
    apply M.joinSep (i.val+m-j.val) (w j)
    have q : (M.p ^ (i.val+m-j.val)) (X j) = X i := by
      dsimp only [X]
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega),
        pow_add, Equiv.Perm.mul_apply]
      exact congrArg (M.p ^ i.val) (M.pper x)
    rw [q]
    exact M.hugeUnique (w i).1 (w j).2.1 e
  apply ringsAbsurd M.hp hm (M.f (M.r x)) (fun i => (X i).fst) (fun i => (Y i).fst) xa ya sep
  · intro i u
    simpa only [xs, xb, ys, f] using M.joinNeighbors (w i) u
  · intro i u
    simpa only [xs, yb, ys, g] using M.joinNeighbors (M.weldSwap (w i)) u

def OnRim (v : Fin n) : Prop := ∃ x : G.Dart, M.Huge x ∧ x.fst = v

lemma nearInner {d : G.Dart} (h : M.OnRim d.fst) (a : M.f d ≤ 6) (b : M.f d.symm ≤ 6) :
    ∃ x : G.Dart, M.Huge x ∧
      (d = M.r x ∨ (d = M.r (M.r x) ∧ M.deg x.fst = 4)) := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨x,hx,?_⟩
  obtain ⟨i,hi,rfl⟩ := M.rot e
  rw [M.bigSide] at b
  have s : 42 ≤ M.f x := hx
  rcases M.hugeCases hx with ⟨d3,_⟩|⟨d4,_⟩
  · rw [d3] at hi
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, M.rim3 d3] at a b ⊢ <;> omega
  · rw [d4] at hi
    interval_cases i <;> simp [pow_succ', Equiv.Perm.mul_apply, M.rim4 d4, d4] at a b ⊢ <;> omega

lemma innerClash {x y : G.Dart} (hx : M.Huge x) (hy : M.Huge y)
    (e : (M.r x).symm = M.r (M.r y)) (dy : M.deg y.fst = 4) : False := by
  have q := M.hugeCases hy
  have t : M.f (M.r x) = 3 := by
    rw [← revBig e, M.bigSide]
    omega
  exact M.bigThin hx hy t (e.trans (M.rev3Big dy).symm)

lemma noBoth {d : G.Dart} (h : M.OnRim d.fst) (h' : M.OnRim d.symm.fst)
    (a : M.f d ≤ 6) (b : M.f d.symm ≤ 6) : False := by
  obtain ⟨x,hx,e⟩ := M.nearInner h a b
  obtain ⟨y,hy,f⟩ := M.nearInner h' b (by rwa [SimpleGraph.Dart.symm_symm])
  rcases e with rfl|⟨rfl,dx⟩ <;> rcases f with f|⟨f,dy⟩
  · exact M.noWeld ⟨hx,hy,f⟩
  · exact M.innerClash hx hy f dy
  · exact M.innerClash hy hx (revBig f) dx
  · have q := M.hugeCases hx
    have a := congrArg M.r (M.rev3Big dx)
    rw [Equiv.apply_symm_apply] at a
    have t : M.f (M.r.symm x) = 3 := by rw [a]; omega
    have w := M.backTri t
    rw [M.rev3Big dx, f, Equiv.symm_apply_apply] at w
    exact M.noWeld ⟨M.hugeBack hx,hy,w⟩

-- Amounts a vertex away from the large faces can contribute along an edge
-- between an a-gon and a b-gon. The degree cases below bound their sum.
def dues (a b : ℕ) : ℚ :=
  if a = 3 ∧ b = 3 then 1/200
  else if (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ (a = 4 ∧ b = 4) then 1/100 else 0

lemma duesBounds (a b : ℕ) : 0 ≤ dues a b ∧ dues a b ≤ 1/100 := by
  unfold dues
  split_ifs <;> norm_num

lemma duesOnly {a b : ℕ} (h : dues a b ≠ 0) :
    (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 6) ∨ (a = 6 ∧ b = 3) ∨ (a = 4 ∧ b = 4) := by
  unfold dues at h
  split_ifs at h <;> tauto

lemma duesSym (a b : ℕ) : dues a b = dues b a := by
  unfold dues
  split_ifs <;> first | rfl | omega

lemma duesHigh {a : ℕ} (ha : 7 ≤ a) (b : ℕ) : dues a b = 0 ∧ dues b a = 0 := by
  constructor <;> by_contra h <;> have := duesOnly h <;> omega

lemma dues3 {a b c : ℕ} (h : dues a b ≠ 0) (hc : 3 ≤ c) (uc : c ≤ 41) :
    dues a b + dues b c + dues c a ≤
      1 - (3:ℚ)/2 + ((a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹) := by
  have p : 0 < c := by omega
  have q : dues a b + dues b c + dues c a ≤ 1/100 + 1/100 + 1/100 := by
    exact add_le_add (add_le_add (duesBounds _ _).2 (duesBounds _ _).2) (duesBounds _ _).2
  have r : (1/2:ℚ) ≤ (a:ℚ)⁻¹ + (b:ℚ)⁻¹ := by
    rcases duesOnly h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  by_cases u : 7 ≤ c
  · rw [(duesHigh u b).2, (duesHigh u a).1]
    linarith [(duesBounds a b).2, sideUp p uc]
  · linarith [sideUp p (show c ≤ 6 by omega)]

lemma dues4same {c d : ℕ} (hc : 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ 41)
    (k : (1/3:ℚ) < (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues 3 3 + dues 3 c + dues c d + dues d 3 ≤ (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1/3 := by
  have p : 0 < c := by omega
  have q : 0 < d := by omega
  have t := sideUp p hcd
  have z : c ≤ 5 := by
    by_contra! z
    linarith [sideUp (by decide) (show 6 ≤ c by omega)]
  have lo := sideUp q hd
  by_cases l : 7 ≤ d
  · rw [(duesHigh l c).2, (duesHigh l 3).1]
    interval_cases c
    · norm_num [dues]
      linarith
    · have u : d ≤ 11 := by
        by_contra! u
        linarith [sideUp (by decide) (show 12 ≤ d by omega)]
      norm_num [dues]
      linarith [sideUp q u]
    · have u : d ≤ 7 := by
        by_contra! u
        linarith [sideUp (by decide) (show 8 ≤ d by omega)]
      norm_num [dues]
      linarith [sideUp q u]
  · have w := sideUp q (show d ≤ 6 by omega)
    have s := sideUp p z
    have v : dues 3 3 = 1/200 := by norm_num [dues]
    have b : dues 3 c ≤ 1/200 := by
      interval_cases c <;> norm_num [dues]
    linarith [(duesBounds c d).2, (duesBounds d 3).2]

lemma dues4aux {a b c d : ℕ} (h : dues a b ≠ 0) (hc : 3 ≤ c) (hcd : c ≤ d) (hd : d ≤ 41)
    (k : (1:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1 := by
  by_cases e : a = 3 ∧ b = 3
  · obtain ⟨rfl,rfl⟩ := e
    linarith [dues4same hc hcd hd (by linarith)]
  have p : (a:ℚ)⁻¹ + (b:ℚ)⁻¹ = 1/2 := by
    rcases duesOnly h with w|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (e w).elim
    · norm_num
    · norm_num
    · norm_num
  have z : c = 3 := by
    by_contra ne
    linarith [sideUp (by decide) (show 4 ≤ c by omega), sideUp (by decide) (show 4 ≤ d by omega)]
  subst c
  have t : d ≤ 5 := by
    by_contra! t
    linarith [sideUp (by decide) (show 6 ≤ d by omega)]
  have l := (duesBounds a b).2
  have u := (duesBounds b 3).2
  by_cases g : d = 5
  · subst d
    have q : dues 3 5 = 0 := by norm_num [dues]
    have w : dues 5 a = 0 := by by_contra e'; have := duesOnly e'; omega
    linarith
  · linarith [(duesBounds 3 d).2,(duesBounds d a).2,
      sideUp (by omega : 0 < d) (show d ≤ 4 by omega)]

lemma dues4 {a b c d : ℕ} (h : dues a b ≠ 0)
    (hc : 3 ≤ c) (hd : 3 ≤ d) (uc : c ≤ 41) (ud : d ≤ 41)
    (k : (1:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ - 1 := by
  rcases le_total c d with p|p
  · exact dues4aux h hc p ud k
  · have r := dues4aux (a := b) (b := a) (by rwa [duesSym]) hd p uc (by linarith)
    rw [duesSym b a, duesSym a d, duesSym d c, duesSym c b] at r
    linarith

set_option maxHeartbeats 1500000 in
lemma dues5aux {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 3 ≤ d) (he : 3 ≤ e)
    (k : (3/2:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹) :
    dues a b ≤ 1/200 ∧
      (3/2:ℚ) + 1/30 ≤ (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹ := by
  have ua := sideUp (by decide) ha
  have ub := sideUp (by decide) hb
  have uc := sideUp (by decide) hc
  have ud := sideUp (by decide) hd
  have ue := sideUp (by decide) he
  have no {x : ℕ} (h : 3 ≤ x) :
      (x:ℚ)⁻¹ = 1/3 ∨ (x:ℚ)⁻¹ ≤ 1/4 := by
    rcases h.eq_or_lt with rfl|h'
    · left; norm_num
    · right; linarith [sideUp (by decide) (show 4 ≤ x by omega)]
  constructor
  · unfold dues
    split
    · exact le_rfl
    split
    · rename_i w
      rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> linarith
    · norm_num
  · have lo {x : ℕ} (h : 3 ≤ x) (hx : 1/6 < (x:ℚ)⁻¹) : 1/5 ≤ (x:ℚ)⁻¹ := by
      have p : x ≤ 5 := by
        by_contra! p
        linarith [sideUp (by decide) (show 6 ≤ x by omega)]
      linarith [sideUp (by omega : 0 < x) p]
    have la := lo ha (by linarith)
    have lb := lo hb (by linarith)
    have lc := lo hc (by linarith)
    have ld := lo hd (by linarith)
    have le := lo he (by linarith)
    rcases no ha with za|za <;> rcases no hb with zb|zb <;>
      rcases no hc with zc|zc <;> rcases no hd with zd|zd <;>
      first | linarith | rcases no he with ze|ze <;> linarith

lemma dues5 {a b c d e : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 3 ≤ d) (he : 3 ≤ e)
    (k : (3/2:ℚ) < (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹) :
    dues a b + dues b c + dues c d + dues d e + dues e a ≤
      (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + (c:ℚ)⁻¹ + (d:ℚ)⁻¹ + (e:ℚ)⁻¹ - 3/2 := by
  have q := dues5aux ha hb hc hd he k
  linarith [q.1,q.2,(dues5aux hb hc hd he ha (by linarith)).1,
    (dues5aux hc hd he ha hb (by linarith)).1,
    (dues5aux hd he ha hb hc (by linarith)).1,
    (dues5aux he ha hb hc hd (by linarith)).1]

noncomputable def toll (d : G.Dart) : ℚ := dues (M.f d) (M.f d.symm)
noncomputable def outward (d : G.Dart) : ℚ := by
  classical
  exact if M.OnRim d.fst then M.toll d else 0

noncomputable def levy (k : ℕ) : ℚ := if 42 ≤ k then (k : ℚ)⁻¹ + 1/100 else 0

lemma tollR (d : G.Dart) : M.toll d = dues (M.f d) (M.f (M.r d)) := by
  rw [toll, M.bigSide]

lemma bigOutward {d : G.Dart} (h : M.OnRim d.fst) :
    M.outward d = M.toll d ∧ M.outward d.symm = 0 := by
  classical
  unfold outward
  rw [if_pos h]
  refine ⟨rfl,?_⟩
  split
  · rename_i h'
    unfold toll
    by_contra e
    have q := duesOnly e
    rw [SimpleGraph.Dart.symm_symm] at q
    exact M.noBoth h h' (by omega) (by omega)
  · rfl

lemma smallOutward (d : G.Dart) : M.outward d.symm ≤ M.toll d := by
  classical
  unfold outward toll
  rw [SimpleGraph.Dart.symm_symm, duesSym (M.f d.symm)]
  split
  · exact le_rfl
  · exact (duesBounds _ _).1

lemma smallTollAux {x : G.Dart} (h : ¬ M.OnRim x.fst) (p : M.toll x ≠ 0) :
    (∑ i ∈ Finset.range (M.deg x.fst), M.toll ((M.r ^ i) x)) ≤ M.k x.fst := by
  have z : ∀ d : G.Dart, d.fst = x.fst → M.f d ≤ 41 := by
    intro d e
    by_contra! t
    exact h ⟨d,t,e⟩
  have c := z (M.r (M.r x)) (by rw [M.rfst,M.rfst])
  have d := z (M.r (M.r (M.r x))) (by rw [M.rfst,M.rfst,M.rfst])
  have k := M.kpos x.fst
  have a := M.dmin x.fst
  have b := M.dmax x.fst
  rw [M.kform] at k ⊢
  rw [M.tollR] at p
  rcases (show M.deg x.fst = 3 ∨ M.deg x.fst = 4 ∨ M.deg x.fst = 5 by omega)
    with t|t|t
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim3 t]
    linarith [dues3 p (M.fmin _) c]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim4 t] at k ⊢
    linarith [dues4 p (M.fmin _) (M.fmin _) c d (by linarith)]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim5 t] at k ⊢
    linarith [dues5 (M.fmin x) (M.fmin (M.r x)) (M.fmin (M.r (M.r x)))
      (M.fmin (M.r (M.r (M.r x)))) (M.fmin (M.r (M.r (M.r (M.r x))))) (by linarith)]

lemma smallToll [DecidableRel G.Adj] (v : Fin n) (h : ¬ M.OnRim v) :
    ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.toll d ≤ M.k v := by
  by_cases a : ∀ x : G.Dart, x.fst = v → M.toll x = 0
  · rw [Finset.sum_eq_zero (fun d hd => a d (Finset.mem_filter.mp hd).2)]
    exact (M.kpos v).le
  · push Not at a
    obtain ⟨x,rfl,p⟩ := a
    rw [M.sumAt]
    exact M.smallTollAux h p

lemma levyLow {a : ℕ} (h : a ≤ 6) : levy a = 0 := if_neg (by omega)

lemma levyD3 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : (a = 3 ∧ b ≤ 6) ∨ (a = 4 ∧ b = 4) ∨ (a ≤ 6 ∧ b = 3)) :
    (1/100:ℚ) ≤ 1 - 3/2 + (a:ℚ)⁻¹ + (b:ℚ)⁻¹ + dues a b := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,rfl⟩ | ⟨h,rfl⟩
  · interval_cases b <;> norm_num [dues]
  · norm_num [dues]
  · interval_cases a <;> norm_num [dues]

lemma largeTollAux {x : G.Dart} (h : M.Huge x) :
    (∑ i ∈ Finset.range (M.deg x.fst), levy (M.f ((M.r ^ i) x))) ≤ M.k x.fst +
      ∑ i ∈ Finset.range (M.deg x.fst), M.toll ((M.r ^ i) x) := by
  have u : 42 ≤ M.f x := h
  have l : 7 ≤ M.f x := by omega
  have e : levy (M.f x) = (M.f x:ℚ)⁻¹ + 1/100 := if_pos u
  rw [M.kform]
  rcases M.hugeCases h with ⟨t,p⟩ | ⟨t,a,b,c⟩
  · have a : M.f (M.r x) ≤ 6 := by omega
    have b : M.f (M.r (M.r x)) ≤ 6 := by omega
    simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim3 t,
      e, levyLow a, levyLow b, (duesHigh l _).1, (duesHigh l _).2]
    linarith [levyD3 (M.fmin _) (M.fmin _) p]
  · simp [t, Finset.sum_range_succ, pow_succ', Equiv.Perm.mul_apply, M.tollR, M.rim4 t,
      a,b,c,e, levyLow (show 3 ≤ 6 by decide), (duesHigh l _).1, (duesHigh l _).2]
    norm_num [dues]
    linarith

lemma levyLocal [DecidableRel G.Adj] (v : Fin n) :
    (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), levy (M.f d)) +
      (∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.outward d.symm) ≤
    M.k v + ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v), M.outward d := by
  by_cases h : M.OnRim v
  · have e (d : G.Dart) (hd : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)) :
        M.outward d = M.toll d ∧ M.outward d.symm = 0 :=
      M.bigOutward (by rwa [(Finset.mem_filter.mp hd).2])
    rw [Finset.sum_eq_zero (fun d hd => (e d hd).2), add_zero,
      Finset.sum_congr rfl (fun d hd => (e d hd).1)]
    obtain ⟨x,p,rfl⟩ := h
    rw [M.sumAt (fun d => levy (M.f d)), M.sumAt M.toll]
    exact M.largeTollAux p
  · have e (d : G.Dart) (hd : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst = v)) :
        levy (M.f d) = 0 ∧ M.outward d = 0 := by
      have a := (Finset.mem_filter.mp hd).2
      exact ⟨if_neg (fun u => h ⟨d,u,a⟩), if_neg (by rwa [a])⟩
    rw [Finset.sum_eq_zero (fun d hd => (e d hd).1), zero_add,
      Finset.sum_eq_zero (fun d hd => (e d hd).2), add_zero]
    exact (Finset.sum_le_sum (fun d _ => M.smallOutward d)).trans (M.smallToll v h)

lemma levySum [DecidableRel G.Adj] : ∑ d, levy (M.f d) ≤ 2 := by
  let flip : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_involutive,
      SimpleGraph.Dart.symm_involutive⟩
  have e : (∑ d : G.Dart, M.outward d.symm) = ∑ d, M.outward d := Equiv.sum_comp flip M.outward
  have q := Finset.sum_le_sum (s := Finset.univ) (fun v _ => M.levyLocal v)
  simp only [Finset.sum_add_distrib, Finset.sum_fiberwise, M.gb, e] at q
  linarith

lemma levyFace [DecidableRel G.Adj] (d : G.Dart) :
    (M.f d : ℚ) * levy (M.f d) ≤ 2 := by
  have nn (e : G.Dart) : 0 ≤ levy (M.f e) := by unfold levy; split <;> positivity
  let s := Finset.range (M.f d)
  let L (i : ℕ) := (M.p ^ i) d
  have inj : Set.InjOn L s := by
    intro i hi j hj e
    exact M.pinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  have f (i : ℕ) : M.f (L i) = M.f d := by
    unfold L
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.fp, ih]
  have e := (Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => levy (M.f x)) (Finset.subset_univ (s.image L)) (fun x _ _ => nn x)).trans M.levySum
  rw [Finset.sum_image inj] at e
  simpa only [f, Finset.sum_const, s, Finset.card_range, nsmul_eq_mul] using e

end Map

lemma noBig {n : ℕ} {G : SimpleGraph (Fin n)} (M : Map G) (d : G.Dart) : M.f d ≤ 104 := by
  classical
  by_contra! h
  have e := M.levyFace d
  rw [Map.levy, if_pos (show 42 ≤ M.f d by omega), mul_add,
    mul_inv_cancel₀ (by exact_mod_cast (show M.f d ≠ 0 by omega))] at e
  have u : (104:ℚ) < M.f d := by exact_mod_cast h
  linarith

namespace Vertex

-- Use the largest face as the start of the cyclic word. The entries are
-- prices indexed by the two preceding, current and two following corners.
def code (x tag : ℕ) : ℕ :=
  if x = 3 then tag else if x ≤ 7 then x else if x ≤ 10 then 8 else
    if x = 11 ∨ x = 13 ∨ x = 19 ∨ x ≥ 40 then min x 42 else 14

abbrev Price := ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

-- The common denominator for face sizes through 104. Each corner uses
-- 1/3 - 1/x of the curvature budget of a vertex surrounded by triangles.
def base : ℕ := 725301063514698899942645214354053893901390400
def spend (x : ℕ) : ℕ := base / 3 - base / x
def start (n : ℕ) : ℕ := base - n * (base / 6)

lemma base_pos : (0 : ℚ) < base := by exact_mod_cast (by decide : 0 < base)

lemma exact_div {x : ℕ} (h : 3 ≤ x) (u : x ≤ 104) :
    ((base / x : ℕ) : ℚ) = (base : ℚ) / x := by
  have hall : (List.range 105).all (fun i => decide (i = 0 ∨ base / i * i = base)) = true := by
    decide +kernel
  have hd : x = 0 ∨ base / x * x = base :=
    of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_range.mpr (by omega)))
  rw [eq_div_iff (by positivity : (x : ℚ) ≠ 0)]
  exact_mod_cast (hd.resolve_left (by omega))

lemma unit_anti {x y : ℕ} (h : 0 < x) (u : x ≤ y) : base / y ≤ base / x :=
  (Nat.le_div_iff_mul_le h).mpr
    ((Nat.mul_le_mul_left _ u).trans (Nat.div_mul_le_self _ _))

lemma spend_eq {x : ℕ} (h : 3 ≤ x) (u : x ≤ 104) :
    (spend x : ℚ) = base * (1/3 - (x : ℚ)⁻¹) := by
  rw [spend, Nat.cast_sub (unit_anti (by decide : 0 < 3) h),
    exact_div h u, exact_div le_rfl (by decide)]
  push_cast
  ring

lemma start_eq {k : ℕ} (h : k ≤ 5) :
    (start k : ℚ) = base * (1 - (k : ℚ)/6) := by
  have hn : k * (base / 6) ≤ base :=
    (Nat.mul_le_mul_right _ (show k ≤ 6 by omega)).trans (Nat.mul_div_le _ _)
  rw [start, Nat.cast_sub hn, Nat.cast_mul, exact_div (by decide : 3 ≤ 6) (by decide)]
  push_cast
  ring

lemma budget (M : Map G) (maxf : ∀ d, M.f d ≤ 104) (d : G.Dart) :
    (∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d))) < start (M.deg d.fst) ∧
    ((start (M.deg d.fst) -
      ∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d)) : ℕ) : ℚ) =
      base * M.k d.fst := by
  have eq : (start (M.deg d.fst) : ℚ) -
      ((∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d)) : ℕ) : ℚ) =
      base * M.k d.fst := by
    rw [start_eq (M.dmax _), Nat.cast_sum, M.kform]
    simp_rw [fun e => spend_eq (M.fmin e) (maxf e)]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hp := mul_pos base_pos (M.kpos d.fst)
  rw [← eq] at hp
  have h := lt_of_sub_pos hp
  have hs : (∑ i ∈ Finset.range (M.deg d.fst), spend (M.f ((M.r ^ i) d))) <
      start (M.deg d.fst) := by exact_mod_cast h
  exact ⟨hs, by rw [Nat.cast_sub hs.le, eq]⟩

-- Stop at the first face that exhausts the budget. Monotonicity of spend
-- guarantees that every larger face would fail as well.
def walk (b : ℕ) (g : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x =>
    if spend x < b then
      let f := g (b - spend x) x
      (if x = 3 then f 0 && f 1 && f 2 else f (code x 0)) && walk b g k (x+1)
    else true

def scan (m b : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Bool := walk b g (m-2) 3

lemma walk_ok {b : ℕ} {g : ℕ → ℕ → ℕ → Bool} {k l x tag : ℕ}
    (h : walk b g k l = true) (hl : 3 ≤ l) (hx : l ≤ x) (hu : x < l + k)
    (ht : tag ≤ 2) (hs : spend x < b) : g (b - spend x) x (code x tag) = true := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    have hw : spend l < b := by
      unfold spend at hs ⊢
      have := unit_anti (show 0 < l by omega) hx
      omega
    rw [walk, if_pos hw, Bool.and_eq_true] at h
    obtain ⟨ha,hb⟩ := h
    by_cases he : l = x
    · subst l
      by_cases hv : x = 3
      · subst x
        rw [if_pos rfl, Bool.and_eq_true, Bool.and_eq_true] at ha
        interval_cases tag
        · exact ha.1.1
        · exact ha.1.2
        · exact ha.2
      · simpa only [code, if_neg hv] using ha
    · exact ih hb (by omega) (by omega) (by omega)

lemma scan_ok {m b : ℕ} {g : ℕ → ℕ → ℕ → Bool} {x tag : ℕ}
    (h : scan m b g = true) (hx : 3 ≤ x) (hu : x ≤ m)
    (ht : tag ≤ 2) (hs : spend x < b) : g (b - spend x) x (code x tag) = true :=
  walk_ok h le_rfl hx (by omega) ht hs

def valid (b : ℕ) (fee : ℤ) : Bool :=
  decide ((fee + 9580) * (base : ℤ) ≤ 1000000 * b)

lemma valid_ok {b : ℕ} {fee : ℤ} {k : ℚ}
    (h : valid b fee = true) (hk : (b : ℚ) = base * k) :
    1000000 * k - 9580 ≥ (fee : ℚ) := by
  have hi : (fee + 9580) * (base : ℤ) ≤ 1000000 * b := of_decide_eq_true h
  have hq : ((fee : ℚ) + 9580) * base ≤ 1000000 * (b : ℚ) := by exact_mod_cast hi
  rw [hk] at hq
  apply (mul_le_mul_iff_of_pos_right base_pos).mp
  linarith

def check3 (p : Price) : Bool :=
  scan 104 (start 3) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  valid b (p a1 a2 a0 a1 a2 +
    p a2 a0 a1 a2 a0 +
    p a0 a1 a2 a0 a1)

lemma ok3 {p : Price} {k : ℚ} {x0 x1 x2 t0 t1 t2 : ℕ}
    (h : check3 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 < start 3)
    (hk : ((start 3 - (spend x0 + spend x1 + spend x2) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    1000000 * k - 9580 ≥
      (p a1 a2 a0 a1 a2 : ℚ) +
      (p a2 a0 a1 a2 a0 : ℚ) +
      (p a0 a1 a2 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have hz := valid_ok h2 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check4 (p : Price) : Bool :=
  scan 104 (start 4) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  scan x b fun b _ a3 =>
  valid b (p a2 a3 a0 a1 a2 +
    p a3 a0 a1 a2 a3 +
    p a0 a1 a2 a3 a0 +
    p a1 a2 a3 a0 a1)

lemma ok4 {p : Price} {k : ℚ} {x0 x1 x2 x3 t0 t1 t2 t3 : ℕ}
    (h : check4 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (l3 : 3 ≤ x3) (u3 : x3 ≤ x0) (ht3 : t3 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 + spend x3 < start 4)
    (hk : ((start 4 - (spend x0 + spend x1 + spend x2 + spend x3) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    let a3 := code x3 t3
    1000000 * k - 9580 ≥
      (p a2 a3 a0 a1 a2 : ℚ) +
      (p a3 a0 a1 a2 a3 : ℚ) +
      (p a0 a1 a2 a3 a0 : ℚ) +
      (p a1 a2 a3 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have h3 := scan_ok h2 l3 u3 ht3 (by omega)
  have hz := valid_ok h3 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check5 (p : Price) : Bool :=
  scan 104 (start 5) fun b x a0 =>
  scan x b fun b _ a1 =>
  scan x b fun b _ a2 =>
  scan x b fun b _ a3 =>
  scan x b fun b _ a4 =>
  valid b (p a3 a4 a0 a1 a2 +
    p a4 a0 a1 a2 a3 +
    p a0 a1 a2 a3 a4 +
    p a1 a2 a3 a4 a0 +
    p a2 a3 a4 a0 a1)

lemma ok5 {p : Price} {k : ℚ} {x0 x1 x2 x3 x4 t0 t1 t2 t3 t4 : ℕ}
    (h : check5 p = true)
    (l0 : 3 ≤ x0) (u0 : x0 ≤ 104) (ht0 : t0 ≤ 2)
    (l1 : 3 ≤ x1) (u1 : x1 ≤ x0) (ht1 : t1 ≤ 2)
    (l2 : 3 ≤ x2) (u2 : x2 ≤ x0) (ht2 : t2 ≤ 2)
    (l3 : 3 ≤ x3) (u3 : x3 ≤ x0) (ht3 : t3 ≤ 2)
    (l4 : 3 ≤ x4) (u4 : x4 ≤ x0) (ht4 : t4 ≤ 2)
    (hs : spend x0 + spend x1 + spend x2 + spend x3 + spend x4 < start 5)
    (hk : ((start 5 - (spend x0 + spend x1 + spend x2 + spend x3 + spend x4) : ℕ) : ℚ) = base * k) :
    let a0 := code x0 t0
    let a1 := code x1 t1
    let a2 := code x2 t2
    let a3 := code x3 t3
    let a4 := code x4 t4
    1000000 * k - 9580 ≥
      (p a3 a4 a0 a1 a2 : ℚ) +
      (p a4 a0 a1 a2 a3 : ℚ) +
      (p a0 a1 a2 a3 a4 : ℚ) +
      (p a1 a2 a3 a4 a0 : ℚ) +
      (p a2 a3 a4 a0 a1 : ℚ) := by
  have h0 := scan_ok h l0 u0 ht0 (by omega)
  have h1 := scan_ok h0 l1 u1 ht1 (by omega)
  have h2 := scan_ok h1 l2 u2 ht2 (by omega)
  have h3 := scan_ok h2 l3 u3 ht3 (by omega)
  have h4 := scan_ok h3 l4 u4 ht4 (by omega)
  have hz := valid_ok h4 (k := k) (by simpa only [Nat.sub_sub, add_assoc] using hk)
  push_cast at hz
  exact hz

def check (p : Price) : Bool := check3 p && check4 p && check5 p

theorem cost (M : Map G) (maxf : ∀ d, M.f d ≤ 104) (tag : G.Dart → ℕ)
    (ht : ∀ d, tag d ≤ 2) (price : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : check price = true) (d : G.Dart) :
    let c := fun e => code (M.f e) (tag e)
    let fee := fun e => price (c (M.r⁻¹ (M.r⁻¹ e))) (c (M.r⁻¹ e)) (c e)
      (c (M.r e)) (c (M.r (M.r e)))
    1000000 * M.k d.fst - 9580 ≥
      ∑ i ∈ Finset.range (M.deg d.fst), (fee ((M.r ^ i) d) : ℚ) := by
  classical
  intro c fee
  let S := Finset.univ.filter (fun e : G.Dart => e.fst = d.fst)
  have hd : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨e, he, big⟩ := Finset.exists_max_image S M.f ⟨d, hd⟩
  have heq : e.fst = d.fst := (Finset.mem_filter.mp he).2
  rw [← M.sumAt (fun x => (fee x : ℚ)) d, ← heq, M.sumAt (fun x => (fee x : ℚ)) e]
  have ub (i : ℕ) : M.f ((M.r ^ i) e) ≤ M.f e :=
    big _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.rpowfst e i).trans heq⟩)
  have ri (x : G.Dart) : M.r⁻¹ (M.r x) = x := M.r.symm_apply_apply x
  have rr := M.rper e
  obtain ⟨hs,hk⟩ := budget M maxf e
  have hlo := M.dmin e.fst
  have hhi := M.dmax e.fst
  simp only [check, Bool.and_eq_true] at h
  have hdg : M.deg e.fst = 3 ∨ M.deg e.fst = 4 ∨ M.deg e.fst = 5 := by omega
  rcases hdg with hn | hn | hn
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r e)) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have hz := ok3 h.1.1 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r (M.r e))) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have ub3 : M.f (M.r (M.r (M.r e))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 3
    have hz := ok4 h.1.2 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      (M.fmin _) ub3 (ht (M.r (M.r (M.r e))))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz
  · rw [hn] at rr hs hk ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at rr hs hk ⊢
    have back : M.r⁻¹ e = (M.r (M.r (M.r (M.r e)))) := by
      apply M.r.injective
      exact (M.r.apply_symm_apply e).trans rr.symm
    have ub1 : M.f (M.r e) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 1
    have ub2 : M.f (M.r (M.r e)) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 2
    have ub3 : M.f (M.r (M.r (M.r e))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 3
    have ub4 : M.f (M.r (M.r (M.r (M.r e)))) ≤ M.f e := by
      simpa only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] using ub 4
    have hz := ok5 h.2 (M.fmin e) (maxf e) (ht e)
      (M.fmin _) ub1 (ht (M.r e))
      (M.fmin _) ub2 (ht (M.r (M.r e)))
      (M.fmin _) ub3 (ht (M.r (M.r (M.r e))))
      (M.fmin _) ub4 (ht (M.r (M.r (M.r (M.r e)))))
      hs hk
    simpa only [fee, c, ri, back, rr] using hz

end Vertex

namespace Cert

def valid (x : ℕ) : Prop := x ∈ [0,1,2,4,5,6,7,8,11,13,14,19,40,41,42]
def pr (x : ℕ) : ℕ := if x ≤ 2 then 1 else if x = 4 then 2 else 0

abbrev Transfer := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

def cycles (price : Vertex.Price) (pay : Transfer) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → m ≤ 104 →
  ∀ (a b c d e : ℕ → ℕ),
  (∀ i, valid (a i)) → (∀ i, valid (b i)) → (∀ i, valid (c i)) →
  (∀ i, valid (d i)) → (∀ i, valid (e i)) →
  (∀ i, max 3 (c i) = max 3 (Vertex.code m 0)) →
  (∀ i, max 3 (d i) = max 3 (b (i+1))) →
  (∀ i, d i ≤ 2 → d i = pr (a (i+1))) →
  (∀ i, b (i+1) ≤ 2 → b (i+1) = pr (e i)) →
  a m = a 0 → b m = b 0 → c m = c 0 → d m = d 0 → e m = e 0 →
  (0 : ℤ) ≤ ∑ i ∈ Finset.range m, (price (a i) (b i) (c i) (d i) (e i) +
    pay (max 3 (c i)) (max 3 (d i)) (b i) (e i) (d (i+1)) (a (i+1)))

def cancels (pay : Transfer) : Prop :=
  ∀ f g u a v b, pay f g u a v b + pay g f b v a u = 0
end Cert

namespace DP

-- A matrix bounds the cost of a path of a specified length from below.
-- Keep the bias on both charges to compute over natural numbers.
abbrev Matrix := ℕ → ℕ → ℕ

def bounds (s : ℕ) (c : Matrix) (n : ℕ) (m : Matrix) : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, a i < s) →
    m (a 0) (a n) ≤ ∑ i ∈ Finset.range n, c (a i) (a (i+1))

def tab (s : ℕ) (m : Matrix) : Matrix :=
  let l := List.range s
  let rows := l.map fun i => l.map (m i)
  fun i j => ((rows[i]?.getD [])[j]?).getD 0

lemma tab_eq {s i j : ℕ} (m : Matrix) (hi : i < s) (hj : j < s) :
    tab s m i j = m i j := by
  unfold tab
  simp [hi, hj]

-- The minimum of x and y is x - (x - y) with truncated subtraction.
def through (m t : Matrix) (i j : ℕ) : ℕ → ℕ
  | 0 => m i 0 + t 0 j
  | k+1 =>
    let x := m i k + t k j
    x - (x - through m t i j k)

lemma through_le (m t : Matrix) (i j : ℕ) {k s : ℕ} (h : k < s) :
    through m t i j s ≤ m i k + t k j := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [through]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · have := ih h
      omega
    · exact Nat.sub_le _ _

def mul (s : ℕ) (m t : Matrix) : Matrix :=
  tab s (fun i j => through m t i j s)

lemma bounds.mul {s k l : ℕ} {c m t : Matrix}
    (hm : bounds s c k m) (ht : bounds s c l t) :
    bounds s c (k+l) (DP.mul s m t) := by
  intro a ha
  rw [DP.mul, tab_eq _ (ha 0) (ha _), Finset.sum_range_add]
  refine (through_le m t _ _ (ha k)).trans (add_le_add (hm a ha) ?_)
  simpa only [Nat.add_zero, Nat.add_assoc] using
    ht (fun i => a (k+i)) (fun i => ha (k+i))

def power (s : ℕ) (m : Matrix) : ℕ → ℕ → Matrix
  | 0, _ => m
  | fuel+1, n =>
    if n ≤ 1 then m else
      let half := power s m fuel (n/2)
      let sq := mul s half half
      if n % 2 = 0 then sq else mul s sq m

lemma bounds.power {s : ℕ} {c m : Matrix} (hm : bounds s c 1 m)
    (fuel n : ℕ) (h : n ≤ fuel) (hp : 0 < n) :
    bounds s c n (DP.power s m fuel n) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [DP.power]
    by_cases hsmall : n ≤ 1
    · rw [if_pos hsmall, show n = 1 by omega]
      exact hm
    rw [if_neg hsmall]
    have half := ih (n/2) (by omega) (by omega)
    by_cases he : n % 2 = 0
    · simp only [if_pos he]
      have sq := half.mul half
      rw [show n/2+n/2 = n by omega] at sq
      exact sq
    · simp only [if_neg he]
      have odd := (half.mul half).mul hm
      rw [show n/2+n/2+1 = n by omega] at odd
      exact odd

-- The diagonal of the nth min-plus power gives lower bounds for each closed
-- walk of length n, including those that revisit a state.
def check (s n : ℕ) (c : Matrix) : Bool :=
  let m := power s (tab s c) n n
  (List.range s).all fun i => decide (n * 2000000 ≤ m i i)

theorem good (s n : ℕ) (c : Matrix) (h : check s n c = true)
    (a : ℕ → ℕ) (ha : ∀ i, a i < s) (hc : a n = a 0) :
    0 ≤ ∑ i ∈ Finset.range n, ((c (a i) (a (i+1)) : ℤ) - 2000000) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sub_nonneg, ← Nat.cast_sum]
  suffices n * 2000000 ≤ ∑ i ∈ Finset.range n, c (a i) (a (i+1)) by exact_mod_cast this
  by_cases hn : n = 0
  · simp [hn]
  have one : bounds s c 1 (tab s c) := by
    intro b hb
    rw [tab_eq _ (hb _) (hb _)]
    simp
  have low := one.power n n le_rfl (by omega) a ha
  rw [hc] at low
  refine le_trans ?_ low
  exact of_decide_eq_true (List.all_eq_true.mp h (a 0) (List.mem_range.mpr (ha 0)))

end DP

namespace Cert

-- Tables of corner and edge charges in millionths of a unit of curvature.
-- Each signed charge is stored with bias one million in a 24 bit field.
def fieldAt (w n i : ℕ) : ℕ := (w >>> (n*i)) % 2^n

def raw (w n i j : ℕ) : ℕ := fieldAt w 24 (n*i+j)

def readCharge (w n i j : ℕ) : ℤ := (raw w n i j : ℤ) - 1000000

def width : ℕ → ℕ
  | 3 => 21
  | 4 => 31
  | 5 => 27
  | 7 => 24
  | 11 => 23
  | 13 => 8
  | 19 => 7
  | 40 => 12
  | 41 => 12
  | _ => 1

def cornerData : ℕ → ℕ
  | 3 => 828222305573982518034855365164440785731382794424219069391800043497612101581164555181906759061896185605799196328435733071577677005293621768360273947096849054553561975953578802226833249046664457118754491604319355772052095347675579946627936466967606959520768610288645816935226057587886810443179696746482132012086625354948437431782560023719743355843939745374701150694864264219348680848558041636099040062025428405028501752347129341809923105600166739513424073584809154844507337660886353195833135426947102224447504944787803399924680428513333171994138003147806216131874399283223576600928184264778708883054773578707885776286277063923234663694516658236429718725696302720160503413643389750194671809583972278173156737837053667957422088915009223067273581851219501024892943546646930127259973818237771959007334668674340468249192236458310846749114898718538000993256866473653775967716313675964212840319332599902457955805134769126509754238049527080806077033149419666819091877320369637864122637847711878933356907897960949455249863095578395126464719592121755842634079246875137863831584574689705117364961665298758878252325245295845158428988203125628987972947945847801649589268161019747384477410164628716987681423798025672965208667862218330799507939757882229682645293385275867923779968832769998892031658896809716154008858075288051219163369765348808130259788548220726939031649033365090331197979839081353732870122337247406768003233344302637154953627529609430119139178676703313052870175900617202134678181433548573369582843499951917168030091780778073102119658019095737407118728332567198997743256693208509536848821197205301751361565300784482283935069598139337762773511974502756062072097150917827888777363749615506367669208213444149455109754701623056744055734263527834708252854419004441085376675754747107717011634868148920086138570528780737368276682219429089898459892162696631547447427615761800414691893095023606925749940080860465941482460654240267625296399698355377413874027929877253646972693452439642917742920378938807023924370244399821494921307676234929949460205650060860463823149832271536552805271822162628284678932846924868798995411101537768149940872935174671121965539182541460208625492871627421357892800241346642792919863903989030875705434725766591371957955321146549307551408018866909281662652300631096689494355113133528193975037450970058542904422094403718497976945682953211533491579377031186941927487730845642257719755966891331880168327179040371433246694537767552221642525921115108920646092394133108942381059121447149057318381743133108323604881011919958493693614479337702189958980051729306369965896618275445900425530779291102671039796366365344450815214240662213327682127327999993337931584054187700406120736170352948006225302772934631102867847815673716685619295785953501635098930132915742571925291863628412214453681840356764947218649361938834135243508348275854572274400399401414027132398530102200166522657623555594652840803798873732982678211835514960379242662933059252143054086756909094070533113965692570627262595676841287177581751021426028070486686924344194576207142995718261385630319239601533405685514514035292486120746184809858388649699542176383346952295642804810668411895701597216716828945869247699963899
  | 4 => 5922332808948775647787510814153649462354654183659290263539686135441320251338733003078339823350707762317039690438868281608607219325622212218807723830182091191283333612842144049754963125279831433064887610499799886012218906270403396567659762644097839980421902276523397404194620599240821626551926786951945561651454974083462475969525704916360412014008580852790172082930101534732186654777849841080655144839287154573602903662358398216603937127880591216159322149225040381169776828957009033051526240604935487075674754358596311982819756600386544116132863623490779137996432087300725343946988899070298013057549631715645512289738087862307933693742624432513919685262616474529890112423607058434172793536556492414610561447157673648037185533768455697863548310409966757861050815741890688041388576977231790073117679987983841532573836210718039226364954701946188558540063750243298754222064841238865762347818126137766497723058527661741777118772205534262412003943935098123603649625249921846496299372919884972665910146446752336307254449603493470398896209857464699542051198084307573137669657337324587065978814929226356490124286426988562314201490602298025358733573762770459951633262434587869708456293880358687645829303147402132972436102031625490786736894173006828293656368647047415732269221804930454621114892512078962689594332929981389345032827940292768919864903062027239079077310916589106314455319425969352058634200589783288762426773855958492373461232637191823823637617979966179575631272157853465439576577932780409933968446212582611322837326558994716907200442221011257171825133554972160179594600447246977040605138280268513965100874473105263587933439774747130824572675592545797288015672388296439911728882966684490830228420472882233692154984540920639739034703741501971411664487886947727814228413243285339089478458721910259416493811602232622994405421999011252802924397770672816507364393541485428729632418668354350282946993365912831811953087612828637579419568326687430404006069603559637400401722206503354061551508667966579895021517438971600096793113451582458320782728635148506998807846527030080170861380566979708473631545562716943642065371042880837988041978185700063946260972632343450207681159823542108821455173395782644860182113201938718669283095508500897248129578886306358573168204983550463533656141986614864505204937965791656118942801838465303991315556482952798679973352169649345459769399166529703470177915493456886199901043974616748847130546214709403525447449804940861838429099950583663612666216465342034990547747648057243534561361100732329115099686328762082847211756168233642208117569616725626750751843484894731877724227569911624723819066183733986804212855238025474978959682687086405839959206516557686116411676689697492001014899186479262369403045345885634926270282245387583630978872218430511852903769461252066072894520491339846600618908731027121849320768340739738131100910470317168432109076118341500576781019541808402082074394373692313643142563911173353540362872759071809806465941415999057287858479053295845324965831690611080353265702400533420815163212874654436097991520854831059585904016970406436739969260520561318522648770491343047354448299645732266913460000796151983314918389265325960007206591406178050944213865939800814047331331429811904931191600240289284928443287317591654302858786756314824636395102068689704057948783973785014725318610102966581729054775125606033056120817162357803257237799470390671350179332640301795626700443630040796321818973887174115867621930892024206747637816162059560998610043165969397623945593118953505180453587812317096222057702920871426197917703447738392565792354849451311816325196639872999355095300015648562433403264927384068169027348568936259087475667310286154412977142875961384056209470288996494496517388795546850810966231316546521373089751168747145639129128774169596873771925224282347755888301560823664715270379488795169119383666453201511903793805054388722228481329753678776819662143216087564609312242564045420294992917272569879548137882334669524086098646346892549374876850601658556963667029117688763599909477072516050836647293567104403964250874387515587129943241025460550153565177094666158949446615561957946956645163776649336219656992464758890211899542226797437294231966525653588033465905278523776453425259216674023042962023336476909982929506320395081405495667165110258326762066095300022622076772866147474466546063686810567593398730329891805535219983262822214974245533397734486438286759467559397583784378575322475723982923970333792210707145087542058422663737203997694921204428917925873118547304448478654904550870211814910690506140539511883965817839243212079669767227051446134103661806576893409531225012946964971742407488455162250714366068234115791901603356044995662146997754478700430163036093602031138591674419920913375330327334525236433363748374238485187546099337338132867450149394280200765459772445750913087828030510001435424643223637789149579102565303748604352730516013305854901545328944309261222022620994102103485329369075699359318228819293632794570122049576524543570897195514186372297232988404842679143477364228932073397392909313958028157743033104077152324754767012222255988379486034401610308000901424696145989470759743918449794838427499201015892695747989141506996572699352439149882087090615612767103964454843455554478003589285644344707888342948075916285803595987941412414817088069769918293182323792144074993594736325992486762527847115605879570110661161723154000067773229653308924790320599584549671211323778135249264380233098220105760298984665179674543587246017851269299064746509123927366312360954698209126465020378801137767480272043731261378128748674014524995989488269792174405923426480383652236145036536395947820117858014086863679660301040315823156702603631360620875216915381911426323360759947447826369503432403541973753487564534739858690319993674462494275227677889712541204451917600400234840695286108959618605773184959134764578721744501128471760350545273315805567864782301173773546176019747495771711388701832425323225042676588328170533748089052180589950774900171404548575853589691504648424186479643556537293632331840547305108862075110717953890320894948332532959348192851751146612862842933043277688544115799240427014869467520190547725131477605306747669426158617866296662336936883025413407661995629565192658599540751119266108402311717596150669108484379391334331216722537044310020893050514944798629003248409384610693933366685061434271030742899900232564681202381165776457879564305183062833139255474588082070409045560157080301501711749025754703138363287425915034309357883468225323603363921805113746536907505499492917407832484420791591941901956029519349515333581625770321902561533100382254585820682973260908915662609480898641201586873070591030635061952382704803983719042647863657250713808763711397253986737208686428285647375617736162522784419197199138523831838789557627960710636328569959079114901586529672976941458416484890576545534323434324530576502392667291468002017811687252851466913186938315889407453060681594459698471984127379
  | 5 => 43398723146291833040738896570186384388220905123418337333976710625174414686279322816020946962183485565772941760373296021917024213162676593770759151832540820456124398641753791375725870847689331573929126141715912499603639825282264410468771374691470564526788152277630920297230257715202653104275311472731194210907509587566036533341516858104240264630621721211941270824569830753791630772364706677523825948410258091666445890722975663275712234592060504289858473667090373399167153153702188368824528286153345393405760512952584056606613926617385140459939365756563456851399106013720533621701645246654529901586581475953125197646056913449193372843008640642329304982394496829787309502186763327236340416405333619845470618424099674073811666650985930126942941548145811270130694835111847580378463011862648118227583653861698338973177694337825520545573495640185160387560984953693212779035083208970749115523868324122195087138683227412042449824976651664694191147252702642415480836374277246135916094040209800072081473627806994045947148708040740117838513848041168850881374591106528238215215146627366053180025754749799989497920522083127532604303251635641684928561785193803583120656773680669336650051339042740628939519471794037650091451050875705854361739343849865568870239711424505780579328036093548456352915411250202136472348530333897441899693551973974690870525299753845660290567899980294894000641362565264612914924545913482741985124029625591230673399673845460786865773089677140561463590535398248183641045411676498012139451013616089401836780577777337096714220554812597321167385631749417624422005519862690351260430106547511689258053912290888705033479927485058831824011427834733840341501511863551590401321294352667588001795443299980545288709811612690821511277504699117815892904938551145140365389747471156863350886623975019075640642921194982841483635986398536719297357543362990082987379703842077695427034275907305748038242598303757551359897426361509853462547353013576898670647372932940804564202885660584019785945079155518569728728003221888808873833020730656760691776094500349912550113577556722970539607734081144902728157379878299693641448102149076443301304827520324686245012731460688011269659431321127899082198530553808551881821750799343078751732003658546339161430496309292257299099078141257523519884866367650602912427689994694673222601705116019139483175572810486910806168489141944332551566314496630888601620586858646038558763220006557492400575041951910894441989488333412336883863474085874501637704012713373704081103140023885184162999105451260378783109559488040235176125535689757224096551312113297259716161812545163643348488479498058924790889231847516040416048234315388579208445167188364600272192860264530773119641929096254425142259150990709558923980987535962688484385922579095691770904618194342724942456080259020085948439136766638995671823612578065843409965068431680052638184250860462824393590266564006178536953628440129883726805192949765773192201830583336859849651814833705626549791202120214773289833845342347074361600076254235987362370858379415558543663204907713839382099753827218675688129459416715288061368608862044655981817170937136908042797543064373168136057321725150115980072846057295581245223769687023582032456750000440596080675025003407154250661082677587146803374301639650467536407005525002096735142478037769013188817310400102709085994474739599267358811705730160549678200400208708793639486180720366147962191750103445545155223394508644851611282297869826422927586989593148547558227918241065375148273966054796140429969276813246299433383416436749909452801169641085980838885414090994016030148234235039258190193119663334544534405010649045490918241672927270977476589377354561691140901448409265042382700539149819252431043164047961520757740135272058965984578997074652102884087018996289216222672766329644397073329049326767649080589029904194868034344289789930805955637305519405639463116129466583406226423768797496129120510769688519940143213326146033415795931974328075358828866966013200071703491039407946672910386858898331075520181816219430582637381291315277049555034532190320681919144778427030445029686826459059390955863725612699521465103573189741688273792380116997386272165986238179339336179170956399405419669866959370855028053480944742302397470488241511064516840418248943802740242563105391450631273396482098372408265878934690495069220603213926271220778353595953940034288754379456209070600384211718304619204220841826517335705873530350340672622546857248607521776659504693784365196148446734838391120969243482533978030452046295866327960172111628502529647526253110116504043312773728710609944187149710364101087625434289082541816350993217755715253885230291398634585245915254535224731899502408125679382046150152448967168152469291808677361437372510763614810440316758486431760312618925174797439877895344567303434577487726299648959347890045892484062633981520024651450073124684406676422620097256236161815472179000420856992320974585476209591550758037192568707692819733378316914695134571946619621405771029727700120852092519595875389010464327955466282207179425719745976493694568838327919344554830392935093216886371215450500628225934746451765925282275259235903682264480414145263908615761014354969145374220708622488307217188021533010478354166419100403993575089479380345053459064592667448780068794018277745056761404
  | 7 => 1800250225466260006043017751852429594802073261006184984889316837513626146410952615823084392899367187560081005827711909742362544361246278589500762865160211586488094261283900081869084371970019475250386509982567634561065582138287341165380556400750463899641886698294697976356517911836391890592050369435811922845092399752701867699435742366056398178814515391806254334751990222259125054075921408637349562066838675826758611726820199260094590392311035890666411432591059206506712328701689559795702913007233006103747422372395438314702874182840705517696545383804098351873919367509999352476925695703137106320872718947543784452995955065877712284748172584127623946287986410723780754228577653491136048643547710496946460109781893859595904486078558486379344768167221052975263282015298326951400063495328257511314808832342505008503804497766649512856332484082350666231478455433243851772675827167165398304558403108543552718403692707274508156696529559753999695516445640131289787441904616222835717745169491737739974442393473147587882401450745133943508618217087292177719845661327265903660055446311711428777140926450299799912232943371505721816064233912639221444418379007623056368542024496951003189837321813535314012841826352533784377324661201759067874574613289008086047817508381505775380823009000161164702654617901217454491907532942887467079457565288360914965782284179692629768705338914606480231450903043271904271854263000181445191898329179832694776993923816287200228797033308922964261591907442244690922581545784991544258391486566079551717559567808974803020171868444153623230931151760610584176886112569783506198340693781575100725574765630064871684121665566552516991393653026880547322382295194644494229713365524625570333761695157027790946806619707907621211583018272557911674444031227195095828655611342933594185928530714706016755965905301391742753061619762506336175765871224304490836983476107979408542346632354787743249394852698266479343710428400093785289603110232075234344159315051594342238991558150586703392966668041433376638507966083774275105941094102634031709907580964126304060358367853520711060664858444281645854886109635575194452647105296552328678167196367797965984389667843744187100106000542056323571823966397805184160471325747818503697147441076944727045140511563751632676078090673274997381316900754142212402728425846542593441509497282957993432349029722297232990875237555990499964627315733708125001140678273333188089885601040053071444664735180639477271025454482043181674500079835732545182307334400174357627453743704625654088688092641211850039129892438543621352518171885135165084418479481470403678446104355712473521203244121750163562125040360507391385371702243503324549731667432541025516022855058636975108828497482272361731498981672226812681019731848021051406817590164280310027563845642669820678350399443622014364510038586421136665816276734876715842425085135740165339214672142526381302093528973720917322223257948444761200761273890537651623194688944940975871775872555570058954413665245083328427005742196014365517767819156409411161188677180716538373563921739888918273203106382084616488959807070838412272866616515527515623061397812775723220923012890849137273849926689356071338582563590960806099137111692342902365601674067153262172156283126738456912898889027202117100005456210925077776215652335864193060129189897826015626736447106077494725608351895401670034387024085698728933700318520462346649587500321639035604335446962354984384562878420672215028699378125261602928221541182273035548440495931436098887470604431267440728860459036041785191919691166799970215678618628030594632573498715378103804215697973598679185304746975796633377545034348416196442666122112631596317309490463805460323402358373555225754734101555891616803927353871200650790679177309025580231848916621561868099284960809484125640610744563900427954984977127178716570125927033196821732998096350851097227077944158705712922115497624974074653424279066549892520967051682876840250513259201982970636989108429136590944780227599718112994227535637983980261280882931677445916122916921289916688735892291237790344417182377513775642410139077530621762859036577105165418704891290904311395320895411683077878009673796492976797796110902212367960576
  | 11 => 493739377339007221828741373656962020971113950388576607170627991298941559074163170474465573419274901909873708809818313004064816975617581244130135592701459917589346449314742493367947525473768193091067380679214695725466004900942988817808057825144093194139808276803818258945371246221078795455885894446175325790841020020081968543769985269047273277924263061706445065398551737852535311395252102069190342615343864082451765249867844080346882156840506708857715207293964023387020033863829311852228106258358241667461155251004253416141550454435999927330689212724992366302335055865341267222118606008022789593442472093155454661985009516955156760135910810661300641092245531960682043530881124091248416471090909292594869614386227495951094019020438797631198376677086516449856443520707236955142808471137370424153952717521004960952992094192555348321939884394455459019707284532381020402777984584861641448479753718979886808549867497534099061405597645282361494859049547451458076056524767200962952329271317741726230903040185258323085053396146087938514494439815079923718023907694964335147084506819254480874785441909631111426036116145569002048923350700944627434445839578465783529047662770455061183237543265503462369467645581225400582815616602803136569223371106889689411537588839399712692262881308652390304110289143794224027065594322306622221514256820885868942393901770716108017233202522819299705721826908545103303396876811524337792973911748147306004943554093326824712228491060687300193599585797003260115208347351068691196521704523750093621664629422873947277181362932238583479300146950228165759407322799116184378460639906545992379474514484954490276625180703330545164360413728210792128340027374414271844504341868339371805717145290636372684516764751300081148104290294630273295508673948383614368778250447075072175647073774965546436830886686220791356508234013924282752646238780098820821485177250318955619673962789712839256133196006997795819554866758567085215081426709425913542237278514408601176393429244795382030534091093452813496456923254471524284442780789421419876766842414320599924848642890132551761986000869845816992375269200209551148878455459165804063379876384053407935144206940743005821015768917186528170054215216819177116870947905754761684292193051798030037820047604741754693259966535056801324881721966852065810396097574376652918395104399251224438577834699603372048501600575639433887842377847288059581850501097609414592214418562868696197148769744549187605179033581674494009659438906397425038851933267191869979082869760999934234596047228314708946246134578556007892961900484599251967423629953422614798169653578517426514623344906034652870175286635640125269683885842646217325686650209383804123107443953813800571950877134863416765882284231125744815470427193548901237418195256093473340716161931684090928909885292999162372104114359536898864356427163455481507170741619495457654501906462689089681464352056988838597067908365827666095406337886977780262931024186066178765482470893832927751049132688798608403674829854094594040803060657532843395429040347571168811584948766114379512785165163699338734940663389081401215583706132830410629106773767711204143877572515208767261600679055937354984009565785115882167167907363019459738449349031057188727007599925627495807680320039030512012889509060884950377814246174280113097595536128127815563279394187365026840409829003207695036978608544262336248902527355357924302445569599029095789965924941186073282295230106335398097925245898497617071876051011270620911961290704663015822765169158565225990492982765388599980714424391593736652174651045026136292342152933927565186341437407336399266273569381624214987637632135612946808096156564175673876369795687677079128441583014463558298215945028842094961282389503880535423722943680789549565435109612899838311116471986274233670747704870710914243750145470302550683680024952540393833984941
  | 13 => 1580324070242370886609087543213307765444564293144158816880896229184511929274902610913666855028132294084443479971011979290651452178473433989666862618076803409336202469613691014138767687996665169596940109087698677777341988015030159930651292619340504929731062884185553330416425795881136712937843835252238075068761700942583669822473999592567106547883517824597265240684427218766008452400018389342738530594493418899156986774283945238871436893380392130417355768732852704
  | 19 => 672895642529023508043035015803620332591105587286341836690711378484757212348852067932834677554214227597344447656259089637530989212427743859415760758536776554461222019037248702212149721173669067022057350791055508145946631075481605230679199178606620385780413810523882041379711988856892699017242769120005239883399439248060843303136613177125893134042140721730
  | 40 => 150085186707683822417445891134170425837752500797418633460835565566023974722562122950018004642663231254902572342248964976823896443220601614650001172460264256725007085983331183806233813160865819636035918725123322703527839393237896672664255257374291041162023790448144054113235692325969651920955782265778280691234915530250309713241336306059780312817121434149808312750673734002795838883439817887619037909771611393769993917025692806498059113751492258690330247019416720233329073889519179754235190212545832527995245138718703742180435630706290874267370140035571731417617460755880589371749938784108207823660113051080531682123724001912160952346213507236693737273048243419331226772171193614653558380300128238761554348437154891459471848851401401170180503410788239972904566091091735400820101163770762113258430107864473572038029284126714430126399524131886735329054799961439396017980993259244607444091962047088248593566827383109005199369383788855029269199882552455951312454439563149965817897413275397363776412174776772507209446939477270157308204632427682001
  | 41 => 150085186707683822417445891134170425837752500797418633460835565566023974722562122950018004642663231254902572342248964976823896817669063071833794843272013022225191735818080355479249165574372647716117109791626998000735375347269613502546028668702763284105247791612981764237101195263300733767921040510478404138642829592881284610923846035661126252128735300368548945164304017406721519974861855956487575022297392666683804011383956055251469985426305154249723859316409784880496545147198188921510705874833288212006815761923652945149185909150954784198323114104459522884074008072378775111742400391058233478025346885456044336408514763696133877882494064119790337046202397713385551364023397489577525672186785818311157635404564576010118518962392215621927385622301963623931316580717709725050828205230217079220397338733106794810844197925439761807700297209509045027840848243947713666959612158348213542416650750906823808341488109020696499232844684553339482656771795407339891940010959899994816434962686564670638253386124838619527876126482926793077295767333334613
  | _ => 0

def edgeData : ℕ → ℕ
  | 4 => 484554502550354371182614521158025865101744433208487385198701592899744384200441791160955076455966998735030520126816495767976954308459999181538813767923989279286818204687084513161769710250168026341672622677256354310090637785760277901025023174569021850695874076471210488630768531066722367369858899684572875493212986964808063720577918168383580352730947590812052725930116636510561005807436211419481332638672819648052902896869221485117779544190036172593427736343909657624854918660448019867868723239558973993963600483977386747780021337249750777490251828835494894616701803141906825998686149904719586388084580652565395153334896018627052638212044357580137789434525283811194070600913079465627296541610870953756579392185963657240201887180344711399877949633352815749320647334087794407199880269067853149056591564835906942505563623404306309947316907836582782282487348988219212144260637499447996062162331975697565868580752037183737472277380735171376285703192976973771082838832927322834274656473222500998155381077487452173005761399973929090351630492721899579844677290821129388576699010588953501153126107996765967513842068389052358881474291597141050513399175125930566686514287531825955017084363275636084917666434152602786868656871717422519914660804414654723301637522479882819512813543318676090264698478603968267006695966262736174840062245444088853248610485220337838703036775301770698318924038524399380109120669935922993154100019159390108464138125466359135886744874190861641226432200952648593252950133813303014065852722374900188159017302514890670029944342443071934074030349090617454329823204742710734271999457446099984899005347855410048636867790235512660494395511290515714444759238754304969214573735158577664751134707389546610602218932921584510553653918313771113321346965028259202304523654513704762079133508971905321469780938155544094370678903774701488535522884431065645637453703539679923617055293103232303086296922926686784589637771812345145961639578743495478916546384484719502457904126193738073485763218319870504899161415935731477476385344570409907412743060519651501486450634597392472198961234152774017857811989891917246070187902859811916471899888224942999365371548640616829564935106068785045609567396755004160968931810868355339190952334320989195304860626635874498697270133958450325630233810842811174097165586384256261587524602204739633108772333340311444864584132310872435763513924630328873056603581751031846569771404521094002302884790093571892128146199939842664192903479232536362863665949503392079728080119068683128666254474447142350904359481763678981991013587831615816695183480885826582996771728321338365931101404302591226615198580638066668198389841294003004479309183974258312054474614494286723030593838327962534922950856655176365344247397558198436284375191114608094805331661030792201421392462313311196988421932905542127110033502576905536321441527096159296285256009178276153450418899603928085253417815400246914722839283666644640129636530478029124787274100490062056178083312309345593335474835336201940128657882580150481933530575551923523244667313922000216953380352553532375278408410711338874701532089691893291252752492086452724542874139144340827936506345122226007405093811258559823850436091227936914852089112746140905938958642873292312590606366925067742341574444936410202390238530222462593259331246068449817370196677636108544563124490126984794276381517596904221806552837506813479031625089381284839405283565006004297416506889364364821130031267185873688337589435886457117217868310162594382588856694477948243826189357057788831850706376475624685723873790658944953122607597929142360839062128623667390969407012006529258685081847793128269696779535962705845334608256051890753277638398045877614657408411643809572991712530949999917668393511474735194241907161022418969295918349794689014147962904847660647680436165701451909805968829493660581659321982407015723452995216999771470620749732606756850950472982073006990380570504101384024017804570331400431616653291416692106920069817014472361706242191856792084505570692952830731082492474741546864533529759613234932161739852128142472173365154380954839486993877053519299933570347117679776528271258196598059347942466148359964627261047868850032413944054636961319337161234587082036810130331903005879987312426583813080261750162702040909956678254745232093677835351943729554408345671093762881038985071437825146225607192082423955077350710037451087465777298068036487218922433310212855635918649879155157874110707516630145680784294710535843711945921726048654992143718939199128543228037551511510675616751651372359584085026337222173399686060768102932518973153351275031448346153858547023216846572223667811489723334593005246620138897929483129489280777810829431183631242887082607962863076514841964513985117750912936751177805571382843277989042703790490270448970206425388639119446674390946284858644686324946361583266929568535616910774996140204618119254351289428164897384218730239230522815427762243899673860295938000382956286692437634179809342286050400389459037386169166685058568797320250635536998731943322005012422358511145390936098806631205731516308573511730660689476081424881460342112313737653642983636617307333148619119170433178264512071578452958684614009164819175755602765034756603819459073567522772504131942022667036591041679965078760276041951743798193658737622552207743576232681959386394772234043425799641368796829520561231038199972592312009830199986510147287225972762699470617678001944435151455540697993367916325850642427452656600109511524153392066663635068301857726866835734103640635154265609959801395387041381888593205233392362027789124491545182619728073599908208538531775137163256104403266543962890149798040392854245645108273876892151508656183732220590980866230604422573684982625602426930898483902273502264548525817150098787309361420204590428647727489355873284574346301150708428919998792597312897157057850528172397940780155775012527261769985900662801092603859367076782665863181783785968933805258670421241432719648114566659784971492200579332868931982057588788527172834206637935085832382533403278646482857926259586268185510525742265435481999144249936560076217989245998023013810413159917743814887774445949053603626394043671462790373391121458320595819802110747330750237125959989394378160741584449239321188181126108392925573457905290426620546671991785154674752912739043979094219673453020926118860005509822964254560245278478888772992192718020772181800493508923159716689779779608552538426904298893951780709402201399950061377581538682033686031496958340542868336741844548318178277153818917522348133477421152472675751702228435470504957237320116387700428225688095911784867811354923221403407752339989129487491724205359969594627373941930342941368335065240366118335882338182443436457620162548262720368634481875731782758120932572235308530769527562386731274092923953132754241359007362122789050954875591342542243178501104662432441920194776690080928948724680269593400288772237198016614584617662221115652437279022177854773017385737221804323788452017422253
  | 5 => 3550804621060240885151364264833431449945346782825136690961730869332452110695580957674441115087739728108695234939633310884120162895128084944880294240844248946410178070688946567104843978447308946957837593433254099931550453436868439888237996808476371426227138340415042717381859204760249379162031035561658615080831291356340674641955447673997247494586909874644253876349745683873563803620263948464403334461703694790498517854563227202225504188604157425057786216786396272233583418817923136785833182226738461167927065630688402756789904149619953732823847933187022090161579875830908150750092624353158145496781300508994758129430458705211153620563782136459241627918565819095668326869938080660597714020142948923199658775919640048959317808304648946785288994289375145648767922816145413891740946272708316283112249857998258646479210802445676381330875107336753645208368905336339158716216991615939195903841395746932708895569990410162613589322300775684852149611382264196437412290261081103870669143125168455699875649384693290541965471920745134538895228447528902777547064215395424384977346038286054383828462617360114648087300121942676340313652806223404427191411374606466749549602079038356529292090834717862065477853026710976917663760783473585278359929044650179643566540697787683746961280075795202294892377596322116577316064640410531137586660200216533743128885682095150118285699898345657419685908922232507318777403479569988564985254417029924552512257502111479720190094478917251458021220659584813828810319382866236139581101190255334881677604155433815650859238846106507239275053542347899261077500427103659403779484217734505251362656792284769238802555457877910601760897398987143364937830375412193844239542221949683243929971518967856011905361315980720480849771069718243120593600141168857510521070457588146305685990769789167808104533954650538760024251988173663645482908504007784743036536223415852163930316876255275526247765737799081601294568854966044347907735767149129909756048911355647838420885537359731562536806689229512330493251099797309906705263282384812139636360673796275249183658751100391308904127336265300145853851247184209899354664813869076771648818322590130118185129751670373028164924806957360416835603107223157684050122712233812425961922319491048558025754454624382874420766871355144318315740228484251567287752784165630915050038270249683023456130553488695382900331823521901628584377561687381320991093689965627713672061154682852387080029609812837929303826296263543707913007531441170166399482024058478402104648691872333811325918743836907570595771127294589643425022828255913032200914260536451521803786264113424640014184335501056458481612084945087158333984179496134339235295232994213684127019819371550821990274028015795674138488848479818280296431021739890994640202742221062188320536462891358128228157648356962135116581818851692850394638510464683570069265432657005442400497950301999076953102952907010290985259887242191626362967663188582189387230772933977239455077057815749464947893643037980759590917102018276304469221064075924033500401611718387634414278703118489185695619910498755660705018360984786619778341986414033681031555671771732085468039854468545503976191440125555825965537627122253302752889165230290370649377501157791906940658704438594055339929096142644361834562691473774318774178363100855194951723952818460991943080853620372402484885957366265506834710562551515392430138789494065652351021976267802277056490165747052829596221570896893577190853704047780275709658994620853261232376118017193771154339298049465834525834199106617903299332178272767602918496279082438543716242304446355652036783098881954431817012905622816218079759904592810455897193425254539053285658666240181360454634215357461461694507906987959950939471564346649976931610025158814240558605649915301532615082239032188499941206729963579506920314103993653071022717256807548195585758104832729679911309389798544139615520954378883425006459370256500655219181669280224741501724248575763481994079951214176198177827609695984604754608822100916413875377992140990215946823836749614916844471622934814035641910528884261233895393083774785139613191137647078389447745392318812452985743399886483907131078280435125167047823891077547566204499321727538821428438105162023134054775285087985245106168450414601208980730492980632433500941111203433645711855090740961210586280148978603866647814056215789634015404756351558076551724899338044082313340212774040724986062073249943519241970678286354766978456000573163542411696541308554125940251486301747831550808882282583191419993325801679791573878065626302592081151794454384849884026413123781381894137138970963945195455750447625780118019098090301672135245265766058971732188221585544869503453591185130153451959366367260517786733029416176009955059098816036037331723712854628186296700165145910512194569769318699510599574722663124700947537409213336255778943763097613152470454997439373023504385032069381836978416941495425772934774882208481650513939902942982966202762786188576225541687414463697597122091587082742914612205820484938870149610374082287927788562087114316864275408563471127480796464535465713274622811128610429240605761591045003045417441346143399362412971283679557941954919559581789224320159306037521604523993994615904213541273998948542503420767072079288284121253498706633448575141602976438149395570967104
  | 7 => 147293200265421273221701452424289694120169630445960589672762286705660321069987032203706904873584588073097536840449156251647844538647422793686426052604017311621753166832319097607470543468896720462790270729980778507316712948240435467938883673084202618688739847598338763577309349158944574022267791824165482348165248797643419577092885465476881957589979338415707492816551403484920314831980165202414193172743192656704738017625232602037467793123504484508828742243272358023891201077835933708014265177419773950400824959001536065514605159701522206897348838444677405134215285718648125413066308741022610932671533830137247914727651988679985439940842146600576506530606686407083623333469481403804246333267028636521157696569542741271669225143295992180366078780921814303731332703526425076757484015831201440199195915779224802801730249803653744919757495325644091867386520792317144699152854723575008319411862513367997176967649849537059825976077138890443557683594640900667499205263769283891614780996257023253227411822926948839822131043904216168898127910851256248226159158304244473597113964621677429983786265229866749780369810770681002929441831019671813296754390245909069435353463895800433332341796660838157271574918557430872818689183045149895375400267302999954554892205952908472440383288641971641381535264598865750219386708518866235792932821225627641071801075394858827025681013955515877378365562722324809684872377372010121366596194074552843281485633730357266946062833622816142180655754766172121620139986382772914384205190178753563861640814769196145945854721489429008489855316139945416077423584549435805674001240267825480551188842996169537718225227055196074767047731102282037763184733637477699242332316287769644643950912077188414714239044022947311289704222374756888421656170197538410306517803657614759661155565645599581257712340569275817901180418837970966430457225304192609307463176439193463450695854237111545215467991010161862339999205372365678360744108316149669907972684936071554193092605923162910754766294684774451561400686013126469334811988135566851350043171192379525311320125579707093022386484291104397243116385122404716449329211961133853073217103472907986848467829867172037371128661457359354679383338289421064639823600465739993485865180774977022006615573689638869860053816543749453051931259966357245131805112189149512202467133598946725310686411749418225524741970025288518644022692839353378522503437563278163982368335925011954101971897072603911811401139910256547939517137447697504510498011247192453185795714505830531210370035193774843269817971431100698164982341691771500123421388510741533116081919115690358010413684192947519129103262840997329898374986339744710169002071357018855890332061311533630786873447525118009741919699998903596082697714233100561546932210702269272162415583793706386115832428930860806751007099698147093508817747671285509967915092973957456751946055383576990965319347472997448950555059697376927785911745535772155081833648377486891795386533025510616670805926643650963783076006783934130323939705402864523798909504197330722868055060121146591309263718469645208449413553259031511851685332470938521049702102503235697066411947111723911117194988216956077884779954825647319532397122932757021088472029479312837020025697913422642587715529919107086564846239072745168584421436276803684790865287819077875991102845167671811371003117028025074389214501361434347742895959425710014735466764117802971585009995865858646154232517526504496897311233249391995584633814797040463167199431153977484752706639089627553720167283092265464188228704097095072747751595076758197491809613940059010473501485825286281581326527749226707365263722035009456875388360600161656068087150069299989527159581571017697249386712034564332104579699530180428860959873961209867062386852698896718711190663733222798113551156382329622210338371906330476101169724669258210447513484644699488063096270132468928365308997931356225143640819489596925107016418903992029137045899401846716130459742438299960105368478993914410740564955302464158440975861475034732936997566407222561677012433715775656478258927937262211458434000869248428515048064093867329393120410765339000590118668769694185085785294032147120939668129465300285342272
  | 11 => 40396858145918772695078839662842347170363868668156267859415017469913400287886077584274456007031582883535121629894225609423485025277802101792465639402846720530037436762115294930071037666958262958101998365867308525471636575830033533747934815370321722937090727164910403604548009613772948993185304023408935923267219134556448563134232484524804623497477512728974102349146556626088740494608564199594746555758569860712754494123261212825828313516151472078074375167347106687096547964843450361170816649590313591773262726754002115090675288272468956792268487607383610655778640406664816249960988456307066735878695549296203276736570154053923698561281172112391484983612385300089725958871238635325845083485241543346447994461180876297637140176803587414256212667068906672463056796032171875756514967124058550725718121435730888251727304544854801295473540337056001060774975089343054510936677455929225785151606591151467985345803543428691847173961742331366081305859198963405947275529902913077453038621724274545502419179828885355835982991499024332707612923489749664845523515411851832058366866327574984155994062113756143959562149009115458085354780469985345962169420511915197488442723628893878760679637338170179619241907492288161011853271498171104914926592568082543441818850721611001728329514952736771705049845798546122710592970034948662589727442042220267157764769426330395020469918093849789754440979019849595723030029479973517976360845024692846798191480619861748585586340603378535091383082607991711241641924002922476385663551255117968112252698271607732371144546988966058301262620071340471341543762656063166018986191123923796153650068511015803544973322078766943547063837544404959099108700281590781673683677593306885818274201044661124992254329345562630484519520119560716672757169019884060928280540723921559567746923867404391901714193129707471327769138770775699459987506461625449148622482403977277029711896134113218520230892785775805825627675693316010789025885310059678673430356816458499831782257720365669811786404961041937679210380142139103904326583778900787337429529153968287890728408975984302640581853759573498654961818536787823510570830964332057788951826955866557399948665795600284324800281117448657451186030701628246958533707536798490994243315710991086362880532468052920432178736503203807361478418418020111374132187065973033809606642770643863624625383298181583148870681611193798284071468632643398679670756604200031337706493162257341284895332670788461093915601477909792820371159867178378206830751276619925618156073833168506343839698071196820575110581222317708300972984626034884850457418020143901613524427754308350450224851004372952038221747309676644421796244719293069937267797527740395257923721737607255547737819062294532131741173191519332770280340769860630502912034637296549737890154130038747141620411333443473592035201487106436054076856540952099546908470330310656201250951452512732651952341736726785647489352644426333512074136201623708240892770639611754758673178088180181424994836689822628488594794385755916781879453592204720691090994980768388545830395574923951212548626211232842742993763323199042997603483554594719358180251309219257170253603660692156457766944953816680552860160107952888380713871428511493896668354292539914927716379910712635673715339682548915836146993694139620382081375657230220831427387763056149642314147633936814759143897216586509843544641656405088549009320537625310059176737137566429918516649055224052001273799609647823237106906192648630734616735609595853703274759633261301079344919573007910946145592833546485112172166665211296520205103254772768156330184975420145545671094818233032378340234482841797825833919964668520222973676236870133753079352744748404084389696588659407741421969588941714920838235150712212081604489207750625815684934103535611288142815759031587521544817743108290505162682853488264059492934490402032282228928
  | 13 => 129299242110739436177107162626543362627282533075431175926618782387960122974423067517464524746933174757607326398707591581050935199668036456698010029209528109202221161281552881366544970463029452100725549313798929064352291604593897367870214713950269264082148771539537837783342422444483880403689312104759436613688666807196996955145752150231151109498589775883009621190381382197050522807949608273336849463170416151422059888062767330401087945436718194013945987073000000
  | 19 => 55055098025101923385339228565750754484726820777973423001968269140566204120319132011698793374708695632074218959998885002806231634029917881848600687600351804835701158091702950748792923066813498957506434495842517383747409777451418438758278502428515516131633016770143373349729002346747503152325147962309823847285822014164717619224210005470113552347956200000
  | 40 => 12279697094265040015972845638250307568543386428879706374068364455401961568209628241365109470763518811347690237560630819773182342100422682328254871310841194696442269979332977051627012297665318611030757752509258577848122733460435754676433388095232172280700815571376288602697235173843733658770720215834586538228488792430404694293955054940816784778588566977550702250375863156415744155933698050466394372223621450510800073419129794333831855611662326039517892523319889823483266222919521231569399357290264983118979393397472926895857577886441883837342561320992567999154447141718195995553938377901079373952219724708005077054768281446337460746649066809950695015743225436735110855091164156135649640466142439452220247104555591531624272693140441762151988694477154853219755508256995885788802324863410770830235987800089918199719452679817382248534012125363145955462720415535239955193329348568725311595470405728882895716215937000836563829242919948048404703991300306211406819406366546517829740121195284321639301223446289208597278407661894244688350374307289280
  | 41 => 12279697094265040015972845638250307568543386428879706374068364455401961568209628241365109470763518811347690237560630819773182342100422682328254871310841194696442269979332977051627012297665318611030757752509258577848122733460435754676433388095232172280700815571376288602697235173843733658770720215834586538228488792430404694293955054940816784778588566977550702250375863156415744155933698050466394372223621450510800073419129794333831855611662326039517892523319889823483266222919521231569399357290264983118979393397472596900306309258001951799576648224130242724666231132968940220835712912921295413883799413268228772753096166163150094422386224358267756034463364349629673908124071626621417251103230276833042084960304387592299081813417527593573713954245911586639890623324767947496687601833754606621745569320752074145401457657696654097809660382803635791782442628726358350450348114770779630538261090646759797225674412228992924186454940870040298334466113261255896354996980788130650151908451176532225833813854638551719460088170713843169174131088808128
  | _ => 0

def plainData : ℕ → ℕ
  | 4 => 2593700348638010985250936588914653243690400462893149822755887461814689177766643282487430292162288303204020544266566913793905884126
  | 5 => 2235936517138551003369850887734900507763118259618850909830664290122479976759465782740336820406916752491514955270045242723541019482
  | 7 => 2057054601305522629265214211672252553605831613648485137470335816765708997185816426516086581390727233072349739758430009147795431159
  | 11 => 1967701073247029900345971356488640047600052118008644021088727444307150605539476248608968009532905322441788577423978614567243307734
  | 13 => 626086705124054968291899977064567287872743855730023097619140550461366101762560624557413575571859648927667454979925557547539602663
  | 19 => 536645747249189972821628551769629103890923304911448369387834757538313801510766249620640207633059273180100261794244218285637966022
  | 40 => 983850536623514950172985678244320023800026059004322010544363722153575302769738124304507047327275334163590390660254000379537501547
  | 41 => 983850536623514950172985678244320023800026059004322010544363722153575302769738124304507047327275334163590390660254000379537501547
  | _ => 0

def markedData : ℕ → ℕ
  | 4 => 65785438030945232557495124128386563672998721706367556087225670473650074686238723189131737389345998437988914169319070392088396143877094492473693786553695878225839635776649782579356599589566168064
  | 5 => 56365918335956465223847659892802337177360622725636417815074963082432691787545964951235227756215844863699922968522461237243739407842067002428632711478105376790909808307404959710444182190215397376
  | 7 => 106552333951566840370027818110104297723527372888979078051983821950031719226816324626855216070163316312850044440599780199435455562544112063820223261105639230485899167784362282142832861060399104000
  | 11 => 103611554671162110771722090658484035249188123207505371349363555679694281142584294149324603732373551084153135285343040682787542413846208960066849858325446600718754948216722933564840884450425307136
  | 13 => 0
  | 19 => 0
  | 40 => 51805777335581055385861045329242017624594078533919131620084569148016046984524614160632102304996062628087465985087890786730577751020966514191772689129472496825640414175233091723689312614741966848
  | 41 => 51805777335581055385861045329242017624594078533919131620084569148016046984524614160632102304996062628087465985087890786730577751020966514191772689129472496825640414175233091723689312614741966848
  | _ => 0

def corner (f i j : ℕ) : ℤ := readCharge (cornerData f) (width f) i j
def edge (f i j : ℕ) : ℤ := readCharge (edgeData f) (width f) i j

def useFace (f : ℕ) : Bool := [4,5,7,11,13,19,40,41].contains f
def feat (f g u a : ℕ) : ℕ :=
  if g = 4 then
    if f = 5 then (if a ≤ 2 then 1 else 0)
    else if f = 11 ∧ u = 2 then 1 else 0
  else 0
def flag (f g u a : ℕ) := feat f g u a + feat g f a u

def plain (f g t : ℕ) : ℕ := fieldAt (plainData f) 5 (2*g+t)
def marked (f t a : ℕ) : ℕ := fieldAt (markedData f) 5 (43*t+a)
def side (f u g a : ℕ) : ℕ :=
  if g ≤ 2 then marked f g a else plain f g (flag f g u a)
def tri (g a : ℕ) : ℕ :=
  if g ≤ 2 then 3 * pr a + g else 9 + [4,5,6,7,8,11,13,14,19,40,41,42].idxOf g
def flip (i : ℕ) : ℕ := if i < 9 then i % 3 * 3 + i / 3 else i
def label (i : ℕ) : ℕ :=
  if i < 9 then i % 3 else [4,5,6,7,8,11,13,14,19,40,41,42][i-9]?.getD 0

def price (a b c d e : ℕ) : ℤ :=
  let f := max 3 c
  if f = 3 then corner 3 (tri b a) (tri d e)
  else if useFace f then corner f (side f d b a) (side f b d e)
  else 0

def square : ℕ → ℕ → ℕ → ℤ
  | 5, 0, 0 => -4
  | 5, 0, 1 => 164
  | 11, 0, 1 => 7544
  | 11, 1, 1 => -6654
  | _, _, _ => 0

def triangle : ℕ → ℕ → ℕ → ℤ
  | 4, 3, 3 => -659
  | 41, 3, 3 => 3490
  | 4, 3, 53 => 2
  | 4, 3, 11 => 8391
  | 11, 3, 4 => 1371
  | 4, 8, 53 => -3466
  | 4, 11, 53 => -12691
  | 5, 3, 7 => 505
  | 7, 3, 5 => -1028
  | 4, 53, 53 => 663
  | 40, 3, 7 => -9135
  | 41, 3, 7 => -30946
  | 11, 3, 11 => 376
  | 11, 3, 13 => -1202
  | 4, 8, 11 => 3480
  | 11, 4, 11 => -444
  | 11, 4, 14 => 2207
  | 11, 4, 13 => 4288
  | 7, 5, 5 => 1028
  | 11, 11, 14 => -376
  | 11, 11, 13 => -1578
  | _, _, _ => 0

def mark (f a : ℕ) : ℕ := if f = 4 ∧ a = 2 then 53 else max 3 a

def bonus (f a b : ℕ) : ℤ :=
  if useFace f then triangle f (min (mark f a) (mark f b)) (max (mark f a) (mark f b))
  else 0

def link (f g x y : ℕ) : ℤ :=
  if useFace f ∧ useFace g then
    (if g = 4 then square f (min x y) (max x y) else 0) -
    (if f = 4 then square g (min y x) (max y x) else 0)
  else 0

def pay (f g u a v b : ℕ) : ℤ :=
  if f = 3 then -bonus g v u
  else if g = 3 then bonus f a b
  else link f g (flag f g u a) (flag f g v b)

lemma pay_ok : cancels pay := by
  intro f g u a v b
  by_cases hf : f = 3
  · subst f
    by_cases hg : g = 3
    · subst g; simp [pay, bonus, useFace]
    simp [pay, hg]
  by_cases hg : g = 3
  · simp [pay, hf, hg]
  have flipFlag (f g u a : ℕ) : flag g f a u = flag f g u a := Nat.add_comm _ _
  simp only [pay, if_neg hf, if_neg hg, flipFlag f g v b, flipFlag f g u a, link,
    and_comm (a := useFace g = true)]
  split <;> simp

def codes := [0,1,2,4,5,6,7,8,11,13,14,19,40,41,42]
def largeCodes := [4,5,6,7,8,11,13,14,19,40,41,42]

lemma large {x : ℕ} (h : valid x) (hx : ¬x ≤ 2) : x ∈ largeCodes := by
  change x ∈ 0 :: 1 :: 2 :: largeCodes at h
  simp only [List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h <;> omega

lemma flag_lt (f g u a : ℕ) : flag f g u a < 2 := by
  unfold flag feat
  split_ifs <;> omega

def checkMarks (f : ℕ) : Bool :=
  codes.all fun a => codes.all fun b =>
    let i := marked f (pr b) a
    let j := marked f (pr a) b
    decide (i < width f ∧ j < width f ∧ edge f i j ≤ bonus f a b)

def checkPlain (f : ℕ) : Bool :=
  largeCodes.all fun g => (List.range 2).all fun x => (List.range 2).all fun y =>
    let i := plain f g x
    let j := plain f g y
    decide (i < width f ∧ j < width f ∧ edge f i j ≤ link f g x y)

-- A boundary step traverses a corner and then an edge. Minimize over
-- their shared label to obtain a lower bound from one corner to the next.
def matrix (f : ℕ) : DP.Matrix :=
  DP.mul (width f) (raw (cornerData f) (width f)) (raw (edgeData f) (width f))

def checkFace (f : ℕ) : Bool :=
  checkMarks f && checkPlain f && DP.check (width f) f (matrix f)

lemma edge_le {f : ℕ} (h : checkFace f = true)
    (u v : ℕ) {g a k b : ℕ} (hg : valid g) (ha : valid a) (hk : valid k) (hb : valid b)
    (hf : f ≠ 3)
    (he : max 3 g = max 3 k) (h1 : g ≤ 2 → g = pr b) (h2 : k ≤ 2 → k = pr a) :
    side f u g a < width f ∧ side f v k b < width f ∧
    edge f (side f u g a) (side f v k b) ≤ pay f (max 3 g) u a v b := by
  simp only [checkFace, Bool.and_eq_true] at h
  have hg3 : g ≠ 3 := by rintro rfl; exact absurd hg (by unfold valid; decide)
  have hk3 : k ≠ 3 := by rintro rfl; exact absurd hk (by unfold valid; decide)
  by_cases h₀ : g ≤ 2
  · have h₁ : k ≤ 2 := by omega
    have hm := List.all_eq_true.mp (List.all_eq_true.mp h.1.1 a ha) b hb
    simp only [side, if_pos h₀, if_pos h₁, pay, if_neg hf,
      show max 3 g = 3 by omega]
    rw [h1 h₀, h2 h₁]
    exact of_decide_eq_true hm
  · have heq : g = k := by omega
    subst k
    have hm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      h.1.2 g (large hg h₀)) _ (List.mem_range.mpr (flag_lt f g u a))) _
        (List.mem_range.mpr (flag_lt f g v b))
    simp only [side, if_neg h₀, pay, if_neg hf, show max 3 g = g by omega, if_neg hg3]
    exact of_decide_eq_true hm

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma vc : Vertex.check price = true := by
  simp only [Vertex.check, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested4 : checkFace 4 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested5 : checkFace 5 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested7 : checkFace 7 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested11 : checkFace 11 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested13 : checkFace 13 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested19 : checkFace 19 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested40 : checkFace 40 = true := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
lemma tested41 : checkFace 41 = true := by decide +kernel

-- A triangular side facing another triangle has two ternary labels.
-- Reversing it exchanges them. Other sides only need the face class.
lemma triLabel {g a : ℕ} (hg : valid g) (ha : valid a) :
    tri g a < 21 ∧ label (tri g a) = g := by
  have t : (codes.all fun u => codes.all fun w =>
      decide (tri u w < 21 ∧ label (tri u w) = u)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t g hg) a ha)

lemma triFlip {g a k b : ℕ} (hg : valid g) (hk : valid k)
    (he : max 3 g = max 3 k) (h1 : g ≤ 2 → g = pr b) (h2 : k ≤ 2 → k = pr a) :
    tri k b = flip (tri g a) := by
  have hg3 : g ≠ 3 := by rintro rfl; exact absurd hg (by unfold valid; decide)
  have hk3 : k ≠ 3 := by rintro rfl; exact absurd hk (by unfold valid; decide)
  by_cases hx : g ≤ 2
  · have hy : k ≤ 2 := by omega
    simp only [flip, tri, if_pos hx, if_pos hy, ← h1 hx, ← h2 hy]
    split <;> omega
  · have h : g = k := by omega
    subst k
    simp only [flip, tri, if_neg hx]
    split <;> omega

def step3 (i j k : ℕ) : ℤ :=
  corner 3 (flip i) j - bonus (max 3 (label j)) (label k) (label (flip i))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
lemma triangle_ok {i j k : ℕ} (hi : i < 21) (hj : j < 21) (hk : k < 21) :
    0 ≤ step3 i j k + step3 j k i + step3 k i j := by
  have h : ((List.range 21).all fun a => (List.range 21).all fun b =>
      (List.range 21).all fun c =>
        decide (0 ≤ step3 a b c + step3 b c a + step3 c a b)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    h _ (List.mem_range.mpr hi)) _ (List.mem_range.mpr hj)) _ (List.mem_range.mpr hk))

lemma triStep {a b c d e dn prev : ℕ}
    (hc : max 3 c = 3) (hb : valid b) (ha : valid a) (hd : valid d) (he : valid e)
    (hprev : tri b a = flip prev)
    {en : ℕ} (hdn : valid dn) (hen : valid en) (an : ℕ) :
    price a b c d e + pay (max 3 c) (max 3 d) b e dn an =
      step3 prev (tri d e) (tri dn en) := by
  simp only [step3, price, pay, hc, ite_true, ← hprev, (triLabel hb ha).2,
    (triLabel hd he).2, (triLabel hdn hen).2, sub_eq_add_neg]

-- The face code retains the exact size on every active face. All remaining
-- faces have zero corner charges and zero transfers.
lemma face_cases {m : ℕ} (hm : 3 ≤ m) (hb : m ≤ 104) :
    let f := max 3 (Vertex.code m 0)
    (m = 3 ∧ f = 3) ∨
    (m = f ∧ f ≠ 3 ∧ useFace f = true ∧ checkFace f = true) ∨
    (f ≠ 3 ∧ useFace f = false) := by
  have test : ((List.range 105).all fun i =>
      let j := max 3 (Vertex.code i 0)
      decide (i < 3 ∨ (i = 3 ∧ j = 3) ∨
        (i = j ∧ j ≠ 3 ∧ useFace j = true ∧ j ∈ [4,5,7,11,13,19,40,41]) ∨
        (j ≠ 3 ∧ useFace j = false))) = true := by decide +kernel
  have r := of_decide_eq_true (List.all_eq_true.mp test m (List.mem_range.mpr (Nat.lt_succ_of_le hb)))
  intro f
  change m < 3 ∨ (m = 3 ∧ f = 3) ∨
    (m = f ∧ f ≠ 3 ∧ useFace f = true ∧ f ∈ [4,5,7,11,13,19,40,41]) ∨
    (f ≠ 3 ∧ useFace f = false) at r
  rcases r with han | h | ⟨h,hf,hu,hs⟩ | h
  · omega
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h,hf,hu,?_⟩)
    have aux : ∀ i ∈ [4,5,7,11,13,19,40,41], checkFace i = true := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact tested4
      · exact tested5
      · exact tested7
      · exact tested11
      · exact tested13
      · exact tested19
      · exact tested40
      · exact tested41
    exact aux f hs
  · exact Or.inr (Or.inr h)

lemma verified : cycles price pay := by
  intro m hm hb a b c d e ha hB _ hd he hc adjacent tr tl ca cb _ cd ce
  let f := max 3 (Vertex.code m 0)
  change ∀ i, max 3 (c i) = f at hc
  rcases face_cases hm hb with ⟨hm3, hf⟩ | ⟨hmf, hf, hu, hcheck⟩ | ⟨hf, hu⟩
  · subst m
    have h3 (i : ℕ) : max 3 (c i) = 3 := (hc i).trans hf
    have fl (i : ℕ) : tri (b (i+1)) (a (i+1)) = flip (tri (d i) (e i)) :=
      triFlip (hd i) (hB _) (adjacent i) (tr i) (tl i)
    have fl0 : tri (b 0) (a 0) = flip (tri (d 2) (e 2)) := by rw [← ca, ← cb]; exact fl 2
    have lt (i : ℕ) := (triLabel (hd i) (he i)).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [triStep (h3 0) (hB 0) (ha 0) (hd 0) (he 0) fl0 (hd 1) (he 1),
      triStep (h3 1) (hB 1) (ha 1) (hd 1) (he 1) (fl 0) (hd 2) (he 2),
      triStep (h3 2) (hB 2) (ha 2) (hd 2) (he 2) (fl 1) (hd 3) (he 3), cd, ce]
    exact triangle_ok (lt 2) (lt 0) (lt 1)
  · let x (i : ℕ) := side f (d i) (b i) (a i)
    let y (i : ℕ) := side f (b i) (d i) (e i)
    have ok (i : ℕ) : y i < width f ∧ x (i+1) < width f ∧
        edge f (y i) (x (i+1)) ≤ pay f (max 3 (d i)) (b i) (e i) (d (i+1)) (a (i+1)) :=
      edge_le hcheck (b i) (d (i+1)) (hd i) (he i) (hB _) (ha _) hf (adjacent i) (tr i) (tl i)
    have closed : x m = x 0 := by simp only [x, ca, cb, cd]
    have bound (i : ℕ) : x i < width f := by
      cases i with
      | zero =>
        have t := (ok (m-1)).2.1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m), closed] at t
        exact t
      | succ j => exact (ok j).2.1
    have pass : DP.check (width f) m (matrix f) = true := by
      have q : DP.check (width f) f (matrix f) = true := by
        simp only [checkFace, Bool.and_eq_true] at hcheck
        exact hcheck.2
      exact (congrArg (fun k => DP.check (width f) k (matrix f)) hmf).trans q
    apply (DP.good _ _ _ pass x bound closed).trans
    apply Finset.sum_le_sum
    intro i _
    change f ≠ 3 at hf
    change useFace f = true at hu
    simp only [price, hc, if_neg hf, if_pos hu]
    unfold matrix DP.mul
    rw [DP.tab_eq _ (bound i) (bound (i+1))]
    have h₁ := DP.through_le (raw (cornerData f) (width f)) (raw (edgeData f) (width f))
      (x i) (x (i+1)) (ok i).1
    have h₂ := (ok i).2.2
    change _ ≤ corner f (x i) (y i) + _
    unfold corner readCharge
    unfold edge readCharge at h₂
    omega
  · apply Finset.sum_nonneg
    intro i _
    change f ≠ 3 at hf
    change useFace f = false at hu
    simp only [price, hc, if_neg hf, hu, pay]
    simp [link, bonus, hu]
end Cert

namespace Map
variable (M : Map G)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-what-is-the-largest-graph-of-positive-curvature.R2.H2.lean (via LTS Wiki)
-- Sum each face inequality once, using the boundary steps as the fiber.
lemma sumBoundary [DecidableRel G.Adj] (u : G.Dart → ℤ)
    (hu : ∀ d : G.Dart, 0 ≤ ∑ i ∈ Finset.range (M.f d), u ((M.p ^ i) d)) :
    0 ≤ ∑ d, u d := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid M.p)
  let q : G.Dart → Q := Quotient.mk _
  let : Finite Q := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise Finset.univ q]
  refine Finset.sum_nonneg fun a _ => ?_
  obtain ⟨d, rfl⟩ := Quotient.mk_surjective a
  apply le_trans (hu d)
  apply le_of_eq
  refine Finset.sum_bij (fun i _ => (M.p ^ i) d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (show q d = q ((M.p ^ i) d) from
      Quotient.sound (sameCycle_iff_exists_nat_pow.mpr ⟨i, rfl⟩)).symm
  · exact fun _ hi _ hj => M.pinj d (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro e he
    have ecy : M.p.SameCycle d e := Quotient.exact (Finset.mem_filter.mp he).2.symm
    obtain ⟨i, rfl⟩ := sameCycle_iff_exists_nat_pow.mp ecy
    refine ⟨i % M.f d, Finset.mem_range.mpr (Nat.mod_lt _ (by have := M.fmin d; omega)), ?_⟩
    have hh (l : ℕ) : (M.p ^ (M.f d * l)) d = d := by
      induction l with
      | zero => simp
      | succ l ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, M.pper, ih]
    conv_rhs => rw [← Nat.mod_add_div i (M.f d), pow_add, Equiv.Perm.mul_apply, hh]

-- Transfers across the two sides of each edge cancel in the full sum.
lemma discharge (fee flow : G.Dart → ℤ)
    (hv : ∀ d : G.Dart, 1000000 * M.k d.fst - 9580 ≥
      ∑ i ∈ Finset.range (M.deg d.fst), (fee ((M.r ^ i) d) : ℚ))
    (hs : ∀ d : G.Dart, flow d + flow d.symm = 0)
    (hp : ∀ d : G.Dart, 0 ≤
      ∑ i ∈ Finset.range (M.f d), (fee ((M.p ^ i) d) + flow ((M.p ^ i) d))) :
    n ≤ 208 := by
  classical
  let flip : Equiv.Perm G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm, SimpleGraph.Dart.symm_involutive,
      SimpleGraph.Dart.symm_involutive⟩
  have hs' : (∑ d : G.Dart, flow d.symm) = ∑ d, flow d := Equiv.sum_comp flip flow
  have hz : ∑ d, (flow d + flow d.symm) = 0 :=
    Finset.sum_eq_zero fun d _ => hs d
  rw [Finset.sum_add_distrib, hs'] at hz
  have hp' := M.sumBoundary (fun d => fee d + flow d) hp
  rw [Finset.sum_add_distrib] at hp'
  have hn : 0 ≤ ∑ d, fee d := by omega
  have hq : 0 ≤ ∑ d, (fee d : ℚ) := by exact_mod_cast hn
  have hb : ∑ d, (fee d : ℚ) ≤ ∑ v, (1000000 * M.k v - 9580) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart => d.fst)]
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨d,rfl⟩ := M.atVertex v
    rw [M.sumAt (fun d => (fee d : ℚ))]
    exact hv d
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, M.gb, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have u : (n : ℚ) < 209 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast u)

lemma pface (d : G.Dart) (i : ℕ) : M.f ((M.p ^ i) d) = M.f d := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, M.fp, ih]

lemma otherFace (d : G.Dart) : M.f (M.r d) = M.f d.symm := by
  have h := M.fp d.symm
  change M.f (M.r d.symm.symm) = _ at h
  rwa [SimpleGraph.Dart.symm_symm] at h

lemma prevAtNext (d : G.Dart) : M.r.symm (M.p d) = d.symm :=
  M.r.symm_apply_apply d.symm

-- On a triangle the opposite edge as seen from a corner is also
-- the edge just before the reversed dart at the next corner.
lemma acrossTri (d : G.Dart) (h : M.f (M.r d) = 3) :
    M.f (M.r (M.r (M.r d).symm)) = M.f (M.r.symm d.symm) := by
  have h₃ := M.pper d.symm
  rw [← M.otherFace, h] at h₃
  simp only [pow_succ', Equiv.Perm.mul_apply, pow_zero, Equiv.Perm.one_apply] at h₃
  have ha := congrArg M.r.symm h₃
  rw [M.prevAtNext] at ha
  have hd : M.p d.symm = M.r d := by
    change M.r d.symm.symm = M.r d
    rw [SimpleGraph.Dart.symm_symm]
  rw [hd] at ha
  exact (M.otherFace (M.p (M.r d))).trans (congrArg M.f ha)

lemma codeFacts {x t : ℕ} (hx : 3 ≤ x) (ht : t ≤ 2) :
    Cert.valid (Vertex.code x t) ∧
    max 3 (Vertex.code x t) = max 3 (Vertex.code x 0) ∧
    Cert.pr (Vertex.code x t) = Cert.pr (Vertex.code x 0) ∧
    (Vertex.code x t ≤ 2 → x = 3 ∧ Vertex.code x t = t) := by
  by_cases h : x = 3
  · subst x
    unfold Cert.valid
    interval_cases t <;> decide
  have hvalid : Cert.valid (Vertex.code x t) := by
    simp only [Cert.valid, List.mem_cons, List.not_mem_nil, or_false]
    unfold Vertex.code
    split_ifs <;> omega
  have he : Vertex.code x t = Vertex.code x 0 := by simp only [Vertex.code, if_neg h]
  refine ⟨hvalid, by rw [he], by rw [he], ?_⟩
  unfold Vertex.code
  split_ifs <;> omega

-- At a triangular corner record the class of the face across
-- the opposite edge. Elsewhere the class is ignored by the code.
noncomputable def cornerTag (d : G.Dart) : ℕ :=
  Cert.pr (Vertex.code (M.f (M.r (M.r d.symm))) 0)

lemma tagLE (d : G.Dart) : M.cornerTag d ≤ 2 := by
  unfold cornerTag Cert.pr
  split_ifs <;> decide

noncomputable def letter (d : G.Dart) : ℕ :=
  Vertex.code (M.f d) (M.cornerTag d)

lemma letterOK (d : G.Dart) : Cert.valid (M.letter d) :=
  (codeFacts (M.fmin d) (M.tagLE d)).1

lemma letterSize (d : G.Dart) : max 3 (M.letter d) = max 3 (Vertex.code (M.f d) 0) :=
  (codeFacts (M.fmin d) (M.tagLE d)).2.1

lemma nextSize (d : G.Dart) : max 3 (M.letter (M.r d)) = max 3 (M.letter d.symm) := by
  rw [M.letterSize, M.letterSize, M.otherFace]

lemma rightTag (d : G.Dart) (h : M.letter (M.r d) ≤ 2) :
    M.letter (M.r d) = Cert.pr (M.letter (M.r.symm d.symm)) := by
  obtain ⟨hx,ht⟩ := (codeFacts (M.fmin (M.r d)) (M.tagLE (M.r d))).2.2.2 h
  have hp := (codeFacts (M.fmin (M.r.symm d.symm)) (M.tagLE (M.r.symm d.symm))).2.2.1
  unfold letter
  rw [ht, hp, cornerTag, M.acrossTri d hx]

lemma leftTag (d : G.Dart) (h : M.letter d.symm ≤ 2) :
    M.letter d.symm = Cert.pr (M.letter (M.r (M.r d))) := by
  have ht := ((codeFacts (M.fmin d.symm) (M.tagLE d.symm)).2.2.2 h).2
  have hp := (codeFacts (M.fmin (M.r (M.r d))) (M.tagLE (M.r (M.r d)))).2.2.1
  unfold letter
  rw [ht, hp, cornerTag, SimpleGraph.Dart.symm_symm]

noncomputable def cornerFee (price : Vertex.Price) (d : G.Dart) : ℤ :=
  price (M.letter (M.r.symm (M.r.symm d))) (M.letter (M.r.symm d)) (M.letter d)
    (M.letter (M.r d)) (M.letter (M.r (M.r d)))

noncomputable def transfer (pay : Cert.Transfer) (d : G.Dart) : ℤ :=
  pay (max 3 (M.letter d)) (max 3 (M.letter d.symm))
    (M.letter (M.r.symm d)) (M.letter (M.r (M.r d)))
    (M.letter (M.r (M.r d.symm))) (M.letter (M.r.symm d.symm))

lemma transferZero (pay : Cert.Transfer) (hcan : Cert.cancels pay) (d : G.Dart) :
    M.transfer pay d + M.transfer pay d.symm = 0 := by
  unfold transfer
  rw [SimpleGraph.Dart.symm_symm]
  exact hcan _ _ _ _ _ _

lemma faceCost (hf : ∀ d, M.f d ≤ 104) (price : Vertex.Price) (pay : Cert.Transfer)
    (hcyc : Cert.cycles price pay) (x : G.Dart) :
    0 ≤ ∑ i ∈ Finset.range (M.f x),
      (M.cornerFee price ((M.p ^ i) x) + M.transfer pay ((M.p ^ i) x)) := by
  let t := fun i : ℕ => (M.p ^ i) x
  let a := fun i => M.letter (M.r.symm (M.r.symm (t i)))
  let b := fun i => M.letter (M.r.symm (t i))
  let c := fun i => M.letter (t i)
  let d := fun i => M.letter (M.r (t i))
  let e := fun i => M.letter (M.r (M.r (t i)))
  have last : t (M.f x) = t 0 := by simp only [t, M.pper, pow_zero, Equiv.Perm.one_apply]
  have step (i : ℕ) : t (i+1) = M.p (t i) := by
    simp only [t, pow_succ', Equiv.Perm.mul_apply]
  have mid (i : ℕ) : max 3 (c i) = max 3 (Vertex.code (M.f x) 0) := by
    simp only [c, t, M.letterSize, M.pface]
  have adjacent (i : ℕ) : max 3 (d i) = max 3 (b (i+1)) := by
    simp only [d, b, step, M.prevAtNext, M.nextSize]
  have right (i : ℕ) : d i ≤ 2 → d i = Cert.pr (a (i+1)) := by
    simp only [a, d, step, M.prevAtNext]
    exact M.rightTag (t i)
  have left (i : ℕ) : b (i+1) ≤ 2 → b (i+1) = Cert.pr (e i) := by
    simp only [b, e, step, M.prevAtNext]
    exact M.leftTag (t i)
  have h := hcyc (M.f x) (M.fmin x) (hf x) a b c d e
    (fun i => M.letterOK _) (fun i => M.letterOK _) (fun i => M.letterOK _)
    (fun i => M.letterOK _) (fun i => M.letterOK _) mid adjacent right left
    (by simp only [a, last]) (by simp only [b, last]) (by simp only [c, last])
    (by simp only [d, last]) (by simp only [e, last])
  apply h.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [a, b, c, d, e, step, M.prevAtNext, M.nextSize]
  rfl

lemma finish (hf : ∀ d, M.f d ≤ 104) (price : Vertex.Price) (pay : Cert.Transfer)
    (hcost : Vertex.check price = true) (hcan : Cert.cancels pay)
    (hcyc : Cert.cycles price pay) : n ≤ 208 :=
  M.discharge (M.cornerFee price) (M.transfer pay)
    (Vertex.cost M hf M.cornerTag M.tagLE price hcost)
    (M.transferZero pay hcan) (M.faceCost hf price pay hcyc)

end Map

end PCC

theorem OMA.solution : OMA.R_opg_what_is_the_largest_graph_of_positive_curvature_R1.H2 := by
  intro n G hp
  obtain ⟨r, hr, he, hf, hk⟩ := hp.2.2.2
  let M : PCC.Map G := ⟨hp, r, hr, he, hf, hk⟩
  exact M.finish (PCC.noBig M) PCC.Cert.price PCC.Cert.pay PCC.Cert.vc
    PCC.Cert.pay_ok PCC.Cert.verified
