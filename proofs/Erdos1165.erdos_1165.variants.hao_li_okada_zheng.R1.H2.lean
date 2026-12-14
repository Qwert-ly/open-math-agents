import OMAReductions.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1

/-!
Four favourite sites at a prescribed height, after Hao, Li, Okada and Zheng,
arXiv:2409.00995, Proposition 4.7. We prove the summability directly.

Use a block length N with (log N)² / π close to m + 1, and k of order m^(1/32).
The finite Green function gives two exponential tests. A capped potential at
each distance scale controls the cost of visiting a pair of sites very often.
A second moment argument and independent blocks then bound the probability
that the walk has still not exceeded m by the chosen horizon.

Another test remembers the last two sites to control an excess of short
backtracks. On the remaining paths, stop at the fourth site reaching m.
Inserting backtracks at three earlier sites gives a factor of order k^11
for each site. The endpoint still reaches m for the first time and at most
seven sites have reached m, which bounds the total mass of the images.
This gives an O(m^(-33/32)) bound for the probability of a tie.
-/

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1165.erdos_1165.variants.hao_li_okada_zheng.R1.H3.lean (via LTS Wiki)

open Erdos1165 MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Function

namespace Astra.Walk

-- Position after a given number of steps.
def pos (y : ℕ → ℤ × ℤ) (t : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range t, y i

-- Number of visits to the origin at times `0, …, n`.
def visits (y : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun t ↦ pos y t = 0).card

def sh (t : ℕ) (y : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ y (t + i)

def path {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (ω : Ω) : ℕ → ℤ × ℤ := fun i ↦ X i ω

-- `A` depends only on the first `m` coordinates.
def Det (m : ℕ) (A : Set (ℕ → ℤ × ℤ)) : Prop :=
  ∀ y y' : ℕ → ℤ × ℤ, (∀ i < m, y i = y' i) → y ∈ A → y' ∈ A

lemma pos_shift (y : ℕ → ℤ × ℤ) (t s : ℕ) : pos y (t + s) = pos y t + pos (sh t y) s :=
  Finset.sum_range_add _ _ _

lemma pos_congr {y y' : ℕ → ℤ × ℤ} {m t : ℕ} (h : ∀ i < m, y i = y' i) (ht : t ≤ m) :
    pos y t = pos y' t :=
  Finset.sum_congr rfl fun i hi ↦ h i (by rw [Finset.mem_range] at hi; omega)

lemma visits_congr {y y' : ℕ → ℤ × ℤ} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    visits y n = visits y' n := by
  unfold visits
  congr 1
  refine Finset.filter_congr fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [pos_congr h (by omega)]

-- extension by zero of a finite window
def ext (m : ℕ) (z : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ := fun i ↦ if h : i < m then z ⟨i, h⟩ else 0

lemma map_window {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (n j : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ X (j + i) ω) ℙ =
      Measure.pi (fun _ : Fin n ↦ Measure.map (X 0) ℙ) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ X (j + i)) ℙ :=
    hX.indep.precomp (g := fun i : Fin n ↦ j + (i : ℕ)) fun a b h ↦ Fin.ext (by simpa using h)
  rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i ↦ (hX.measurable _).aemeasurable).mp hind]
  congr 1
  funext i
  exact Eq.trans (hX.isUniform (j + i)) (Eq.symm (hX.isUniform 0))

lemma det_pre {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A)
    (j : ℕ) : {ω | sh j (path X ω) ∈ A} =
      (fun ω (i : Fin m) ↦ X (j + i) ω) ⁻¹' {z | ext m z ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]
  · exact hA _ _ fun i hi ↦ by simp [ext, hi, sh, path]

lemma meas_window {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (m j : ℕ) :
    Measurable (fun ω (i : Fin m) ↦ X (j + i) ω) :=
  measurable_pi_iff.mpr fun _ ↦ hX.measurable _

lemma det_meas {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det m A) (j : ℕ) :
    MeasurableSet {ω | sh j (path X ω) ∈ A} := by
  rw [det_pre X hA j]
  exact meas_window hX m j (Set.to_countable _).measurableSet

lemma sh_zero (y : ℕ → ℤ × ℤ) : sh 0 y = y := funext fun i ↦ by simp [sh]

lemma path_eq {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) (A : Set (ℕ → ℤ × ℤ)) :
    {ω | path X ω ∈ A} = {ω | sh 0 (path X ω) ∈ A} := by
  simp only [sh_zero]

-- fixed-time Markov property: shifting does not change probabilities
lemma prob_shift {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {m : ℕ} {A : Set (ℕ → ℤ × ℤ)}
    (hA : Det m A) (j : ℕ) :
    ℙ {ω | sh j (path X ω) ∈ A} = ℙ {ω | path X ω ∈ A} := by
  have hT : MeasurableSet {z : Fin m → ℤ × ℤ | ext m z ∈ A} := (Set.to_countable _).measurableSet
  rw [path_eq, det_pre X hA, det_pre X hA, ← Measure.map_apply (meas_window hX m j) hT,
    ← Measure.map_apply (meas_window hX m 0) hT, map_window hX, map_window hX]

end Astra.Walk

namespace Astra.Walk

lemma preA {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t : ℕ} {A : Set (ℕ → ℤ × ℤ)} (hA : Det t A) :
    {ω | path X ω ∈ A} = (fun ω (i : Finset.range t) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : i ∈ Finset.range t then z ⟨i, h⟩ else 0) ∈ A} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · exact hA _ _ fun i hi ↦ by simp [hi, path]
  · exact hA _ _ fun i hi ↦ by simp [hi, path]

lemma preB {Ω : Type} (X : ℕ → Ω → ℤ × ℤ) {t s : ℕ} {B : Set (ℕ → ℤ × ℤ)} (hB : Det s B) :
    {ω | sh t (path X ω) ∈ B} = (fun ω (i : Finset.Ico t (t + s)) ↦ X i ω) ⁻¹'
      {z | (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then z ⟨t + i, h⟩ else 0) ∈ B} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have key : ∀ i < s, sh t (path X ω) i =
      (fun i ↦ if h : t + i ∈ Finset.Ico t (t + s) then
        (fun (i : Finset.Ico t (t + s)) ↦ X i ω) ⟨t + i, h⟩ else 0) i := by
    intro i hi
    have hm : t + i ∈ Finset.Ico t (t + s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp [hm, sh, path]
  constructor
  · exact hB _ _ key
  · exact hB _ _ fun i hi ↦ (key i hi).symm

-- independence of disjoint blocks, combined with the Markov property
lemma prob_block {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) {t s : ℕ}
    {A B : Set (ℕ → ℤ × ℤ)} (hA : Det t A) (hB : Det s B) :
    ℙ {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      ℙ {ω | path X ω ∈ A} * ℙ {ω | path X ω ∈ B} := by
  have hdisj : Disjoint (Finset.range t) (Finset.Ico t (t + s)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_range] at ha
    rw [Finset.mem_Ico] at hb
    omega
  have hind := hX.indep.indepFun_finset (Finset.range t) (Finset.Ico t (t + s)) hdisj
    hX.measurable
  have hset : {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} =
      {ω | path X ω ∈ A} ∩ {ω | sh t (path X ω) ∈ B} := rfl
  rw [hset, ← prob_shift hX hB t, preA X hA, preB X hB]
  exact hind.measure_inter_preimage_eq_mul _ _ (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet

end Astra.Walk

namespace Astra.Walk

-- number of `±1` paths of length `t` ending at `u`
def c : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | t + 1, u => c t (u - 1) + c t (u + 1)

lemma c_neg : ∀ (t : ℕ) (u : ℤ), u < -(t : ℤ) → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_neg t (u - 1) (by push_cast at h; omega), c_neg t (u + 1) (by push_cast at h; omega)]

lemma c_odd : ∀ (t : ℕ) (u : ℤ), ((t : ℤ) + u) % 2 = 1 → c t u = 0
  | 0, u, h => by simp [c]; omega
  | t + 1, u, h => by
    simp only [c]
    rw [c_odd t (u - 1) (by push_cast at h; omega), c_odd t (u + 1) (by push_cast at h; omega)]

lemma c_choose : ∀ (t i : ℕ), c t (2 * (i : ℤ) - t) = t.choose i
  | 0, i => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [c]
    · simp [c, Nat.choose_eq_zero_of_lt h]; omega
  | t + 1, 0 => by
    simp only [c, Nat.choose_zero_right]
    rw [c_neg t _ (by push_cast; omega)]
    have := c_choose t 0
    simp only [Nat.choose_zero_right] at this
    rw [show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - (t : ℤ) by
      push_cast; ring, this]
  | t + 1, i + 1 => by
    simp only [c, Nat.choose_succ_succ]
    have h1 := c_choose t i
    have h2 := c_choose t (i + 1)
    rw [show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (i : ℤ) - t by push_cast; ring,
      show (2 * ((i + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((i + 1 : ℕ) : ℤ) - t by
        push_cast; ring, h1, h2]

lemma c_even (j : ℕ) : c (2 * j) 0 = j.centralBinom := by
  have := c_choose (2 * j) j
  rw [show (2 * (j : ℤ) - ((2 * j : ℕ) : ℤ)) = 0 by push_cast; ring] at this
  rw [this, Nat.centralBinom_eq_two_mul_choose]

-- the 2D count factorizes after the 45 degree rotation
lemma c_step (t : ℕ) (a b : ℤ) :
    c (t + 1) (a + b) * c (t + 1) (a - b) =
      c t ((a - 1) + b) * c t ((a - 1) - b) + c t ((a + 1) + b) * c t ((a + 1) - b) +
      c t (a + (b - 1)) * c t (a - (b - 1)) + c t (a + (b + 1)) * c t (a - (b + 1)) := by
  simp only [c]
  rw [show a - 1 + b = a + b - 1 by ring, show a - 1 - b = a - b - 1 by ring,
    show a + 1 + b = a + b + 1 by ring, show a + 1 - b = a - b + 1 by ring,
    show a + (b - 1) = a + b - 1 by ring, show a - (b - 1) = a - b + 1 by ring,
    show a + (b + 1) = a + b + 1 by ring, show a - (b + 1) = a - b - 1 by ring]
  ring

end Astra.Walk

namespace Astra.Walk

def stepsF : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

lemma steps_eq : steps = (stepsF : Set (ℤ × ℤ)) := by
  simp [steps, stepsF]

lemma prob_step {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) (S : Set (ℤ × ℤ)) :
    ℙ (X k ⁻¹' S) = (4 : ℝ≥0∞)⁻¹ * Measure.count (steps ∩ S) := by
  have hu : Measure.map (X k) ℙ = ProbabilityTheory.cond Measure.count steps := hX.isUniform k
  rw [← Measure.map_apply (hX.measurable k) (Set.to_countable S).measurableSet, hu,
    ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet, steps_eq,
    Measure.count_apply_finset]
  rfl

lemma prob_step_eq {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) {e : ℤ × ℤ} (he : e ∈ steps) :
    ℙ (X k ⁻¹' {e}) = (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_step hX, Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr he),
    Measure.count_singleton, mul_one]

lemma prob_step_bad {Ω : Type} [MeasureSpace Ω] {X : ℕ → Ω → ℤ × ℤ}
    (hX : IsSimpleRandomWalkSteps X) (k : ℕ) : ℙ (X k ⁻¹' stepsᶜ) = 0 := by
  rw [prob_step hX, Set.inter_compl_self, measure_empty, mul_zero]

lemma det_pos (t : ℕ) (z : ℤ × ℤ) : Det t {y | pos y t = z} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← pos_congr h le_rfl, hy]

lemma det_zero (e : ℤ × ℤ) : Det 1 {y | y 0 = e} := fun y y' h hy ↦ by
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← h 0 one_pos, hy]

lemma prob_pos_step {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) (t : ℕ) (x e : ℤ × ℤ)
    (he : e ∈ steps) :
    ℙ {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}} =
      ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ := by
  rw [prob_block hX (det_pos t (x - e)) (det_zero e)]
  congr 1
  exact prob_step_eq hX 0 he

lemma pos_succ (y : ℕ → ℤ × ℤ) (t : ℕ) : pos y (t + 1) = pos y t + y t :=
  Finset.sum_range_succ _ _

-- the return probability bound, in counting form
lemma prob_pos_le {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ} (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t ≤
      ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞)
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      simp only [c, add_zero, sub_self, if_true, mul_one, Nat.cast_one]
      exact prob_le_one
    · have : {ω | pos (path X ω) 0 = (a, b)} = ∅ := by
        ext ω
        simp only [pos, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact fun h' ↦ h h'.symm
      rw [this, measure_empty]
      simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hsub : {ω | pos (path X ω) (t + 1) = x} ⊆
        (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ∪ X t ⁻¹' stepsᶜ := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ] at hω
      by_cases hs : X t ω ∈ steps
      · have hx : pos (path X ω) t = x - X t ω := by rw [← hω]; simp [path]
        have hE : ω ∈ E (X t ω) := ⟨hx, rfl⟩
        simp only [steps, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with h | h | h | h <;> rw [h] at hE <;> simp [hE]
      · exact Or.inr hs
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) ≤
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      apply le_of_eq
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hm : ℙ {ω | pos (path X ω) (t + 1) = x} ≤
        ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) := by
      refine (measure_mono hsub).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [prob_step_bad hX t, add_zero]
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      refine (measure_union_le _ _).trans ?_
      gcongr ?_ + _
      exact measure_union_le _ _
    calc ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1)
        ≤ (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) :=
          by gcongr
      _ = ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by ring
      _ ≤ ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
        gcongr
        · refine (hE _ h1).trans ?_
          have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h2).trans ?_
          have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h3).trans ?_
          have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
        · refine (hE _ h4).trans ?_
          have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_le hX t _ _
      _ = ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞) := by
        rw [c_step]; push_cast; ring

end Astra.Walk

namespace Astra.Walk

lemma cb_sq_le (j : ℕ) (hj : 1 ≤ j) :
    ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j ≤ 1 / (Real.pi * j) := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.le_W j
  have h1 : Real.pi * j / (2 * j + 1) ≤ (2 * (j : ℝ) + 1) / (2 * j + 2) * (Real.pi / 2) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (j : ℝ) + 1) * Real.pi * (2 * j + 1) =
        Real.pi * j * ((2 * j + 2) * 2) + Real.pi := by ring
    rw [this]
    linarith [Real.pi_pos]
  have h2 : Real.pi * j ≤ Real.Wallis.W j * (2 * j + 1) := by
    have := h1.trans hle
    rwa [div_le_iff₀ (by positivity)] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc (j.centralBinom : ℝ) ^ 2 * (Real.pi * j)
      ≤ (j.centralBinom : ℝ) ^ 2 * (Real.Wallis.W j * (2 * j + 1)) := by gcongr
    _ = Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by ring

-- return probability, as a real number
noncomputable def u {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : ℝ :=
  (ℙ {ω | pos (path X ω) t = 0}).toReal

lemma u_nonneg {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (t : ℕ) : 0 ≤ u X t :=
  ENNReal.toReal_nonneg

end Astra.Walk
namespace Astra.Walk

def NoRet (m : ℕ) : Set (ℕ → ℤ × ℤ) := {y | ∀ s, 1 ≤ s → s ≤ m → pos y s ≠ 0}

def FR (t : ℕ) : Set (ℕ → ℤ × ℤ) := {y | pos y t = 0 ∧ ∀ s, 1 ≤ s → s < t → pos y s ≠ 0}

def Vis (n k : ℕ) : Set (ℕ → ℤ × ℤ) := {y | k ≤ visits y n}

lemma det_noRet (m : ℕ) : Det m (NoRet m) := fun y y' h hy s h1 h2 ↦ by
  rw [← pos_congr h h2]; exact hy s h1 h2

lemma det_FR (t : ℕ) : Det t (FR t) := fun y y' h hy ↦
  ⟨by rw [← pos_congr h le_rfl]; exact hy.1,
   fun s h1 h2 ↦ by rw [← pos_congr h h2.le]; exact hy.2 s h1 h2⟩

lemma det_vis (n k : ℕ) : Det n (Vis n k) := fun y y' h hy ↦ by
  simp only [Vis, Set.mem_ofPred_eq] at hy ⊢
  rw [← visits_congr h]; exact hy

lemma pos_zero (y : ℕ → ℤ × ℤ) : pos y 0 = 0 := by simp [pos]

lemma pos_sh (y : ℕ → ℤ × ℤ) {t : ℕ} (ht : pos y t = 0) (s : ℕ) :
    pos (sh t y) s = pos y (t + s) := by
  rw [pos_shift, ht, zero_add]

lemma sum_pairs (u : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range (2 * M + 1), u t =
      u 0 + ∑ j ∈ Finset.range M, (u (2 * j + 1) + u (2 * j + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring_nf

noncomputable def q {Ω : Type} [MeasureSpace Ω] (X : ℕ → Ω → ℤ × ℤ) (m : ℕ) : ℝ :=
  (ℙ {ω | path X ω ∈ NoRet m}).toReal

variable {Ω : Type} [MeasureSpace Ω]
    {X : ℕ → Ω → ℤ × ℤ}

lemma q_nonneg (m : ℕ) : 0 ≤ q X m := ENNReal.toReal_nonneg

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

lemma q_anti : Antitone (q X) := by
  intro a b hab
  unfold q
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω s h1 h2 ↦ ?_)
  exact hω s h1 (h2.trans hab)

end Astra.Walk

namespace Astra.Walk.Blocks
open Astra.Walk

variable {Ω : Type} [MeasureSpace Ω]
    {X : ℕ → Ω → ℤ × ℤ}

lemma meas_block (hX : IsSimpleRandomWalkSteps X) {t s : ℕ} {A B : Set (ℕ → ℤ × ℤ)}
    (hA : Det t A) (hB : Det s B) :
    MeasurableSet {ω | path X ω ∈ A ∧ sh t (path X ω) ∈ B} := by
  have h1 : MeasurableSet {ω | path X ω ∈ A} := by rw [path_eq]; exact det_meas hX hA 0
  exact h1.inter (det_meas hX hB t)

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

-- the return probability lower bound, in counting form
lemma prob_pos_ge (hX : IsSimpleRandomWalkSteps X) :
    ∀ (t : ℕ) (a b : ℤ), ((c t (a + b) * c t (a - b) : ℕ) : ℝ≥0∞) ≤
      ℙ {ω | pos (path X ω) t = (a, b)} * 4 ^ t
  | 0, a, b => by
    simp only [pow_zero, mul_one]
    by_cases h : (a, b) = 0
    · have ha : a = 0 := congrArg Prod.fst h
      have hb : b = 0 := congrArg Prod.snd h
      subst ha hb
      have : {ω | pos (path X ω) 0 = ((0 : ℤ), (0 : ℤ))} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pos_zero]; rfl
      rw [this, measure_univ]
      simp [c]
    · have hc : c 0 (a + b) * c 0 (a - b) = 0 := by
        simp only [c]
        by_cases ha : a + b = 0
        · have : a - b ≠ 0 := by
            intro hb; apply h; ext <;> simp <;> omega
          simp [this]
        · simp [ha]
      rw [hc]; simp
  | t + 1, a, b => by
    set x : ℤ × ℤ := (a, b)
    let E : ℤ × ℤ → Set Ω := fun e ↦
      {ω | path X ω ∈ {y | pos y t = x - e} ∧ sh t (path X ω) ∈ {y | y 0 = e}}
    have hEm : ∀ e, MeasurableSet (E e) := fun e ↦ meas_block hX (det_pos t _) (det_zero e)
    have hsub : (((E (1, 0) ∪ E (-1, 0)) ∪ E (0, 1)) ∪ E (0, -1)) ⊆
        {ω | pos (path X ω) (t + 1) = x} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, pos_succ]
      have key : ∀ e, ω ∈ E e → pos (path X ω) t + path X ω t = x := by
        rintro e ⟨h1, h2⟩
        simp only [Set.mem_ofPred_eq] at h1 h2
        have : path X ω t = e := h2
        rw [h1, this]; abel
      rcases hω with ((h | h) | h) | h <;> exact key _ h
    have hd : ∀ e e', e ≠ e' → Disjoint (E e) (E e') := by
      intro e e' hne
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      exact hne ((show path X ω t = e from h1).symm.trans h2)
    have hsum : ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1)) ≤
        ℙ {ω | pos (path X ω) (t + 1) = x} := by
      refine le_trans (le_of_eq ?_) (measure_mono hsub)
      rw [measure_union _ (hEm _), measure_union _ (hEm _), measure_union _ (hEm _)]
      · exact hd _ _ (by decide)
      · exact Disjoint.union_left (hd _ _ (by decide)) (hd _ _ (by decide))
      · exact Disjoint.union_left (Disjoint.union_left (hd _ _ (by decide))
          (hd _ _ (by decide))) (hd _ _ (by decide))
    have hE : ∀ e ∈ steps, ℙ (E e) * 4 ^ (t + 1) =
        ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
      intro e he
      rw [prob_pos_step hX t x e he, pow_succ]
      calc ℙ {ω | pos (path X ω) t = x - e} * (4 : ℝ≥0∞)⁻¹ * (4 ^ t * 4)
          = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t * (4 * (4 : ℝ≥0∞)⁻¹) := by ring
        _ = ℙ {ω | pos (path X ω) t = x - e} * 4 ^ t := by
          rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h2 : ((-1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
    have h3 : ((0 : ℤ), (1 : ℤ)) ∈ steps := by simp [steps]
    have h4 : ((0 : ℤ), (-1 : ℤ)) ∈ steps := by simp [steps]
    calc ((c (t + 1) (a + b) * c (t + 1) (a - b) : ℕ) : ℝ≥0∞)
        = ((c t ((a - 1) + b) * c t ((a - 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t ((a + 1) + b) * c t ((a + 1) - b) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b - 1)) * c t (a - (b - 1)) : ℕ) : ℝ≥0∞) +
          ((c t (a + (b + 1)) * c t (a - (b + 1)) : ℕ) : ℝ≥0∞) := by
          rw [c_step]; push_cast; ring
      _ ≤ ℙ (E (1, 0)) * 4 ^ (t + 1) + ℙ (E (-1, 0)) * 4 ^ (t + 1) +
          ℙ (E (0, 1)) * 4 ^ (t + 1) + ℙ (E (0, -1)) * 4 ^ (t + 1) := by
        rw [hE _ h1, hE _ h2, hE _ h3, hE _ h4]
        gcongr
        · have : x - (1, 0) = (a - 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (-1, 0) = (a + 1, b) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, 1) = (a, b - 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
        · have : x - (0, -1) = (a, b + 1) := by simp [x]
          rw [this]; exact prob_pos_ge hX t _ _
      _ = (ℙ (E (1, 0)) + ℙ (E (-1, 0)) + ℙ (E (0, 1)) + ℙ (E (0, -1))) * 4 ^ (t + 1) := by ring
      _ ≤ ℙ {ω | pos (path X ω) (t + 1) = x} * 4 ^ (t + 1) := by gcongr

end Astra.Walk.Blocks

namespace Astra.Walk.Blocks
open Astra.Walk Real

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    {X : ℕ → Ω → ℤ × ℤ}

lemma cb_sq_ge (j : ℕ) : 1 / (π * ((j : ℝ) + 1)) ≤ ((j.centralBinom : ℝ)) ^ 2 / 16 ^ j := by
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfac : ((2 * j).factorial : ℝ) = (j.centralBinom : ℝ) * (j.factorial : ℝ) ^ 2 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at h
    rw [Nat.centralBinom_eq_two_mul_choose, ← h]
    push_cast; ring
  have hcb : (0 : ℝ) < (j.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos j
  have hW := Real.Wallis.W_eq_factorial_ratio j
  rw [hfac] at hW
  have hW2 : Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) = 16 ^ j := by
    rw [hW, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [show (16 : ℝ) ^ j = 2 ^ (4 * j) by rw [pow_mul]; norm_num]
    ring
  have hle := Real.Wallis.W_le j
  have hpi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hW2]
  calc Real.Wallis.W j * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1))
      ≤ π / 2 * ((j.centralBinom : ℝ) ^ 2 * (2 * j + 1)) := by gcongr
    _ ≤ (j.centralBinom : ℝ) ^ 2 * (π * ((j : ℝ) + 1)) := by nlinarith

lemma u_even_ge (hX : IsSimpleRandomWalkSteps X) (j : ℕ) :
    1 / (π * ((j : ℝ) + 1)) ≤ u X (2 * j) := by
  have h := prob_pos_ge hX (2 * j) 0 0
  simp only [add_zero, sub_zero] at h
  change _ ≤ ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j) at h
  have h' : ((c (2 * j) 0 * c (2 * j) 0 : ℕ) : ℝ≥0∞).toReal ≤
      (ℙ {ω | pos (path X ω) (2 * j) = 0} * 4 ^ (2 * j)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at h'
  simp only [ENNReal.toReal_natCast] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [h4, c_even, pow_mul] at h'
  norm_num at h'
  refine (cb_sq_ge j).trans ?_
  rw [div_le_iff₀ (by positivity)]
  unfold u
  nlinarith

lemma green_ge (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    Real.log (M + 1) / π ≤ ∑ t ∈ Finset.range (2 * M + 1), u X t := by
  have hpi := Real.pi_pos
  rw [sum_pairs]
  have h0 : 1 ≤ u X 0 := by
    have hu : u X 0 = 1 := by
      unfold u
      have : {ω | pos (path X ω) 0 = 0} = Set.univ := by
        ext ω; simp [pos_zero]
      rw [this, measure_univ]; simp
    rw [hu]
  have hs : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range M, (u X (2 * j + 1) + u X (2 * j + 2)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have := u_even_ge hX (j + 1)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this
    linarith [u_nonneg X (2 * j + 1)]
  have hH : ∑ j ∈ Finset.range M, 1 / (π * (((j + 1 : ℕ) : ℝ) + 1)) =
      ((harmonic (M + 1) : ℝ) - 1) / π := by
    rw [harmonic, Finset.sum_range_succ', Rat.cast_add, Rat.cast_sum]
    simp only [Nat.cast_add, Nat.cast_one, Rat.cast_inv, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, zero_add, inv_one, add_sub_cancel_right]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_div, mul_inv, div_eq_mul_inv, mul_comm]
  have hlog := log_add_one_le_harmonic (M + 1)
  have hcast : Real.log ((M : ℝ) + 1) ≤ Real.log (((M + 1 + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have e : Real.log (M + 1) / π ≤ 1 + ((harmonic (M + 1) : ℝ) - 1) / π := by
    have h1 : Real.log (M + 1) / π ≤ (harmonic (M + 1) : ℝ) / π := by
      gcongr; exact hcast.trans hlog
    have h2 : (harmonic (M + 1) : ℝ) / π = ((harmonic (M + 1) : ℝ) - 1) / π + 1 / π := by ring
    have h3 : 1 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    linarith
  linarith

lemma lastexit_le (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1),
      ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)} ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) fun t ↦
      {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    simp only [Set.mem_ofPred_eq] at h1 h3
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne hab with h | h
    · apply h2 (b - a) (by omega) (by omega)
      rw [pos_sh _ h1, show a + (b - a) = b by omega]; exact h3
    · apply h4 (a - b) (by omega) (by omega)
      rw [pos_sh _ h3, show b + (a - b) = a by omega]; exact h1
  calc ∑ t ∈ Finset.range (n + 1),
        ℙ {ω | pos (path X ω) t = 0} * ℙ {ω | path X ω ∈ NoRet (n - t)}
      = ∑ t ∈ Finset.range (n + 1),
          ℙ {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)} :=
        Finset.sum_congr rfl fun t _ ↦ (prob_block hX (det_pos t 0) (det_noRet (n - t))).symm
    _ = ℙ (⋃ t ∈ Finset.range (n + 1),
          {ω | path X ω ∈ {y | pos y t = 0} ∧ sh t (path X ω) ∈ NoRet (n - t)}) :=
        (measure_biUnion_finset hdisj fun t _ ↦ meas_block hX (det_pos t 0)
          (det_noRet (n - t))).symm
    _ ≤ 1 := prob_le_one

lemma q_green (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    q X n * ∑ t ∈ Finset.range (n + 1), u X t ≤ 1 := by
  have h := lastexit_le hX n
  have hne : ∀ t ∈ Finset.range (n + 1), ℙ {ω | pos (path X ω) t = 0} *
      ℙ {ω | path X ω ∈ NoRet (n - t)} ≠ ⊤ := fun t _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_sum hne] at h'
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul] at h'
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_) h'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (q_anti (Nat.sub_le n t)) (u_nonneg X t)

-- the upper bound on the escape probability at even times
lemma q_le (hX : IsSimpleRandomWalkSteps X) (M : ℕ) :
    q X (2 * M) * Real.log (M + 1) ≤ π := by
  have hpi := Real.pi_pos
  have h1 := q_green hX (2 * M)
  have h2 := green_ge hX M
  have h3 : q X (2 * M) * (Real.log (M + 1) / π) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (q_nonneg _)) h1
  have e : q X (2 * M) * Real.log (M + 1) = q X (2 * M) * (Real.log (M + 1) / π) * π := by
    rw [mul_assoc, div_mul_cancel₀ _ hpi.ne']
  rw [e]
  nlinarith

end Astra.Walk.Blocks

namespace Astra.Walk.Blocks
open Astra.Walk Real

lemma visits_sh_le (y : ℕ → ℤ × ℤ) {t n N : ℕ} (ht : 1 ≤ t) (hp : pos y t = 0)
    (hN : t + n ≤ N) : visits (sh t y) n + 1 ≤ visits y N := by
  unfold visits
  set V := (Finset.range (N + 1)).filter fun a ↦ pos y a = 0
  have h0 : 0 ∈ V := Finset.mem_filter.mpr ⟨by simp, pos_zero y⟩
  have hc := Finset.card_erase_of_mem h0
  have hle : ((Finset.range (n + 1)).filter fun a ↦ pos (sh t y) a = 0).card ≤ (V.erase 0).card := by
    refine Finset.card_le_card_of_injOn (fun a ↦ t + a) ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      have han := Finset.mem_range.mp ha'.1
      refine Finset.mem_erase.mpr ⟨show t + a ≠ 0 by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (show t + a < N + 1 by omega), ?_⟩⟩
      show pos y (t + a) = 0
      rw [← pos_sh y hp]; exact ha'.2
    · intro a _ b _ hab
      have : t + a = t + b := hab
      omega
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨0, h0⟩
  omega

lemma sh_sh (a b : ℕ) (y : ℕ → ℤ × ℤ) : sh a (sh b y) = sh (b + a) y :=
  funext fun i ↦ by simp [sh, add_assoc]

variable {Ω : Type} [MeasureSpace Ω]
    {X : ℕ → Ω → ℤ × ℤ}

lemma compl_noRet (hX : IsSimpleRandomWalkSteps X) (n : ℕ) :
    ℙ {ω | path X ω ∈ NoRet n}ᶜ = ∑ t ∈ Finset.Icc 1 n, ℙ {ω | path X ω ∈ FR t} := by
  have hU : {ω | path X ω ∈ NoRet n}ᶜ = ⋃ t ∈ Finset.Icc 1 n, {ω | path X ω ∈ FR t} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, NoRet, Set.mem_iUnion, FR,
      Finset.mem_Icc, exists_prop, not_forall, not_not]
    constructor
    · rintro ⟨s, h1, h2, hs⟩
      classical
      let P : ℕ → Prop := fun s ↦ 1 ≤ s ∧ s ≤ n ∧ pos (path X ω) s = 0
      have hex : ∃ s, P s := ⟨s, h1, h2, hs⟩
      refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩,
        (Nat.find_spec hex).2.2, fun r hr1 hr2 hr ↦ ?_⟩
      exact Nat.find_min hex hr2 ⟨hr1, by have := (Nat.find_spec hex).2.1; omega, hr⟩
    · rintro ⟨t, ⟨h1, h2⟩, ht, -⟩
      exact ⟨t, h1, h2, ht⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n)) fun t ↦ {ω | path X ω ∈ FR t} := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq, FR] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
    · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
  rw [hU, measure_biUnion_finset hdisj fun t _ ↦ by rw [path_eq]; exact det_meas hX (det_FR t) 0]

variable [IsProbabilityMeasure (ℙ : Measure Ω)]

lemma renewal_lower (hX : IsSimpleRandomWalkSteps X) (s : ℕ) :
    ∀ k, ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k ≤ ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)}
  | 0 => by
    have : {ω | path X ω ∈ Vis (0 * s) (0 + 1)} = Set.univ := by
      ext ω
      simp only [Vis, Set.mem_ofPred_eq, Set.mem_univ, iff_true, visits]
      exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, pos_zero _⟩⟩
    rw [this, measure_univ, pow_zero]
  | k + 1 => by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 s)) fun t ↦
        {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨h1, -⟩ ⟨h2, -⟩
      simp only [FR, Set.mem_ofPred_eq] at h1 h2
      rcases lt_or_gt_of_ne hab with h | h
      · exact h2.2 a (Finset.mem_Icc.mp ha).1 h h1.1
      · exact h1.2 b (Finset.mem_Icc.mp hb).1 h h2.1
    calc ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ (k + 1)
        = ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ NoRet s}ᶜ ^ k := pow_succ' _ _
      _ ≤ ℙ {ω | path X ω ∈ NoRet s}ᶜ * ℙ {ω | path X ω ∈ Vis (k * s) (k + 1)} := by
          gcongr; exact renewal_lower hX s k
      _ = ∑ t ∈ Finset.Icc 1 s,
            ℙ {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)} := by
          rw [compl_noRet hX, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦
            (prob_block hX (det_FR t) (det_vis (k * s) (k + 1))).symm
      _ = ℙ (⋃ t ∈ Finset.Icc 1 s,
            {ω | path X ω ∈ FR t ∧ sh t (path X ω) ∈ Vis (k * s) (k + 1)}) :=
          (measure_biUnion_finset hdisj fun t _ ↦
            meas_block hX (det_FR t) (det_vis _ _)).symm
      _ ≤ ℙ {ω | path X ω ∈ Vis ((k + 1) * s) (k + 1 + 1)} := by
          refine measure_mono fun ω hω ↦ ?_
          obtain ⟨t, ht, h1, h2⟩ := Set.mem_iUnion₂.mp hω
          have ht' := Finset.mem_Icc.mp ht
          simp only [Vis, Set.mem_ofPred_eq] at h2 ⊢
          have := visits_sh_le (path X ω) ht'.1 h1.1
            (show t + k * s ≤ (k + 1) * s by nlinarith)
          omega

end Astra.Walk.Blocks
namespace Astra.Walk.Blocks
open Real

lemma one_sub_ge_exp {x : ℝ} (h1 : x < 1) : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (x / (1 - x))
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by
    rw [div_add_one hp.ne', show x + (1 - x) = 1 by ring]
  rw [e] at h
  rw [Real.exp_neg]
  calc (Real.exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := by
        gcongr
    _ = 1 - x := by rw [one_div, inv_inv]

end Astra.Walk.Blocks

namespace Astra.Walk

abbrev Site := ℤ × ℤ
abbrev Path := ℕ → Site

noncomputable def stepLaw : Measure Site := ProbabilityTheory.cond Measure.count steps

lemma step_count : (Measure.count : Measure Site) steps = 4 := by
  rw [steps_eq, Measure.count_apply_finset]
  rfl

instance : IsProbabilityMeasure stepLaw :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [step_count]; norm_num)
    (by rw [step_count]; exact ENNReal.ofNat_ne_top)

noncomputable def law : Measure Path := Measure.infinitePi (fun _ : ℕ => stepLaw)

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => stepLaw)))

noncomputable instance : MeasureSpace Path := ⟨law⟩

instance : IsProbabilityMeasure (ℙ : Measure Path) := inferInstanceAs (IsProbabilityMeasure law)

abbrev coord (i : ℕ) (w : Path) := w i

lemma walk : IsSimpleRandomWalkSteps coord := by
  refine ⟨fun i => measurable_pi_apply i, ?_, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)).mpr
    change law.map id = Measure.infinitePi (fun i : ℕ => law.map (coord i))
    rw [Measure.map_id]
    exact congrArg Measure.infinitePi (funext fun i => (Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i).symm)
  · intro i
    exact Measure.infinitePi_map_eval (fun _ : ℕ => stepLaw) i

lemma prob_block_law {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    law {w | w ∈ A ∧ sh t w ∈ B} = law A * law B :=
  prob_block walk hA hB

lemma measurable_det {t : ℕ} {A : Set Path} (hA : Det t A) : MeasurableSet A := by
  let cut (w : Path) (i : Fin t) := w i
  have he : A = cut ⁻¹' {x | ext t x ∈ A} := by
    ext w
    exact ⟨hA _ _ (fun i hi => by simp [ext, cut, hi]),
      hA _ _ (fun i hi => by simp [ext, cut, hi])⟩
  rw [he]
  exact (measurable_pi_lambda _ fun i => measurable_pi_apply i.val) MeasurableSet.of_discrete

noncomputable def pr (A : Set Path) : ℝ := (law A).toReal

lemma pr_le_one (A : Set Path) : pr A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one (μ := law) (s := A)))

lemma pr_mono {A B : Set Path} (h : A ⊆ B) : pr A ≤ pr B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

lemma pr_block {t s : ℕ} {A B : Set Path} (hA : Det t A) (hB : Det s B) :
    pr {w | w ∈ A ∧ sh t w ∈ B} = pr A * pr B := by
  simp [pr, prob_block_law hA hB, ENNReal.toReal_mul]

lemma pr_union_finset {ι : Type*} (I : Finset ι) (A : ι → Set Path) :
    pr (⋃ i ∈ I, A i) ≤ ∑ i ∈ I, pr (A i) := by
  unfold pr
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top law (A i))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top law (A i)))
    (measure_biUnion_finset_le I A)

lemma pr_union (A B : Set Path) : pr (A ∪ B) ≤ pr A + pr B := by
  rw [pr, pr, pr, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (measure_union_le _ _)

end Astra.Walk

end

/- Estimates for the Green function truncated at twice the block length. -/

namespace Astra

open Real
abbrev Site := ℤ × ℤ

noncomputable def D (z : Site) : ℝ := 1 + (z.1:ℝ)^2 + (z.2:ℝ)^2

noncomputable def P (f : Site → ℝ) (z : Site) : ℝ :=
  (f (z+(1,0)) + f (z+(-1,0)) + f (z+(0,1)) + f (z+(0,-1))) / 4

namespace Kernel
open Walk Walk.Blocks

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1165.erdos_1165.variants.hao_li_okada_zheng.R1.H3.lean (via LTS Wiki)
lemma c_even_le (j : ℕ) (u : ℤ) : c (2 * j) u ≤ j.centralBinom := by
  by_cases hn : u < -((2 * j : ℕ) : ℤ)
  · simp [c_neg _ _ hn]
  by_cases h : u % 2 = 0
  · let i := ((u + (2 * j : ℕ)) / 2).toNat
    have hi : 2 * (i : ℤ) - (2 * j : ℕ) = u := by dsimp [i]; omega
    rw [← hi, c_choose]
    exact Nat.choose_le_centralBinom _ _
  · rw [Walk.c_odd _ _ (by omega)]
    exact Nat.zero_le _

noncomputable def heat (t : ℕ) (z : Site) : ℝ :=
  ((c t (z.1 + z.2) * c t (z.1 - z.2) : ℕ) : ℝ) / 4 ^ t

lemma heat_pos (t : ℕ) (z : Site) : 0 ≤ heat t z := by
  unfold heat
  positivity

lemma heat_zero (z : Site) : heat 0 z = if z = 0 then 1 else 0 := by
  rcases z with ⟨a,b⟩
  simp [heat, c, Prod.ext_iff]
  split_ifs <;> simp_all; omega

lemma heat_step (t : ℕ) (z : Site) : heat (t+1) z = P (heat t) z := by
  rcases z with ⟨a,b⟩
  simp only [heat, P, Prod.fst_add, Prod.snd_add, add_zero, ← sub_eq_add_neg, c_step, pow_succ]
  push_cast
  ring

lemma heat_upper (j : ℕ) (hj : 1 ≤ j) (z : Site) :
    heat (2*j) z ≤ 1 / (π * j) := by
  refine le_trans ?_ (cb_sq_le j hj)
  unfold heat
  rw [pow_mul, show (4:ℝ)^2 = 16 by norm_num, pow_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mul_le_mul (c_even_le j _) (c_even_le j _)

lemma c_reflect (n : ℕ) (k : ℤ) : c n (-k) = c n k := by
  induction n generalizing k with
  | zero => simp [c]
  | succ n ih =>
    rw [c, c, show -k - 1 = -(k+1) by ring, show -k+1 = -(k-1) by ring,
      ih, ih, add_comm]

noncomputable def f (j k : ℕ) : ℝ :=
  ((2*j).choose (j+k) : ℝ) / j.centralBinom

lemma f_zero (j : ℕ) : f j 0 = 1 := by
  have hc : (0:ℝ) < j.centralBinom := by exact_mod_cast Nat.centralBinom_pos j
  simp [f, ← Nat.centralBinom_eq_two_mul_choose, hc.ne']

lemma f_bounds (j k : ℕ) : 0 ≤ f j k ∧ f j k ≤ 1 := by
  have hc : (0:ℝ) < j.centralBinom := by exact_mod_cast Nat.centralBinom_pos j
  unfold f
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hc, one_mul]
  exact_mod_cast Nat.choose_le_centralBinom _ _

lemma f_rec (j k : ℕ) :
    f j (k+1) * ((j:ℝ)+k+1) = f j k * ((j:ℝ)-k) := by
  unfold f
  rw [← Nat.add_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
  by_cases hk : k ≤ j
  · congr 1
    have h := Nat.choose_succ_right_eq (2*j) (j+k)
    rw [show 2*j-(j+k)=j-k by omega] at h
    have h' := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub hk] at h'
    exact h'
  · simp [Nat.choose_eq_zero_of_lt (show 2*j < j+k by omega),
          Nat.choose_eq_zero_of_lt (show 2*j < j+k+1 by omega)]

lemma f_weight (j k : ℕ) : f j k * ((j:ℝ) + (k:ℝ)^2) ≤ j := by
  induction k with
  | zero => simp [f_zero]
  | succ k ih =>
    have hk : (0:ℝ) ≤ k := by positivity
    have h1 := (f_bounds j k).1
    have h2 := (f_bounds j (k+1)).1
    have he := f_rec j k
    have hm : f j (k+1) ≤ f j k := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+k+1 by positivity)
      rw [he]
      gcongr
      linarith
    push_cast
    nlinarith only [ih, he, mul_le_mul_of_nonneg_right hm (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_right hm hk]

lemma f_diff (j k : ℕ) : (j:ℝ) * (1 - f j k) ≤ (k:ℝ)^2 := by
  induction k with
  | zero => simp [f_zero]
  | succ k ih =>
    have hk : (0:ℝ) ≤ k := by positivity
    have h1 := (f_bounds j k).2
    have h2 := (f_bounds j (k+1)).2
    have he := f_rec j k
    push_cast
    nlinarith only [ih, he, h2, mul_le_mul_of_nonneg_right h1 hk,
      mul_le_mul_of_nonneg_right h2 hk]

lemma c_even_f (j : ℕ) (a : ℤ) (ha : a % 2 = 0) :
    ∃ k : ℕ, (a:ℝ)^2 = 4 * (k:ℝ)^2 ∧
      (c (2*j) a : ℝ) = j.centralBinom * f j k := by
  let k := a.natAbs / 2
  have hk : a = 2 * (k:ℤ) ∨ a = -(2 * (k:ℤ)) := by dsimp [k]; omega
  have hf : (c (2*j) (2 * (k:ℤ)) : ℝ) = j.centralBinom * f j k := by
    have hc : (0:ℝ) < j.centralBinom := by exact_mod_cast Nat.centralBinom_pos j
    have hh := c_choose (2*j) (j+k)
    rw [show 2*((j+k:ℕ):ℤ)-((2*j:ℕ):ℤ) = 2*(k:ℤ) by push_cast; ring] at hh
    rw [hh, f, mul_div_cancel₀ _ hc.ne']
  refine ⟨k, ?_, ?_⟩
  · rcases hk with h|h <;> rw [h] <;> push_cast <;> ring
  · rcases hk with h|h
    · rw [h, hf]
    · rw [h, c_reflect, hf]

lemma heat_even_f (j : ℕ) (z : Site) (hz : (z.1+z.2)%2=0) :
    ∃ k l : ℕ, D z = 1 + 2*((k:ℝ)^2+(l:ℝ)^2) ∧
      heat (2*j) z = ((j.centralBinom:ℝ)^2 / 16^j) * (f j k * f j l) := by
  obtain ⟨k,hk,ek⟩ := c_even_f j (z.1+z.2) hz
  obtain ⟨l,hl,el⟩ := c_even_f j (z.1-z.2) (by omega)
  refine ⟨k,l,?_,?_⟩
  · push_cast at hk hl
    unfold D
    linarith
  · rw [heat, Nat.cast_mul, ek, el, pow_mul, show (4:ℝ)^2 = 16 by norm_num]
    ring

lemma coeff_bounds (t i j a b w : ℝ) (ht : 1 ≤ t) (hw : 0 ≤ w)
    (hw' : t*w ≤ 1) (hw'' : 1 ≤ (t+1)*w)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hia : a*(t + i^2) ≤ t) (hjb : b*(t + j^2) ≤ t)
    (hda : t*(1-a) ≤ i^2) (hdb : t*(1-b) ≤ j^2) :
    let d := 1 + 2*(i^2+j^2)
    let p := w*(a*b)
    t*p ≤ 1 ∧ d*p ≤ 5 ∧ t*(1-t*p) ≤ d := by
  have ht0 : 0 ≤ t := by linarith
  have hw1 : w ≤ 1 := le_trans (le_mul_of_one_le_left hw ht) hw'
  have hab := mul_le_one₀ ha.2 hb.1 hb.2
  have hab' := mul_nonneg ha.1 hb.1
  have hwi : w * (a*i^2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (show a*i^2 ≤ t by nlinarith [ha.1]) hw)
      (by linarith)
  have hwj : w * (b*j^2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (show b*j^2 ≤ t by nlinarith [hb.1]) hw)
      (by linarith)
  refine ⟨by nlinarith only [mul_le_one₀ hw' hab' hab], ?_, ?_⟩
  · nlinarith only [mul_le_one₀ hw1 hab' hab, mul_le_one₀ hwi hb.1 hb.2,
      mul_le_one₀ hwj ha.1 ha.2]
  · have hw2 : t*(1-t*w) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith : 1 - t*w ≤ w) ht0) hw'
    have h : t*(1-a*b) ≤ i^2+j^2 := by
      nlinarith only [hda, hdb, mul_nonneg ht0
        (mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2))]
    nlinarith only [h, hw2, mul_nonneg ht0
      (mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hab)), sq_nonneg i, sq_nonneg j]

lemma heat_coeff (j : ℕ) (z : Site) (hz : (z.1+z.2)%2=0) :
    let p := π * heat (2*j) z
    (j:ℝ)*p ≤ 1 ∧ D z*p ≤ 5 ∧ (j:ℝ)*(1-j*p) ≤ D z := by
  by_cases hj : j = 0
  · subst j
    by_cases h : z = 0
    · simp [h, D, heat_zero]
      all_goals linarith [Real.pi_lt_four]
    · simp [h, D, heat_zero]
      all_goals positivity
  obtain ⟨k,l,hd,he⟩ := heat_even_f j z hz
  have ht : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hu := cb_sq_le j (by omega)
  have hl := cb_sq_ge j
  rw [le_div_iff₀ (by positivity : 0 < π * (j:ℝ))] at hu
  rw [div_le_iff₀ (by positivity : 0 < π * ((j:ℝ)+1))] at hl
  dsimp only
  rw [he, hd, ← mul_assoc π]
  apply coeff_bounds _ _ _ _ _ _ ht (by positivity) (by linarith) (by linarith)
    (f_bounds j k) (f_bounds j l) (f_weight j k) (f_weight j l) (f_diff j k) (f_diff j l)

lemma approx_step (d t p : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (h : t*p ≤ 1 ∧ d*p ≤ 5 ∧ t*(1-t*p) ≤ d) :
    |p - (log (t+1+d) - log (t+d))| ≤
      15 * (d/(t+d) - d/(t+1+d)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hd' : 0 < d := by linarith
  have hlog : 1/(t+1+d) ≤ log (t+1+d) - log (t+d) ∧
      log (t+1+d) - log (t+d) ≤ 1/(t+d) := by
    rw [← log_div (by positivity) (by positivity)]
    constructor
    · apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
    · apply le_trans (log_le_sub_one_of_pos (by positivity))
      field_simp
      linarith
  rw [abs_le]
  constructor
  · refine le_trans ?_ (sub_le_sub_left hlog.2 _)
    field_simp
    nlinarith only [h₃, hd, mul_nonneg hp (show 0 ≤ t + 2*t*d + d + d^2 by positivity)]
  · refine le_trans (sub_le_sub_left hlog.1 _) ?_
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₁ ht, mul_le_mul_of_nonneg_left h₁ hd'.le,
      h₁, h₂, mul_le_mul_of_nonneg_left h₂ hd'.le, hd]

lemma D_one (z : Site) : 1 ≤ D z := by
  unfold D
  nlinarith [sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]

lemma approx_sum (N : ℕ) (z : Site) (hz : (z.1+z.2)%2=0) :
    |π * (∑ j ∈ Finset.range N, heat (2*j) z) - (log (N+D z) - log (D z))| ≤
      15 * (1 - D z/(N+D z)) := by
  have hd := D_one z
  have hd' : 0 < D z := by linarith
  induction N with
  | zero => simp [div_self hd'.ne']
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, mul_add]
    have h := approx_step (D z) N (π * heat (2*N) z) hd (by positivity)
      (mul_nonneg Real.pi_pos.le (heat_pos _ _)) (heat_coeff _ _ hz)
    rw [abs_le] at h ih ⊢
    constructor <;> linarith

lemma log_shift (N d : ℝ) (hN : 0 < N) (hd : 0 < d) :
    |log (N+d) - log d - max 0 (log N - log d)| ≤ 1 := by
  have h : max 0 (log N - log d) = log (max d N) - log d := by
    rcases le_total N d with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr (log_le_log hN h)), sub_self]
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr (log_le_log hd h))]
  have hm : 0 < max d N := lt_of_lt_of_le hd (le_max_left _ _)
  rw [h, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr (log_le_log hm
    (max_le (by linarith) (by linarith)))), ← log_div (by positivity) hm.ne']
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  rw [sub_le_iff_le_add, div_le_iff₀ hm]
  linarith [le_max_left d N, le_max_right d N]

end Kernel

open Kernel

noncomputable def G (N : ℕ) (z : Site) : ℝ :=
  ∑ j ∈ Finset.range N, (heat (2*j) z + heat (2*j+1) z)

lemma G_nonneg (N : ℕ) (z : Site) : 0 ≤ G N z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (heat_pos _ _) (heat_pos _ _)

lemma G_drift_eq (N : ℕ) (z : Site) :
    G N z - P (G N) z = (if z = 0 then (1:ℝ) else 0) - heat (2*N) z := by
  induction N with
  | zero => simp [G, P, heat_zero]
  | succ N ih =>
    have hg (w : Site) : G (N+1) w = G N w + (heat (2*N) w + heat (2*N+1) w) := by
      simp [G, Finset.sum_range_succ]
    rw [show 2*N.succ = 2*N+1+1 by omega, heat_step (2*N+1)]
    have he := heat_step (2*N) z
    simp only [P, hg] at he ih ⊢
    linarith

lemma G_drift (N : ℕ) (hN : 1 ≤ N) (z : Site) :
    (if z = 0 then (1:ℝ) else 0) - 10 / N ≤ G N z - P (G N) z := by
  rw [G_drift_eq]
  apply sub_le_sub_left
  refine le_trans (heat_upper N hN z) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) N]

lemma G_even (N : ℕ) (hN : 1 ≤ N) (z : Site) (hz : (z.1+z.2)%2=0) :
    |G N z - max 0 (log (N:ℝ) - log (D z)) / π| ≤ 16 := by
  have he : G N z = ∑ j ∈ Finset.range N, heat (2*j) z := by
    apply Finset.sum_congr rfl
    intro j _
    rw [add_eq_left]
    unfold heat
    rw [Walk.c_odd (2*j+1) (z.1+z.2) (by omega)]
    simp
  have hd : 0 < D z := lt_of_lt_of_le zero_lt_one (D_one z)
  have h := approx_sum N z hz
  have h' := log_shift N (D z) (by positivity) hd
  rw [← he] at h
  rw [← mul_le_mul_iff_right₀ Real.pi_pos, ← abs_of_pos Real.pi_pos, ← abs_mul,
      abs_of_pos Real.pi_pos, mul_sub, mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [abs_le] at h h' ⊢
  constructor <;> linarith [Real.pi_gt_three, show 0 ≤ D z / ((N:ℝ)+D z) by positivity]

lemma G_even_near (N : ℕ) (hN : 1 ≤ N) (z w : Site) (hw : (w.1+w.2)%2=0)
    (h₁ : D w ≤ 4*D z) (h₂ : D z ≤ 4*D w) :
    |G N w - max 0 (log (N:ℝ) - log (D z)) / π| ≤ 1000 := by
  have h := G_even N hN w hw
  have hlog {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ 4*b) :
      max 0 (log (N:ℝ) - log b) / π ≤ max 0 (log (N:ℝ) - log a) / π + 3 := by
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    have hl : log a - log b ≤ 3 := by
      rw [← log_div ha'.ne' hb'.ne']
      apply le_trans (log_le_sub_one_of_pos (by positivity))
      rw [sub_le_iff_le_add, div_le_iff₀ hb']
      linarith
    rw [div_le_iff₀ Real.pi_pos, add_mul, div_mul_cancel₀ _ Real.pi_pos.ne']
    exact max_le (by linarith [le_max_left (0:ℝ) (log (N:ℝ)-log a), Real.pi_gt_three])
      (by linarith [le_max_right (0:ℝ) (log (N:ℝ)-log a), Real.pi_gt_three])
  have h₃ := hlog (D_one w) (D_one z) h₁
  have h₄ := hlog (D_one z) (D_one w) h₂
  rw [abs_le] at h ⊢
  constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma G_est (N : ℕ) (hN : 1 ≤ N) (z : Site) :
    |G N z - max 0 (log (N:ℝ) - log (D z)) / π| ≤ 1000 := by
  by_cases hz : (z.1+z.2)%2=0
  · exact le_trans (G_even N hN z hz) (by norm_num)
  have hn : z ≠ 0 := by intro hh; apply hz; simp [hh]
  have he := G_drift_eq N z
  unfold heat at he
  rw [Walk.c_odd (2*N) (z.1+z.2) (by omega), if_neg hn] at he
  simp only [zero_mul, Nat.cast_zero, zero_div, sub_zero, sub_eq_zero] at he
  rw [he, P]
  have h (u : Site) (hp : (u.1+u.2)%2=1)
      (hs : (u.1:ℝ)^2 + (u.2:ℝ)^2 = 1) :
      |G N (z+u) - max 0 (log (N:ℝ) - log (D z)) / π| ≤ 1000 := by
    apply G_even_near N hN
    · simp only [Prod.fst_add, Prod.snd_add]
      omega
    · simp only [D, Prod.fst_add, Prod.snd_add, Int.cast_add]
      nlinarith [sq_nonneg ((z.1:ℝ)-u.1), sq_nonneg ((z.2:ℝ)-u.2),
        sq_nonneg (z.1:ℝ), sq_nonneg (z.2:ℝ)]
    · simp only [D, Prod.fst_add, Prod.snd_add, Int.cast_add]
      nlinarith [sq_nonneg ((z.1:ℝ)+2*u.1), sq_nonneg ((z.2:ℝ)+2*u.2),
        sq_nonneg ((z.1:ℝ)+u.1), sq_nonneg ((z.2:ℝ)+u.2)]
  have h₁ := abs_le.mp (h (1,0) (by decide) (by norm_num))
  have h₂ := abs_le.mp (h (-1,0) (by decide) (by norm_num))
  have h₃ := abs_le.mp (h (0,1) (by decide) (by norm_num))
  have h₄ := abs_le.mp (h (0,-1) (by decide) (by norm_num))
  rw [abs_le]
  constructor <;> linarith

end Astra

/- Exponential tests with a finite prefix and an auxiliary state. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

lemma ae_steps : ∀ᵐ w ∂law, ∀ i, w i ∈ steps := by
  apply ae_all_iff.mpr
  intro i
  exact prob_step_bad walk i

lemma first_le (A : Set Path) (B : Site → Set Path) {n : ℕ}
    (hb : ∀ e, Det n (B e))
    (ha : ∀ w ∈ A, sh 1 w ∈ B (w 0))
    (g : Site → ℝ) (hg : ∀ e ∈ steps, pr (B e) ≤ g e) :
    pr A ≤ (g (1,0) + g (-1,0) + g (0,1) + g (0,-1)) / 4 := by
  let C (e : Site) := {w : Path | w 0 = e ∧ sh 1 w ∈ B e}
  have h : A ≤ᵐ[law] ⋃ e ∈ stepsF, C e := by
    filter_upwards [ae_steps] with w hw hA
    exact Set.mem_iUnion₂.mpr ⟨w 0, by simpa [steps_eq] using hw 0, rfl, ha w hA⟩
  refine (show pr A ≤ pr (⋃ e ∈ stepsF, C e) from ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae h)).trans ((pr_union_finset stepsF C).trans ?_)
  calc
    _ ≤ ∑ e ∈ stepsF, (4:ℝ)⁻¹ * g e := by
      apply Finset.sum_le_sum
      intro e he
      have hes : e ∈ steps := by rwa [steps_eq]
      have h0 : pr {w | w 0 = e} = (4:ℝ)⁻¹ := by
        unfold pr
        change (law (coord 0 ⁻¹' {e})).toReal = _
        rw [show law (coord 0 ⁻¹' {e}) = (4:ℝ≥0∞)⁻¹ from prob_step_eq walk 0 hes]
        norm_num
      rw [show pr (C e) = pr {w | w 0 = e} * pr (B e) from pr_block (det_zero e) (hb e), h0]
      exact mul_le_mul_of_nonneg_left (hg e hes) (by norm_num)
    _ = _ := by simp [stepsF]; ring

def traceAt (z : Site) (w : Path) (n : ℕ) : List Site :=
  (List.range n).map fun i => z + pos w i

lemma trace_zero (z : Site) (w : Path) : traceAt z w 0 = [] := rfl

lemma trace_cons (z : Site) (w : Path) (n : ℕ) :
    traceAt z w (n+1) = z :: traceAt (z + w 0) (sh 1 w) n := by
  unfold traceAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, pos_zero, add_zero]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  rw [add_comm i 1, pos_shift, pos_succ, pos_zero, zero_add, add_assoc]

lemma trace_det {v w : Path} {n : ℕ} (h : ∀ i < n, v i = w i) (z : Site) :
    traceAt z v n = traceAt z w n := by
  apply List.map_congr_left
  intro i hi
  rw [pos_congr h (List.mem_range.mp hi).le]

def scan {α : Type} (T : α → Site → α) (F : α → Site → ℝ) :
    α → List Site → ℝ
  | _, [] => 0
  | a, z :: l => F a z + scan T F (T a z) l

lemma scan_le {α : Type} (T : α → Site → α) (F H : α → Site → ℝ)
    (h1 : ∀ a z, 1 ≤ H a z)
    (h2 : ∀ a z, P (H (T a z)) z ≤ H a z * exp (-F a z))
    (n : ℕ) (a : α) (z : Site) (b : ℝ) :
    pr {w | ∃ i ≤ n, b ≤ scan T F a (traceAt z w i)} ≤ H a z * exp (-b) := by
  induction n generalizing a z b with
  | zero =>
    by_cases hb : b ≤ 0
    · exact (pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (h1 a z)
        (one_le_exp_iff.mpr (by linarith)))
    · simp [trace_zero, scan, hb, pr]
      exact mul_nonneg (by linarith [h1 a z]) (exp_pos _).le
  | succ n ih =>
    by_cases hb : b ≤ 0
    · exact (pr_le_one _).trans (one_le_mul_of_one_le_of_one_le (h1 a z)
        (one_le_exp_iff.mpr (by linarith)))
    let B (e : Site) := {w : Path |
      ∃ i ≤ n, b - F a z ≤ scan T F (T a z) (traceAt (z+e) w i)}
    refine (first_le _ B (n := n) ?_ ?_
      (fun e => H (T a z) (z+e) * exp (-(b - F a z)))
      (fun e _ => ih _ _ _)).trans ?_
    · intro e w v h hw
      obtain ⟨i, hi, hi'⟩ := hw
      refine ⟨i, hi, ?_⟩
      rwa [← trace_det (n := i) (fun j hj => h j (hj.trans_le hi)) (z+e)]
    · rintro w ⟨i, hi, hi'⟩
      cases i with
      | zero => exact (hb hi').elim
      | succ i =>
        rw [trace_cons, scan] at hi'
        exact ⟨i, Nat.le_of_succ_le_succ hi, by linarith⟩
    · have ht := mul_le_mul_of_nonneg_right (h2 a z) (exp_pos (-(b - F a z))).le
      rw [mul_assoc, ← exp_add, show -F a z + -(b - F a z) = -b by ring] at ht
      unfold P at ht
      exact le_trans (le_of_eq (by ring)) ht

lemma test {N : ℕ} (F : Site → ℝ)
    (hc : ∃ H : Site → ℝ, (∀ z, 1 ≤ H z) ∧ (∀ z, H z ≤ 2 * (log N / π) + 6000) ∧
      (∀ z, F z * H z ≤ H z - P H z)) (b : ℝ) :
    pr {w | b ≤ ∑ i ∈ Finset.range N, F (pos w i)} ≤
      (2 * (log N / π) + 6000) * exp (-b) := by
  obtain ⟨H, h1, h2, h3⟩ := hc
  have hh : ∀ z, P H z ≤ H z * exp (-F z) := by
    intro z
    nlinarith [h3 z, mul_le_mul_of_nonneg_left (add_one_le_exp (-F z))
      (show 0 ≤ H z by linarith [h1 z])]
  let T := fun (_ : Unit) (_ : Site) => ()
  have he (w : Path) : scan T (fun _ => F) () (traceAt 0 w N) =
      ∑ i ∈ Finset.range N, F (pos w i) := by
    have aux (l : List Site) : scan T (fun _ => F) () l = (l.map F).sum := by
      induction l <;> simp_all only [scan, T, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
    rw [aux, traceAt, List.map_map, ← List.sum_toFinset _ (List.nodup_range (n := N))]
    rw [show (List.range N).toFinset = Finset.range N by ext; simp]
    simp
  simp_rw [← he]
  refine le_trans ?_ ((scan_le T (fun _ => F) (fun _ => H) (fun _ => h1) (fun _ => hh) N () 0 b).trans
    (mul_le_mul_of_nonneg_right (h2 _) (exp_pos _).le))
  exact pr_mono (fun w hw => ⟨N, le_rfl, hw⟩)

end Astra

/- Spatial barriers for two-point estimates. -/
namespace Astra.Barrier
open Real

lemma D_one_le (z : Site) : 1 ≤ D z := by
  unfold D
  nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

lemma D_sub_swap (x y : Site) : D (x - y) = D (y - x) := by
  simp only [D, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

lemma D_sub_le (u v : Site) : D (u - v) ≤ 2 * (D u + D v) := by
  simp only [D, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  nlinarith [sq_nonneg ((u.1 : ℝ) + v.1), sq_nonneg ((u.2 : ℝ) + v.2)]

lemma logD_triangle (z x y : Site) :
    log (D (z - y)) ≤ 3 + max (log (D (z - x))) (log (D (y - x))) := by
  have ha : 0 < D (z - x) := lt_of_lt_of_le zero_lt_one (D_one_le _)
  have hb : 0 < D (y - x) := lt_of_lt_of_le zero_lt_one (D_one_le _)
  have hc : 0 < D (z - y) := lt_of_lt_of_le zero_lt_one (D_one_le _)
  have h := D_sub_le (z - x) (y - x)
  rw [sub_sub_sub_cancel_right] at h
  have hf := log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  rcases le_total (D (z - x)) (D (y - x)) with hle | hle
  · have ht := log_le_log hc (show D (z - y) ≤ 4 * D (y - x) by linarith)
    rw [log_mul (by norm_num) hb.ne'] at ht
    exact ht.trans (add_le_add (by linarith) (le_max_right _ _))
  · have ht := log_le_log hc (show D (z - y) ≤ 4 * D (z - x) by linarith)
    rw [log_mul (by norm_num) ha.ne'] at ht
    exact ht.trans (add_le_add (by linarith) (le_max_left _ _))

lemma G_upper {N : ℕ} (hn : 1 ≤ N) (u : Site) :
    G N u ≤ log (N : ℝ) / π + 1000 := by
  have h := (abs_le.mp (G_est N hn u)).2
  have ha : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hn)
  have hb := log_nonneg (D_one_le u)
  have hc : max 0 (log (N : ℝ) - log (D u)) / π ≤ log (N : ℝ) / π :=
    div_le_div_of_nonneg_right (max_le ha (by linarith)) pi_pos.le
  linarith

lemma G_far {N : ℕ} (hn : 1 ≤ N) {u : Site} {l : ℝ} (hl : l ≤ log (D u)) :
    G N u ≤ max 0 (log (N : ℝ) - l) / π + 1000 := by
  have h := (abs_le.mp (G_est N hn u)).2
  have hc : max 0 (log (N : ℝ) - log (D u)) / π ≤ max 0 (log (N : ℝ) - l) / π :=
    div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub_left hl _)) pi_pos.le
  linarith

lemma log_cmp (r s t : ℝ) (h : t ≤ s + 4) :
    max 0 (r - s) / π ≤ max 0 (r - t) / π + 4 := by
  rw [div_le_iff₀ pi_pos, add_mul, div_mul_cancel₀ _ pi_pos.ne']
  apply max_le
  · linarith [le_max_left (0 : ℝ) (r - t), pi_pos]
  · linarith [le_max_right (0 : ℝ) (r - t), pi_gt_three]

lemma G_near {N : ℕ} (hn : 1 ≤ N) {x y : Site} {l : ℝ}
    (hl : log (D (y - x)) ≤ l + 1) (z : Site) :
    min (G N (z - x)) (max 0 (log (N : ℝ) - l) / π) ≤ G N (z - y) + 3000 := by
  have h := logD_triangle z x y
  have hlow := (abs_le.mp (G_est N hn (z - y))).1
  rcases le_total (log (D (z - x))) (log (D (y - x))) with he | he
  · rw [max_eq_right he] at h
    apply min_le_of_right_le
    linarith [log_cmp (log (N : ℝ)) l (log (D (z - y))) (by linarith)]
  · rw [max_eq_left he] at h
    apply min_le_of_left_le
    linarith [(abs_le.mp (G_est N hn (z - x))).2,
      log_cmp (log (N : ℝ)) (log (D (z - x))) (log (D (z - y))) (by linarith)]

noncomputable def A (N : ℕ) : ℝ := log (N : ℝ) / π
noncomputable def B (N l : ℕ) : ℝ := max 0 (log (N : ℝ) - l) / π
noncomputable def delta (k : ℕ) : ℝ := ((k : ℝ) ^ 7)⁻¹
noncomputable def point (x z : Site) : ℝ := if z = x then 1 else 0
noncomputable def g (N : ℕ) (x z : Site) : ℝ := G N (z - x)
noncomputable def cap (N l : ℕ) (x z : Site) : ℝ := min (g N x z) (B N l)
noncomputable def mass (N l : ℕ) (x z : Site) : ℝ :=
  cap N l x z - P (cap N l x) z + 10 / N
noncomputable def weight (N l : ℕ) (x z : Site) : ℝ :=
  mass N l x z / (1 + g N x z)
noncomputable def W (N k l : ℕ) : ℝ := max 0 (log (N : ℝ) - l) + 16 * (k : ℝ) ^ 9

noncomputable def den (N l : ℕ) (d : ℝ) : ℝ := 1001 + (1-d) * A N + d * B N l
noncomputable def tilt (N l : ℕ) (d : ℝ) (x z : Site) : ℝ :=
  (1-d) / den N l d * point x z + d * weight N l x z - 10 / N
noncomputable def F0 (N : ℕ) (x z : Site) : ℝ := tilt N 0 0 x z
noncomputable def F1 (N k l : ℕ) (x z : Site) : ℝ := tilt N l (delta k) x z
noncomputable def F2 (N l : ℕ) (x y z : Site) : ℝ :=
  1 / (A N + 6000) * (point x z + point y z) - weight N l x z - 10 / N

lemma A_nn {N : ℕ} (hn : 1 ≤ N) : 0 ≤ A N :=
  div_nonneg (log_nonneg (by exact_mod_cast hn)) pi_pos.le

lemma B_nn (N l : ℕ) : 0 ≤ B N l := div_nonneg (le_max_left _ _) pi_pos.le

lemma delta_bounds {k : ℕ} (hk : (10^10 : ℝ) ≤ k) : 0 ≤ delta k ∧ delta k ≤ 1 / 2 := by
  have hk1 : (2 : ℝ) ≤ (k : ℝ) ^ 7 :=
    le_trans (by linarith : (2 : ℝ) ≤ (k : ℝ)) (le_self_pow₀ (by linarith) (by decide))
  unfold delta
  rw [← one_div]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hk1⟩

lemma g_drift {N : ℕ} (hn : 1 ≤ N) (x z : Site) :
    point x z - 10 / N ≤ g N x z - P (g N x) z := by
  have h := G_drift N hn (z - x)
  have hP : P (g N x) z = P (G N) (z - x) := by
    unfold P g
    simp only [sub_add_eq_add_sub]
  rw [hP]
  simpa only [point, g, sub_eq_zero] using h

lemma P_mono' {f h : Site → ℝ} (hle : ∀ u, f u ≤ h u) (z : Site) :
    P f z ≤ P h z := by
  unfold P
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add (hle _) (hle _)) (hle _)) (hle _)) (by norm_num)

lemma mass_nn {N : ℕ} (hn : 1 ≤ N) (l : ℕ) (x z : Site) : 0 ≤ mass N l x z := by
  unfold mass
  rcases le_total (g N x z) (B N l) with h | h
  · have hp := P_mono' (f := cap N l x) (h := g N x) (fun _ => min_le_left _ _) z
    have h0 : 0 ≤ point x z := by unfold point; split <;> norm_num
    rw [show cap N l x z = g N x z from min_eq_left h]
    linarith [g_drift hn x z]
  · have hp := P_mono' (f := cap N l x) (h := fun _ => B N l) (fun _ => min_le_right _ _) z
    rw [show P (fun _ => B N l) z = B N l by unfold P; ring] at hp
    rw [show cap N l x z = B N l from min_eq_right h]
    linarith [show (0 : ℝ) ≤ 10 / N by positivity]

lemma weight_nn {N : ℕ} (hn : 1 ≤ N) (l : ℕ) (x z : Site) : 0 ≤ weight N l x z :=
  div_nonneg (mass_nn hn _ _ _) (add_nonneg zero_le_one (G_nonneg _ _))

lemma weight_mul (N l : ℕ) (x z : Site) :
    weight N l x z * (1 + g N x z) = mass N l x z :=
  div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (G_nonneg _ _)).ne'

lemma point_mul_le {x z : Site} {U H : ℝ} (h : z = x → H ≤ U) :
    point x z * H ≤ point x z * U := by
  unfold point
  split
  · simpa only [one_mul] using h (by assumption)
  · simp

lemma den_pos {N : ℕ} (hn : 1 ≤ N) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 < den N l d := by
  unfold den
  have := A_nn hn
  have := B_nn N l
  have := sub_nonneg.mpr hd1
  positivity

lemma scaled_point {p H U a : ℝ} (hu : 0 < U) (ha : 0 ≤ a) (hp : p * H ≤ p * U) :
    a / U * p * H ≤ a * p := by
  calc
    _ = (a / U) * (p * H) := by ring
    _ ≤ (a / U) * (p * U) := mul_le_mul_of_nonneg_left hp (div_nonneg ha hu.le)
    _ = a * p := by field_simp

lemma cert_tilt {N : ℕ} (hN : 1 ≤ N) (l : ℕ) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (x : Site) :
    ∃ H : Site → ℝ, (∀ z, 1 ≤ H z) ∧ (∀ z, H z ≤ 2 * (log N / π) + 6000) ∧
      (∀ z, tilt N l d x z * H z ≤ H z - P H z) := by
  let H (z : Site) := 1 + (1-d) * g N x z + d * cap N l x z
  have ha : 0 ≤ 1 - d := by linarith
  have hlo (z) : 1 ≤ H z := by
    have hc : 0 ≤ cap N l x z := le_min (G_nonneg _ _) (B_nn _ _)
    have hg : 0 ≤ g N x z := G_nonneg _ _
    unfold H
    linarith [mul_nonneg ha hg, mul_nonneg hd hc]
  have hhi (z) : H z ≤ 1 + g N x z := by
    unfold H
    linarith [mul_le_mul_of_nonneg_left (show cap N l x z ≤ g N x z from min_le_left _ _) hd]
  refine ⟨H, hlo, fun z => ?_, fun z => ?_⟩
  · have hh : g N x z ≤ log N / π + 1000 := G_upper hN _
    have a : 0 ≤ log N / π := A_nn hN
    linarith [hhi z]
  · have hden : H z ≤ den N l d := by
      have hh : g N x z ≤ A N + 1000 := G_upper hN _
      unfold H den
      linarith [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left
        (show cap N l x z ≤ B N l from min_le_right _ _) hd]
    have hpt := scaled_point (den_pos hN l hd hd1) ha
      (point_mul_le (x := x) (z := z) fun _ => hden)
    have hw := mul_le_mul_of_nonneg_left (hhi z) (weight_nn hN l x z)
    rw [weight_mul, mass] at hw
    have hh : H z - P H z = (1-d) * (g N x z - P (g N x) z) +
        d * (cap N l x z - P (cap N l x) z) := by unfold H P; ring
    have he := mul_le_mul_of_nonneg_left (hlo z) (show (0 : ℝ) ≤ 10 / N by positivity)
    rw [hh]
    unfold tilt
    linarith only [hpt, mul_le_mul_of_nonneg_left hw hd, he,
      mul_le_mul_of_nonneg_left (g_drift hN x z) ha]

lemma cert0 {N : ℕ} (hN : 1 ≤ N) (x : Site) :
    ∃ H : Site → ℝ, (∀ z, 1 ≤ H z) ∧ (∀ z, H z ≤ 2 * (log N / π) + 6000) ∧
      (∀ z, F0 N x z * H z ≤ H z - P H z) :=
  cert_tilt hN 0 le_rfl zero_le_one x

lemma cert1 {N k : ℕ} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k) (l : ℕ) (x : Site) :
    ∃ H : Site → ℝ, (∀ z, 1 ≤ H z) ∧ (∀ z, H z ≤ 2 * (log N / π) + 6000) ∧
      (∀ z, F1 N k l x z * H z ≤ H z - P H z) :=
  cert_tilt hN l (delta_bounds hk).1 ((delta_bounds hk).2.trans (by norm_num)) x

lemma cert2 {N l : ℕ} {x y : Site} (hN : 1 ≤ N)
    (hlo : (l : ℝ) ≤ log (D (y-x))) (hhi : log (D (y-x)) ≤ (l : ℝ) + 1) :
    ∃ H : Site → ℝ, (∀ z, 1 ≤ H z) ∧ (∀ z, H z ≤ 2 * (log N / π) + 6000) ∧
      (∀ z, F2 N l x y z * H z ≤ H z - P H z) := by
  let H (z : Site) := 3001 + g N x z + g N y z - cap N l x z
  have hlow (z) : 1 + g N x z ≤ H z := by
    have hm : cap N l x z ≤ g N y z + 3000 := G_near hN hhi z
    unfold H
    linarith
  have h1 (z) : 1 ≤ H z :=
    le_trans (le_add_of_nonneg_right (G_nonneg N (z-x))) (hlow z)
  have hg (z t) : g N t z ≤ A N + 1000 := G_upper hN _
  refine ⟨H, h1, fun z => ?_, fun z => ?_⟩
  · change H z ≤ 2 * A N + 6000
    have hc : 0 ≤ cap N l x z := le_min (G_nonneg _ _) (B_nn _ _)
    unfold H
    linarith [hg z x, hg z y]
  · have hx : H x ≤ A N + 6000 := by
      have hp : g N y x ≤ B N l + 1000 :=
        G_far hN (by rw [D_sub_swap]; exact hlo)
      unfold H cap
      rcases le_total (g N x x) (B N l) with hd | hd
      · rw [min_eq_left hd]
        linarith [hg x y]
      · rw [min_eq_right hd]
        linarith [hg x x]
    have hy : H y ≤ A N + 6000 := by
      have hp : g N x y ≤ B N l + 1000 := G_far hN hlo
      unfold H cap
      rcases le_total (g N x y) (B N l) with hd | hd
      · rw [min_eq_left hd]
        linarith [hg y y]
      · rw [min_eq_right hd]
        linarith [hg y y]
    have hpt := scaled_point (a := 1) (p := point x z + point y z)
      (show 0 < A N + 6000 by linarith [A_nn hN]) zero_le_one
      (show (point x z + point y z) * H z ≤ (point x z + point y z) * (A N + 6000) by
        rw [add_mul, add_mul]
        exact add_le_add (point_mul_le (fun e => e.symm ▸ hx))
          (point_mul_le (fun e => e.symm ▸ hy)))
    have hw := mul_le_mul_of_nonneg_left (hlow z) (weight_nn hN l x z)
    rw [weight_mul, mass] at hw
    have hh : H z - P H z = (g N x z - P (g N x) z) +
        (g N y z - P (g N y) z) - (cap N l x z - P (cap N l x) z) := by unfold H P; ring
    have he := mul_le_mul_of_nonneg_left (h1 z) (show (0 : ℝ) ≤ 10 / N by positivity)
    rw [hh]
    unfold F2
    linarith only [hpt, hw, he, g_drift hN x z, g_drift hN y z]

lemma count_point {m N : ℕ} {x : Site} {w : ℕ → Site}
    (hx : m ≤ ((Finset.range N).filter fun i => w i = x).card) :
    (m : ℝ) ≤ ∑ i ∈ Finset.range N, point x (w i) := by
  simp only [point, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hx

lemma log_le_A {N : ℕ} (hn : 1 ≤ N) : log (N : ℝ) ≤ 4 * A N := by
  have he : π * A N = log (N : ℝ) := mul_div_cancel₀ _ pi_pos.ne'
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (A_nn hn)]

lemma coeff_bound {N : ℕ} (hn : 1 ≤ N) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    log N - d * max 0 (log N - (l : ℝ)) - 2 * d ^ 2 * log N - 8008 ≤
      (1-d) / den N l d * (log N * A N) := by
  let t : ℝ := max 0 (log N - (l : ℝ))
  let u := den N l d
  have h0 := A_nn hn
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : t ≤ log N := max_le (log_nonneg (by exact_mod_cast hn))
    (sub_le_self _ (Nat.cast_nonneg _))
  have hu : 0 < u := den_pos hn _ hd (by linarith)
  have huv : (1-d) * A N ≤ u := by
    unfold u den
    linarith [mul_nonneg hd (B_nn N l)]
  have hA : A N ≤ (1+2*d)*u := by
    have h2 : 1 ≤ (1+2*d)*(1-d) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h2 h0,
      mul_le_mul_of_nonneg_left huv (show 0 ≤ 1+2*d by linarith)]
  have hL : log N ≤ 8*u := by nlinarith [log_le_A hn]
  have hT : t * A N = log N * B N l := by unfold t A B; ring
  have he : u * log N = 1001 * log N + (1-d) * A N * log N + d * (t * A N) := by
    rw [hT]
    unfold u den
    ring
  change log N - d*t - 2*d^2*log N - 8008 ≤ (1-d) / u * _
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  linarith only [he, hL, mul_le_mul_of_nonneg_left hA (mul_nonneg hd ht),
    mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2*d^2*u by positivity)]

lemma tilt_sum {N m : ℕ} {x : Site} (hN : 1 ≤ N)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (w : ℕ → Site)
    (hx : m ≤ ((Finset.range N).filter fun i => w i = x).card)
    (l : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1 / 2) :
    log N - d * max 0 (log N - (l : ℝ)) - 2 * d ^ 2 * log N - 8018 +
      d * (∑ i ∈ Finset.range N, weight N l x (w i)) ≤
      ∑ i ∈ Finset.range N, tilt N l d x (w i) := by
  have hpos := den_pos hN l hd (show d ≤ 1 by linarith)
  have hm' : log N * A N ≤ ∑ i ∈ Finset.range N, point x (w i) := hm.trans (count_point hx)
  have hn : (N : ℝ) * (10 / N) = 10 := mul_div_cancel₀ _ (by positivity)
  simp only [tilt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  linarith only [coeff_bound hN l hd hd1, mul_le_mul_of_nonneg_left hm'
    (div_nonneg (show 0 ≤ 1 - d by linarith) hpos.le)]

lemma exp0 {N m : ℕ} {x : Site} (hN : 1 ≤ N)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (w : ℕ → Site)
    (hx : m ≤ ((Finset.range N).filter fun i => w i = x).card) :
    log N - 30000 ≤ ∑ i ∈ Finset.range N, F0 N x (w i) := by
  unfold F0
  linarith [tilt_sum hN hm w hx 0 (d := 0) le_rfl (by norm_num)]

lemma exp1 {N m k l : ℕ} {x : Site} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (_klo : (k : ℝ) ^ 16 ≤ log N) (khi : log N ≤ 2 * (k : ℝ) ^ 16)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (w : ℕ → Site)
    (hx : m ≤ ((Finset.range N).filter fun i => w i = x).card)
    (hw : W N k l ≤ ∑ i ∈ Finset.range N, weight N l x (w i)) :
    log N + (k : ℝ)^2 ≤ ∑ i ∈ Finset.range N, F1 N k l x (w i) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have he : delta k * (k : ℝ)^9 = (k : ℝ)^2 := by unfold delta; field_simp
  have he' : 2 * delta k ^ 2 * log N ≤ 4 * (k : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left khi (show 0 ≤ 2 * delta k ^ 2 by positivity)).trans ?_
    exact le_of_eq (by unfold delta; field_simp; ring)
  obtain ⟨hd, hd1⟩ := delta_bounds hk
  refine le_trans ?_ (tilt_sum hN hm w hx l hd hd1)
  unfold W at hw
  have hbig : 8018 ≤ 11 * (k : ℝ)^2 := by nlinarith
  linarith only [he, he', hbig, mul_le_mul_of_nonneg_left hw hd]

lemma exp2 {N m k l : ℕ} {x y : Site} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (w : ℕ → Site)
    (hx : m ≤ ((Finset.range N).filter fun i => w i = x).card)
    (hy : m ≤ ((Finset.range N).filter fun i => w i = y).card)
    (hw : (∑ i ∈ Finset.range N, weight N l x (w i)) ≤ W N k l) :
    log N + min (log N) (l : ℝ) - 100 * (k : ℝ)^9 ≤
      ∑ i ∈ Finset.range N, F2 N l x y (w i) := by
  have hA : 0 < A N + 6000 := by linarith [A_nn hN]
  have hx' := count_point hx
  have hy' := count_point hy
  have he : 2 * log N - 48000 ≤
      1 / (A N + 6000) * ((∑ i ∈ Finset.range N, point x (w i)) +
        ∑ i ∈ Finset.range N, point y (w i)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA]
    change log N * A N ≤ (m : ℝ) at hm
    linarith [log_le_A hN]
  have hn : (N : ℝ) * (10 / N) = 10 := mul_div_cancel₀ _ (by positivity)
  have hbig : 48010 ≤ 84 * (k : ℝ)^9 := by
    have h : (k : ℝ) ≤ (k : ℝ)^9 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have eq : min (log N) (l : ℝ) + max 0 (log N - l) = log N := by
    rcases le_total (log N) (l : ℝ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  simp only [F2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  unfold W at hw
  linarith only [he, hw, eq, hbig]

end Astra.Barrier

/- Lower bound for visiting a fixed site m times. -/

namespace Astra

open Walk Real MeasureTheory
open scoped ProbabilityTheory ENNReal

namespace Reach

def first (x : Site) (i : ℕ) : Set Walk.Path :=
  {w | pos w i = x ∧ ∀ j < i, pos w j ≠ x}

lemma first_det (x : Site) (i : ℕ) : Det i (first x i) := by
  intro w w' h hw
  exact ⟨(pos_congr h le_rfl).symm.trans hw.1,
    fun j hj he => hw.2 j hj ((pos_congr h hj.le).trans he)⟩

lemma heat_eq (i : ℕ) (x : Site) :
    Kernel.heat i x = pr {w | pos w i = x} := by
  rcases x with ⟨a,b⟩
  have h := congrArg ENNReal.toReal (le_antisymm
    (prob_pos_le walk i a b) (Blocks.prob_pos_ge walk i a b))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    show (4:ℝ≥0∞).toReal = 4 by norm_num] at h
  rw [Kernel.heat, div_eq_iff (by positivity)]
  exact h.symm

lemma Green_eq (n : ℕ) (x : Site) :
    G n x = ∑ i ∈ Finset.range (2*n), pr {w | pos w i = x} := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [show 2*n.succ = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ← ih, G, Finset.sum_range_succ, G, heat_eq, heat_eq]
    ring

lemma first_bound (x : Site) (t : ℕ) :
    pr {w | pos w t = x} ≤
      ∑ i ∈ Finset.range (t+1), pr (first x i) * pr {w | pos w (t-i) = 0} := by
  let A := fun i => {w | w ∈ first x i ∧ pos (sh i w) (t-i) = 0}
  calc
    _ ≤ pr (⋃ i ∈ Finset.range (t+1), A i) := by
      apply pr_mono
      intro w hw
      have hex : ∃ i, pos w i = x := ⟨t, hw⟩
      let i := Nat.find hex
      have hi : i ≤ t := Nat.find_min' hex hw
      have he : pos w i = x := Nat.find_spec hex
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega),
        ⟨he, fun j hj => Nat.find_min hex hj⟩, ?_⟩
      have hh := pos_shift w i (t-i)
      change pos w t = x at hw
      rw [Nat.add_sub_of_le hi, hw, he] at hh
      exact add_left_cancel (show x + pos (sh i w) (t-i) = x + 0 by simpa using hh.symm)
    _ ≤ _ := (pr_union_finset _ A).trans (le_of_eq (Finset.sum_congr rfl
        fun i _ => pr_block (first_det x i) (det_pos _ _)))

lemma first_green (x : Site) (n : ℕ) :
    G n x ≤ (∑ i ∈ Finset.range (2*n), pr (first x i)) * G n 0 := by
  rw [Green_eq, Green_eq, Finset.sum_mul_sum]
  let F := fun t i j : ℕ => if t = i+j then pr (first x i) * pr {w | pos w j = 0} else 0
  have h (t : ℕ) (ht : t ∈ Finset.range (2*n)) :
      pr {w | pos w t = x} ≤
        ∑ i ∈ Finset.range (2*n), ∑ j ∈ Finset.range (2*n), F t i j := by
    have ht' := Finset.mem_range.mp ht
    refine (first_bound x t).trans ?_
    have hF (i j : ℕ) : 0 ≤ F t i j := by
      unfold F pr
      split <;> positivity
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show t+1 ≤ 2*n by omega))
      (f := fun i => ∑ j ∈ Finset.range (2*n), F t i j)
      (fun i _ _ => Finset.sum_nonneg fun j _ => hF i j))
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hh := Finset.single_le_sum (f := F t i) (fun j _ => hF i j)
      (Finset.mem_range.mpr (show t-i < 2*n by omega))
    apply le_trans _ hh
    unfold F
    rw [if_pos (show t=i+(t-i) by omega)]
  refine le_trans (Finset.sum_le_sum h) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp only [F, Finset.sum_ite_eq']
  split
  · exact le_rfl
  · unfold pr
    positivity

lemma many_first (x : Site) (n s m N : ℕ) (hh : 2*n + m*s ≤ N) :
    (∑ i ∈ Finset.range (2*n), pr (first x i)) * pr (Vis (m*s) (m+1)) ≤
      pr {w | m ≤ ((Finset.range N).filter fun i => pos w i = x).card} := by
  let A := fun i => {w | w ∈ first x i ∧ sh i w ∈ Vis (m*s) (m+1)}
  have hd : Set.PairwiseDisjoint (↑(Finset.range (2*n))) A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨hi,_⟩ ⟨hj,_⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have hm : ∀ i ∈ Finset.range (2*n), MeasurableSet (A i) :=
    fun i _ => Blocks.meas_block walk (first_det x i) (det_vis _ _)
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ Finset.range (2*n), pr (A i) :=
      Finset.sum_congr rfl fun i _ => (pr_block (first_det x i) (det_vis _ _)).symm
    _ = pr (⋃ i ∈ Finset.range (2*n), A i) := by
      unfold pr
      rw [measure_biUnion_finset hd hm, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    _ ≤ _ := by
      apply pr_mono
      intro w hw
      obtain ⟨i,hi,h₁,h₂⟩ := Set.mem_iUnion₂.mp hw
      have hi' := Finset.mem_range.mp hi
      change m+1 ≤ visits (sh i w) (m*s) at h₂
      refine le_trans (le_trans (Nat.le_succ m) h₂) ?_
      unfold visits
      refine Finset.card_le_card_of_injOn (fun j => i+j) ?_ ?_
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hj'' := Finset.mem_range.mp hj'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (show i+j < N by omega),
          by change pos w (i+j) = x; rw [pos_shift, h₁.1, hj'.2, add_zero]⟩
      · exact fun _ _ _ _ h => Nat.add_left_cancel h

lemma first_prob {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (hN : N ≤ 8*n)
    (x : Site) (hx : D x ≤ (N:ℝ)/exp 20000) :
    1 / (log N + 2000) ≤ ∑ i ∈ Finset.range (2*n), pr (first x i) := by
  have hN' : 1 ≤ N := hn.trans hnN
  have h₀ : 0 < D x := lt_of_lt_of_le zero_lt_one (Kernel.D_one x)
  have ha := log_le_log h₀ hx
  rw [log_div (by positivity) (by positivity), log_exp] at ha
  have nb : (N:ℝ) ≤ 8*(n:ℝ) := by exact_mod_cast hN
  have hb := log_le_log (by positivity) nb
  rw [log_mul (by norm_num) (by positivity)] at hb
  have hc := log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num)
  have hl : 1 ≤ G n x := by
    have h := (abs_le.mp (G_est n hn x)).1
    have he : (1001:ℝ) ≤ max 0 (log (n:ℝ)-log (D x)) / π := by
      rw [le_div_iff₀ pi_pos]
      linarith [le_max_right (0:ℝ) (log (n:ℝ)-log (D x)), pi_lt_four]
    linarith
  have hd := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have he := log_le_log (by positivity) (show (n:ℝ) ≤ N by exact_mod_cast hnN)
  have hu : G n 0 ≤ log (N:ℝ) + 2000 := by
    have h := (abs_le.mp (G_est n hn 0)).2
    rw [show D 0 = 1 by simp [D], log_one, sub_zero, max_eq_right hd] at h
    have : log n / π ≤ log n := by
      rw [div_le_iff₀ pi_pos]
      nlinarith [pi_gt_three]
    linarith
  rw [div_le_iff₀ (by linarith)]
  exact (hl.trans (first_green x n)).trans
    (mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))

lemma bounds (b m k : ℝ) (hk : (10^10:ℝ) ≤ k) (klo : k^16 ≤ b) (khi : b ≤ 2*k^16)
    (hm : m ≤ b * (b / π) + 10*b) (hm' : 0 ≤ m) :
    k ≤ b ∧ log (b + 2000) ≤ k/2 ∧ log (4 * (m+1)) ≤ k/10 := by
  have hk' : 1 ≤ k := by linarith
  have hkp : 0 < k := by linarith
  have hb : k ≤ b := (le_self_pow₀ hk' (show (16:ℕ) ≠ 0 by decide)).trans klo
  have hb' : 1 ≤ b := hk'.trans hb
  have h₁ : log k ≤ k/1000 := by
    have he := log_le_sub_one_of_pos (show (0:ℝ) < k / 10000 by positivity)
    rw [log_div hkp.ne' (by norm_num)] at he
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10000 by norm_num)]
  have h₂ : log b ≤ k/50 := by
    have he := log_le_log (show 0 < b by linarith) khi
    rw [log_mul (by norm_num) (by positivity), log_pow] at he
    norm_num at he
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hc : b / π ≤ b := by
    rw [div_le_iff₀ pi_pos]
    nlinarith [pi_gt_three]
  refine ⟨hb, ?_, ?_⟩
  · have he := log_le_log (show 0 < b+2000 by linarith) (show b+2000 ≤ 2*b by linarith)
    rw [log_mul (by norm_num) (by linarith)] at he
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  · have h₃ : 4*(m+1) ≤ 48*b^2 := by nlinarith
    have he := log_le_log (by positivity) h₃
    rw [log_mul (show (48:ℝ) ≠ 0 by norm_num) (by positivity), log_pow] at he
    norm_num at he
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<48 by norm_num)]

lemma cost (b m k p : ℝ) (hk : (10^10:ℝ) ≤ k) (hb : k ≤ b)
    (hm : m ≤ b * (b / π) + 10*b)
    (hp : 0 ≤ p) (hp' : p * (b - k/10) ≤ π) :
    p < 1 ∧ p/(1-p)*m ≤ b+k/2 := by
  have hk' : 0 ≤ k := by linarith
  have hb' : 0 ≤ b := by linarith
  have h₁ : p < 1 := by nlinarith [pi_lt_four]
  have h₂ : π*m ≤ (b+k/2)*(b-k/10-π) := by
    have h := mul_le_mul_of_nonneg_left hm pi_pos.le
    rw [mul_add, mul_left_comm π b, mul_div_cancel₀ _ pi_pos.ne'] at h
    nlinarith only [h, mul_le_mul_of_nonneg_right pi_lt_four.le hb',
      mul_le_mul_of_nonneg_right pi_lt_four.le hk', mul_le_mul_of_nonneg_left hb hk',
      hb, mul_le_mul_of_nonneg_right hk hb', hb']
  refine ⟨h₁, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ pi_pos
  have h := mul_le_mul_of_nonneg_left h₂ hp
  have h' := mul_le_mul_of_nonneg_left hp' (show 0 ≤ b+k/2 by positivity)
  linarith

lemma returns (s m : ℕ) (b k : ℝ) (hk : (10^10:ℝ) ≤ k) (hb : k ≤ b)
    (hm : (m:ℝ) ≤ b * (b / π) + 10*b)
    (hs : b-k/10 ≤ log ((s:ℝ)+1)) :
    exp (-b-k/2) ≤ pr (Vis (m*(2*s)) (m+1)) := by
  have hp : 0 ≤ q coord (2*s) := q_nonneg _
  have hq := (mul_le_mul_of_nonneg_left hs hp).trans (Blocks.q_le walk s)
  obtain ⟨h₁,h₂⟩ := cost b m k (q coord (2*s)) hk hb hm hp hq
  have h₃ : exp (-b-k/2) ≤ (1 - q coord (2*s))^m := by
    calc
      _ ≤ exp (m * (-(q coord (2*s) / (1 - q coord (2*s))))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (exp (-(q coord (2*s) / (1 - q coord (2*s))))) ^ m := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Blocks.one_sub_ge_exp h₁) _
  apply le_trans h₃
  have he : 1 - q coord (2*s) = (law (NoRet (2*s))ᶜ).toReal := by
    rw [prob_compl_eq_one_sub (measurable_det (det_noRet _)),
      ENNReal.toReal_sub_of_le (prob_le_one (μ := law)) ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rw [he, ← ENNReal.toReal_pow]
  exact ENNReal.toReal_mono (measure_ne_top law _) (Blocks.renewal_lower walk _ _)

end Reach

theorem lower {N m k : ℕ} (hN : 1 ≤ N) (hk : (10^10:ℝ) ≤ k)
    (klo : (k:ℝ)^16 ≤ log N) (khi : log N ≤ 2 * (k:ℝ)^16)
    (hm : (m:ℝ) ≤ log N * (log N / π) + 10 * log N)
    (x : Site) (hx : D x ≤ (N:ℝ) / exp 20000) :
    exp (-log N - k) ≤ pr {w | m ≤ ((Finset.range N).filter fun i => pos w i = x).card} := by
  let s := N / (4*(m+1))
  obtain ⟨hb,hb₁,hb₂⟩ := Reach.bounds (log N) m k hk klo khi hm (Nat.cast_nonneg m)
  have hN' : 8 ≤ N := by
    have hn := log_le_sub_one_of_pos (show (0:ℝ)<N by positivity)
    exact_mod_cast (show (8:ℝ) ≤ N by linarith)
  have hs : log N - k/10 ≤ log ((s:ℝ)+1) := by
    have hs' : (N:ℝ) ≤ 4*((m:ℝ)+1)*((s:ℝ)+1) := by
      have hh := Nat.mod_add_div N (4*(m+1))
      have hl := Nat.mod_lt N (show 0 < 4*(m+1) by omega)
      have : N ≤ 4*(m+1)*(s+1) := by
        rw [Nat.mul_add _ s 1, Nat.mul_one]
        unfold s
        omega
      exact_mod_cast this
    have h := log_le_log (by positivity) hs'
    rw [log_mul (by positivity) (by positivity)] at h
    linarith
  have ht : 2*(N/4) + m*(2*s) ≤ N := by
    have h := Nat.mul_div_le N (4*(m+1))
    change 4*(m+1)*s ≤ N at h
    have h' : 4*(m*s) ≤ N := by nlinarith only [h, Nat.zero_le s]
    rw [show m*(2*s)=2*(m*s) by ring]
    omega
  have h₁ := Reach.first_prob (n := N/4) (by omega) (by omega) (by omega) x hx
  have h₂ := Reach.returns s m (log N) k hk hb hm hs
  have h₃ : exp (-(k:ℝ)/2) ≤ 1 / (log N + 2000) := by
    rw [neg_div, Real.exp_neg, one_div]
    apply (inv_le_inv₀ (by positivity) (by linarith)).mpr
    exact (Real.log_le_iff_le_exp (by linarith)).mp hb₁
  rw [show -log N - (k:ℝ) = -(k:ℝ)/2 + (-log N - (k:ℝ)/2) by ring, exp_add]
  exact (mul_le_mul (h₃.trans h₁) h₂ (by positivity)
    (le_trans (exp_pos _).le (h₃.trans h₁))).trans (Reach.many_first x _ _ _ _ ht)

end Astra

/- A finite second moment estimate with one barrier per distance scale. -/
namespace Astra
open Walk Real MeasureTheory Barrier

namespace Moment

noncomputable def ind (s : Set Path) : Path → ℝ := s.indicator 1

lemma int_ind {s : Set Path} (hs : MeasurableSet s) : Integrable (ind s) law :=
  (integrable_const (1 : ℝ)).indicator hs

lemma val_ind {s : Set Path} (hs : MeasurableSet s) : (∫ w, ind s w ∂law) = pr s :=
  integral_indicator_one hs

lemma indicator_mul (s t : Set Path) (w : Path) :
    ind (s ∩ t) w = ind s w * ind t w := by
  by_cases hs : w ∈ s <;> by_cases ht : w ∈ t <;> simp [ind, hs, ht]

lemma union_lower (S : Finset Site) (E : Site → Set Path) (T : Set Path)
    (hE : ∀ x, MeasurableSet (E x)) (hsub : ∀ x, E x ⊆ T) (a : ℝ) :
    (∑ x ∈ S, (a * pr (E x) - a^2 * (∑ y ∈ S, pr (E x ∩ E y)))) ≤ pr T := by
  let U := ⋃ x ∈ S, E x
  have hU : MeasurableSet U := S.measurableSet_biUnion fun x _ => hE x
  have hu : U ⊆ T := Set.iUnion₂_subset fun x _ => hsub x
  let f (x : Site) (w : Path) :=
    a * ind (E x) w - a^2 * ∑ y ∈ S, ind (E x ∩ E y) w
  have hi (x : Site) : Integrable (fun w => ∑ y ∈ S, ind (E x ∩ E y) w) law :=
    integrable_finsetSum S (fun y _ => int_ind ((hE x).inter (hE y)))
  have hf (x : Site) : Integrable (f x) law :=
    ((int_ind (hE x)).const_mul a).sub ((hi x).const_mul (a^2))
  have hv (x : Site) : (∫ w, f x w ∂law) =
      a * pr (E x) - a^2 * (∑ y ∈ S, pr (E x ∩ E y)) := by
    unfold f
    rw [integral_sub ((int_ind (hE x)).const_mul a) ((hi x).const_mul (a^2)),
      integral_const_mul, integral_const_mul, val_ind (hE x),
      integral_finsetSum S (f := fun y => ind (E x ∩ E y))
        (fun y _ => int_ind ((hE x).inter (hE y)))]
    simp_rw [fun y => val_ind ((hE x).inter (hE y))]

  have hpoint (w : Path) : (∑ x ∈ S, f x w) ≤ ind U w := by
    have he : (∑ x ∈ S, f x w) = a * (∑ x ∈ S, ind (E x) w) -
        (a * ∑ x ∈ S, ind (E x) w)^2 := by
      simp only [f, indicator_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    rw [he]
    by_cases hw : w ∈ U
    · rw [ind, Set.indicator_of_mem hw, Pi.one_apply]
      nlinarith [sq_nonneg (a * (∑ x ∈ S, ind (E x) w) - 1/2)]
    · have h0 : (∑ x ∈ S, ind (E x) w) = 0 := by
        apply Finset.sum_eq_zero
        exact fun x hx => Set.indicator_of_notMem (fun he => hw (Set.mem_iUnion₂.mpr ⟨x,hx,he⟩)) _
      rw [h0, ind, Set.indicator_of_notMem hw]
      norm_num
  refine le_trans ?_ (pr_mono hu)
  rw [← val_ind hU, ← Finset.sum_congr (s₁ := S) rfl (fun x _ => hv x),
    ← integral_finsetSum S (fun x _ => hf x)]
  exact integral_mono (integrable_finsetSum S (fun x _ => hf x)) (int_ind hU) hpoint

lemma box_exists {N : ℕ} (hn : 1 ≤ N) (hl : 20004 ≤ log N) :
    ∃ S : Finset Site, exp (log N - 20004) ≤ (S.card : ℝ) ∧
      (∀ x ∈ S, D x ≤ (N : ℝ) / exp 20000) ∧ (∀ x ∈ S, ∀ y ∈ S, D (y-x) ≤ N) := by
  let r := exp ((log N - 20004) / 2)
  let w := ⌊r⌋₊
  let I := Finset.Icc (0 : ℤ) (w : ℤ)
  have hr : r^2 = exp (log N - 20004) := by
    unfold r
    rw [sq, ← exp_add]
    congr 1
    ring
  have h1 : 1 ≤ r^2 := hr.symm ▸ one_le_exp_iff.mpr (by linarith)
  have hw (a : ℤ) (ha : a ∈ I) : (0 : ℝ) ≤ a ∧ (a : ℝ) ≤ r := by
    obtain ⟨ha0,ha1⟩ := Finset.mem_Icc.mp ha
    exact ⟨by exact_mod_cast ha0, le_trans (by exact_mod_cast ha1 : (a : ℝ) ≤ w)
      (Nat.floor_le (exp_pos _).le)⟩
  have h3 : 3*r^2 ≤ (N : ℝ) / exp 20000 := by
    rw [hr, ← exp_log (show (0 : ℝ) < N by positivity), log_exp, ← exp_sub,
      show log N - 20000 = 4 + (log N - 20004) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4 : ℝ)]) (exp_pos _).le
  have h4 : 3*r^2 ≤ (N : ℝ) :=
    h3.trans (div_le_self (by positivity) (one_le_exp_iff.mpr (by norm_num)))
  refine ⟨I ×ˢ I, ?_, ?_, ?_⟩
  · have hi : I.card = w+1 := by unfold I; rw [Int.card_Icc]; omega
    have hle : r ≤ (I.card : ℝ) := by
      rw [hi, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one r).le
    rw [← hr, Finset.card_product, Nat.cast_mul, sq]
    exact mul_self_le_mul_self (exp_pos _).le hle
  · intro x hx
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    have aux (a : ℤ) (ha : a ∈ I) : (a : ℝ)^2 ≤ r^2 :=
      pow_le_pow_left₀ (hw a ha).1 (hw a ha).2 _
    unfold D
    linarith [aux _ hx1, aux _ hx2]
  · intro x hx y hy
    obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy1,hy2⟩ := Finset.mem_product.mp hy
    have aux (a b : ℤ) (ha : a ∈ I) (hb : b ∈ I) : ((a : ℝ)-b)^2 ≤ r^2 := by
      have hh : |(a : ℝ)-b| ≤ r := abs_le.mpr
        ⟨by linarith [(hw a ha).1,(hw b hb).2], by linarith [(hw b hb).1,(hw a ha).2]⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simp only [D, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    linarith [aux _ _ hy1 hx1, aux _ _ hy2 hx2]

noncomputable def level (x y : Site) := ⌊log (D (y-x))⌋₊
noncomputable def scales (N : ℕ) := Finset.range (⌊log N⌋₊ + 1)

lemma level_spec (x y : Site) :
    (level x y : ℝ) ≤ log (D (y-x)) ∧ log (D (y-x)) ≤ level x y + (1 : ℝ) :=
  ⟨Nat.floor_le (log_nonneg (D_one_le _)), (Nat.lt_floor_add_one _).le⟩

lemma level_mem {x y : Site} {N : ℕ} (h : D (y-x) ≤ N) : level x y ∈ scales N :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (log_le_log
    (lt_of_lt_of_le zero_lt_one (D_one_le _)) h)))

lemma scale_le {N l : ℕ} (hN : 1 ≤ N) (h : l ∈ scales N) : (l : ℝ) ≤ log N := by
  have hh : l ≤ ⌊log N⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  exact le_trans (Nat.cast_le.mpr hh) (Nat.floor_le (log_nonneg (by exact_mod_cast hN)))

lemma shell_card (S : Finset Site) (x : Site) (l : ℕ) :
    (((S.filter fun y => level x y = l).card : ℕ) : ℝ) ≤ 100 * exp l := by
  let r := exp (((l : ℝ) + 1) / 2)
  let w := ⌊r⌋₊
  let I (a : ℤ) := Finset.Icc (a - w : ℤ) (a + w)
  have hr : r^2 = exp l * exp 1 := by
    unfold r
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have h1 : 1 ≤ r := one_le_exp_iff.mpr (by positivity)
  have aux (a b : ℤ) (h : ((b : ℝ)-a)^2 ≤ r^2) : b ∈ I a := by
    have h0 : |(b : ℝ)-a| ≤ r := by nlinarith [sq_abs ((b : ℝ)-a)]
    have h1 : (b-a).natAbs ≤ w := by
      apply Nat.le_floor
      simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using h0
    apply Finset.mem_Icc.mpr
    omega
  have hs : (S.filter fun y => level x y = l) ⊆ I x.1 ×ˢ I x.2 := by
    intro y hy
    have hh := (level_spec x y).2
    rw [(Finset.mem_filter.mp hy).2] at hh
    have ht : D (y-x) ≤ r^2 := by
      rw [hr, ← exp_add]
      simpa only [exp_log (lt_of_lt_of_le zero_lt_one (D_one_le (y-x)))] using exp_le_exp.mpr hh
    simp only [D, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at ht
    exact Finset.mem_product.mpr ⟨aux _ _ (by nlinarith [sq_nonneg ((y.2 : ℝ)-x.2)]),
      aux _ _ (by nlinarith [sq_nonneg ((y.1 : ℝ)-x.1)])⟩
  have hi (a : ℤ) : ((I a).card : ℝ) ≤ 3 * r := by
    have he : (I a).card = 2*w+1 := by unfold I; rw [Int.card_Icc]; omega
    rw [he]
    push_cast
    have h : (w : ℝ) ≤ r := Nat.floor_le (by linarith)
    linarith
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hs)) ?_
  rw [Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ (3*r)*(3*r) := mul_le_mul (hi _) (hi _) (by positivity) (by positivity)
    _ = 9 * (exp l * exp 1) := by rw [← hr]; ring
    _ ≤ _ := by nlinarith [exp_one_lt_three, exp_pos (l : ℝ)]

def Rich (N m : ℕ) (x : Site) (w : Path) : Prop :=
  m ≤ ((Finset.range N).filter fun i => pos w i = x).card

def good (N m k : ℕ) (x : Site) : Set Path :=
  {w | Rich N m x w ∧ ∀ l ∈ scales N,
    (∑ i ∈ Finset.range N, weight N l x (pos w i)) ≤ W N k l}

lemma good_meas (N m k : ℕ) (x : Site) : MeasurableSet (good N m k x) := by
  apply measurable_det (t := N)
  intro w v h hw
  have he (i : ℕ) (hi : i ∈ Finset.range N) : pos w i = pos v i :=
    pos_congr h (Finset.mem_range.mp hi).le
  constructor
  · unfold Rich
    have eq : (Finset.range N).filter (fun i => pos w i = x) =
        (Finset.range N).filter (fun i => pos v i = x) :=
      Finset.filter_congr (fun i hi => by rw [he i hi])
    rw [← eq]
    exact hw.1
  · intro l hl
    refine le_trans ?_ (hw.2 l hl)
    exact le_of_eq (Finset.sum_congr rfl (fun i hi => by rw [he i hi]))

lemma growth {N k : ℕ} (hn : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (khi : log N ≤ 2 * (k : ℝ)^16) :
    (scales N).card * (2 * (log N / π) + 6000) ≤ exp (40 * (k : ℝ)) := by
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have hd : log N / π ≤ log N := div_le_self hl (by linarith [pi_gt_three])
  have hpow : (k : ℝ) ≤ (k : ℝ)^16 := le_self_pow₀ (by linarith) (by decide)
  have hc : ((scales N).card : ℝ) ≤ 3 * (k : ℝ)^16 := by
    rw [scales, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hl]
  have hp : 2 * (log N / π) + 6000 ≤ 5 * (k : ℝ)^16 := by linarith
  have h1 : (k : ℝ)^16 ≤ exp (16 * (k : ℝ)) := by
    rw [show (16 : ℝ) = (↑(16:ℕ) : ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (k : ℝ)]) _
  have h5 : 5 * (k : ℝ)^16 ≤ exp (20 * (k : ℝ)) := by
    rw [show 20 * (k:ℝ) = 4*k + 16*k by ring, exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp (4*(k:ℝ))]) h1 (by positivity) (by positivity)
  rw [show 40 * (k:ℝ) = 20*k + 20*k by ring, exp_add]
  exact mul_le_mul (by linarith) (hp.trans h5) (by positivity) (by positivity)

lemma good_lower {N m k : ℕ} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (klo : (k : ℝ)^16 ≤ log N) (khi : log N ≤ 2 * (k : ℝ)^16)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (x : Site)
    (hl : exp (-log N - k) ≤ pr {w | Rich N m x w}) :
    exp (-log N - 2 * k) ≤ pr (good N m k x) := by
  let E (l : ℕ) := {w : Path | log N + (k : ℝ)^2 ≤
    ∑ i ∈ Finset.range N, F1 N k l x (pos w i)}
  have hsub : {w | Rich N m x w} ⊆ good N m k x ∪ (⋃ l ∈ scales N, E l) := by
    intro w hw
    by_cases hh : ∀ l ∈ scales N,
        (∑ i ∈ Finset.range N, weight N l x (pos w i)) ≤ W N k l
    · exact Or.inl ⟨hw, hh⟩
    push Not at hh
    obtain ⟨l,hl,hh⟩ := hh
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl, exp1 hN hk klo khi hm (pos w) hw hh.le⟩)
  have hbad : pr (⋃ l ∈ scales N, E l) ≤ exp (-log N - 2 * k) := by
    refine (pr_union_finset (scales N) E).trans ?_
    refine (Finset.sum_le_sum (fun l _ => test _ (cert1 hN hk l x) (log N + (k : ℝ)^2))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (growth hN hk khi) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  have h2 : 2 * exp (-log N - 2*(k:ℝ)) ≤ exp (-log N - k) := by
    rw [show -log N - (k:ℝ) = (k:ℝ) + (-log N - 2*k) by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (k:ℝ)]) (exp_pos _).le
  linarith only [h2, hbad, hl.trans ((pr_mono hsub).trans (pr_union _ _))]

lemma pair_bound {N m k : ℕ} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (x y : Site)
    {l : ℕ} (hl : l ∈ scales N) (hxy : level x y = l) :
    pr (good N m k x ∩ good N m k y) ≤
      (2 * (log N / π) + 6000) * exp (-(log N + (l:ℝ) - 100 * (k:ℝ)^9)) := by
  subst l
  obtain ⟨hlo,hhi⟩ := level_spec x y
  refine le_trans ?_ (test _ (cert2 hN hlo hhi) _)
  apply pr_mono
  intro w hw
  have h := exp2 hN hk hm (pos w) (x := x) (y := y) hw.1.1 hw.2.1
    (hw.1.2 _ hl)
  rw [min_eq_right (scale_le hN hl)] at h
  exact h

lemma row_bound {N m k : ℕ} (hN : 1 ≤ N) (hk : (10^10 : ℝ) ≤ k)
    (khi : log N ≤ 2 * (k : ℝ)^16)
    (hm : log N * (log N / π) ≤ (m : ℝ)) (x : Site) (S : Finset Site)
    (hd : ∀ y ∈ S, D (y-x) ≤ N) :
    (∑ y ∈ S, pr (good N m k x ∩ good N m k y)) ≤
      exp (-log N + 200 * (k:ℝ)^9) := by
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  have hh : ∀ y ∈ S, level x y ∈ scales N := fun y hy => level_mem (hd y hy)
  rw [← Finset.sum_fiberwise_of_maps_to hh]
  let C := 2 * (log N / π) + 6000
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ _l ∈ scales N, C * (100 * exp (-log N + 100 * (k:ℝ)^9)) := by
      apply Finset.sum_le_sum
      intro l h
      refine (Finset.sum_le_sum (fun y hy =>
        pair_bound hN hk hm x y h (Finset.mem_filter.mp hy).2)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (shell_card S x l) (by positivity)).trans ?_
      change 100 * exp l * (C * exp _) ≤ _
      rw [show -(log N + (l:ℝ) - 100 * (k:ℝ)^9) =
        -(l:ℝ) + (-log N + 100 * (k:ℝ)^9) by ring, exp_add, exp_neg]
      field_simp
      exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      have h0 : 100 ≤ exp (k:ℝ) := by linarith [add_one_le_exp (k:ℝ)]
      refine (mul_le_mul (growth hN hk khi) (mul_le_mul_of_nonneg_right h0 (exp_pos _).le)
        (by positivity) (by positivity)).trans ?_
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith [show (k:ℝ) ≤ (k:ℝ)^9 from le_self_pow₀ (by linarith) (by decide)]

lemma combine {L k p q : ℝ} (hk : 10^10 ≤ k)
    (hp : exp (-L - 2*k) ≤ p) (hq : q ≤ exp (-L + 200*k^9)) :
    exp (-L - 400*k^9) ≤ exp (-300*k^9) * p - exp (-300*k^9)^2 * q := by
  have h9 : k ≤ k^9 := le_self_pow₀ (by linarith) (by decide)
  have ha : exp (-300*k^9)^2 * q ≤ exp (-L - 400*k^9) := by
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
    rw [sq, ← exp_add, ← exp_add, exp_le_exp]
    linarith
  have hb : 2 * exp (-L - 400*k^9) ≤ exp (-300*k^9) * p := by
    refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp k by linarith [add_one_le_exp k])
      (exp_pos _).le) (le_trans ?_ (mul_le_mul_of_nonneg_left hp (exp_pos _).le))
    rw [← exp_add, ← exp_add, exp_le_exp]
    linarith
  linarith only [ha, hb]

end Moment

open Moment

theorem second {N m k : ℕ} (hN : 1 ≤ N) (hk : (10^10:ℝ) ≤ k)
    (klo : (k:ℝ)^16 ≤ log N) (khi : log N ≤ 2 * (k:ℝ)^16)
    (hmlo : log N * (log N / π) ≤ m)
    (hmhi : (m:ℝ) ≤ log N * (log N / π) + 10 * log N) :
    exp (-1000*(k:ℝ)^9) ≤ pr {w | ∃ x : Site, m ≤ ((Finset.range N).filter fun i => pos w i = x).card} := by
  have hl : 20004 ≤ log N := by
    linarith [show (k:ℝ) ≤ (k:ℝ)^16 from le_self_pow₀ (by linarith) (by decide)]
  obtain ⟨S,hs,hx,hd⟩ := box_exists hN hl
  refine le_trans ?_ (union_lower S (good N m k) {w | ∃ x : Site, Rich N m x w} (good_meas _ _ _)
    (fun x _ hw => ⟨x,hw.1⟩) (exp (-300*(k:ℝ)^9)))
  calc
    _ ≤ exp (log N - 20004) * exp (-log N - 400*(k:ℝ)^9) := by
      rw [← exp_add, exp_le_exp]
      linarith [show (k:ℝ) ≤ (k:ℝ)^9 from le_self_pow₀ (by linarith) (by decide)]
    _ ≤ ∑ _x ∈ S, exp (-log N - 400*(k:ℝ)^9) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (exp_pos _).le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x h
      exact combine hk (good_lower hN hk klo khi hmlo x (lower hN hk klo khi hmhi x (hx x h)))
        (row_bound hN hk khi hmlo x S (hd x h))

end Astra

/- Choice of height and time scales. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

structure Scale (m N k : ℕ) : Prop where
  hn : 1 ≤ N
  hk : (10^10 : ℝ) ≤ k
  lo : (k:ℝ)^16 ≤ log N
  hi : log N ≤ 2 * (k:ℝ)^16
  mlo : log N * (log N / π) ≤ (m:ℝ)+1
  mhi : (m:ℝ)+1 ≤ log N * (log N / π) + 10 * log N

lemma scales : ∀ᶠ m : ℕ in atTop, ∃ N k, Scale m N k := by
  filter_upwards [eventually_ge_atTop ((10^10+1)^32 : ℕ)] with m hm
  let u := √(π * ((m:ℝ)+1))
  have hu : u^2 = π * ((m:ℝ)+1) := Real.sq_sqrt (by positivity)
  have h1 : ((10:ℝ)^10+1)^16 ≤ u := by
    apply le_of_sq_le_sq _ (by unfold u; positivity)
    rw [hu, ← pow_mul]
    have hh : ((10:ℝ)^10+1)^32 ≤ m := by exact_mod_cast hm
    rw [show 16 * 2 = (32:ℕ) by decide]
    exact le_trans hh (le_trans (by linarith : (m:ℝ) ≤ 1 * (m+1))
      (mul_le_mul_of_nonneg_right (by linarith [pi_gt_three]) (by positivity)))
  let N := ⌊exp u⌋₊
  have hu0 : 1 ≤ u := by linarith
  have hn : 1 ≤ N := Nat.le_floor (by simpa using one_le_exp_iff.mpr (show 0 ≤ u by linarith))
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hL : log N ≤ u := (Real.log_le_iff_le_exp (by linarith)).mpr (Nat.floor_le (exp_pos _).le)
  have hU : u ≤ log N + 1 := by
    apply Real.exp_le_exp.mp
    rw [exp_add, exp_log (by linarith)]
    have ht : exp u < (N:ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith [Real.add_one_le_exp 1]
  have hbig : ((10:ℝ)^10)^16 ≤ log N := by linarith
  let S := {i : ℕ | (i:ℝ)^16 ≤ log N}
  have hmem : 10^10 ∈ S := by norm_num [S] at hbig ⊢; exact hbig
  have hb : BddAbove S := by
    use N
    intro i hi
    by_cases h : i = 0
    · subst i; omega
    have hi1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have hi2 := le_self_pow₀ hi1 (show 16 ≠ (0:ℕ) by decide)
    exact_mod_cast (hi2.trans hi).trans (le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith : (N:ℝ)-1 ≤ N))
  let k := sSup S
  have hk : (10^10:ℝ) ≤ k := by exact_mod_cast (le_csSup hb hmem : 10^10 ≤ k)
  have hnext : log N < ((k:ℝ)+1)^16 := by
    by_contra! bad
    have hm' : k+1 ∈ S := by simpa [S] using bad
    exact Nat.not_succ_le_self _ (le_csSup hb hm')
  refine ⟨N,k,hn,hk,Nat.sSup_mem ⟨_,hmem⟩ hb,?_,?_,?_⟩
  · calc
      _ ≤ (101/100 * (k:ℝ))^16 := hnext.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
      _ ≤ 2 * (k:ℝ)^16 := by rw [mul_pow]; gcongr; norm_num
  · rw [← mul_div_assoc, div_le_iff₀ pi_pos]
    nlinarith [log_nonneg hn1]
  · have ht : u^2 ≤ (log N + 1)^2 := pow_le_pow_left₀ (by linarith) hU _
    rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ pi_pos]
    nlinarith [pi_gt_three]

namespace Scale

variable {m N k : ℕ}

lemma sizes (d : Scale m N k) : k^32 ≤ 10*m ∧ (m:ℝ) ≤ 2 * (k:ℝ)^32 := by
  have hk := d.hk
  have hlo := d.lo
  have hhi := d.hi
  have hkt : (100:ℝ) ≤ (k:ℝ)^16 :=
    le_trans (by linarith : (100:ℝ) ≤ k) (le_self_pow₀ (by linarith) (by decide))
  have hp := d.mlo
  have hq := d.mhi
  rw [← mul_div_assoc, div_le_iff₀ pi_pos] at hp
  rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ pi_pos] at hq
  constructor
  · have hh : (k:ℝ)^32 ≤ 10*m := by
      nlinarith [pi_lt_four, mul_le_mul_of_nonneg_right pi_lt_four.le (show 0 ≤ (m:ℝ)+1 by positivity)]
    exact_mod_cast hh
  · by_cases h : (m:ℝ)+1 ≤ 10 * log N
    · nlinarith
    · nlinarith [pow_le_pow_left₀ (show 0 ≤ log (N:ℝ) by linarith) hhi 2,
        mul_le_mul_of_nonneg_right pi_gt_three.le
        (show 0 ≤ (m:ℝ) + 1 - 10 * log N by linarith)]

noncomputable def blocks (k : ℕ) := ⌈exp (2000 * (k:ℝ)^9)⌉₊
noncomputable def horizon (N k : ℕ) := blocks k * N

lemma blocks_pos (k : ℕ) : 1 ≤ blocks k := Nat.ceil_pos.mpr (by positivity)

lemma time (d : Scale m N k) : 1 ≤ horizon N k ∧
    log (horizon N k) ≤ log N + 2001 * (k:ℝ)^9 := by
  have hb := blocks_pos k
  have hn := d.hn
  have hk := d.hk
  have h9 : (1:ℝ) ≤ (k:ℝ)^9 := one_le_pow₀ (by linarith)
  refine ⟨Nat.mul_pos hb hn, ?_⟩
  rw [horizon, Nat.cast_mul, log_mul (by positivity) (by positivity), add_comm]
  gcongr
  apply (log_le_iff_le_exp (by positivity)).mpr
  have h1 : (blocks k:ℝ) < exp (2000*(k:ℝ)^9) + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [show 2001*(k:ℝ)^9 = 2000*(k:ℝ)^9 + (k:ℝ)^9 by ring, exp_add]
  nlinarith [one_le_exp_iff.mpr (show 0 ≤ 2000*(k:ℝ)^9 by positivity),
    add_one_le_exp ((k:ℝ)^9)]
end Scale
end Astra

/- Amplification in independent blocks. -/

namespace Astra
open Walk Real Scale MeasureTheory
open scoped ENNReal

def low (m T : ℕ) : Set Walk.Path :=
  {w | ∀ x : Site, ((Finset.range T).filter fun i => pos w i = x).card ≤ m}

lemma low_det (m T : ℕ) : Det T (low m T) := by
  intro w v hw h x
  have he : (Finset.range T).filter (fun i => pos v i = x) =
      (Finset.range T).filter (fun i => pos w i = x) := by
    apply Finset.filter_congr
    intro i hi
    rw [pos_congr hw (Finset.mem_range.mp hi).le]
  rw [he]
  exact h x

lemma low_split (m i j : ℕ) :
    low m (i+j) ⊆ {w | w ∈ low m i ∧ sh i w ∈ low m j} := by
  intro w hw
  constructor
  · intro x
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono (Nat.le_add_right _ _)))) (hw x)
  · intro x
    refine le_trans ?_ (hw (pos w i + x))
    refine Finset.card_le_card_of_injOn (fun t => i + t) ?_ ?_
    · intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.add_lt_add_left
        (Finset.mem_range.mp ht) i), by change pos w (i+t) = _; rw [pos_shift, he]⟩
    · exact fun _ _ _ _ h => Nat.add_left_cancel h

lemma low_amp (m N t : ℕ) : pr (low m (t*N)) ≤ pr (low m N)^t := by
  induction t with
  | zero => rw [pow_zero]; exact pr_le_one _
  | succ t ih =>
    rw [Nat.succ_mul, pow_succ]
    refine (pr_mono (low_split m (t*N) N)).trans ?_
    rw [pr_block (low_det m (t*N)) (low_det m N)]
    exact mul_le_mul_of_nonneg_right ih ENNReal.toReal_nonneg

theorem late {m N k : ℕ} (_d : Scale m N k)
    (h : exp (-1000*(k:ℝ)^9) ≤
      pr {w | ∃ x : Site, m+1 ≤ ((Finset.range N).filter fun i => pos w i = x).card}) :
    pr (low m (horizon N k)) ≤ exp (-(k:ℝ)^9) := by
  have he : (low m N)ᶜ =
      {w | ∃ x : Site, m+1 ≤ ((Finset.range N).filter fun i => pos w i = x).card} := by
    ext w
    simp only [low, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Nat.succ_le_iff]
  rw [← he, pr, prob_compl_eq_one_sub (measurable_det (low_det m N)),
    ENNReal.toReal_sub_of_le (prob_le_one (μ := law)) ENNReal.one_ne_top,
    ENNReal.toReal_one] at h
  let p := exp (-1000*(k:ℝ)^9)
  have h₁ : pr (low m N) ≤ exp (-p) := by
    unfold pr p
    linarith [add_one_le_exp (-exp (-1000*(k:ℝ)^9))]
  have h₂ : (k:ℝ)^9 ≤ (blocks k : ℝ)*p := by
    unfold p
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (exp (2000*(k:ℝ)^9))) (exp_pos _).le)
    rw [← exp_add, show 2000*(k:ℝ)^9 + -1000*(k:ℝ)^9 = 1000*(k:ℝ)^9 by ring]
    linarith [add_one_le_exp (1000*(k:ℝ)^9), pow_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) 9]
  apply (low_amp m N (blocks k)).trans
  apply (pow_le_pow_left₀ ENNReal.toReal_nonneg h₁ _).trans
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [h₂])

end Astra

/- Counting marked positions and inserting two-step loops. -/

namespace Astra
open scoped ENNReal

abbrev Word := List Site

def valid (w : Word) : Prop :=
  w.head? = some 0 ∧ w.IsChain (fun a b => b - a ∈ Erdos1165.steps)

def loops (u v : Site) : Word → ℕ
  | [] => 0
  | x :: xs => (if (x :: xs).take 3 = [u,v,u] then 1 else 0) + loops u v xs

noncomputable def mass (w : Word) : ℝ≥0∞ := (1 / 4 : ℝ≥0∞) ^ w.length

def stop (m r : ℕ) (w : Word) : Prop :=
  valid w ∧ (∃ x, w.getLast? = some x ∧ w.count x = m) ∧
    (w.toFinset.filter fun x => m ≤ w.count x).card ≤ r

def tied (m : ℕ) (w : Word) : Prop :=
  stop m 4 w ∧ (∀ x, w.count x ≤ m) ∧
    (w.toFinset.filter fun x => m ≤ w.count x).card = 4

def balanced (m k : ℕ) (w : Word) : Prop :=
  ∀ u v, w.count u = m → v - u ∈ Erdos1165.steps → 16 * loops u v w ≤ m + k^21

namespace Ins

-- Mark one occurrence of a fixed nonempty word.
def occ (p : Word) : Word → ℕ
  | [] => 0
  | x :: xs => (if (x :: xs).take p.length = p then 1 else 0) + occ p xs

lemma occ_one (u : Site) (w : Word) : occ [u] w = w.count u := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [occ, List.count_cons, ih]
    by_cases hx : x = u <;> simp [hx, add_comm]

lemma occ_loop (u v : Site) (w : Word) : occ [u,v,u] w = loops u v w := by
  induction w with
  | nil => rfl
  | cons x xs ih => rw [occ, loops, ih]; rfl

lemma cons_tsum (f : Word → ℝ≥0∞) (x : Site)
    (hf : ∀ l, f l ≠ 0 → ∃ s, x :: s = l) :
    ∑' l, f l = ∑' s, f (x :: s) := by
  have h : Function.Injective (List.cons x) := fun a b hab => (List.cons.inj hab).2
  exact (h.tsum_eq (f := f) (fun l hl => hf l hl)).symm

lemma occ_identity (p : Word) (hp : p ≠ []) (w : Word) :
    (occ p w : ℝ≥0∞) =
      ∑' a : Word, ∑' b : Word, if a ++ (p ++ b) = w then (1 : ℝ≥0∞) else 0 := by
  induction w with
  | nil => simp [occ, hp]
  | cons x w ih =>
    rw [occ, Nat.cast_add, ENNReal.tsum_eq_add_tsum_ite ([] : Word)]
    congr 1
    · simp only [List.nil_append]
      by_cases h : (x :: w).take p.length = p
      · rw [if_pos h, tsum_eq_single ((x :: w).drop p.length)]
        · have he : p ++ (x :: w).drop p.length = x :: w := by
            nth_rw 1 [← h]
            rw [List.take_append_drop]
          simp [he]
        · intro b hb
          rw [if_neg]
          intro he
          apply hb
          rw [← he]
          simp
      · rw [if_neg h, Nat.cast_zero]
        have hh : ∀ b : Word, p ++ b ≠ x :: w := by
          intro b he
          apply h
          rw [← he]
          simp
        simp [hh]
    · rw [ih]
      symm
      rw [cons_tsum _ x]
      · simp
      · intro l hl
        cases l with
        | nil => simp at hl
        | cons y l =>
          by_cases h : x = y
          · exact ⟨l, by rw [h]⟩
          · simp [Ne.symm h] at hl

lemma mark (p : Word) (hp : p ≠ []) (f : Word → ℝ≥0∞) :
    (∑' w, (occ p w : ℝ≥0∞) * f w) = ∑' a : Word, ∑' b : Word, f (a ++ (p ++ b)) := by
  simp_rw [occ_identity p hp, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr (fun a => ?_)
  rw [ENNReal.tsum_comm]
  refine tsum_congr (fun b => ?_)
  rw [tsum_eq_single (a ++ (p ++ b))]
  · simp
  · intro w hw
    simp [Ne.symm hw]

noncomputable def wt (A : Set Word) (w : Word) : ℝ≥0∞ := A.indicator mass w
noncomputable def total (A : Set Word) : ℝ≥0∞ := ∑' w, wt A w

lemma mass_bump (u v : Site) (a b : Word) :
    mass (a ++ u :: b) = 16 * mass (a ++ u :: v :: u :: b) := by
  have h : (16 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ^ 2 = 1 := by
    rw [one_div, ← ENNReal.inv_pow, show (4 : ℝ≥0∞)^2 = 16 by norm_num]
    exact ENNReal.mul_inv_cancel (by norm_num) (by finiteness)
  unfold mass
  rw [show (a ++ u :: v :: u :: b).length = (a ++ u :: b).length + 2 by simp; omega]
  rw [pow_add, mul_left_comm, h, mul_one]

lemma bump {A B : Set Word} {u v : Site} {m M : ℕ}
    (ha : ∀ w ∈ A, m ≤ w.count u)
    (hb : ∀ w ∈ B, 16 * loops u v w ≤ M)
    (hab : ∀ a b : Word, a ++ u :: b ∈ A → a ++ u :: v :: u :: b ∈ B) :
    (m : ℝ≥0∞) * total A ≤ (M : ℝ≥0∞) * total B := by
  calc
    _ ≤ ∑' w, (occ [u] w : ℝ≥0∞) * wt A w := by
      rw [total, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases h : w ∈ A
      · rw [occ_one]
        exact mul_le_mul_left (Nat.cast_le.mpr (ha w h)) _
      · simp [wt, h]
    _ ≤ 16 * ∑' w, (occ [u,v,u] w : ℝ≥0∞) * wt B w := by
      rw [mark _ (by simp), mark _ (by simp), ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun a => ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases h : a ++ u :: b ∈ A
      · simp only [List.cons_append, List.nil_append, wt, Set.indicator_of_mem h,
          Set.indicator_of_mem (hab _ _ h), mass_bump u v a b, le_refl]
      · simp [wt, h]
    _ ≤ _ := by
      rw [total, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun w => ?_
      by_cases h : w ∈ B
      · rw [occ_loop, ← mul_assoc]
        have he : (16 : ℝ≥0∞) * loops u v w ≤ M := by exact_mod_cast hb w h
        exact mul_le_mul_left he _
      · simp [wt, h]

lemma loops_bump (p q u v : Site) (a b : Word) :
    loops p q (a ++ u :: v :: u :: b) ≤ loops p q (a ++ u :: b) + 3 := by
  induction a with
  | nil =>
    simp only [List.nil_append]
    rw [loops, loops]
    split_ifs <;> omega
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [loops, loops]
    cases xs with
    | nil =>
      simp only [List.nil_append]
      rw [loops, loops]
      split_ifs <;> omega
    | cons y ys =>
      have he : (x :: (y :: ys ++ u :: v :: u :: b)).take 3 =
          (x :: (y :: ys ++ u :: b)).take 3 := by cases ys <;> rfl
      rw [he]
      omega

lemma legal_bump {u v : Site} {a b : Word} (h : valid (a ++ u :: b))
    (he : v - u ∈ Erdos1165.steps) : valid (a ++ u :: v :: u :: b) := by
  have hf : u - v ∈ Erdos1165.steps := by
    rw [← neg_sub]
    unfold Erdos1165.steps at he ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he | he | he | he <;> rw [he] <;> decide
  refine ⟨?_, ?_⟩
  · cases a <;> exact h.1
  · obtain ⟨hl, hr⟩ := List.isChain_split.mp h.2
    exact List.isChain_split.mpr ⟨hl, List.isChain_cons_cons.mpr ⟨he,
      List.isChain_cons_cons.mpr ⟨hf, hr⟩⟩⟩

lemma last_bump (u v : Site) (a b : Word) :
    (a ++ u :: v :: u :: b).getLast? = (a ++ u :: b).getLast? := by
  simp [List.getLast?_append]

def tall (m : ℕ) (w : Word) : Finset Site := w.toFinset.filter fun x => m ≤ w.count x

lemma mem_tall {m : ℕ} (hm : 0 < m) {w : Word} {x : Site} :
    x ∈ tall m w ↔ m ≤ w.count x := by
  simp only [tall, Finset.mem_filter, List.mem_toFinset]
  exact and_iff_right_of_imp (fun h => List.count_pos_iff.mp (hm.trans_le h))

def fine (m t : ℕ) (w : Word) (x : Site) : Prop :=
  w.count x = m ∧ w.getLast? ≠ some x ∧
    ∀ y, y - x ∈ Erdos1165.steps → 16 * loops x y w ≤ m + t

def Ready (m k r : ℕ) : Set Word :=
  {w | stop m (4+r) w ∧
    ∃ s : Finset Site, s.card = 3-r ∧ ∀ x ∈ s, fine m (k^21 + r * (48 * k^11)) w x}

def Trail (m k r : ℕ) (u v : Site) (j : ℕ) : Set Word :=
  {w | valid w ∧ (∃ x, w.getLast? = some x ∧ w.count x = m) ∧
    ((tall m w).erase v).card ≤ 4 + r ∧ v - u ∈ Erdos1165.steps ∧
    w.count u = m + j ∧ w.getLast? ≠ some u ∧ w.getLast? ≠ some v ∧
    16 * loops u v w ≤ m + (k^21 + r * (48 * k^11) + 48*j) ∧
    ∃ s : Finset Site, s.card = 2-r ∧
      ∀ x ∈ s, x ≠ u ∧ x ≠ v ∧ fine m (k^21 + r * (48 * k^11) + 48*j) w x}

lemma trail_bump {m k r j : ℕ} {u v : Site} (hm : 0 < m) (a b : Word)
    (h : a ++ u :: b ∈ Trail m k r u v j) :
    a ++ u :: v :: u :: b ∈ Trail m k r u v (j+1) := by
  obtain ⟨hw, ⟨z, hz, hc⟩, ht, he, hu, hl, hr, hb, s, hs, hall⟩ := h
  have huv : u ≠ v := by
    intro huv
    rw [huv, sub_self] at he
    exact (by simp [Erdos1165.steps, Prod.ext_iff] : (0 : Site) ∉ Erdos1165.steps) he
  have eq : ∀ x, x ≠ u → x ≠ v →
      (a ++ u :: v :: u :: b).count x = (a ++ u :: b).count x := by
    intro x hxu hxv
    simp [Ne.symm hxu, Ne.symm hxv]
  have hsub : (tall m (a ++ u :: v :: u :: b)).erase v ⊆
      (tall m (a ++ u :: b)).erase v := by
    intro x hx
    rw [Finset.mem_erase, mem_tall hm] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_cases hxu : x = u
    · rw [hxu, hu]; omega
    · rw [← eq x hxu hx.1]
      exact hx.2
  refine ⟨legal_bump hw he, ⟨z, (last_bump _ _ _ _).trans hz, ?_⟩,
    (Finset.card_le_card hsub).trans ht, he, ?_, ?_, ?_, ?_, s, hs, ?_⟩
  · rw [eq z (fun e => hl (e ▸ hz)) (fun e => hr (e ▸ hz)), hc]
  · simp [Ne.symm huv] at hu ⊢
    omega
  · rwa [last_bump]
  · rwa [last_bump]
  · have := loops_bump u v u v a b
    omega
  · intro x hx
    obtain ⟨hxu, hxv, h1, h2, h3⟩ := hall x hx
    refine ⟨hxu, hxv, (eq x hxu hxv).trans h1, ?_, ?_⟩
    · rwa [last_bump]
    · intro y hy
      have := loops_bump x y u v a b
      have := h3 y hy
      omega

def nbr (x : Site) : Finset Site :=
  {(x.1+1,x.2), (x.1-1,x.2), (x.1,x.2+1), (x.1,x.2-1)}

lemma nbr_card (x : Site) : (nbr x).card = 4 := by
  unfold nbr
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega

lemma mem_nbr (u v : Site) : v ∈ nbr u ↔ v - u ∈ Erdos1165.steps := by
  simp [nbr, Erdos1165.steps, Prod.ext_iff]
  omega

lemma start {m k r : ℕ} {w : Word} (hr : r < 3) (h : w ∈ Ready m k r) :
    ∃ u v, w ∈ Trail m k r u v 0 := by
  obtain ⟨⟨hw, ⟨z, hz, hc⟩, ht⟩, s, hs, hall⟩ := h
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hcard := Finset.card_erase_of_mem hu
  have hn : ¬ nbr u ⊆ insert z (s.erase u) := by
    intro hn
    have h1 := Finset.card_le_card hn
    have h2 := Finset.card_insert_le z (s.erase u)
    rw [nbr_card] at h1
    omega
  obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp hn
  have he := (mem_nbr u v).mp hv
  obtain ⟨hu1, hu2, hu3⟩ := hall u hu
  refine ⟨u, v, hw, ⟨z, hz, hc⟩, (Finset.card_le_card (Finset.erase_subset v _)).trans ht,
    he, hu1, hu2, ?_, ?_, s.erase u, by omega, ?_⟩
  · rw [hz]
    intro hh
    exact hvs (Finset.mem_insert.mpr (.inl (Option.some.inj hh).symm))
  · simpa using hu3 v he
  · intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
    refine ⟨h1, ?_, by simpa using hall x h2⟩
    intro h3
    exact hvs (Finset.mem_insert_of_mem (h3 ▸ hx))

lemma finish {m k r j : ℕ} {u v : Site} {w : Word} (hj : j ≤ k^11)
    (h : w ∈ Trail m k r u v j) : w ∈ Ready m k (r + 1) := by
  obtain ⟨hw, hz, ht, _, _, _, _, _, s, hs, hall⟩ := h
  have h1 : (tall m w).card - 1 ≤ ((tall m w).erase v).card := Finset.pred_card_le_card_erase
  refine ⟨⟨hw, hz, show (tall m w).card ≤ _ by omega⟩, s, by omega, ?_⟩
  intro x hx
  obtain ⟨_, _, h3, h4, h5⟩ := hall x hx
  refine ⟨h3, h4, fun y hy => ?_⟩
  rw [Nat.add_mul, one_mul]
  have := h5 y hy
  omega

def H (k : ℕ) := k^11 / 4000 + 1

lemma index_le {k : ℕ} (j : Fin (H k)) : j.val ≤ k^11 := by
  have h := j.isLt
  unfold H at h
  omega

lemma compare {a : ℕ} {Q : ℕ → ℝ≥0∞}
    (h : ∀ j ≤ a, (a : ℝ≥0∞) * Q j ≤ (↑(a+2000 : ℕ) : ℝ≥0∞) * Q (j+1))
    (j : ℕ) (hj : j ≤ a) :
    (↑(a - 2000 * j) : ℝ≥0∞) * Q 0 ≤ (a : ℝ≥0∞) * Q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc : (a+2000) * (a - 2000 * (j+1)) ≤ a * (a - 2000*j) := by
      by_cases hn : a ≤ 2000 * (j+1)
      · simp [Nat.sub_eq_zero_of_le hn]
      have h1 : a - 2000 * (j+1) + 2000 = a - 2000*j := by omega
      rw [← h1, Nat.add_mul a 2000, Nat.mul_add a _ 2000, Nat.mul_comm a 2000]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2000 (Nat.sub_le a (2000 * (j+1))))
    apply (ENNReal.mul_le_mul_iff_right
      (show (↑(a+2000 : ℕ) : ℝ≥0∞) ≠ 0 by simp) (by finiteness)).mp
    calc
      _ ≤ (a : ℝ≥0∞) * ((↑(a - 2000 * j) : ℝ≥0∞) * Q 0) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_left (by exact_mod_cast hc) _
      _ ≤ (a : ℝ≥0∞) * ((a : ℝ≥0∞) * Q j) := mul_le_mul_right (ih (by omega)) _
      _ ≤ _ := by
        rw [mul_left_comm (↑(a + 2000 : ℕ) : ℝ≥0∞) (a : ℝ≥0∞)]
        exact mul_le_mul_right (h j (by omega)) _

lemma sweep {k : ℕ} {Q : ℕ → ℝ≥0∞} (hk : 0 < k)
    (h : ∀ j ≤ k^11, (↑(k^11 : ℕ) : ℝ≥0∞) * Q j ≤
      (↑(k^11 + 2000 : ℕ) : ℝ≥0∞) * Q (j+1)) :
    (k : ℝ≥0∞)^11 * Q 0 ≤ 8000 * ∑' j : Fin (H k), Q j := by
  have h1 (j : Fin (H k)) : Q 0 ≤ 2 * Q j := by
    have hj := j.isLt
    unfold H at hj
    have hi : k^11 ≤ 2 * (k^11 - 2000*j.val) := by omega
    apply (ENNReal.mul_le_mul_iff_right
      (show (↑(k^11 : ℕ) : ℝ≥0∞) ≠ 0 by positivity) (by finiteness)).mp
    rw [mul_left_comm]
    refine le_trans ?_ (mul_le_mul_right (compare h j (index_le j)) 2)
    rw [← mul_assoc]
    exact mul_le_mul_left (by exact_mod_cast hi) _
  have h2 : k^11 ≤ 4000 * H k := by unfold H; omega
  rw [tsum_fintype]
  calc
    _ ≤ (4000 * (H k : ℝ≥0∞)) * Q 0 := mul_le_mul_left (by exact_mod_cast h2) _
    _ = 4000 * ∑ _ : Fin (H k), Q 0 := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ 4000 * ∑ j : Fin (H k), 2 * Q j :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => h1 j) _
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]; norm_num

lemma trail_sum {m k r : ℕ} (hk : 0 < k) (hm : k^32 ≤ 10*m)
    (hr : r < 3) (u v : Site) :
    (k : ℝ≥0∞)^11 * total (Trail m k r u v 0) ≤
      8000 * ∑' j : Fin (H k), total (Trail m k r u v j) := by
  have hp : 0 < m := by have h := pow_pos hk 32; omega
  refine sweep (Q := fun j => total (Trail m k r u v j)) hk ?_
  intro j hj
  have h11 : k^11 ≤ k^21 := Nat.pow_le_pow_right hk (by decide)
  have hr' : r * (48 * k^11) ≤ 2 * (48 * k^11) := Nat.mul_le_mul_right _ (by omega)
  have ht := bump (A := Trail m k r u v j) (B := Trail m k r u v (j+1))
    (m := m) (M := m+200*k^21) (u := u) (v := v)
    (by
      rintro w ⟨_, _, _, _, hw, _⟩
      omega)
    (by
      rintro w ⟨_, _, _, _, _, _, _, hw, _⟩
      have hd := pow_pos hk 21
      omega)
    (fun a b => trail_bump hp a b)
  have hc : k^11 * (m+200*k^21) ≤ m * (k^11+2000) := by
    rw [Nat.mul_add, Nat.mul_left_comm (k^11) 200, ← pow_add, show 11+21 = 32 by rfl, Nat.mul_comm (k^11),
        Nat.mul_add m]
    omega
  apply (ENNReal.mul_le_mul_iff_right
    (show (m : ℝ≥0∞) ≠ 0 by positivity) (by finiteness)).mp
  rw [mul_left_comm (m : ℝ≥0∞) (↑(k^11 : ℕ))]
  refine le_trans (mul_le_mul_right ht (↑(k^11 : ℕ) : ℝ≥0∞)) ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left (by exact_mod_cast hc) _

lemma by_card {α : Type} {f : α → ℝ≥0∞} (s : Finset α) (c : ℝ≥0∞)
    (h : ∀ x, f x ≠ 0 → x ∈ s ∧ f x ≤ c) :
    ∑' x, f x ≤ (s.card : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := s) (fun x hx => Classical.byContradiction fun h0 => hx (h x h0).1)]
  calc
    _ ≤ ∑ _ ∈ s, c := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : f x = 0
      · simp [hx]
      exact (h x hx).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma one_idx {m k r : ℕ} (u v : Site) (w : Word) :
    (∑' j : Fin (H k), wt (Trail m k r u v j) w) ≠ 0 →
      u ∈ tall m w ∧ v ∈ nbr u ∧
      (∑' j : Fin (H k), wt (Trail m k r u v j) w) ≤ wt (Ready m k (r+1)) w := by
  intro h
  have he : ∃ j : Fin (H k), w ∈ Trail m k r u v j := by
    by_contra! h1
    simp [wt, h1] at h
  obtain ⟨j, hj⟩ := he
  have hr := finish (index_le j) hj
  have hmem := hj
  obtain ⟨_, ⟨z, hz, hc⟩, _, hv, hu, _⟩ := hj
  have hm : 0 < m := by
    rw [← hc]
    exact List.count_pos_iff.mpr (List.mem_of_getLast? hz)
  refine ⟨(mem_tall hm).mpr (by omega), (mem_nbr u v).mpr hv, ?_⟩
  rw [tsum_eq_single j]
  · simp [wt, hr, hmem]
  · intro i hi
    have hn : w ∉ Trail m k r u v i := by
      rintro ⟨_, _, _, _, h1, _⟩
      exact hi (Fin.ext (by omega))
    simp [wt, hn]

lemma overlap {m k r : ℕ} (hr : r < 3) (w : Word) :
    (∑' u, ∑' v, ∑' j : Fin (H k), wt (Trail m k r u v j) w) ≤
      28 * wt (Ready m k (r+1)) w := by
  have hc (u : Site) : (∑' v, ∑' j : Fin (H k), wt (Trail m k r u v j) w) ≠ 0 →
      u ∈ tall m w ∧ (∑' v, ∑' j : Fin (H k), wt (Trail m k r u v j) w) ≤
        4 * wt (Ready m k (r+1)) w := by
    intro h
    constructor
    · by_contra hn
      have h0 : ∀ v, (∑' j : Fin (H k), wt (Trail m k r u v j) w) = 0 :=
        fun v => Classical.byContradiction fun hx => hn (one_idx u v w hx).1
      simp only [h0, tsum_zero, ne_eq, not_true_eq_false] at h
    · have hn : ((nbr u).card : ℝ≥0∞) = 4 := by rw [nbr_card]; norm_num
      rw [← hn]
      exact by_card _ _ fun v hx => (one_idx u v w hx).2
  refine (by_card (tall m w) _ hc).trans ?_
  by_cases hw : w ∈ Ready m k (r+1)
  · have ht : (tall m w).card ≤ 4 + (r + 1) := hw.1.2.2
    rw [← mul_assoc]
    exact mul_le_mul_left (by exact_mod_cast (show (tall m w).card * 4 ≤ 28 by omega)) _
  · simp [wt, hw]

lemma interchange (f : Site → Site → Word → ℝ≥0∞) :
    (∑' u, ∑' v, ∑' w, f u v w) = ∑' w, ∑' u, ∑' v, f u v w := by
  have he (u : Site) : (∑' v, ∑' w, f u v w) = ∑' w, ∑' v, f u v w := ENNReal.tsum_comm
  simp_rw [he]
  exact ENNReal.tsum_comm

lemma stage {m k r : ℕ} (hk : 0 < k) (hm : k^32 ≤ 10*m) (hr : r < 3) :
    (k : ℝ≥0∞)^11 * total (Ready m k r) ≤ 224000 * total (Ready m k (r+1)) := by
  have hh : total (Ready m k r) ≤ ∑' u, ∑' v, total (Trail m k r u v 0) := by
    unfold total
    rw [interchange (fun u v w => wt (Trail m k r u v 0) w)]
    refine ENNReal.tsum_le_tsum fun w => ?_
    by_cases h : w ∈ Ready m k r
    · obtain ⟨u, v, hv⟩ := start hr h
      refine le_trans ?_ (ENNReal.le_tsum u)
      refine le_trans ?_ (ENNReal.le_tsum v)
      simp [wt, hv, h]
    · simp [wt, h]
  calc
    _ ≤ (k : ℝ≥0∞)^11 * ∑' u, ∑' v, total (Trail m k r u v 0) := mul_le_mul_right hh _
    _ ≤ 8000 * ∑' u, ∑' v, ∑' j : Fin (H k), total (Trail m k r u v j) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun u => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun v => trail_sum hk hm hr u v
    _ ≤ 8000 * (28 * total (Ready m k (r+1))) := by
      apply mul_le_mul_right
      unfold total
      have he (u v : Site) :
          (∑' j : Fin (H k), ∑' w, wt (Trail m k r u v j) w) =
            ∑' w, ∑' j : Fin (H k), wt (Trail m k r u v j) w := ENNReal.tsum_comm
      simp_rw [he]
      rw [interchange (fun u v w => ∑' j : Fin (H k), wt (Trail m k r u v j) w),
        ← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun w => overlap hr w
    _ = _ := by rw [← mul_assoc]; norm_num

lemma initial {m k : ℕ} (hm : 0 < m) {w : Word} (h : tied m w ∧ balanced m k w) :
    w ∈ Ready m k 0 := by
  have hs := h.1.1
  obtain ⟨z, hz, hc⟩ := hs.2.1
  have ht : (tall m w).card = 4 := h.1.2.2
  have hmz : z ∈ tall m w := (mem_tall hm).mpr hc.ge
  refine ⟨hs, (tall m w).erase z, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hmz, ht]
  intro x hx
  obtain ⟨hxz, hxt⟩ := Finset.mem_erase.mp hx
  have he := le_antisymm (h.1.2.1 x) ((mem_tall hm).mp hxt)
  refine ⟨he, ?_, fun y hy => ?_⟩
  · rw [hz]
    exact fun e => hxz (Option.some.inj e).symm
  · simpa using h.2 x y he hy

lemma total_le {A B : Set Word} (h : A ⊆ B) : total A ≤ total B := by
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ A
  · simp [wt, hw, h hw]
  · simp [wt, hw]

end Ins

open Ins in
theorem insert_bound (m k : ℕ) (hk : 10^10 ≤ k) (hm : k^32 ≤ 10*m) :
    (∑' w : Word, Set.indicator {w | tied m w ∧ balanced m k w} mass w) * (k:ℝ≥0∞)^33 ≤
      10^30 * (∑' w : Word, Set.indicator {w | stop m 7 w} mass w) := by
  have hk' : 0 < k := by omega
  have hp : 0 < m := by have := pow_pos hk' 32; omega
  have h0 : total {w | tied m w ∧ balanced m k w} ≤ total (Ready m k 0) :=
    total_le (fun _ h => initial hp h)
  have h3 : total (Ready m k 3) ≤ total {w | stop m 7 w} := total_le (fun _ h => h.1)
  let K := (k : ℝ≥0∞)^11
  have hpow : (k : ℝ≥0∞)^33 = K * K * K := by
    dsimp [K]
    rw [← pow_add, ← pow_add]
  rw [hpow, mul_comm]
  calc
    _ ≤ K * K * K * total (Ready m k 0) := mul_le_mul_right h0 _
    _ ≤ K * K * (224000 * total (Ready m k 1)) := by
      rw [mul_assoc (K*K)]
      exact mul_le_mul_right (stage hk' hm (by decide : 0 < 3)) _
    _ = 224000 * (K * (K * total (Ready m k 1))) := by ac_rfl
    _ ≤ 224000 * (K * (224000 * total (Ready m k 2))) :=
      mul_le_mul_right (mul_le_mul_right (stage hk' hm (by decide : 1 < 3)) _) _
    _ = (224000 * 224000) * (K * total (Ready m k 2)) := by ac_rfl
    _ ≤ (224000 * 224000) * (224000 * total (Ready m k 3)) :=
      mul_le_mul_right (stage hk' hm (by decide : 2 < 3)) _
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul' (by norm_num) h3

end Astra

/- Cylinder masses and the first four sites to reach the level. -/

namespace Astra
open Walk Ins MeasureTheory Erdos1165
open scoped ENNReal

def hit (m : ℕ) : Set Path :=
  {w | ∃ n, (∀ x, localTime coord n w x ≤ m) ∧ (∃ x, localTime coord n w x = m) ∧
    (4 : ℕ∞) ≤ (favouriteSites coord n w).encard}

def skew (m k : ℕ) : Set Path :=
  {w | ∃ n, tied m (traceAt 0 w n) ∧ ¬balanced m k (traceAt 0 w n)}

lemma trace_append (w : Path) (n : ℕ) :
    traceAt 0 w (n+1) = traceAt 0 w n ++ [pos w n] := by
  simp [traceAt, List.range_succ]

lemma trace_count (w : Path) (n : ℕ) (x : Site) :
    (traceAt 0 w n).count x = ((Finset.range n).filter fun i => pos w i = x).card := by
  induction n with
  | zero => simp [trace_zero]
  | succ n ih =>
    rw [trace_append, List.count_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : pos w n = x
    · simp [h]
    · simp [h]

namespace Crossing

lemma legal {w : Path} (hw : ∀ i, w i ∈ steps) (n : ℕ) :
    valid (traceAt 0 w (n+1)) := by
  constructor
  · simp [trace_cons]
  have aux (z : Site) (s : Path) (hs : ∀ i, s i ∈ steps) :
      (traceAt z s (n+1)).IsChain (fun a b => b - a ∈ steps) := by
    induction n generalizing z s with
    | zero => simp [trace_cons, trace_zero]
    | succ n ih =>
      have hh := ih (z + s 0) (sh 1 s) (fun i => hs (1+i))
      rw [trace_cons] at hh
      rw [trace_cons, trace_cons]
      exact List.isChain_cons_cons.mpr ⟨by simpa using hs 0, hh⟩
  exact aux _ _ hw

def cyl (l : Word) : Set Path := {w | traceAt 0 w l.length = l}

lemma cyl_meas (l : Word) : MeasurableSet (cyl l) := by
  apply measurable_det (t := l.length)
  intro w v h hw
  change traceAt 0 v l.length = l
  exact (trace_det h 0).symm.trans hw

lemma cyl_law {l : Word} (hl : valid l) : law (cyl l) = 4 * mass l := by
  have aux (z : Site) (t : Word) (ht : (z :: t).IsChain (fun a b => b - a ∈ steps)) :
      law {w | traceAt z w (t.length + 1) = z :: t} = (1 / 4 : ℝ≥0∞) ^ t.length := by
    induction t generalizing z with
    | nil => simp [trace_cons, trace_zero]
    | cons y t ih =>
      obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp ht
      let B := {w | traceAt y w (t.length + 1) = y :: t}
      have hB : Det (t.length+1) B := fun w v h hw => (trace_det h y).symm.trans hw
      have he : {w | traceAt z w ((y::t).length + 1) = z :: y :: t} =
          {w | w 0 = y - z ∧ sh 1 w ∈ B} := by
        ext w
        simp only [Set.mem_ofPred_eq, List.length_cons]
        rw [trace_cons, List.cons.injEq, eq_self, true_and]
        constructor
        · intro h
          have hh : z + w 0 = y := by
            rw [trace_cons] at h
            exact (List.cons.inj h).1
          rw [hh] at h
          exact ⟨eq_sub_iff_add_eq'.mpr hh, h⟩
        · rintro ⟨h, hb⟩
          rw [h, add_comm z (y-z), sub_add_cancel]
          exact hb
      have hstep : law {w | w 0 = y - z} = (4:ℝ≥0∞)⁻¹ := prob_step_eq walk 0 h1
      rw [he, show law {w | w 0 = y-z ∧ sh 1 w ∈ B} = law {w | w 0 = y-z} * law B from
        prob_block_law (det_zero _) hB, hstep, show law B = _ from ih y h2, List.length_cons,
        pow_succ', one_div]
  cases l with
  | nil => simp [valid] at hl
  | cons a l =>
    obtain ⟨ha,h⟩ := hl
    have ha0 : a = 0 := Option.some.inj ha
    subst a
    unfold cyl mass
    rw [List.length_cons, aux _ _ h, pow_succ', ← mul_assoc, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by finiteness), one_mul]

lemma mono {m : ℕ} (hm : 0 < m) (w : Path) {a b : ℕ} (h : a ≤ b) :
    tall m (traceAt 0 w a) ⊆ tall m (traceAt 0 w b) := by
  intro x hx
  rw [mem_tall hm, trace_count] at hx ⊢
  exact hx.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h)))

lemma last_new {m : ℕ} (hm : 0 < m) (w : Path) (n : ℕ)
    (h : ∃ x, (traceAt 0 w (n+1)).getLast? = some x ∧
      (traceAt 0 w (n+1)).count x = m) :
    (tall m (traceAt 0 w n)).card < (tall m (traceAt 0 w (n+1))).card := by
  obtain ⟨x, hx, hc⟩ := h
  have he : pos w n = x := by simpa [trace_append] using hx
  apply Finset.card_lt_card
  refine ⟨mono hm w (Nat.le_succ _), fun hn => ?_⟩
  have h0 := (mem_tall hm).mp (hn ((mem_tall hm).mpr hc.ge))
  simp [trace_append, he] at hc
  omega

lemma order {m : ℕ} (hm : 0 < m) {u v : Word} {w : Path} (hu : w ∈ cyl u) (hv : w ∈ cyl v)
    (hl : ∃ x, v.getLast? = some x ∧ v.count x = m)
    (he : (tall m u).card = (tall m v).card) : v.length ≤ u.length := by
  change traceAt 0 w u.length = u at hu
  change traceAt 0 w v.length = v at hv
  by_contra! h
  cases en : v.length with
  | zero => omega
  | succ n =>
    rw [en] at hv
    have hm' := Finset.card_le_card (mono hm w (show u.length ≤ n by omega))
    have hlt := last_new hm w n (by rwa [hv])
    rw [hu] at hm'
    rw [hv] at hlt
    omega

def slice (m j : ℕ) (l : Word) : Set Path :=
  {w | stop m 7 l ∧ (tall m l).card = j ∧ w ∈ cyl l}

lemma slice_sum {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (∑' l, law (slice m j l)) ≤ 1 := by
  have dis : Pairwise (fun u v => Disjoint (slice m j u) (slice m j v)) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    rintro w ⟨hu, huj, hwu⟩ ⟨hv, hvj, hwv⟩
    have he := huj.trans hvj.symm
    have hlen := le_antisymm (order hm hwv hwu hu.2.1 he.symm) (order hm hwu hwv hv.2.1 he)
    apply huv
    exact (show traceAt 0 w u.length = u from hwu).symm.trans (by rw [hlen]; exact hwv)
  have meas (l : Word) : MeasurableSet (slice m j l) := by
    by_cases h : stop m 7 l
    · by_cases ht : (tall m l).card = j
      · simpa [slice, h, ht] using cyl_meas l
      · simp [slice, h, ht]
    · simp [slice, h]
  rw [← measure_iUnion dis meas]
  exact prob_le_one

lemma stop_total {m : ℕ} (hm : 0 < m) :
    4 * total {l | stop m 7 l} ≤ 8 := by
  unfold total
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' l, ∑' j : Fin 8, law (slice m j l) := by
      apply ENNReal.tsum_le_tsum
      intro l
      by_cases h : stop m 7 l
      · have hc : (tall m l).card ≤ 7 := h.2.2
        have he : slice m (tall m l).card l = cyl l := by ext w; simp [slice, h]
        simp only [wt, Set.indicator_of_mem (show l ∈ {l | stop m 7 l} from h)]
        rw [← cyl_law h.1, ← he]
        exact ENNReal.le_tsum (f := fun j : Fin 8 => law (slice m j l)) ⟨(tall m l).card, by omega⟩
      · simp [wt, h]
    _ = ∑' j : Fin 8, ∑' l, law (slice m j l) := ENNReal.tsum_comm
    _ ≤ ∑' _ : Fin 8, (1 : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j => slice_sum hm j
    _ = _ := by simp [tsum_fintype]

lemma exists_tie {m : ℕ} (hm : 0 < m) {w : Path} (hw : ∀ i, w i ∈ steps)
    (h : w ∈ hit m) : ∃ n, tied m (traceAt 0 w n) := by
  classical
  obtain ⟨t, ht, ⟨z,hz⟩, hc⟩ := h
  have ht' (x : Site) : (traceAt 0 w (t+1)).count x ≤ m := by
    rw [trace_count]; exact ht x
  let P (n : ℕ) := 4 ≤ (tall m (traceAt 0 w n)).card
  have hp : P (t+1) := by
    have he : favouriteSites coord t w ⊆ (tall m (traceAt 0 w (t+1)) : Set Site) := by
      intro x hx
      rw [Finset.mem_coe, mem_tall hm, trace_count, ← hz]
      exact hx z
    have h4 := hc.trans (Set.encard_mono he)
    rw [Set.encard_coe_eq_coe_finsetCard] at h4
    unfold P
    exact_mod_cast h4
  have hex : ∃ n, P n := ⟨_,hp⟩
  have hf := Nat.find_spec hex
  have hu := Nat.find_min' hex hp
  cases he : Nat.find hex with
  | zero =>
    rw [he] at hf
    simp [P, tall, trace_zero] at hf
  | succ n =>
    have hprev := Nat.find_min hex (show n < Nat.find hex by omega)
    rw [he] at hf hu
    have hub (x : Site) : (traceAt 0 w (n+1)).count x ≤ m := by
      refine le_trans ?_ (ht' x)
      rw [trace_count, trace_count]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hu))
    let x := pos w n
    have hs : tall m (traceAt 0 w (n+1)) ⊆ insert x (tall m (traceAt 0 w n)) := by
      intro y hy
      by_cases hxy : x = y
      · exact Finset.mem_insert.mpr (.inl hxy.symm)
      apply Finset.mem_insert_of_mem
      rw [mem_tall hm] at hy ⊢
      simpa [trace_append, show pos w n ≠ y from hxy] using hy
    unfold P at hprev hf
    have hcard := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    have hx : x ∈ tall m (traceAt 0 w (n+1)) := by
      by_contra hn
      have hsub : tall m (traceAt 0 w (n+1)) ⊆ tall m (traceAt 0 w n) :=
        fun y hy => (Finset.mem_insert.mp (hs hy)).resolve_left (fun e => hn (e ▸ hy))
      exact hprev (hf.trans (Finset.card_le_card hsub))
    have heq : (tall m (traceAt 0 w (n+1))).card = 4 := by omega
    exact ⟨n+1, ⟨legal hw n, ⟨x, by simp [trace_append, x],
      le_antisymm (hub _) ((mem_tall hm).mp hx)⟩, heq.le⟩, hub, heq⟩

end Crossing

open Crossing

theorem bridge (m k : ℕ) (hk : 10^10 ≤ k) (hm : k^32 ≤ 10*m) :
    pr (hit m) ≤ pr (skew m k) + 10^40 / (k:ℝ)^33 := by
  let A : Set Word := {l | tied m l ∧ balanced m k l}
  let C (l : Word) := {w | l ∈ A ∧ w ∈ cyl l}
  have hk' : 0 < k := by omega
  have hm' : 0 < m := by have := pow_pos hk' 32; omega
  have hs : hit m ≤ᵐ[law] (skew m k ∪ ⋃ l, C l : Set Path) := by
    filter_upwards [ae_steps] with w hw hh
    obtain ⟨n, hn⟩ := exists_tie hm' hw hh
    by_cases hb : balanced m k (traceAt 0 w n)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨traceAt 0 w n, ⟨hn,hb⟩, ?_⟩)
      change traceAt 0 w (traceAt 0 w n).length = traceAt 0 w n
      simp [traceAt]
    · exact Or.inl ⟨n, hn, hb⟩
  have hl : law (⋃ l, C l) ≤ 4 * total A := by
    refine (measure_iUnion_le C).trans ?_
    rw [total, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    by_cases h : l ∈ A
    · have he : C l = cyl l := by ext w; simp [C, h]
      rw [he, cyl_law h.1.1.1]
      simp [wt,h]
    · simp [C, h]
  have ht : total A * (k : ℝ≥0∞)^33 ≤ 10^30 * total {l | stop m 7 l} := insert_bound m k hk hm
  have he : law (⋃ l, C l) * (k:ℝ≥0∞)^33 ≤ 10^30 * 8 := calc
    _ ≤ 4 * total A * (k : ℝ≥0∞)^33 := mul_le_mul_left hl _
    _ ≤ 4 * (10^30 * total {l | stop m 7 l}) := by
      rw [mul_assoc]
      exact mul_le_mul_right ht _
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_right (stop_total hm') _
  refine (show pr (hit m) ≤ pr (skew m k ∪ ⋃ l, C l) from
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans ((pr_union _ _).trans ?_)
  apply add_le_add le_rfl
  rw [le_div_iff₀ (by positivity)]
  have hreal := ENNReal.toReal_mono (by finiteness) he
  rw [pr]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hreal
  norm_num at hreal
  linarith

end Astra

/- An exponential test that counts a specified two-step loop. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

namespace Tilt

def nxt (v : Site) (p : ℕ) (z : Site) : ℕ :=
  if z = 0 then 1 else if p = 1 ∧ z = v then 2 else 0

noncomputable def score (a s c : ℝ) (p : ℕ) (z : Site) : ℝ :=
  (if z = 0 then a else 0) + (if p = 2 ∧ z = 0 then s else 0) - c

def extra (v : Site) (p : ℕ) (l : Word) : ℕ :=
  if p = 1 ∧ l.take 2 = [v,0] then 1 else if p = 2 ∧ l.take 1 = [0] then 1 else 0

lemma extra_cons {v : Site} (hv : v ≠ 0) (p : ℕ) (z : Site) (l : Word) :
    loops 0 v (z::l) + extra v p (z::l) =
    (if p = 2 ∧ z = 0 then 1 else 0) + (loops 0 v l + extra v (nxt v p z) l) := by
  rw [loops]
  by_cases h : z = 0
  · subst z
    simp [extra, nxt, Ne.symm hv, add_comm]
  · by_cases hp : p = 1 ∧ z = v
    · obtain ⟨rfl, rfl⟩ := hp
      simp [extra, nxt, hv]
    · simp [extra, nxt, h, ← and_assoc, hp]

lemma score_eq {v : Site} (hv : v ≠ 0) (a s c : ℝ) (p : ℕ) (l : Word) :
    scan (nxt v) (score a s c) p l =
    a * l.count (0 : Site) + s * (loops 0 v l + extra v p l : ℕ) - c * l.length := by
  induction l generalizing p with
  | nil => simp [scan, loops, extra]
  | cons z l ih =>
    rw [scan, ih, extra_cons hv, List.count_cons, List.length_cons]
    simp only [score, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> ring

noncomputable def R (N : ℕ) (s : ℝ) := (exp s - 1) * (1 + G N 0)
noncomputable def pot (N : ℕ) (v : Site) (s : ℝ) (p : ℕ) (z : Site) : ℝ :=
  1 + G N z + (if p = 2 ∧ z = 0 then R N s else 0) +
    (if p = 1 ∧ z = v then R N s / 4 else 0)

lemma Rnn (N : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ R N s :=
  mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hs)) (by linarith [G_nonneg N 0])

lemma atom (z y : Site) (r : ℝ) (hr : 0 ≤ r) (f : Site → ℝ) :
    P (fun x => f x + (if x = y then r else 0)) z ≤ P f z + r / 4 := by
  have h : (∑ e ∈ stepsF, if z + e = y then r else 0) ≤ r := by
    simp_rw [show ∀ e, z + e = y ↔ e = y - z from fun e => by rw [eq_sub_iff_add_eq']]
    rw [Finset.sum_ite_eq']
    split <;> first | assumption | exact le_rfl
  simp [stepsF] at h
  unfold P
  linarith only [h]

noncomputable def rate (N : ℕ) (s : ℝ) :=
  1 / (1001 + log N / π) - (exp s - 1) / 16

lemma pot_ge (N : ℕ) (v : Site) {s : ℝ} (hs : 0 ≤ s) (p : ℕ) (z : Site) :
    1 ≤ pot N v s p z := by
  unfold pot
  split_ifs <;> linarith [G_nonneg N z, Rnn N hs]

lemma pot_step {N : ℕ} (hN : 1 ≤ N) {v : Site} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s)
    (p : ℕ) (z : Site) :
    P (pot N v s (nxt v p z)) z ≤ pot N v s p z * exp (-score (rate N s) s (10/N) p z) := by
  have h := G_drift N hN z
  let f (x : Site) := 1 + G N x
  have he : P f z = 1 + P (G N) z := by unfold P f; ring
  have hc : 0 ≤ (10:ℝ)/N := by positivity
  have h1 : 1 ≤ f z := by dsimp [f]; linarith [G_nonneg N z]
  by_cases hz : z = 0
  · subst z
    rw [if_pos rfl] at h
    have hq : 1 / (1001 + log (N:ℝ) / π) * f 0 ≤ 1 := by
      have h0 := Barrier.G_upper hN 0
      rw [one_div, inv_mul_le_iff₀ (by linarith [G_nonneg N 0] : 0 < 1001 + log (N:ℝ) / π)]
      unfold f
      linarith
    have hL : P (pot N v s (nxt v p 0)) 0 ≤ P f 0 + R N s / 4 / 4 := by
      simpa [P, nxt, pot, f]
        using atom 0 v _ (div_nonneg (Rnn N hs) (show (0:ℝ) ≤ 4 by norm_num)) f
    have hR : pot N v s p 0 * exp (-score (rate N s) s (10/N) p 0) =
        f 0 * exp (-rate N s + 10/N) := by
      by_cases hp : p = 2
      · simp [pot, hp, score, Ne.symm hv, R, f, show -(rate N s + s - 10 / N) =
          -s + (-rate N s + 10/N) by ring, exp_add, exp_neg]
        field_simp
        ring
      · simp [pot, hp, score, Ne.symm hv, f, sub_eq_add_neg, add_comm]
    rw [hR]
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp (-rate N s + 10/N))
      (show 0 ≤ f 0 by linarith)
    have hb : R N s = (exp s - 1) * f 0 := rfl
    unfold rate at ha ⊢
    linarith [mul_le_mul_of_nonneg_right h1 hc]
  · rw [if_neg hz] at h
    have ha := mul_le_mul_of_nonneg_left (add_one_le_exp ((10:ℝ)/N))
      (show 0 ≤ pot N v s p z by linarith [pot_ge N v hs p z])
    rw [show -score (rate N s) s (10/N) p z = 10/N by simp [score, hz]]
    refine le_trans ?_ ha
    have hb := mul_le_mul_of_nonneg_right (pot_ge N v hs p z) hc
    by_cases hp : p = 1 ∧ z = v
    · have hl : P (pot N v s (nxt v p z)) z ≤ P f z + R N s / 4 := by
        simpa [P, nxt, hv, hp, pot, f] using atom z 0 _ (Rnn N hs) f
      have : pot N v s p z = 1 + G N z + R N s / 4 := by simp [pot, hp]
      linarith
    · have hl : P (pot N v s (nxt v p z)) z = P f z := by simp [P, nxt, hz, hp, pot, f]
      have : pot N v s p z = 1 + G N z := by simp [pot, hz, hp]
      linarith
end Tilt
end Astra

/- A deviation estimate valid at all prefixes up to the horizon. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

namespace Tilt
open Scale

variable {m N k : ℕ}

noncomputable def eps (k : ℕ) : ℝ := 1 / (16*(k:ℝ)^11)

lemma exp_aux {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1/2) :
    exp s - 1 ≤ s + 2*s^2 := by
  have he := Real.exp_bound_div_one_sub_of_interval h (show s < 1 by linarith)
  rw [le_div_iff₀ (by linarith)] at he
  apply le_of_mul_le_mul_right _ (show 0 < 1-s by linarith)
  nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-2*s by linarith)]

lemma bonus (d : Scale m N k) (b : ℕ) (h : m + k^21 ≤ 16*b) :
    16000 * (k:ℝ)^9 ≤ eps k * b - (exp (eps k)-1)/16 * m := by
  have hk := d.hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hk1 : 1 ≤ (k:ℝ)^11 := one_le_pow₀ (by linarith)
  have hp : 0 ≤ eps k := by unfold eps; positivity
  have hq : eps k ≤ 1/2 := by unfold eps; rw [div_le_iff₀ (by positivity)]; linarith
  have hb : (m:ℝ) + (k:ℝ)^21 ≤ 16*b := by exact_mod_cast h
  have h1 : eps k * (k:ℝ)^21 = (k:ℝ)^10 / 16 := by unfold eps; field_simp
  have h2 : eps k ^ 2 * (k:ℝ)^32 = (k:ℝ)^10 / 256 := by unfold eps; field_simp; norm_num
  linarith only [pow_nonneg hk0.le 9, mul_le_mul_of_nonneg_left hb hp, h1, h2,
    mul_le_mul_of_nonneg_right (exp_aux hp hq) (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left d.sizes.2 (sq_nonneg (eps k)),
    mul_le_mul_of_nonneg_right hk (pow_nonneg hk0.le 9)]

lemma main_cost (d : Scale m N k) :
    let L := log (horizon N k)
    L - 10000 * (k:ℝ)^9 ≤ 1 / (1001 + L / π) * m := by
  intro L
  have hk := d.hk
  have hx : (1:ℝ) ≤ (k:ℝ)^9 := one_le_pow₀ (by linarith)
  have hL : 0 ≤ L := log_nonneg (by exact_mod_cast d.time.1)
  have ht : L ≤ log N + 2001 * (k:ℝ)^9 := d.time.2
  have hlo : 0 ≤ log (N:ℝ) := log_nonneg (by exact_mod_cast d.hn)
  have hm := d.mlo
  rw [← mul_div_assoc, div_le_iff₀ pi_pos] at hm
  have hD := div_nonneg hL pi_pos.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1001 + L / π)]
  apply le_of_mul_le_mul_right _ pi_pos
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ pi_pos.ne']
  by_cases h : L ≤ 10000 * (k:ℝ)^9
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith [pi_pos])) (by positivity)
  · have hx1 : 1001*π + L ≤ log N + 6100 * (k:ℝ)^9 := by linarith [pi_lt_four]
    have hx2 : L - 10000*(k:ℝ)^9 ≤ log N - 6100 * (k:ℝ)^9 := by linarith
    have hv := mul_le_mul hx2 hx1 (by linarith [pi_pos]) (by linarith)
    nlinarith only [hv, hm, pi_lt_four, hx]

def excess (m k T : ℕ) (v : Site) : Set Path :=
  {w | ∃ i ≤ T, (traceAt 0 w i).count (0 : Site) = m ∧
    m + k^21 ≤ 16 * loops 0 v (traceAt 0 w i)}

lemma excess_bound (d : Scale m N k) (v : Site) (hv : v ≠ 0) :
    pr (excess m k (horizon N k) v) ≤ exp (-(k:ℝ)^9) / (horizon N k) := by
  let T := horizon N k
  have ht : 1 ≤ T := d.time.1
  have hk := d.hk
  have h9 : (1:ℝ) ≤ (k:ℝ)^9 := one_le_pow₀ (by linarith)
  have hs : 0 ≤ eps k := by unfold eps; positivity
  have hb := scan_le (nxt v) (score (rate T (eps k)) (eps k) (10/T)) (pot T v (eps k))
    (pot_ge T v hs) (pot_step ht hv hs) T 0 0 (log T + 5000 * (k:ℝ)^9)
  refine le_trans (pr_mono ?_) (hb.trans ?_)
  · rintro w ⟨i,hi,hc,hl⟩
    refine ⟨i, hi, ?_⟩
    rw [score_eq hv, hc, show extra v 0 (traceAt 0 w i) = 0 by simp [extra], add_zero,
      show (traceAt 0 w i).length = i by simp [traceAt]]
    have ht' : 10 / (T:ℝ) * i ≤ 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
    have hh := main_cost d
    change log (T:ℝ) - _ ≤ _ at hh
    unfold rate
    dsimp only [T] at *
    linarith only [bonus d _ hl, ht', h9, hh]
  · have hu : log (T:ℝ) ≤ 2003 * (k:ℝ)^18 := by
      linarith [show log (T:ℝ) ≤ log N + 2001 * (k:ℝ)^9 from d.time.2, d.hi,
        pow_le_pow_right₀ (show (1:ℝ) ≤ k by linarith) (by decide : 9 ≤ 18),
        pow_le_pow_right₀ (show (1:ℝ) ≤ k by linarith) (by decide : 16 ≤ 18)]
    have hl : 0 ≤ log (T:ℝ) := log_nonneg (by exact_mod_cast ht)
    have hE : pot T v (eps k) 0 0 ≤ exp (4999 * (k:ℝ)^9) := by
      simp only [pot, show ¬ (0:ℕ) = 2 by decide, zero_ne_one, false_and, ↓reduceIte, add_zero]
      have ht1 := add_one_le_exp (2499.5 * (k:ℝ)^9)
      rw [show 4999 * (k:ℝ)^9 = 2499.5 * (k:ℝ)^9 + 2499.5 * (k:ℝ)^9 by ring, exp_add]
      have hA : log T / π ≤ log T := by
        rw [div_le_iff₀ pi_pos]
        nlinarith [pi_gt_three]
      nlinarith [Barrier.G_upper ht 0, pow_le_pow_left₀ (by positivity) ht1 2]
    refine le_trans (mul_le_mul_of_nonneg_right hE (exp_pos _).le) ?_
    rw [← exp_add, show 4999 * (k:ℝ)^9 + -(log (T:ℝ) + 5000 * (k:ℝ)^9) =
      -(k:ℝ)^9 - log T by ring, exp_sub, exp_log (by positivity)]

end Tilt
end Astra

/- Translate the test to the first visit to any site. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

open Astra.Tilt Scale
lemma anchor_count (u : Site) (l : Word) :
    (l.map (u + ·)).count u = l.count 0 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    simp

lemma anchor_loops (u v : Site) (l : Word) :
    loops u v (l.map (u + ·)) = loops 0 (v-u) l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.map_cons, loops, loops, ih]
    have hh (x : Site) : u + x = v ↔ x = v - u := by rw [eq_sub_iff_add_eq']
    match l with
    | [] => simp
    | [_] => simp
    | _::_::_ => simp [hh]

lemma anchor {n m k T : ℕ} (hm : 0 < m) (hn : n ≤ T) (u v z : Site) (w : Path)
    (hc : (traceAt z w n).count u = m) (he : m + k^21 ≤ 16 * loops u v (traceAt z w n)) :
    ∃ j < n, sh j w ∈ excess m k T (v-u) := by
  induction n generalizing z w with
  | zero => simp [trace_zero] at hc; omega
  | succ n ih =>
    by_cases hz : z = u
    · subst z
      have h : traceAt u w (n+1) = (traceAt 0 w (n+1)).map (u + ·) := by
        simp [traceAt, Function.comp_def]
      rw [h, anchor_count] at hc
      rw [h, anchor_loops] at he
      exact ⟨0, Nat.zero_lt_succ _, by rw [sh_zero]; exact ⟨n+1, hn, hc, he⟩⟩
    · rw [trace_cons, List.count_cons] at hc
      rw [trace_cons, loops] at he
      simp only [beq_iff_eq, hz, ↓reduceIte, add_zero] at hc
      simp [hz] at he
      obtain ⟨j,hj,hs⟩ := ih (by omega) _ _ hc he
      rw [Blocks.sh_sh] at hs
      exact ⟨1+j, by omega, hs⟩

lemma excess_det (m k T : ℕ) (v : Site) : Det T (excess m k T v) := by
  rintro w s he ⟨i,hi,hc,hl⟩
  refine ⟨i,hi,?_⟩
  rw [← trace_det (n := i) (fun j hj => he j (hj.trans_le hi))]
  exact ⟨hc,hl⟩

def early (m k T : ℕ) : Set Path :=
  ⋃ j ∈ Finset.range T, ⋃ v ∈ stepsF, {w | sh j w ∈ excess m k T v}

lemma early_bound {m N k : ℕ} (d : Scale m N k) :
    pr (early m k (horizon N k)) ≤ 4 * exp (-(k:ℝ)^9) := by
  let T := horizon N k
  let B (j : ℕ) (v : Site) := {w | sh j w ∈ excess m k T v}
  have ht : 1 ≤ T := d.time.1
  refine (pr_union_finset (Finset.range T) (fun j => ⋃ v ∈ stepsF, B j v)).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range T, ∑ _v ∈ stepsF, exp (-(k:ℝ)^9) / T := by
      apply Finset.sum_le_sum
      intro j _
      refine (pr_union_finset _ (B j)).trans (Finset.sum_le_sum ?_)
      intro v hv
      have he : pr (B j v) = pr (excess m k T v) := by
        exact congrArg ENNReal.toReal (prob_shift walk (excess_det m k T v) j)
      rw [he]
      apply excess_bound d v
      intro hh
      subst v
      exact (by decide : (0:Site) ∉ stepsF) hv
    _ = _ := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_range,
        show stepsF.card = 4 by decide, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      field_simp

end Astra

/- Comparison with a convergent power series. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

lemma exp_small {k : ℕ} (hk : (10^10:ℝ) ≤ k) :
    exp (-(k:ℝ)^9) ≤ 1 / (k:ℝ)^33 := by
  have hk0 : (0:ℝ) < k := by linarith
  have ha := log_le_sub_one_of_pos hk0
  have hb : (k:ℝ)^2 ≤ (k:ℝ)^9 := pow_le_pow_right₀ (by linarith) (by decide)
  rw [Real.exp_neg, one_div, inv_le_inv₀ (by positivity) (by positivity),
    ← Real.log_le_iff_le_exp (by positivity), log_pow]
  push_cast
  nlinarith

lemma rpow_bound {m N k : ℕ} (d : Scale m N k) :
    (m:ℝ)^((33:ℝ)/32) ≤ 4*(k:ℝ)^33 := by
  have ht : (2:ℝ)^((33:ℝ)/32) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  calc
    _ ≤ (2*(k:ℝ)^32)^((33:ℝ)/32) :=
      Real.rpow_le_rpow (by positivity) d.sizes.2 (by norm_num)
    _ = (2:ℝ)^((33:ℝ)/32) * (k:ℝ)^33 := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

lemma sum_goal (A : ℕ → Set Path)
    (ha : ∀ {m N k : ℕ}, Scale m N k → pr (A m) ≤
      5 * exp (-(k:ℝ)^9) + 10^40 / (k:ℝ)^33) :
    (∑' m, law (A m)) ≠ ∞ := by
  have hh : Summable fun m => pr (A m) := by
    have hp := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 33/32)).mul_left
      ((5 + 10^40) * 4)
    refine hp.of_norm_bounded_eventually_nat ?_
    filter_upwards [scales, eventually_ge_atTop 1] with m h h1
    obtain ⟨N,k,d⟩ := h
    have hk := d.hk
    have hk0 : (0:ℝ) < k := by linarith
    rw [Real.norm_of_nonneg (show 0 ≤ pr (A m) from ENNReal.toReal_nonneg)]
    refine (ha d).trans ?_
    calc
      _ ≤ 5 * (1 / (k:ℝ)^33) + 10^40 / (k:ℝ)^33 := by gcongr; exact exp_small hk
      _ = (5 + 10^40) / (k:ℝ)^33 := by ring
      _ ≤ (5 + 10^40) * 4 * (1 / (m:ℝ)^((33:ℝ)/32)) := by
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rpow_bound d) (by positivity)
  simpa only [pr, ENNReal.ofReal_toReal (measure_ne_top law _)] using hh.tsum_ofReal_ne_top
end Astra

/- Combine the estimates on the canonical path space. -/

namespace Astra
open Walk Real MeasureTheory Erdos1165 Filter
open scoped ENNReal

open Scale

lemma capture {m N k : ℕ} (d : Scale m N k) :
    skew m k ⊆ low m (horizon N k) ∪ early m k (horizon N k) := by
  rintro w ⟨n, ht, hu⟩
  rcases le_total (horizon N k) n with hn | hn
  · left
    intro x
    refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono hn))) ?_
    rw [← trace_count]
    exact ht.2.1 x
  · right
    simp only [balanced, not_forall] at hu
    obtain ⟨x, y, hc, hv, he⟩ := hu
    have hpos : 0 < m := by
      have hk : 10^10 ≤ k := by exact_mod_cast d.hk
      have h := d.sizes.1
      have hh : 0 < k^32 := pow_pos (by omega) _
      omega
    obtain ⟨j,hj,ha⟩ := anchor hpos hn x y 0 w hc (le_of_not_ge he)
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (hj.trans_le hn),
      Set.mem_iUnion₂.mpr ⟨y-x, by rwa [steps_eq] at hv, ha⟩⟩

lemma estimate {m N k : ℕ} (d : Scale m N k) :
    pr (hit m) ≤ 5 * exp (-(k:ℝ)^9) + 10^40 / (k:ℝ)^33 := by
  have h := second (m := m+1) d.hn d.hk d.lo d.hi
    (by push_cast; exact d.mlo) (by push_cast; exact d.mhi)
  have h1 := late d h
  have h2 := early_bound d
  have h3 := (pr_mono (capture d)).trans (pr_union _ _)
  have h4 := bridge m k (by exact_mod_cast d.hk) d.sizes.1
  linarith only [h1,h2,h3,h4]

end Astra

theorem OMA.solution : OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1.H2 := by
  exact Astra.sum_goal Astra.hit (fun d => Astra.estimate d)
