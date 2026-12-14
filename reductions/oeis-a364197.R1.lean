import OMAStatements.S_oeis_a364197

-- Credit: @Qwert-ly

/-!
# A sparse record criterion for the square-delay recurrence A364197

The two hypotheses isolate global validity of the lookups and the frequency of
large record jumps among valid terms. For each fixed K we allow M exceptional
records in the first (K M)³ transitions. We place no restriction on drops or
on jumps that miss the record.

A first escape from the table would force every other value thereafter to be 1.
Otherwise every increasing step looks back at least the square of its predecessor.
Charging exceptional records one unit of height gives a sharp upper bound
with leading constant 3. A comparison along the actual lookup edges then gives
the matching lower bound. Conversely the conjectured asymptotic implies both
hypotheses.

Related work on first visits and cubic estimates includes the A364198 and
A339931 arguments in project submissions #266529 and #269031.
-/

namespace OMA.R_oeis_a364197_R1

open OMA.S_oeis_a364197 Filter Topology Asymptotics

/-- Every lookup refers to an existing term. -/
def H1 : Prop := ∀ n : ℕ, a n ^ 2 ≤ 2 * n

/-- Count only strict records which land within the validity bound. -/
def H2 : Prop := ∀ K : ℕ, ∀ᶠ M : ℕ in atTop,
  ((Finset.range ((K * M) ^ 3)).filter (fun i =>
    a i + M < a (i + 1) ∧ a (i + 1) ^ 2 ≤ 2 * (i + 1) ∧
      ∀ j ∈ Finset.range (i + 1), a j < a (i + 1))).card ≤ M

lemma table_length (n : ℕ) : (table n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, OMA.S_oeis_a364197.extend, ih]

lemma past {i n : ℕ} (hi : i ≤ n) : (table n).getD i 0 = a i := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; rfl
  | succ n ih =>
    rcases hi.eq_or_lt with he | he
    · subst i; rfl
    · simp only [table, OMA.S_oeis_a364197.extend]
      rw [List.getD_append _ _ _ _ (by rw [table_length]; omega)]
      exact ih (by omega)

lemma lookup (n : ℕ) :
    a (n+1) = (table n).getD (Nat.dist n (a n ^ 2)) 0 + 1 := by
  change (table (n + 1)).getD (n+1) 0 = _
  rw [table, OMA.S_oeis_a364197.extend]
  simp only [table_length, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [table_length])]
  simp [table_length, a]

lemma safe_lookup {i : ℕ} (h : a i ^ 2 ≤ 2*i) :
    a (i+1) = a (Nat.dist i (a i ^ 2)) + 1 := by
  rw [lookup, past]
  rcases le_total i (a i ^ 2) with hi | hi
  · rw [Nat.dist_eq_sub_of_le hi]; omega
  · rw [Nat.dist_eq_sub_of_le_right hi]; omega

lemma overflow {i : ℕ} (h : 2*i < a i ^ 2) : a (i+1) = 1 := by
  rw [lookup, Nat.dist_eq_sub_of_le (by omega),
    List.getD_eq_default _ _ (by rw [table_length]; omega)]

lemma zero_value : a 0 = 0 := by rfl

lemma escape {i : ℕ} (h : 2*i < a i ^ 2) (t : ℕ) :
    2*(i+2*t) < a (i+2*t) ^ 2 := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    let j := i+2*t
    change 2*j < a j ^ 2 at ih
    have hj : 0 < j := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, zero_value] at ih
      omega
    have hj' : 2 ≤ a j := by
      by_contra! h1
      have := Nat.pow_le_pow_left (show a j ≤ 1 by omega) 2
      omega
    have ha : a (j+1+1) = a j + 1 := by
      rw [safe_lookup (by rw [overflow ih]; omega), overflow ih]
      simp [Nat.dist_eq_sub_of_le_right (show 1 ≤ j+1 by omega)]
    rw [show i+2*(t+1) = j+1+1 by dsimp [j]; omega, ha]
    nlinarith

lemma parent {n : ℕ} (hn : a n ^ 2 ≤ 2*n) :
    ∃ p ≤ n, a (n+1) = a p + 1 ∧ n ≤ p + a n ^ 2 := by
  refine ⟨Nat.dist n (a n ^ 2), ?_, safe_lookup hn, ?_⟩ <;>
    rcases le_total n (a n ^ 2) with h | h
  all_goals first | rw [Nat.dist_eq_sub_of_le h]; omega
                  | rw [Nat.dist_eq_sub_of_le_right h]; omega

/-- A reflection cannot increase the height under H1. -/
lemma increasing_lookup (hs : H1) {i : ℕ} (h : a i < a (i+1)) :
    a i ^ 2 ≤ i := by
  by_contra! he
  have hi := hs i
  have ha := safe_lookup hi
  rw [Nat.dist_eq_sub_of_le he.le] at ha
  have hprev := hs (a i ^ 2 - i)
  have hm := Nat.pow_le_pow_left (show a i ≤ a (a i ^ 2 - i) by omega) 2
  have hsat : a i ^ 2 = 2*i := by omega
  have hpos : 1 ≤ a i := by
    by_contra! ha0
    rw [show a i = 0 by omega] at he
    omega
  have hsucc := Nat.pow_le_pow_left (show a i + 1 ≤ a (i+1) by omega) 2
  nlinarith [hs (i+1)]

/-- A real exception at index i increases the count even relative to a much earlier parent. -/
lemma cubic_bound (hs : H1) (M : ℕ) (B : ℕ → ℕ)
    (hmono : Monotone B)
    (hcharge : ∀ i : ℕ, a i + M < a (i+1) →
      (∀ j ≤ i, a j < a (i+1)) → B i < B (i+1)) (n : ℕ) :
    (a n - (M + B n + 1)) ^ 3 ≤ 3*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [zero_value]
    | succ i =>
      by_cases hr : ∀ j ≤ i, a j < a (i+1)
      · have hi := increasing_lookup hs (hr i le_rfl)
        let p := i - a i ^ 2
        have hp : p ≤ i := Nat.sub_le _ _
        have hv := safe_lookup (hs i)
        rw [Nat.dist_eq_sub_of_le_right hi] at hv
        change a (i+1) = a p + 1 at hv
        have hpb := hmono hp
        have hnext : B i ≤ B (i+1) := hmono (Nat.le_succ i)
        have hind := ih p (by omega)
        by_cases hbig : a i + M < a (i+1)
        · have hb := hcharge i hbig hr
          exact (Nat.pow_le_pow_left (show a (i+1) - (M+B (i+1)+1) ≤
            a p - (M+B p+1) by omega) 3).trans (hind.trans (by omega))
        · let z := a (i+1) - (M + B (i+1) + 1)
          have hz : z ≤ a i := by dsimp [z]; omega
          have hz' : z - 1 ≤ a p - (M+B p+1) := by
            unfold z
            rw [Nat.sub_sub, hv, Nat.add_sub_add_right]
            exact Nat.sub_le_sub_left (by omega) _
          have hprev := (Nat.pow_le_pow_left hz' 3).trans hind
          have hdiff : z ^ 3 ≤ (z-1)^3 + 3*a i^2 := by
            have hd : ∀ u : ℕ, u ≤ a i → u ^ 3 ≤ (u-1)^3 + 3*a i^2 := by
              intro u hu
              cases u with
              | zero => simp
              | succ w =>
                rw [Nat.add_sub_cancel]
                nlinarith [Nat.pow_le_pow_left hu 2]
            exact hd z hz
          change z ^ 3 ≤ _
          dsimp [p] at *
          omega
      · push Not at hr
        obtain ⟨j,hj,ha⟩ := hr
        have hb := hmono (show j ≤ i+1 by omega)
        exact (Nat.pow_le_pow_left (show a (i+1) - (M+B (i+1)+1) ≤
          a j - (M+B j+1) by omega) 3).trans ((ih j (by omega)).trans (by omega))

lemma cubing : StrictMono fun x : ℝ => x ^ 3 :=
  (show Odd 3 by decide).strictMono_pow

lemma root_cube (n : ℕ) :
    ((3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = 3 * n := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by decide)

/-- On sufficiently large scales, moving along a lookup edge costs at most 1 + δ
in the cube-root coordinate. -/
lemma root_step {u v L δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 ≤ L)
    (hfar : 8*(L+1) ≤ δ*u)
    (h : u^3 - v^3 ≤ 3*((u+L)^2+1)) : u ≤ v + (1+δ) := by
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ δ*u) hd
  have hul : L + 1 ≤ u := by nlinarith
  have hc : 3*((u+L)^2+1) ≤ u^3 - (u - (1+δ))^3 := by
    have hmul := mul_le_mul_of_nonneg_right hfar hu
    have hsq : δ^2*u ≤ u := by
      nlinarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ 1 by nlinarith) hu]
    have hlin := mul_le_mul_of_nonneg_right hd' hu
    have hp := mul_le_mul_of_nonneg_left hul hl
    nlinarith [show 0 ≤ δ^3 by positivity]
  have hp : u - (1+δ) ≤ v := cubing.le_iff_le.mp (by linarith)
  linarith

section
variable {R : ℕ → ℝ} (hR : ∀ n : ℕ, R n ^ 3 = 3 * n)
include hR

lemma root_nonneg (n : ℕ) : 0 ≤ R n :=
  cubing.le_iff_le.mp (by rw [hR]; simp)

lemma root_mono : Monotone R := by
  intro m n h
  apply cubing.le_iff_le.mp
  rw [hR, hR]
  gcongr

lemma root_top : Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro y
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (y^3))] with n hn
  apply cubing.le_iff_le.mp
  rw [hR]
  linarith [show 0 ≤ (n : ℝ) by positivity]

lemma root_nonzero : ∀ᶠ n in atTop, R n ≠ 0 := by
  filter_upwards [(root_top hR).eventually (eventually_gt_atTop 0)] with n hn using hn.ne'

lemma reverse_bound (hs : H1) {δ L : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 ≤ L)
    (N : ℕ) (hupper : ∀ i ≤ N, (a i : ℝ) ≤ R i + L) :
    R N ≤ (1+δ)*(a N:ℝ) + 8*(L+1)/δ := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : R N ≤ 8*(L+1)/δ
    · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
    have hfar : 8*(L+1) ≤ δ*R N := by
      have hh := (div_lt_iff₀ hd).mp (lt_of_not_ge hsmall)
      linarith
    cases N with
    | zero =>
      have h0 : R 0 = 0 := cubing.injective (by rw [hR]; norm_num)
      rw [h0] at hfar
      linarith
    | succ i =>
      obtain ⟨p,hp,hlookup,hgap⟩ := parent (hs i)
      have hind := ih p (by omega) (fun j hj => hupper j (by omega))
      have hu : (a i : ℝ) ≤ R (i+1) + L :=
        (hupper i (by omega)).trans (add_le_add_left (root_mono hR (Nat.le_succ i)) L)
      have hi : (i : ℝ) ≤ p + (a i : ℝ)^2 := by exact_mod_cast hgap
      have hcost : R (i+1)^3 - R p ^3 ≤ 3*((R (i+1)+L)^2+1) := by
        rw [hR, hR, Nat.cast_add_one]
        linarith [pow_le_pow_left₀ (by positivity) hu 2]
      have hedge := root_step hd hd' hl hfar hcost
      rw [hlookup, Nat.cast_add_one]
      linarith

lemma prefix_upper (hs : H1) (M N : ℕ)
    (hbudget : ((Finset.range N).filter (fun i =>
      a i + M < a (i+1) ∧ a (i+1)^2 ≤ 2*(i+1) ∧
        ∀ j ∈ Finset.range (i+1), a j < a (i+1))).card ≤ M) :
    ∀ i ≤ N, (a i : ℝ) ≤ R i + (2 * (M:ℝ) + 1) := by
  let P : ℕ → Prop := fun i => a i + M < a (i+1) ∧ a (i+1)^2 ≤ 2*(i+1) ∧
    ∀ j ∈ Finset.range (i+1), a j < a (i+1)
  let B := fun n => ((Finset.range n).filter P).card
  have hmono : Monotone B := fun _ _ h =>
    Finset.card_le_card (Finset.filter_subset_filter P (Finset.range_mono h))
  have hcharge : ∀ i : ℕ, a i + M < a (i+1) →
      (∀ j ≤ i, a j < a (i+1)) → B i < B (i+1) := by
    intro i hi hr
    have hpi : P i := ⟨hi, hs (i+1), fun j hj => hr j (by simpa using hj)⟩
    have hnot : i ∉ (Finset.range i).filter P := by simp
    unfold B
    rw [Finset.range_add_one, Finset.filter_insert, if_pos hpi, Finset.card_insert_of_notMem hnot]
    omega
  intro i hi
  have hb : B i ≤ M := (hmono hi).trans hbudget
  have hc := cubic_bound hs M B hmono hcharge i
  have hu : ((a i - (M + B i + 1) : ℕ) : ℝ) ≤ R i := by
    apply cubing.le_iff_le.mp
    rw [hR]
    exact_mod_cast hc
  have hsplit : (a i : ℝ) ≤ ((a i - (M+B i+1) : ℕ) : ℝ) + (2*(M:ℝ)+1) := by
    exact_mod_cast (show a i ≤ a i - (M+B i+1) + (2*M+1) by omega)
  linarith

end

section
variable {R : ℕ → ℝ} (hR : ∀ n : ℕ, R n ^ 3 = 3 * n)
include hR

/-- Spread the record budget over a prefix of arbitrary length. -/
lemma prefix_scale (hs : H1) (hb : H2) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℝ, 0 ≤ L ∧ L+1 ≤ η * R n ∧
      ∀ i ≤ n, (a i : ℝ) ≤ R i + L := by
  obtain ⟨K,hK⟩ := exists_nat_gt (6/η)
  have hk : (0:ℝ) < K := lt_trans (by positivity) hK
  have hk' : 6 < η * K := by linarith [(div_lt_iff₀ he).mp hK]
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.1 (hb K)
  filter_upwards [(root_top hR).eventually
    (eventually_ge_atTop ((M₀+1:ℝ) * K))] with n hn
  let M := ⌊R n / K⌋₊ + 1
  have hd : M₀ + 1 ≤ R n / K := (le_div_iff₀ hk).2 hn
  have hm : M₀ ≤ M := by
    have h := Nat.le_floor (show (M₀ : ℝ) ≤ R n / K by linarith)
    unfold M
    omega
  have hms : R n / K < (M:ℝ) := by
    unfold M
    rw [Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  have hbound : n ≤ (K*M)^3 := by
    have hmn : R n ≤ (K:ℝ)*M := by linarith [(div_lt_iff₀ hk).mp hms]
    have hc : R n ^3 ≤ ((K:ℝ)*M)^3 := cubing.monotone hmn
    have hnn : (n : ℝ) ≤ ((K:ℝ)*M)^3 := by linarith [hR n, show 0 ≤ (n:ℝ) by positivity]
    exact_mod_cast hnn
  have hsize : 2*(M:ℝ)+1+1 ≤ η * R n := by
    have h0 : 0 ≤ (M₀:ℝ) := by positivity
    have hm' : (M:ℝ) ≤ R n / K + 1 := by
      unfold M
      rw [Nat.cast_add_one]
      exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ R n / K)) _
    have hmul : 6*(R n / K) ≤ η * R n := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hk).2
      nlinarith [mul_le_mul_of_nonneg_right hk'.le (root_nonneg hR n)]
    linarith
  exact ⟨2*(M:ℝ)+1, by positivity, hsize, fun i hi =>
    prefix_upper hR hs M _ (hM₀ M hm) i (hi.trans hbound)⟩

lemma forward (hs : H1) (hb : H2) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) R := by
  apply (isEquivalent_iff_tendsto_one (root_nonzero hR)).2
  apply Metric.tendsto_nhds.2
  intro ε he
  let δ := min (ε / 3) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_right _ _
  have hd'' : 2 * δ < ε := by linarith [show δ ≤ ε / 3 from min_le_left _ _]
  filter_upwards [prefix_scale hR hs hb (show 0 < δ^2 / 8 by positivity),
    (root_top hR).eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨L,hl,hsmall,hupper⟩ := hn
  have hu := hupper n le_rfl
  have hrev := reverse_bound hR hs hd hd' hl n hupper
  have herr : 8*(L+1)/δ ≤ δ * R n := by
    apply (div_le_iff₀ hd).2
    linarith
  have herr' : L ≤ δ * R n := by
    have hsq : δ ^ 2 / 8 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hsq hr.le]
  have hlow : (1-2*δ) * R n ≤ (a n : ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+δ by positivity)
    nlinarith [show 0 ≤ δ^2 * R n by positivity]
  rw [Real.dist_eq, Pi.div_apply, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hr]
    change _ < (a n : ℝ)
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
    change (a n : ℝ) < _
    nlinarith

end

lemma depth_bound (hs : H1) (n : ℕ) : a n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [zero_value]
    | succ i =>
      obtain ⟨p,hp,hp',_⟩ := parent (hs i)
      have := ih p (by omega)
      omega

section
variable {R : ℕ → ℝ} (hR : ∀ n : ℕ, R n ^ 3 = 3 * n)
include hR

lemma safe_of_asymptotic
    (ht : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) R) : H1 := by
  have hh : Tendsto (fun n : ℕ => (a n : ℝ)) atTop atTop :=
    ht.symm.tendsto_atTop (root_top hR)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.eventually (eventually_gt_atTop 1))
  intro i
  by_contra! h
  have hlarge := hN (i+2*N+1) (by omega)
  have he := overflow (escape h N)
  simp [he] at hlarge

lemma small_jumps
    (ht : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) R)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (a (i+1) : ℝ) - a i ≤ 2 + 2*ε*R (i+1) := by
  have hratio := (isEquivalent_iff_tendsto_one (root_nonzero hR)).mp ht
  have h : ∀ᶠ i : ℕ in atTop, R i - ε*R i ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ R i + ε*R i := by
    filter_upwards [Metric.tendsto_nhds.1 hratio ε he,
      (root_top hR).eventually (eventually_gt_atTop 0)] with i hi hpos
    rw [Real.dist_eq, Pi.div_apply, abs_lt] at hi
    change -ε < (a i:ℝ) / R i - 1 ∧ (a i:ℝ) / R i - 1 < ε at hi
    obtain ⟨hl,hu⟩ := hi
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos] at hl
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos] at hu
    constructor <;> linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop N] with i hi
  have h0 := root_nonneg hR i
  have hinc : R (i+1) ≤ R i + 2 := by
    apply cubing.le_iff_le.mp
    rw [hR, Nat.cast_add_one]
    nlinarith [hR i]
  have hε := mul_le_mul_of_nonneg_left (root_mono hR (Nat.le_succ i)) he.le
  linarith [(hN i hi).1, (hN (i+1) (by omega)).2]

lemma sparse_of_asymptotic
    (ht : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) R) : H2 := by
  intro K
  let ε : ℝ := 1 / (8*((K:ℝ)+1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : 8*ε*(K:ℝ) ≤ 1 := by
    have h1 : ε * (8*((K:ℝ)+1)) = 1 := by
      unfold ε
      exact one_div_mul_cancel (by positivity)
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small_jumps hR ht he)
  filter_upwards [eventually_ge_atTop (N+4)] with M hM
  have hstep : ∀ i : ℕ, i < (K*M)^3 → a (i+1) ≤ a i + M := by
    intro i hi
    by_cases hiN : i < N
    · have hh := depth_bound (safe_of_asymptotic hR ht) (i+1)
      omega
    have hi' : (↑(i+1) : ℝ) ≤ ((K:ℝ)*M)^3 := by
      exact_mod_cast (show i+1 ≤ (K*M)^3 by omega)
    have hR' : R (i+1) ≤ 2*((K:ℝ)*M) := by
      apply cubing.le_iff_le.mp
      rw [hR]
      linarith [show 0 ≤ ((K:ℝ)*M)^3 by positivity]
    have h4 : (4:ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
    have h2 := mul_le_mul_of_nonneg_left hR' he.le
    have h3 := mul_le_mul_of_nonneg_right he' (show (0:ℝ) ≤ M by positivity)
    have hh : (a (i+1):ℝ) ≤ a i + (M:ℝ) := by
      linarith [hN i (by omega)]
    exact_mod_cast hh
  have hemp : (Finset.range ((K*M)^3)).filter (fun i =>
      a i + M < a (i+1) ∧ a (i+1)^2 ≤ 2*(i+1) ∧
      ∀ j ∈ Finset.range (i+1), a j < a (i+1)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hbad,_⟩ := Finset.mem_filter.mp hi
    exact (hstep i (Finset.mem_range.mp hi)).not_gt hbad
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le _

end

lemma necessary
    (ht : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ)/3))) : H1 ∧ H2 :=
  ⟨safe_of_asymptotic root_cube ht, sparse_of_asymptotic root_cube ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364197.main :=
  forward root_cube

end OMA.R_oeis_a364197_R1
