import OMAStatements.S_mo_338437

/-!
# From local color recovery to mixed differences

Source: https://mathoverflow.net/questions/338437
Credit: @Qwert-ly

A recovery rule determines the color at a marked point from finitely many
other colors in every congruent copy. We ask for a finite list of nonzero
steps whose product of differences annihilates the coloring and continues
to do so after rotating all steps together. The first problem concerns
three satellites, where one can analyze the finite set of Boolean rules.
The second concerns unrestricted larger sets. Both allow repeated steps.

Here we prove that the annihilation conclusion always implies a constant
coloring. This part needs neither measurability nor a restriction on the
number, lengths, angles or arithmetic nature of the steps.

* A rational linear functional on the complex plane cannot vanish on a
  member of every rotation of a fixed finite set of nonzero points unless
  it vanishes at 1. To prove this, vary a direction by the circle map
  q ↦ (r-q)/(1-qr) with real rational q close to zero. If two endpoints of
  a finite orbit segment have zero images along an ultrafilter, so do all
  the odd interior coefficients before deformation. The proof uses a
  finite recurrence for scalar values, never continuity of the functional.
* Use that extraction twice. First thicken a finite covering one direction
  at a time. Then eliminate the generators of the resulting finitely
  generated monoid of unit shifts, one by one, using opposite endpoints.
* Take differences of a vector-valued function carrying all rotations
  simultaneously. For each finite family of zero products, one period
  from every product can be obtained while preserving the absence of a
  positive integer period. The unit-cover result applied to the resulting
  rational subspace contradicts separation by a linear functional.

The three-site recovery results in notes 2046084 and 2491551 motivated
looking at the next arity. The mixed difference argument here also applies
to every higher arity.
-/

namespace OMA.R_mo_338437_R3


namespace CircleDifference

open Filter Topology
open scoped ComplexConjugate

theorem nearZero_tends : Tendsto (fun q : ℚ => q) ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ) (𝓝 0) :=
  (Ultrafilter.of_le _).trans nhdsWithin_le_nhds

theorem nearZero_nonzero : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), q ≠ 0 :=
  Ultrafilter.of_le _ self_mem_nhdsWithin

theorem turn_den {r : ℂ} (hr : ‖r‖ = 1) :
    ∀ᶠ (q : ℚ) in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), 1 - (q : ℂ) * r ≠ 0 := by
  filter_upwards [nearZero_tends.eventually (gt_mem_nhds (show (0 : ℚ) < 1 by norm_num)),
    nearZero_tends.eventually (lt_mem_nhds (show (-1 : ℚ) < 0 by norm_num))] with q hq hq'
  have h : ‖(q : ℂ) * r‖ < 1 := by
    rw [norm_mul, hr, mul_one, Complex.norm_ratCast]
    exact_mod_cast (abs_lt.mpr ⟨hq', hq⟩ : |q| < 1)
  exact sub_ne_zero.mpr fun he => by rw [← he, norm_one] at h; exact lt_irrefl _ h

theorem turn_unit {r : ℂ} (hr : ‖r‖ = 1) :
    ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), ‖((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))‖ = 1 := by
  filter_upwards [turn_den hr] with q hq
  have hs : r * conj r = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr]
    norm_num
  have he : (1 - (q : ℂ) * r) = r * conj (r - q) := by
    rw [map_sub, map_ratCast, mul_sub, hs, mul_comm r]
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hq), he, norm_mul,
    hr, one_mul, Complex.norm_conj]

variable (L : ℂ →ₗ[ℚ] ℚ) {r : ℂ}

theorem turn_linear (hr : ‖r‖ = 1) (x : ℂ) :
    ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ),
      L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = L (x * r) + q * (L (x * r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) - L x) := by
  filter_upwards [turn_den hr] with q hq
  have hj : x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) = x * r + q • (x * r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) - x) := by
    rw [Rat.smul_def]
    have ha : ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) * (1 - (q : ℂ) * r) = r - q := div_mul_cancel₀ _ hq
    linear_combination x * ha
  rw [hj, map_add, map_smul, map_sub, smul_eq_mul]

/-- Only the values on a finite orbit segment enter the limit computation.
There is no continuity assumption on the rational linear functional. -/
theorem turn_limit (hr : ‖r‖ = 1) (x : ℂ) (n : ℕ)
    (hh : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * r ^ n * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0) :
    ∃ a, Tendsto (fun q => L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)))) ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ) (𝓝 a) := by
  induction n generalizing x with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hh] with q hq
    simpa using hq.symm
  | succ n ih =>
    have hx : x * r * r ^ n = x * r ^ (n+1) := by rw [pow_succ', mul_assoc]
    obtain ⟨a, ha⟩ := ih (x * r) (by rw [hx]; exact hh)
    refine ⟨_, (tendsto_const_nhds (x := L (x*r)) |>.add
      (nearZero_tends.mul (ha.sub (tendsto_const_nhds (x := L x))))).congr' ?_⟩
    exact (show (fun q => L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)))) =ᶠ[((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ)] _ from
      turn_linear L hr x).symm

theorem turn_peel (hr : ‖r‖ = 1) (x : ℂ) (n : ℕ)
    (h₀ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0)
    (hn : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * r ^ (n+2) * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0) :
    L (x*r) = 0 ∧ (∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x*r*r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0) := by
  have hx : x*r*r * r^n = x * r^(n+2) := by ring
  obtain ⟨a, ha⟩ := turn_limit L hr (x*r*r) n (by rw [hx]; exact hn)
  have hb : Tendsto (fun q => L (x*r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)))) ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ) (𝓝 (L (x*r*r))) := by
    have hh := (tendsto_const_nhds (x := L (x*r*r)) |>.add
      (nearZero_tends.mul (ha.sub (tendsto_const_nhds (x := L (x*r))))))
    simpa using hh.congr' (show (fun q => L (x*r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)))) =ᶠ[((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ)] _
      from turn_linear L hr (x*r)).symm
  have hc : L (x*r) = 0 := by
    have hh := (tendsto_const_nhds (x := L (x*r)) |>.add
      (nearZero_tends.mul (hb.sub (tendsto_const_nhds (x := L x)))))
    have hh' := hh.congr' (show (fun q => L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)))) =ᶠ[((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ)] _
      from turn_linear L hr x).symm
    simpa using tendsto_nhds_unique hh' (tendsto_const_nhds.congr' (show
      (fun _ => (0 : ℚ)) =ᶠ[((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ)] (fun q => L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))))
        from h₀.mono fun _ he => he.symm))
  have hd : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x*r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = L x := by
    filter_upwards [turn_linear L hr x, nearZero_nonzero, h₀] with q ha' hq hq'
    rw [hc, hq', zero_add] at ha'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ha'.symm).resolve_left hq)
  have he : L (x*r*r) = L x := tendsto_nhds_unique hb (tendsto_const_nhds.congr'
    (show (fun _ => L x) =ᶠ[((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ)] (fun q => L (x*r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))))
      from hd.mono fun _ hq => hq.symm))
  refine ⟨hc, ?_⟩
  filter_upwards [turn_linear L hr (x*r), nearZero_nonzero, hd] with q hq hq' hq''
  rw [hq'', he, hc, sub_zero] at hq
  exact (mul_eq_zero.mp (add_left_cancel (hq.symm.trans (add_zero _).symm))).resolve_left hq'

theorem turn_extract (hr : ‖r‖ = 1) (x : ℂ) (i j : ℕ)
    (h₀ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0)
    (hn : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * (r^2)^(i+j+1) * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0) :
    L (x * (r^2)^i * r) = 0 := by
  induction i generalizing x with
  | zero =>
    have hp := turn_peel L hr x (2*j) h₀ (by
      rw [zero_add, ← pow_mul, Nat.mul_add, Nat.mul_one] at hn
      exact hn)
    simpa using hp.1
  | succ i ih =>
    have hp := turn_peel L hr x (2*(i.succ+j)) h₀ (by
      rw [← pow_mul, Nat.mul_add 2 (i.succ+j), Nat.mul_one] at hn
      exact hn)
    have e : x*r*r * (r^2)^(i+j+1) = x * (r^2)^(i.succ+j+1) := by
      rw [show i.succ+j+1=i+j+1+1 by omega, pow_succ _ (i+j+1)]
      ring
    have hi := ih (x*r*r) hp.2 (by rw [e]; exact hn)
    rw [show x*(r^2)^i.succ*r=x*r*r*(r^2)^i*r by rw [pow_succ];ring]
    exact hi

theorem unit_sqrt {s : ℂ} (hs : ‖s‖ = 1) : ∃ r : ℂ, ‖r‖ = 1 ∧ r^2=s := by
  have hs' : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
  let r := Complex.exp (Complex.log s / 2)
  have he : r^2=s := by
    unfold r
    rw [← Complex.exp_nat_mul, show (↑(2:ℕ):ℂ) * (Complex.log s / 2) = Complex.log s by norm_num;ring]
    exact Complex.exp_log hs'
  refine ⟨r, ?_, he⟩
  have hp : ‖r‖^2=1 := by rw [← norm_pow, he, hs]
  nlinarith [norm_nonneg r]

theorem scaled_units (z : ℂ) :
    ∃ (n : ℕ) (u v : ℂ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ z = (n : ℂ) * (u + v) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (norm_nonneg _) hn
  obtain ⟨c, hc, hcz⟩ := Complex.exists_norm_mul_eq_self z
  let a := ‖z‖ / (2 * (n:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr (by linarith)
  let b := Real.sqrt (1 - a^2)
  have hb' : b^2 = 1 - a^2 := Real.sq_sqrt (by nlinarith)
  let u : ℂ := ⟨a,b⟩
  have hu : ‖u‖ = 1 := by
    have he : ‖u‖^2 = 1 := by
      rw [Complex.sq_norm]
      change a*a+b*b=1
      nlinarith
    nlinarith [norm_nonneg u]
  refine ⟨n, c*u, c*conj u, by rw [norm_mul, hc, hu, one_mul],
    by rw [norm_mul, hc, Complex.norm_conj, hu, one_mul], ?_⟩
  have hh : (n:ℂ) * (u + conj u) = ↑‖z‖ := by
    rw [Complex.add_conj]
    change (n:ℂ) * (↑(2 * a : ℝ) : ℂ) = _
    have hh' : (n:ℝ) * (2*a) = ‖z‖ := by
      unfold a
      field_simp
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hh']
  rw [← mul_add, mul_left_comm, hh, hcz]

end CircleDifference

namespace CircleDifference
open Filter Topology

variable {L : ℂ →ₗ[ℚ] ℚ} {G : Submonoid ℂ} {D A : Set ℂ}

theorem two_hits {I : Type} [Fintype I] (f : ℕ → I) :
    ∃ i ≤ Fintype.card I, ∃ j, i < j ∧ f i = f j := by
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Iic (Fintype.card I)) (t := Finset.univ) (by simp)
    (f := f) (by intro x _; exact Finset.mem_univ _)
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨i, Finset.mem_Iic.mp hi, j, h, he⟩
  · exact ⟨j, Finset.mem_Iic.mp hj, i, h, he.symm⟩

theorem expand_pair {s : ℂ} (hs : ‖s‖ = 1) (hsg : s ∈ G)
    (hD : D.Finite) (ha : (∃ W : Set ℂ, W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∃ d ∈ D, ∀ a ∈ A, L (t * w * d * a) = 0)) :
    (∃ W : Set ℂ, W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∃ d ∈ D, ∀ a ∈ (A ∪ (s * ·) '' A), L (t * w * d * a) = 0) := by
  classical
  obtain ⟨W, hw, hwg, h⟩ := ha
  let : Fintype W := hw.fintype
  let : Fintype D := hD.fintype
  let N := Fintype.card (↥W × ↥D)
  let M := Set.Iic N
  refine ⟨Set.image2 (fun w i => w * s^(2*i)) W M,
    Set.Finite.image2 _ hw (Set.finite_Iic _), ?_, ?_⟩
  · rintro _ ⟨w, hwm, i, _, rfl⟩
    exact G.mul_mem (hwg hwm) (G.pow_mem hsg _)
  intro t ht
  obtain ⟨r, hr, he⟩ := unit_sqrt hs
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  have hit (n : ℕ) : ∃ k : ↥W × ↥D, ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ),
      ∀ a ∈ A, L (t / r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) * s^(2*n) * k.1.val * k.2.val * a) = 0 := by
    apply (Ultrafilter.eventually_exists_iff (f := (Ultrafilter.of (𝓝[≠] (0 : ℚ))))).mp
    filter_upwards [turn_unit hr] with q hq
    rw [norm_div] at hq
    obtain ⟨w, hwm, d, hd, hx⟩ := h (t / r * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) * s^(2*n)) (by
      simp [norm_pow, ht, hs, hq, hr])
    exact ⟨(⟨w, hwm⟩, ⟨d, hd⟩), hx⟩
  choose k hk using hit
  obtain ⟨i, hi, j, hij, heq⟩ := two_hits k
  let w := (k i).1.val
  let d := (k i).2.val
  refine ⟨w * s^(2*i), ⟨w, (k i).1.property, i, hi, rfl⟩, d, (k i).2.property, ?_⟩
  have both (a : ℂ) (haa : a ∈ A) :
      L (t * (w * s^(2*i)) * d * a) = 0 ∧ L (t * (w * s^(2*i)) * d * (s*a)) = 0 := by
    let x := t / r * s^(2*i) * w * d * a
    have h₀ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0 := by
      filter_upwards [hk i] with q hq
      convert hq a haa using 2
      unfold x w d
      ring
    have h₁ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * (r^2)^(2*j-2*i) * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0 := by
      have hj := hk j
      rw [← heq] at hj
      filter_upwards [hj] with q hq
      convert hq a haa using 2
      rw [he]
      unfold x w d
      have hh : s^(2*i) * s^(2*j-2*i) = s^(2*j) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : 2*i ≤ 2*j)]
      conv_rhs => rw [← hh]
      ring
    have h₂ (b : ℕ) (hb : b ≤ 1) : L (x * (r^2)^b * r) = 0 :=
      turn_extract L hr x b (2*j-2*i-b-1) h₀ (by rw [show b+(2*j-2*i-b-1)+1=2*j-2*i by omega]; exact h₁)
    constructor
    · convert h₂ 0 (by omega) using 2
      unfold x
      field_simp
    · convert h₂ 1 (by omega) using 2
      rw [he]
      unfold x
      field_simp
  rintro _ (ha|⟨a, haa, rfl⟩)
  · exact (both _ ha).1
  · exact (both a haa).2

end CircleDifference

namespace CircleDifference
open Filter Topology

variable {L : ℂ →ₗ[ℚ] ℚ} {G : Submonoid ℂ} {D A : Set ℂ}

theorem shifts_all (hu : ∀ z ∈ G, ‖z‖ = 1) (hD : D.Finite)
    (h : ∀ t : ℂ, ‖t‖ = 1 → ∃ d ∈ D, L (t*d) = 0)
    (ha : A.Finite) (hag : A ⊆ G) : (∃ W : Set ℂ, W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∃ d ∈ D, ∀ a ∈ (insert 1 A), L (t * w * d * a) = 0) := by
  induction A, ha using Set.Finite.induction_on with
  | empty =>
    refine ⟨{1}, Set.finite_singleton _, Set.singleton_subset_iff.mpr G.one_mem, ?_⟩
    intro t ht
    obtain ⟨d,hd,he⟩ := h t ht
    exact ⟨1, rfl, d, hd, by simpa⟩
  | @insert x A _ _ ih =>
    have hx : x ∈ G := hag (Set.mem_insert _ _)
    have hA := ih (fun _ ha => hag (Set.mem_insert_of_mem _ ha))
    obtain ⟨W, hw, hwg, hh⟩ := expand_pair (hu _ hx) hx hD hA
    refine ⟨W, hw, hwg, ?_⟩
    intro t ht
    obtain ⟨w, hwm, d, hdm, hi⟩ := hh t ht
    refine ⟨w, hwm, d, hdm, ?_⟩
    rintro a (rfl|rfl|ha)
    · exact hi _ (.inl (Set.mem_insert _ _))
    · exact hi _ (.inr ⟨1, Set.mem_insert _ _, mul_one _⟩)
    · exact hi _ (.inl (Set.mem_insert_of_mem _ ha))

theorem dense_of_cover (hu : ∀ z ∈ G, ‖z‖ = 1) (hD : D.Finite)
    (hn : ∀ d ∈ D, d ≠ 0)
    (h : ∀ t : ℂ, ‖t‖ = 1 → ∃ d ∈ D, L (t*d) = 0)
    (n : ℂ → ℕ) (u v : ℂ → ℂ)
    (eq : ∀ d ∈ D, d⁻¹ = (n d : ℂ) * (u d + v d))
    (huG : ∀ d ∈ D, u d ∈ G) (hvG : ∀ d ∈ D, v d ∈ G) :
    (∀ A : Set ℂ, A.Finite → A ⊆ G → ∃ W : Set ℂ, W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∀ a ∈ A, L (t*w*a) = 0) := by
  intro A ha hag
  let B := Set.image2 (fun d a => u d * a) D A ∪ Set.image2 (fun d a => v d * a) D A
  have hb : B.Finite := (Set.Finite.image2 _ hD ha).union (Set.Finite.image2 _ hD ha)
  have hbg : B ⊆ G := by
    rintro _ (⟨d, hd, a, haa, rfl⟩ | ⟨d, hd, a, haa, rfl⟩)
    · exact G.mul_mem (huG _ hd) (hag haa)
    · exact G.mul_mem (hvG _ hd) (hag haa)
  obtain ⟨W, hw, hwg, hh⟩ := shifts_all hu hD h hb hbg
  refine ⟨W, hw, hwg, ?_⟩
  intro t ht
  obtain ⟨w, hwm, d, hd, hi⟩ := hh t ht
  refine ⟨w, hwm, ?_⟩
  intro a haa
  have h1 := hi (u d * a) (Set.mem_insert_of_mem _ (.inl ⟨d, hd, a, haa, rfl⟩))
  have h2 := hi (v d * a) (Set.mem_insert_of_mem _ (.inr ⟨d, hd, a, haa, rfl⟩))
  have he : t*w*a = n d • (t*w*d*(u d*a) + t*w*d*(v d*a)) := by
    rw [nsmul_eq_mul]
    calc
      _ = t*w*a*(d*d⁻¹) := by rw [mul_inv_cancel₀ (hn d hd), mul_one]
      _ = _ := by rw [eq d hd]; ring
  rw [he, map_nsmul, map_add, h1, h2, add_zero, smul_zero]

/-- A finite list of shifts in the enlarged monoid can be described by a
bounded exponent and a finite list of shifts in the old monoid. -/
theorem bounded_box {s : ℂ} (h : (∀ A : Set ℂ, A.Finite → A ⊆ ((G ⊔ Submonoid.powers s) : Submonoid ℂ) → ∃ W : Set ℂ, W.Finite ∧ W ⊆ ((G ⊔ Submonoid.powers s) : Submonoid ℂ) ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∀ a ∈ A, L (t*w*a) = 0))
    (ha : A.Finite) (hag : A ⊆ G) :
    ∃ (N : ℕ) (W : Set ℂ), W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 →
      ∃ w ∈ W, ∃ k ∈ Set.Iic N, ∀ a ∈ A, L (t * (w * s^k) * a) = 0 := by
  classical
  obtain ⟨V, hv, hvg, hh⟩ := h A ha (fun _ hx => Submonoid.mem_sup_left (hag hx))
  have hd (x : ℂ) (hx : x ∈ V) : ∃ (w : ℂ) (n : ℕ), w ∈ G ∧ w * s^n = x := by
    obtain ⟨w, hw, y, hy, he⟩ := Submonoid.mem_sup.mp (hvg hx)
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact ⟨w, n, hw, he⟩
  choose! w n hw he using hd
  obtain ⟨N, hN⟩ := (hv.image n).bddAbove
  refine ⟨N, w '' V, hv.image _, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hw x hx
  intro t ht
  obtain ⟨x, hx, hi⟩ := hh t ht
  exact ⟨w x, ⟨x, hx, rfl⟩, n x, hN ⟨x, hx, rfl⟩, by rw [he x hx]; exact hi⟩

theorem turn_box {s : ℂ} {r : ℂ} (hr : ‖r‖ = 1) (he : r^2=s)
    (N k₁ k₂ : ℕ) (hk : k₁ ≤ N) (x : ℂ)
    (h₁ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * r / s^(N+1) * s^k₁ * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0)
    (h₂ : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), L (x * r * s^k₂ * ((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r))) = 0) :
    L x = 0 := by
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  have hs0 : s ≠ 0 := by rw [← he]; exact pow_ne_zero _ hr0
  let y := x*r/s^(N+1)*s^k₁
  have hy : y*(r^2)^(N-k₁)*r=x := by
    unfold y
    rw [he, mul_assoc (x*r/s^(N+1)), ← pow_add, Nat.add_sub_of_le hk]
    rw [pow_succ]
    field_simp
    rw [he]
  have hz : y*(r^2)^(N-k₁+k₂+1)=x*r*s^k₂ := by
    rw [show N-k₁+k₂+1=N-k₁+1+k₂ by omega, pow_add _ (N-k₁+1), pow_succ]
    calc
      _ = y*(r^2)^(N-k₁)*r*r*(r^2)^k₂ := by ring
      _ = _ := by rw [hy, he]
  rw [← hy]
  exact turn_extract L hr y (N-k₁) k₂ h₁ (by rw [hz]; exact h₂)

end CircleDifference

namespace CircleDifference
open Filter Topology

variable {L : ℂ →ₗ[ℚ] ℚ} {G : Submonoid ℂ} {D A : Set ℂ}

/-- Eliminate one generator by producing two endpoints on opposite sides
of the desired exponent. The upper box accounts for every possible shift
of the lower box. -/
theorem remove_generator {s : ℂ} (hs : ‖s‖ = 1)
    (hG : ∀ z ∈ G, ‖z‖ = 1)
    (h : (∀ A : Set ℂ, A.Finite → A ⊆ ((G ⊔ Submonoid.powers s) : Submonoid ℂ) → ∃ W : Set ℂ, W.Finite ∧ W ⊆ ((G ⊔ Submonoid.powers s) : Submonoid ℂ) ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∀ a ∈ A, L (t*w*a) = 0)) : (∀ A : Set ℂ, A.Finite → A ⊆ G → ∃ W : Set ℂ, W.Finite ∧ W ⊆ G ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∀ a ∈ A, L (t*w*a) = 0) := by
  intro A ha hag
  obtain ⟨N, W, hw, hwg, h₁⟩ := bounded_box h ha hag
  let B := Set.image2 (· * ·) W A
  have hb : B.Finite := Set.Finite.image2 _ hw ha
  have hbg : B ⊆ G := by
    rintro _ ⟨w, hwm, a, haa, rfl⟩
    exact G.mul_mem (hwg hwm) (hag haa)
  obtain ⟨M, V, hv, hvg, h₂⟩ := bounded_box h hb hbg
  refine ⟨Set.image2 (· * ·) V W, Set.Finite.image2 _ hv hw, ?_, ?_⟩
  · rintro _ ⟨v, hvm, w, hwm, rfl⟩
    exact G.mul_mem (hvg hvm) (hwg hwm)
  intro t ht
  obtain ⟨r, hr, he⟩ := unit_sqrt hs
  have hpos : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), ∃ v ∈ V, ∃ k ∈ Set.Iic M,
      ∀ b ∈ B, L (t*r*((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) * (v*s^k) * b) = 0 := by
    filter_upwards [turn_unit hr] with q hq
    rw [norm_div] at hq
    exact h₂ _ (by simp [ht, hr, hq])
  obtain ⟨v, hvm, hvk⟩ := (Ultrafilter.eventually_exists_mem_iff hv).mp hpos
  obtain ⟨k₂, _, hkb⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic M)).mp hvk
  have hneg : ∀ᶠ q in ((Ultrafilter.of (𝓝[≠] (0 : ℚ))) : Filter ℚ), ∃ w ∈ W, ∃ k ∈ Set.Iic N,
      ∀ a ∈ A, L (t*v*r/s^(N+1)*((r - ((q : ℚ) : ℂ)) / (1 - (q : ℂ) * r)) * (w*s^k) * a) = 0 := by
    filter_upwards [turn_unit hr] with q hq
    rw [norm_div] at hq
    exact h₁ _ (by simp [ht, hr, hq, hG _ (hvg hvm), norm_pow, hs])
  obtain ⟨w, hwm, hwk⟩ := (Ultrafilter.eventually_exists_mem_iff hw).mp hneg
  obtain ⟨k₁, hk, hka⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic N)).mp hwk
  refine ⟨v*w, ⟨v,hvm,w,hwm,rfl⟩, ?_⟩
  intro a haa
  apply turn_box hr he N k₁ k₂ hk
  · filter_upwards [hka] with q hq
    convert hq a haa using 2
    ring
  · filter_upwards [hkb] with q hq
    convert hq (w*a) ⟨w,hwm,a,haa,rfl⟩ using 2
    ring

theorem closure_norm (hd : ∀ z ∈ D, ‖z‖ = 1) :
    ∀ z ∈ Submonoid.closure D, ‖z‖ = 1 := by
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem y hy => exact hd _ hy
  | one => exact norm_one
  | mul a b _ _ ha hb => rw [norm_mul, ha, hb, one_mul]

theorem dense_zero (hf : D.Finite) (hd : ∀ z ∈ D, ‖z‖ = 1)
    (h : (∀ A : Set ℂ, A.Finite → A ⊆ (Submonoid.closure D) → ∃ W : Set ℂ, W.Finite ∧ W ⊆ (Submonoid.closure D) ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ w ∈ W, ∀ a ∈ A, L (t*w*a) = 0)) : L 1 = 0 := by
  induction D, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨W, _, hwg, hh⟩ := h {1} (Set.finite_singleton _)
      (Set.singleton_subset_iff.mpr (Submonoid.one_mem _))
    obtain ⟨w, hwm, hi⟩ := hh 1 norm_one
    have hw : w = 1 := by simpa using hwg hwm
    simpa [hw] using hi 1 rfl
  | @insert z A _ _ ih =>
    have hA : ∀ w ∈ A, ‖w‖ = 1 := fun w hw => hd w (Set.mem_insert_of_mem _ hw)
    apply ih hA
    refine remove_generator (hd z (Set.mem_insert _ _)) (closure_norm hA) ?_
    rw [Submonoid.powers_eq_closure, ← Submonoid.closure_union, Set.union_comm, ← Set.insert_eq]
    exact h

theorem unit_cover (hf : D.Finite) (hn : ∀ d ∈ D, d ≠ 0)
    (h : ∀ t : ℂ, ‖t‖ = 1 → ∃ d ∈ D, L (t*d) = 0) : L 1 = 0 := by
  choose n u v hu hv he using fun d : ℂ => scaled_units d⁻¹
  let E := u '' D ∪ v '' D
  have hE : E.Finite := (hf.image _).union (hf.image _)
  have hU : ∀ z ∈ E, ‖z‖ = 1 := by
    rintro _ (⟨d, _, rfl⟩|⟨d, _, rfl⟩)
    · exact hu _
    · exact hv _
  apply dense_zero hE hU
  apply dense_of_cover (closure_norm hU) hf hn h n u v (fun d _ => he d)
  · exact fun d hd => Submonoid.subset_closure (.inl ⟨d,hd,rfl⟩)
  · exact fun d hd => Submonoid.subset_closure (.inr ⟨d,hd,rfl⟩)

end CircleDifference

namespace CircleDifference
open Filter Function

variable {A : Type} [AddCommGroup A]

theorem step_zero_iff {v : ℂ} {f : ℂ → A} : (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) v f = 0 ↔ Periodic f v := by
  constructor
  · intro h x
    exact sub_eq_zero.mp (congrFun h x)
  · intro h
    funext x
    exact sub_eq_zero.mpr (h x)

theorem step_commute (x y : ℂ) (f : ℂ → A) :
    (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) x ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y f) = (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) x f) := by
  funext z
  simp only [add_right_comm z x y]
  abel

theorem mixed_step (D : List ℂ) (t y : ℂ) (f : ℂ → A) :
    (D.foldr (fun d k x => k (x+t*d) - k x) ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y f)) = (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y ((D.foldr (fun d k x => k (x+t*d) - k x) f)) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    change (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) (t*d) ((D.foldr (fun d k x => k (x+t*d) - k x) ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y f))) = (fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) (t*d) ((D.foldr (fun d k x => k (x+t*d) - k x) f)))
    rw [ih, step_commute]

theorem rotate_period {x y : ℂ} {f : ℂ → A} (h : Periodic ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) x f) y) :
    Periodic ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) y f) x := by
  apply (step_zero_iff (v := x)).mp
  rw [step_commute]
  exact (step_zero_iff (v := y)).mpr h

theorem free_step (double : ∀ a : A, a+a=0) {f : ℂ → A}
    (hf : (∀ k : ℕ, 0 < k → ¬ Periodic f (k : ℂ))) (m : ℕ) (hm : 0 < m) : (∀ k : ℕ, 0 < k → ¬ Periodic ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) m f) (k : ℂ)) := by
  intro n hn h
  have hx := (rotate_period (h.nat_mul m)).nat_mul n
  rw [mul_comm (n:ℂ) (m:ℂ), ← Nat.cast_mul] at hx
  apply hf (m*n + m*n) (by positivity)
  rw [Nat.cast_add]
  intro z
  rw [← add_assoc]
  let a := ((m*n : ℕ) : ℂ)
  have hh : f (z+a+a) - f (z+a) = f (z+a) - f z := hx z
  have hp : f (z+a+a) - f z = 0 := by
    rw [← sub_add_sub_cancel (f (z+a+a)) (f (z+a)) (f z), hh, double]
  exact sub_eq_zero.mp hp

theorem extract_period (double : ∀ a : A, a+a=0)
    (P : (ℂ → A) → Prop) (hP : ∀ (g : ℂ → A), P g → ∀ x : ℂ, P ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) x g))
    (D : List ℂ) (t : ℂ) (f : ℂ → A) (hp : P f) (hf : (∀ k : ℕ, 0 < k → ¬ Periodic f (k : ℂ)))
    (hz : (D.foldr (fun d k x => k (x+t*d) - k x) f) = 0) :
    ∃ g : ℂ → A, P g ∧ (∀ k : ℕ, 0 < k → ¬ Periodic g (k : ℂ)) ∧ ∃ d ∈ D, Periodic g (t*d) := by
  induction D generalizing f with
  | nil =>
    change f = 0 at hz
    exact False.elim (hf 1 (by decide) (by rw [hz]; intro x; rfl))
  | cons d D ih =>
    by_cases hs : (∀ k : ℕ, 0 < k → ¬ Periodic ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) (t*d) f) (k : ℂ))
    · have he : (D.foldr (fun d k x => k (x+t*d) - k x) ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) (t*d) f)) = 0 := by rw [mixed_step]; exact hz
      obtain ⟨g,hpg,hfg,u,hu,hgu⟩ := ih _ (hP _ hp _) hs he
      exact ⟨g,hpg,hfg,u,List.mem_cons_of_mem _ hu,hgu⟩
    · push Not at hs
      obtain ⟨m,hm,hper⟩ := hs
      exact ⟨(fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) m f,hP _ hp _,free_step double hf m hm,d,List.mem_cons_self,
        rotate_period hper⟩

theorem finite_periods (double : ∀ a : A, a+a=0)
    (D : List ℂ) (f : ℂ → A) (hf : (∀ k : ℕ, 0 < k → ¬ Periodic f (k : ℂ)))
    (hz : ∀ t : ℂ, ‖t‖ = 1 → (D.foldr (fun d k x => k (x+t*d) - k x) f) = 0) (R : Finset ℂ) :
    ∃ g : ℂ → A, (∀ k : ℕ, 0 < k → ¬ Periodic g (k : ℂ)) ∧ (∀ t : ℂ, ‖t‖ = 1 → (D.foldr (fun d k x => k (x+t*d) - k x) g) = 0) ∧
      ∀ t ∈ R, ‖t‖ = 1 → ∃ d ∈ D, Periodic g (t*d) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨f,hf,hz,by simp⟩
  | @insert r R _ ih =>
    obtain ⟨g,hg,hzg,hpg⟩ := ih
    by_cases hr : ‖r‖ = 1
    · let P (j : ℂ → A) := (∀ t : ℂ, ‖t‖ = 1 → (D.foldr (fun d k x => k (x+t*d) - k x) j) = 0) ∧
        ∀ t ∈ R, ‖t‖ = 1 → ∃ d ∈ D, Periodic j (t*d)
      have hP (j : ℂ → A) (hj : P j) (x : ℂ) : P ((fun (u : ℂ) (h : ℂ → A) (z : ℂ) => h (z+u)-h z) x j) := by
        constructor
        · intro t ht
          rw [mixed_step, hj.1 t ht]
          funext z
          exact sub_self (0 : A)
        · intro t htr ht
          obtain ⟨d,hd,hper⟩ := hj.2 t htr ht
          refine ⟨d,hd,?_⟩
          intro z
          simp only [add_right_comm z (t*d) x, hper _]
      obtain ⟨j,hj,hfj,hpj⟩ := extract_period double P hP D r g ⟨hzg,hpg⟩ hg (hzg r hr)
      refine ⟨j,hfj,hj.1,?_⟩
      intro t htr ht
      rcases Finset.mem_insert.mp htr with rfl|ht'
      · exact hpj
      · exact hj.2 t ht' ht
    · refine ⟨g,hg,hzg,?_⟩
      intro t htr ht
      rcases Finset.mem_insert.mp htr with rfl|ht'
      · exact False.elim (hr ht)
      · exact hpg t ht' ht

end CircleDifference

namespace CircleDifference
open Filter Function

variable {A : Type} [AddCommGroup A]

theorem not_free (double : ∀ a : A, a+a=0)
    (D : List ℂ) (hd : ∀ d ∈ D, d ≠ 0) (f : ℂ → A)
    (hz : ∀ t : ℂ, ‖t‖ = 1 → (D.foldr (fun d k x => k (x+t*d) - k x) f) = 0) : ¬ (∀ k : ℕ, 0 < k → ¬ Periodic f (k : ℂ)) := by
  intro hf
  choose h hh _ hp using finite_periods double D f hf hz
  let H : Submodule ℚ ℂ := {
    carrier := {x | ∀ᶠ R in ((Ultrafilter.of (atTop : Filter (Finset ℂ))) : Filter (Finset ℂ)), ∃ m : ℕ, 0 < m ∧
      Periodic (h R) ((m : ℂ) * x)}
    zero_mem' := Eventually.of_forall fun _ => ⟨1, by decide, by intro x; simp⟩
    add_mem' := by
      intro x y hx hy
      filter_upwards [hx, hy] with R hr hs
      obtain ⟨m, hm, h₁⟩ := hr
      obtain ⟨n, hn, h₂⟩ := hs
      refine ⟨m*n, by positivity, ?_⟩
      rw [show ((m*n : ℕ) : ℂ) * (x+y) = n * ((m : ℂ)*x) + m * ((n : ℂ)*y) by push_cast; ring]
      exact (h₁.nat_mul n).add_period (h₂.nat_mul m)
    smul_mem' := by
      intro q x hx
      filter_upwards [hx] with R hr
      obtain ⟨m, hm, h₁⟩ := hr
      refine ⟨q.den*m, Nat.mul_pos q.den_pos hm, ?_⟩
      have he : ((q.den*m : ℕ) : ℂ) * (q • x) = (q.num : ℂ) * ((m : ℂ)*x) := by
        rw [Rat.smul_def, Rat.cast_def, Nat.cast_mul]
        have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        field_simp
      rw [he]
      exact h₁.int_mul q.num
  }
  have hne : (1:ℂ) ∉ H := by
    intro hone
    change ∀ᶠ R in ((Ultrafilter.of (atTop : Filter (Finset ℂ))) : Filter (Finset ℂ)), ∃ m : ℕ, 0 < m ∧
      Periodic (h R) ((m : ℂ) * 1) at hone
    obtain ⟨R,m,hm,ht⟩ := hone.exists
    exact hh R m hm (by simpa using ht)
  obtain ⟨L,hL,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  apply hL
  apply unit_cover (D := {d : ℂ | d ∈ D}) D.finite_toSet hd
  intro t ht
  have hu : ∀ᶠ R in ((Ultrafilter.of (atTop : Filter (Finset ℂ))) : Filter (Finset ℂ)), ∃ d ∈ ({d : ℂ | d ∈ D} : Set ℂ),
      Periodic (h R) (t*d) := by
    have he : ∀ᶠ R in ((Ultrafilter.of (atTop : Filter (Finset ℂ))) : Filter (Finset ℂ)), ({t} : Finset ℂ) ≤ R :=
      (eventually_ge_atTop ({t} : Finset ℂ)).filter_mono (Ultrafilter.of_le _)
    filter_upwards [he] with R hr
    exact hp R t (hr (Finset.mem_singleton_self _)) ht
  obtain ⟨d,hd',he⟩ := (Ultrafilter.eventually_exists_mem_iff D.finite_toSet).mp hu
  refine ⟨d,hd',?_⟩
  have htd : t*d ∈ H := by
    filter_upwards [he] with R hr
    exact ⟨1, by decide, by simpa using hr⟩
  have hl : L (t*d) ∈ (H).map L := ⟨t*d, htd, rfl⟩
  rw [hm] at hl
  simpa using hl

theorem mixed_rotation (D : List ℂ) (f : ℂ → ZMod 2) (t x : ℂ)
    (v : {z : ℂ // ‖z‖=1}) :
    (D.foldr (fun d k x => k (x+t*d) - k x) (fun y (u : {z : ℂ // ‖z‖=1}) => f (u.val*y))) x v =
      (D.foldr (fun d k x => k (x+(v.val*t)*d) - k x) f) (v.val*x) := by
  induction D generalizing x with
  | nil => rfl
  | cons d D ih =>
    simp only [List.foldr_cons, Pi.sub_apply] at ih ⊢
    rw [ih, ih, mul_add, ← mul_assoc]

theorem mixed_constant (D : List ℂ) (hd : ∀ d ∈ D, d ≠ 0)
    (f : ℂ → ZMod 2) (hz : ∀ t : ℂ, ‖t‖ = 1 → (D.foldr (fun d k x => k (x+t*d) - k x) f) = 0) :
    ∀ x y : ℂ, f x = f y := by
  let g := fun y (v : {z : ℂ // ‖z‖=1}) => f (v.val*y)
  have hg (t : ℂ) (ht : ‖t‖ = 1) : (D.foldr (fun d k x => k (x+t*d) - k x) g) = 0 := by
    funext x u
    rw [show g = _ from rfl, mixed_rotation, hz _ (by rw [norm_mul, u.property, ht, one_mul])]
    rfl
  have dbl (a : {z : ℂ // ‖z‖=1} → ZMod 2) : a+a=0 := by
    funext u
    change a u + a u = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have he := not_free dbl D hd g hg
  push Not at he
  obtain ⟨m,hm,hp⟩ := he
  have h0 : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht (u : ℂ) (hu : ‖u‖ = 1) : Periodic f (u*(m:ℂ)) := by
    intro z
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    have eq := congrFun (hp (z/u)) ⟨u,hu⟩
    change f (u*(z/u+(m:ℂ))) = f (u*(z/u)) at eq
    rwa [mul_add, mul_div_cancel₀ _ hu0] at eq
  intro x y
  obtain ⟨n,u,v,hu,hv,hw⟩ := scaled_units ((x-y)/(m:ℂ))
  have hxy : x = y + n • (u*m + v*m) := by
    rw [nsmul_eq_mul]
    have hj := (div_eq_iff h0).mp hw
    linear_combination hj
  rw [hxy, (((ht u hu).add_period (ht v hv)).nsmul n) y]

end CircleDifference





open OMA.S_mo_338437
open MeasureTheory
open scoped symmDiff

/-- Three satellite sites. A successful Boolean recovery rule must force
a mixed difference in nonzero directions to vanish for every rotation. -/
def H1 : Prop :=
  ∀ a b c : ℂ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ f : ℂ → ZMod 2, (∀ e g : ℂ ≃ᵢ ℂ, f (e a) = f (g a) →
      f (e b) = f (g b) → f (e c) = f (g c) → f (e 0) = f (g 0)) →
    ∃ D : List ℂ, (∀ d ∈ D, d ≠ 0) ∧ ∀ t : ℂ, ‖t‖ = 1 →
      D.foldr (fun d k x => k (x + t*d) - k x) f = 0

/-- The corresponding finite difference assertion for larger satellite sets. -/
def H2 : Prop :=
  ∀ B : Set ℂ, B.Finite → 0 ∉ B → 3 < B.encard →
    ∀ f : ℂ → ZMod 2, (∀ e g : ℂ ≃ᵢ ℂ,
      (∀ b ∈ B, f (e b) = f (g b)) → f (e 0) = f (g 0)) →
    ∃ D : List ℂ, (∀ d ∈ D, d ≠ 0) ∧ ∀ t : ℂ, ‖t‖ = 1 →
      D.foldr (fun d k x => k (x + t*d) - k x) f = 0

theorem recovery_constant (h₁ : H1) (h₂ : H2)
    (B : Set ℂ) (hb : B.Finite) (h0 : 0 ∉ B)
    (f : ℂ → ZMod 2)
    (hf : ∀ e g : ℂ ≃ᵢ ℂ, (∀ b ∈ B, f (e b) = f (g b)) → f (e 0) = f (g 0)) :
    ∀ x y, f x = f y := by
  have he : ∃ D : List ℂ, (∀ d ∈ D, d ≠ 0) ∧ ∀ t : ℂ, ‖t‖ = 1 →
      D.foldr (fun d k x => k (x + t*d) - k x) f = 0 := by
    rcases le_or_gt B.encard 3 with h|h
    · have hh : B ⊆ ({0} : Set ℂ)ᶜ := by
        intro b hb' he
        exact h0 ((Set.mem_singleton_iff.mp he) ▸ hb')
      have hi : (({0} : Set ℂ)ᶜ).Infinite := (Set.finite_singleton _).infinite_compl
      obtain ⟨C,hbc,hc,hcard⟩ := Set.exists_superset_subset_encard_eq hh h
        (by rw [hi.encard_eq]; exact le_top)
      obtain ⟨a,b,c,hab,hac,hbc',rfl⟩ := Set.encard_eq_three.mp hcard
      have hn (z : ℂ) (hz : z ∈ ({a,b,c} : Set ℂ)) : z ≠ 0 :=
        fun hz0 => hc hz (Set.mem_singleton_iff.mpr hz0)
      refine h₁ a b c (hn a (by simp)) (hn b (by simp)) (hn c (by simp)) hab hac hbc' f ?_
      intro e g ha hb' hc'
      apply hf e g
      intro y hy
      have hy' := hbc hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
      rcases hy' with rfl|rfl|rfl
      · exact ha
      · exact hb'
      · exact hc'
    · exact h₂ B hb h0 h f hf
  obtain ⟨D,hd,hz⟩ := he
  exact CircleDifference.mixed_constant D hd f hz

theorem main : H1 → H2 → type_of% @OMA.S_mo_338437.main := by
  classical
  intro h₁ h₂ S hs s hsm A ha hc
  by_contra bad
  let J : ℂ ≃ᵢ Plane := Complex.orthonormalBasisOneI.repr.toIsometryEquiv
  let offset (p : Plane) := J.symm p - J.symm s
  let B := offset '' (S \ {s})
  have hb : B.Finite := (hs.sdiff).image offset
  have h0 : 0 ∉ B := by
    rintro ⟨p,hp,hp0⟩
    exact hp.2 (Set.mem_singleton_iff.mpr (J.symm.injective (sub_eq_zero.mp hp0)))
  let f (z : ℂ) : ZMod 2 := if J z ∈ A then 1 else 0
  have iff_eq (z w : ℂ) : f z = f w ↔ (J z ∈ A ↔ J w ∈ A) := by
    unfold f
    by_cases hz : J z ∈ A <;> by_cases hw : J w ∈ A <;> simp [hz,hw]
  have hf (e g : ℂ ≃ᵢ ℂ) (h : ∀ b ∈ B, f (e b) = f (g b)) :
      f (e 0) = f (g 0) := by
    rw [iff_eq]
    by_contra hne
    let pull : Plane ≃ᵢ ℂ := J.symm.trans (IsometryEquiv.vaddConst (-J.symm s))
    have hp (p : Plane) : pull p = offset p := by
      change J.symm p + - J.symm s = _
      simp [offset, sub_eq_add_neg]
    apply bad
    refine ⟨pull.trans (e.trans J), pull.trans (g.trans J), ?_⟩
    ext p
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      IsometryEquiv.trans_apply, hp]
    by_cases he : p = s
    · subst p
      have hz : offset s = 0 := sub_self _
      rw [hz]
      tauto
    · by_cases hm : p ∈ S
      · have hm' := (iff_eq _ _).mp (h (offset p) ⟨p,⟨hm,he⟩,rfl⟩)
        tauto
      · tauto
  obtain ⟨p,hp⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => ha (by rw [he,measure_empty]))
  obtain ⟨q,hq⟩ : Aᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => hc (by rw [he,measure_empty]))
  have hx := (iff_eq _ _).mp (recovery_constant h₁ h₂ B hb h0 f hf (J.symm p) (J.symm q))
  rw [J.apply_symm_apply, J.apply_symm_apply] at hx
  exact hq (hx.mp hp)

end OMA.R_mo_338437_R3
