import OMAReductions.R_PartitionParity_zheng_odd_R1_H1_R1
import Mathlib

/-
# The first odd partition in a quadratic progression

A genus-zero reduction of (1.2) in K. Ono and A. Swaminathan,
Parity of the partition function in quadratic progressions (OS),
https://arxiv.org/abs/2509.09553v4. The coordinates are from R. Maier,
On rationally parametrized modular equations, Tables 2, 3 and 7,
https://arxiv.org/abs/math/0611041.

The three inputs below are stated entirely in terms of standard objects.
Here is the intended mathematical justification of the inputs, distinct
from the formal implications proved below.

* H1 is a local square-class formulation of the twisted divisor calculation
  (OS (2.3)–(2.6), Theorem 5, Corollary 6 and Lemmas 9–10). Use the
  coordinate eta(z)^4 eta(6z)^8 / (eta(2z)^8 eta(3z)^4) on X₀(6).
  Its zero is the cusp at infinity and its pole the cusp 1/2. On the
  connected ordinary component its reduction is T = (eta(3z)/eta(z))^12
  by Frobenius. The two orientations at 3 persist after forgetting the
  common connected subgroup at 2. The reciprocal coordinates at their
  points are the reductions of s = (eta(z)/eta(3z))^12.
  On a genus-zero curve, the logarithmic differential is determined by
  its simple poles and residues. In characteristic zero one can subtract
  the signed dlog terms of the linear factors in the level-six coordinate
  before reducing the expansion. All residue signs become equal modulo two.

  On the product side, in the group of local units modulo squares,
  reciprocation does nothing. Thus the twisted root-of-unity product
  (2.4) has the class of the cyclotomic polynomial of order D, represented
  by the product of 1-X^d over d dividing D since D is squarefree. The
  even m factors are squares, and for odd m only the f components of
  (2.3) contribute. Equality of dlog expansions over the perfect residue
  field means equality up to a square, since series with zero derivative
  have only even exponents. This explains H1 at each finite precision.
  It does not require a global reduction of a modular function with character.

* H2 uses the usual ideal-class parametrization and integrality of the
  singular moduli of fundamental discriminant -D, together with Maier's
  level-three formula for j after putting t = 729/s. Only coverage by
  the class group is required. H3 is ordinary CM reduction and uniqueness
  of the canonical lift, at level one (OS §3.3, proof of Lemma 11).
  Here 2 splits and the only supersingular j in characteristic two is zero.

The Lean argument counts at most four coordinates per class by integrality
and the quartic equation. A divided difference lifts separation from j to s.
The Durfee rectangle telescope gives the mock coefficient congruence.
Differentiating finite products, removing the primes of D and applying
Möbius inversion recovers the first admissible odd partition exactly.
Reversion of T bounds the order by the degree of the pole polynomial,
giving 4h directly in place of the holomorphic lift and Sturm argument.
-/

namespace OMA.R_PartitionParity_zheng_odd_R1_H1_R1_H1_R1

open Finset PowerSeries NumberField
open scoped PowerSeries NumberField

private noncomputable abbrev A := integralClosure ℤ ℂ
private noncomputable abbrev k := AlgebraicClosure (ZMod 2)

private def points (D : ℕ) : Set ℂ := {s | ∃ a b c : ℤ, 0 < a ∧ b^2 - 4*a*c = -(D : ℤ) ∧ 6 ∣ a ∧
        (b % 12 = 1 ∨ b % 12 = 5) ∧
        ∃ z : ℂ, z = (-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a) ∧
          s = (ModularForm.eta z / ModularForm.eta (3*z))^12}

private def singular (D : ℕ) (j : A) : Prop :=
  ∃ a b c : ℤ, 0 < a ∧ b^2 - 4*a*c = -(D : ℤ) ∧
    ∃ z : UpperHalfPlane, (z : ℂ) = (-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a) ∧
      (j : ℂ) = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z

private noncomputable def mock (R : Type) [Field R] : R⟦X⟧ :=
  mk fun d => coeff d (∑ n ∈ range (d+1),
    X^(n*n) * ((∏ i ∈ range n, (1 + X^(i+1) : R⟦X⟧))⁻¹)^2)

private noncomputable def fourier (R : Type) [Field R] (D : ℕ) : R⟦X⟧ :=
  mk fun n => ∑ m ∈ n.divisors, if 3 ∣ m then 0 else
    (m : R) * (jacobiSym ((n/m : ℕ) : ℤ) D : R) *
      coeff (D*m^2+1) (expand 24 (by decide) (mock R))

private noncomputable def parameter (R : Type) [Field R] : R⟦X⟧ :=
  X * (expand 3 (by decide) (pentagonalSeries R) * (pentagonalSeries R)⁻¹)^12

/-- Modulo squares the parity of each odd component of the Maass input
is enough. The even components make square factors automatically. -/
private noncomputable def exponent (D m : ℕ) : ℕ :=
  if 3 ∣ m then 0 else (coeff (D*m^2+1) (expand 24 (by decide) (mock (ZMod 2)))).val

private noncomputable def twist (R : Type) [Field R] (D N : ℕ) : R⟦X⟧ :=
  ∏ m ∈ Icc 1 N, (∏ d ∈ D.divisors, (1 - X^(m*d))) ^ exponent D m

/-- The twisted product and its ordinary CM divisor give the same local
square class. Only the q-expansion at the connected component is used. -/
def H1 : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    let packet : Set ℂ := {s | ∃ a b c : ℤ, 0 < a ∧ b^2 - 4*a*c = -(D : ℤ) ∧ 6 ∣ a ∧
        (b % 12 = 1 ∨ b % 12 = 5) ∧
        ∃ z : ℂ, z = (-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a) ∧
          s = (ModularForm.eta z / ModularForm.eta (3*z))^12}
    ∀ S : Finset (integralClosure ℤ ℂ), Subtype.val '' (S : Set (integralClosure ℤ ℂ)) = packet →
    ∃ ρ : integralClosure ℤ ℂ →+* AlgebraicClosure (ZMod 2),
    let L := AlgebraicClosure (ZMod 2)
    let T : L⟦X⟧ := X * (expand 3 (by decide) (pentagonalSeries L) * (pentagonalSeries L)⁻¹)^12
    let U := ∏ s ∈ S, (1 - C (ρ s) * T)
    let f : (ZMod 2)⟦X⟧ := mk fun d => coeff d (∑ n ∈ range (d+1),
      X^(n*n) * ((∏ i ∈ range n, (1 + X^(i+1) : (ZMod 2)⟦X⟧))⁻¹)^2)
    let e (m : ℕ) := if 3 ∣ m then 0 else (coeff (D*m^2+1) (expand 24 (by decide) f)).val
    ∀ N : ℕ, ∃ G : L⟦X⟧, IsUnit G ∧
      X^(N+1) ∣ (∏ m ∈ Icc 1 N, (∏ d ∈ D.divisors, (1 - X^(m*d))) ^ e m) - U * G^2

/-- CM parametrization and the classical degree-four modular equation at level three. -/
def H2 : Prop :=
  ∀ (D : ℕ) (hD : 1 < D), Squarefree D → D % 24 = 23 →
    haveI : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) :=
      ⟨Polynomial.irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩
    let K := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))
    ∃ J : ClassGroup (𝓞 K) → integralClosure ℤ ℂ,
      ∀ a b c : ℤ, 0 < a → b^2 - 4*a*c = -(D : ℤ) →
      ∀ z : UpperHalfPlane, (z : ℂ) = (-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a) →
      let s := (ModularForm.eta z / ModularForm.eta (3*(z : ℂ)))^12
      ∃ i, (J i : ℂ) = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z ∧
        (J i : ℂ) * s^3 = (s+27)*(s+243)^3

/-- Ordinary reduction and canonical lifting for the underlying singular moduli. -/
def H3 : Prop :=
  ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    let J (j : integralClosure ℤ ℂ) : Prop :=
      ∃ a b c : ℤ, 0 < a ∧ b^2 - 4*a*c = -(D : ℤ) ∧
          ∃ z : UpperHalfPlane, (z : ℂ) = (-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a) ∧
            (j : ℂ) = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z
    ∀ ρ : integralClosure ℤ ℂ →+* AlgebraicClosure (ZMod 2),
      (∀ j, J j → ρ j ≠ 0) ∧ Set.InjOn ρ J

section Count

private noncomputable def quartic (j : A) : Polynomial A :=
  (Polynomial.X + Polynomial.C 27) * (Polynomial.X + Polynomial.C 243)^3 -
    Polynomial.C j * Polynomial.X^3

private lemma quartic_spec (j : A) : (quartic j).Monic ∧ (quartic j).natDegree = 4 := by
  let p : Polynomial A := (Polynomial.X + Polynomial.C 27) * (Polynomial.X + Polynomial.C 243)^3
  have hm : p.Monic := (Polynomial.monic_X_add_C _).mul ((Polynomial.monic_X_add_C _).pow _)
  have hd : p.natDegree = 4 := by
    unfold p
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C _).ne_zero
      ((Polynomial.monic_X_add_C _).pow 3).ne_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
  have hlt : (Polynomial.C j * Polynomial.X^3).natDegree < p.natDegree := by
    apply lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
    rw [hd, Polynomial.natDegree_X_pow]
    decide
  exact ⟨hm.sub_of_left (Polynomial.degree_lt_degree hlt),
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

private lemma integral_coordinate (j : A) (s : ℂ)
    (h : (j : ℂ)*s^3 = (s+27)*(s+243)^3) :
    ∃ u : A, (u : ℂ) = s ∧ j*u^3 = (u+27)*(u+243)^3 := by
  have hv : Polynomial.aeval s (quartic j) = 0 := by
    simp only [quartic, map_sub, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
      map_ofNat]
    exact sub_eq_zero.mpr h.symm
  have ht : IsIntegral A s := ⟨_, (quartic_spec j).1, hv⟩
  have hi : IsIntegral ℤ s := isIntegral_trans s ht
  refine ⟨⟨s, hi⟩, rfl, ?_⟩
  have hin : Function.Injective (algebraMap A ℂ) := Subtype.val_injective
  apply hin
  simp only [map_mul, map_pow, map_add, map_ofNat]
  exact h

/-- Each ideal class contributes at most four roots, without requiring
a count of oriented classes or a free action on either Heegner packet. -/
private lemma collect {ι : Type} [Fintype ι] {D : ℕ} (P : Set ℂ)
    (hp : P.Nonempty) (J : ι → A)
    (hj : ∀ s ∈ P, ∃ i, singular D (J i) ∧ (J i : ℂ)*s^3 = (s+27)*(s+243)^3) :
    ∃ S : Finset A, Subtype.val '' (S : Set A) = P ∧ S.Nonempty ∧
      S.card ≤ Fintype.card ι * 4 ∧
      ∀ s ∈ S, ∃ j : A, singular D j ∧ j*s^3 = (s+27)*(s+243)^3 := by
  classical
  let F (i : ι) := (quartic (J i)).roots.toFinset
  let S : Finset A := (univ.biUnion F).filter fun s : A => (s : ℂ) ∈ P
  have hm (s : ℂ) (hs : s ∈ P) :
      ∃ u ∈ S, (u : ℂ) = s ∧ ∃ j : A, singular D j ∧ j*u^3 = (u+27)*(u+243)^3 := by
    obtain ⟨i,hj',he⟩ := hj s hs
    obtain ⟨u,hu,hq⟩ := integral_coordinate (J i) s he
    refine ⟨u, mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,?_⟩, by rwa [hu]⟩,
      hu, J i, hj', hq⟩
    unfold F
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (quartic_spec _).1.ne_zero, Polynomial.IsRoot.def]
    simp [quartic, hq]
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact (mem_filter.mp hu).2
    · intro hs
      obtain ⟨u,hu,he,_⟩ := hm s hs
      exact ⟨u,hu,he⟩
  · obtain ⟨s,hs⟩ := hp
    obtain ⟨u,hu,_⟩ := hm s hs
    exact ⟨u,hu⟩
  · calc
      S.card ≤ (univ.biUnion F).card := card_filter_le _ _
      _ ≤ ∑ i, (F i).card := card_biUnion_le
      _ ≤ ∑ _i : ι, 4 := by
        refine sum_le_sum fun i _ => ?_
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
          (quartic_spec (J i)).2.le)
      _ = _ := by simp
  · intro s hs
    obtain ⟨u, _, he, hj'⟩ := hm s (mem_filter.mp hs).2
    rwa [show u = s from Subtype.ext he] at hj'

end Count

private theorem points_nonempty {D : ℕ} (hm : D % 24 = 23) : (points D).Nonempty := by
  let z := (-(1 : ℂ) + Complex.I * Real.sqrt D) / (2 * (6 : ℂ))
  refine ⟨(ModularForm.eta z / ModularForm.eta (3*z))^12, 6, 1, ((D+1)/24 : ℕ),
    by decide, ?_, dvd_rfl, Or.inl rfl, z, ?_, rfl⟩
  · norm_num
    omega
  · simp [z]

private lemma cm_im {D : ℕ} (hD : 1 < D) {a : ℤ} (ha : 0 < a) (b : ℤ) :
    0 < ((-(b : ℂ) + Complex.I * Real.sqrt D) / (2 * a)).im := by
  simp [Complex.div_im, Complex.normSq_apply]
  positivity

section Specialization

variable {O L : Type} [CommRing O] [Field L] [CharP L 2]

/-- A level-three coordinate over an ordinary point is a unit at two. -/
private theorem ordinary_unit (r : O →+* L) {s j : O}
    (hs : j*s^3 = (s+27)*(s+243)^3) : r s ≠ 0 := by
  intro hz
  have h := congrArg r hs
  have h27 : (27 : L) = 1 := by
    rw [show (27 : L) = 2*13+1 by ring, CharTwo.two_eq_zero, zero_mul, zero_add]
  have h243 : (243 : L) = 1 := by
    rw [show (243 : L) = 2*121+1 by ring, CharTwo.two_eq_zero, zero_mul, zero_add]
  simp [hz, map_ofNat, h27, h243] at h

/-- Injectivity in one fibre of the forgetful map. Divide the two quartic
equations by the difference *before* specializing. On the diagonal in
characteristic two the divided difference reduces to j times s squared. -/
private theorem unramified [IsDomain O] (r : O →+* L) {s t j : O}
    (hs : j*s^3 = (s+27)*(s+243)^3)
    (ht : j*t^3 = (t+27)*(t+243)^3)
    (hj : r j ≠ 0) (he : r s = r t) : s = t := by
  by_contra hne
  have hd : j * (s^2 + s*t + t^2) =
      (s+243)^3 + (t+27)*((s+243)^2 + (s+243)*(t+243) + (t+243)^2) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hs - ht
  have h := congrArg r hd
  have h27 : (27 : L) = 1 := by
    rw [show (27 : L) = 2*13+1 by ring, CharTwo.two_eq_zero, zero_mul, zero_add]
  have h243 : (243 : L) = 1 := by
    rw [show (243 : L) = 2*121+1 by ring, CharTwo.two_eq_zero, zero_mul, zero_add]
  simp only [map_mul, map_add, map_pow, map_ofNat, h27, h243, ← he] at h
  have hzero : r j * (r s)^2 = 0 := by
    linear_combination h + (2*(r s+1)^3 - r j * (r s)^2) * (CharTwo.two_eq_zero (R := L))
  exact mul_ne_zero hj (pow_ne_zero _ (ordinary_unit r hs)) hzero

private theorem specialize {D : ℕ} (S : Finset A) (ρ : A →+* k)
    (hj : ∀ s ∈ S, ∃ j : A, singular D j ∧ j*s^3 = (s+27)*(s+243)^3)
    (h0 : ∀ j, singular D j → ρ j ≠ 0) (hi : Set.InjOn ρ (singular D)) :
    (∀ s ∈ S, ρ s ≠ 0) ∧ Set.InjOn ρ (S : Set A) := by
  have hu : ∀ s ∈ S, ρ s ≠ 0 := by
    intro s hs
    obtain ⟨_, _, he⟩ := hj s hs
    exact ordinary_unit ρ he
  refine ⟨hu, ?_⟩
  intro s hs t ht he
  obtain ⟨j, hj₁, hj₂⟩ := hj s hs
  obtain ⟨l, hl₁, hl₂⟩ := hj t ht
  have heq : j = l := by
    apply hi hj₁ hl₁
    apply mul_right_cancel₀ (pow_ne_zero 3 (hu t ht))
    have h := congrArg ρ hj₂
    have h' := congrArg ρ hl₂
    simp only [map_mul, map_pow, map_add, he] at h h'
    exact h.trans h'.symm
  subst l
  exact unramified ρ hj₂ hl₂ (h0 j hj₁) he

end Specialization

section Durfee

open Filter
open scoped PowerSeries.WithPiTopology Topology

variable (R : Type) [Field R]

/-- Reciprocal finite Euler product. -/
private noncomputable def rr (m : ℕ) : R⟦X⟧ :=
  (∏ i ∈ range m, (1 - X^(i+1) : R⟦X⟧))⁻¹

private lemma rr_step (m : ℕ) :
    rr R (m+1) * (1 - X^(m+1)) = rr R m := by
  unfold rr
  rw [prod_range_succ, PowerSeries.mul_inv_rev, mul_comm _ (1 - X ^ (m+1)),
    ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), one_mul]

private lemma rr_zero : rr R 0 = 1 := by
  unfold rr
  rw [prod_range_zero, PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  simp

/-- Geometric factors give both the finite truncations and Euler's inverse series. -/
private lemma euler [TopologicalSpace R] [DiscreteTopology R] :
    Tendsto (rr R) atTop (𝓝 (Nat.Partition.genFun fun _ _ => (1 : R))) ∧
    pentagonalSeries R * Nat.Partition.genFun (fun _ _ => (1 : R)) = 1 := by
  let f (i : ℕ) := (1 - X^(i+1) : R⟦X⟧)
  have hg : HasProd (fun i => (f i)⁻¹) (Nat.Partition.genFun fun _ _ => (1 : R)) := by
    convert! Nat.Partition.hasProd_genFun (fun _ _ => (1 : R)) using 1
    funext i
    have hz : constantCoeff ((X : R⟦X⟧)^(i+1)) = 0 := by simp
    have ht := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hz
    have ht' := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hz
    rw [ht.tsum_eq_zero_add] at ht'
    apply PowerSeries.inv_eq_iff_mul_eq_one (by simp [f]) |>.mpr
    simpa only [pow_zero, ← pow_mul, one_smul, f] using ht'
  constructor
  · have hprod (n : ℕ) : ∏ i ∈ range n, (f i)⁻¹ = rr R n := by
      induction n with
      | zero => rw [prod_range_zero, rr_zero]
      | succ n ih =>
        rw [prod_range_succ, ih]
        unfold rr
        rw [prod_range_succ, PowerSeries.mul_inv_rev, mul_comm]
    simpa only [hprod] using hg.tendsto_prod_nat
  · have hp : HasProd f (pentagonalSeries R) := WithPiTopology.hasProd_one_sub_X_pow R
    have he (i : ℕ) : f i * (f i)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [f])
    exact (hp.mul hg).unique (by simp only [he]; exact hasProd_one)

/-- Durfee rectangles of height n and width n+a, with the two leftover partitions. -/
private noncomputable def rect (a n : ℕ) : R⟦X⟧ :=
  X^(n*(n+a)) * (rr R n * rr R (n+a))

private noncomputable def edge (a n : ℕ) : R⟦X⟧ :=
  X^(n*(n+a+1)+n+a+1) * (rr R n * rr R (n+a+1))

private lemma rect_diff (a n : ℕ) :
    rect R a (n+1) - rect R (a+1) (n+1) = edge R a n - edge R a (n+1) := by
  have h (m : ℕ) : rect R a m - rect R (a+1) m + edge R a m =
      X^(m*(m+a)) * (rr R m * (1 - X^m)) * rr R (m+a) := by
    unfold rect edge
    rw [← Nat.add_assoc m a 1, show m*(m+a+1)+m+a+1 = m*(m+a+1)+(m+a+1) by omega,
      pow_add, show m*(m+a+1) = m*(m+a)+m by ring, pow_add]
    linear_combination -X^(m*(m+a)) * X^m * rr R m * rr_step R (m+a)
  have e := h (n+1)
  rw [rr_step, show n+1+a = n+a+1 by omega,
    show (n+1)*(n+a+1) = n*(n+a+1)+n+a+1 by ring, mul_assoc] at e
  exact eq_sub_of_add_eq e

private lemma rectangle_sum (a n : ℕ) :
    (∑ i ∈ range (n+1), rect R a i) - (∑ i ∈ range (n+1), rect R (a+1) i) =
      -edge R a n := by
  induction n with
  | zero =>
    simp only [sum_range_one, rect, edge, zero_mul, pow_zero, one_mul, zero_add, rr_zero]
    linear_combination -rr_step R a
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (rect R (a+1))]
    linear_combination ih + rect_diff R a n

private lemma durfee (d : ℕ) :
    coeff d (∑ i ∈ range (d+1), rect R 0 i) = (Nat.partitionNumber d : R) := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have h (a : ℕ) : coeff d (∑ i ∈ range (d+1), rect R 0 i) =
      coeff d (∑ i ∈ range (d+1), rect R a i) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [ih, ← sub_eq_zero, ← map_sub, rectangle_sum, edge, map_neg, coeff_X_pow_mul',
        if_neg (by omega), neg_zero]
  have ht := (WithPiTopology.tendsto_iff_coeff_tendsto R _ _ _).mp (euler R).1 d
  have hu : Tendsto (fun _ : ℕ => coeff d (∑ i ∈ range (d+1), rect R 0 i)) atTop
      (𝓝 (coeff d (Nat.Partition.genFun fun _ _ => (1 : R)))) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop d] with a ha
    rw [h a, map_sum, sum_eq_single 0]
    · simp [rect, rr_zero]
    · intro i _ hi
      have hlt : d < i*(i+a) := lt_of_lt_of_le (by omega : d < i+a)
        (Nat.le_mul_of_pos_left _ (by omega))
      simp [rect, coeff_X_pow_mul', hlt.not_ge]
    · simp
  have he := tendsto_nhds_unique tendsto_const_nhds hu
  simpa [Nat.partitionNumber, Finsupp.prod] using he

private lemma mock_coeff [CharP R 2] (d : ℕ) :
    coeff d (mock R) = (Nat.partitionNumber d : R) := by
  rw [mock, coeff_mk, ← durfee]
  have he (u : R⟦X⟧) : 1 - u = 1 + u := by
    ext n
    simp only [map_sub, map_add, CharTwo.sub_eq_add]
  simp only [rect, add_zero, rr, he, sq]

end Durfee

section Poles

variable {R : Type} [Field R] {ι : Type} (S : Finset ι) (x : ι → R)

private noncomputable def poles : Polynomial R :=
  ∏ i ∈ S, (1 - Polynomial.C (x i) * Polynomial.X)

private theorem poles_degree : (poles S x).natDegree ≤ S.card := by
  refine (Polynomial.natDegree_prod_le S _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, 1 := by
      apply sum_le_sum
      intro i _
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le (by simp)
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    _ = _ := by simp

/-- A single separated simple pole prevents the derivative from disappearing. -/
private theorem poles_regular (hne : S.Nonempty) (hu : ∀ i ∈ S, x i ≠ 0)
    (hi : Set.InjOn x (S : Set ι)) : Polynomial.derivative (poles S x) ≠ 0 := by
  classical
  obtain ⟨i, h⟩ := hne
  let y := (x i)⁻¹
  have hy : 1 - x i * y = 0 := sub_eq_zero.mpr (mul_inv_cancel₀ (hu i h)).symm
  have hrest : (∏ j ∈ S.erase i, (1 - x j * y)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj he
    obtain ⟨hn, hm⟩ := mem_erase.mp hj
    apply hn
    apply hi hm h
    exact mul_right_cancel₀ (inv_ne_zero (hu i h)) ((sub_eq_zero.mp he).symm.trans
      (sub_eq_zero.mp hy))
  intro hz
  unfold poles at hz
  rw [← mul_prod_erase _ _ h, Polynomial.derivative_mul] at hz
  have hv := congrArg (Polynomial.eval y) hz
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_prod,
    map_sub, Polynomial.derivative_one, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_X, mul_one, zero_mul, zero_add, hy, add_zero, zero_sub,
    Polynomial.eval_neg] at hv
  exact mul_ne_zero (neg_ne_zero.mpr (hu i h)) hrest hv

/-- Substitution of a local coordinate preserves order, by reversion. -/
private theorem coord_order {T : R⟦X⟧} (h0 : constantCoeff T = 0)
    (h1 : IsUnit (coeff 1 T)) (f : R⟦X⟧) :
    order (subst T f) = order f := by
  apply le_antisymm _ (le_order_subst_left' h0)
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero h0
  have h := le_order_subst_left' (φ := subst T f) (constantCoeff_substInvOfIsUnit T h1)
  rw [subst_comp_subst_apply ht (HasSubst.substInvOfIsUnit T h1),
    subst_substInvOfIsUnit_right T h0 h1, X_subst] at h
  exact h

private lemma parameter_linear (R : Type) [Field R] : coeff 1 (parameter R) = 1 := by
  have he : constantCoeff (pentagonalSeries R) = 1 := by
    have hh := coeff_pentagonalSeries_pentagonal R 0
    rw [show pentagonal 0 = 0 by decide, coeff_zero_eq_constantCoeff] at hh
    simpa using hh
  unfold parameter
  rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff]
  simp [constantCoeff_expand, constantCoeff_inv, he]

/-- Nonvanishing and a finite bound for a logarithmic differential on the line.
No lift to a space of holomorphic forms is required. -/
private theorem pole_bound (hne : S.Nonempty) (hu : ∀ i ∈ S, x i ≠ 0)
    (hi : Set.InjOn x (S : Set ι)) (F T : R⟦X⟧) (h0 : constantCoeff T = 0)
    (h1 : coeff 1 T = 1)
    (he : F * (∏ i ∈ S, (1 - C (x i) * T)) =
      X * derivative R (∏ i ∈ S, (1 - C (x i) * T))) :
    order F ≤ (S.card : ℕ∞) := by
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero h0
  have hs : subst T (poles S x : R⟦X⟧) = ∏ i ∈ S, (1 - C (x i) * T) := by
    rw [subst_coe ht]
    simp only [poles, map_prod, map_sub, map_mul, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, PowerSeries.algebraMap_eq]
  rw [← hs, derivative_subst ht, derivative_coe] at he
  have hd : order (derivative R T) = 0 := by
    apply order_zero_of_unit
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_derivative]
    simp [h1]
  have hdeg : (Polynomial.derivative (poles S x)).natDegree < S.card := by
    have hp := card_pos.mpr hne
    have := poles_degree S x
    have := Polynomial.natDegree_derivative_le (poles S x)
    omega
  have ho : order ((Polynomial.derivative (poles S x)) : R⟦X⟧) ≤
      ((Polynomial.derivative (poles S x)).natDegree : ℕ∞) := by
    apply order_le
    rw [Polynomial.coeff_coe, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (poles_regular S x hne hu hi)
  calc
    order F ≤ order (F * subst T (poles S x : R⟦X⟧)) := by rw [order_mul]; exact le_self_add
    _ = 1 + order ((Polynomial.derivative (poles S x)) : R⟦X⟧) := by
      rw [he, order_mul, order_X, order_mul, hd, add_zero,
        coord_order h0 (h1.symm ▸ isUnit_one)]
    _ ≤ 1 + ((Polynomial.derivative (poles S x)).natDegree : ℕ∞) := by gcongr
    _ ≤ (S.card : ℕ∞) := by exact_mod_cast (by omega :
      1 + (Polynomial.derivative (poles S x)).natDegree ≤ S.card)

end Poles

section Lambert

open ArithmeticFunction

variable {R : Type} [Field R]

/-- Removing Euler factors at all primes of D commutes with Dirichlet convolution. -/
private def away (D : ℕ) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n => if n.Coprime D then f n else 0, by simp⟩

private lemma away_apply (D : ℕ) (f : ArithmeticFunction R) (n : ℕ) :
    away D f n = if n.Coprime D then f n else 0 := rfl

private lemma away_mul (D : ℕ) (f g : ArithmeticFunction R) :
    away D (f*g) = away D f * away D g := by
  ext n
  rw [away_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  simp only [away_apply]
  by_cases hc : n.Coprime D
  · rw [if_pos hc]
    refine sum_congr rfl fun p hp => ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.coprime_mul_iff_left] at hc
    rw [if_pos hc.1, if_pos hc.2]
  · rw [if_neg hc]
    symm
    refine sum_eq_zero fun p hp => ?_
    rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.coprime_mul_iff_left] at hc
    by_cases h : p.1.Coprime D
    · rw [if_neg (show ¬p.2.Coprime D from fun e => hc ⟨h,e⟩), mul_zero]
    · rw [if_neg h, zero_mul]

private lemma away_inverse (D : ℕ) :
    away D (moebius : ArithmeticFunction R) * away D (zeta : ArithmeticFunction R) = 1 := by
  rw [← away_mul, coe_moebius_mul_coe_zeta]
  ext n
  by_cases hn : n = 1 <;> simp [away, hn, ArithmeticFunction.one_apply]

private noncomputable def values (R : Type) [Field R] (D : ℕ) : ArithmeticFunction R :=
  ⟨fun m => if m.Coprime 6 then (Nat.partitionNumber ((D*m^2+1)/24) : R) else 0, by simp⟩

private lemma numerator {D m : ℕ} (h23 : D % 24 = 23) (hc : m.Coprime 6) :
    24 ∣ D*m^2+1 := by
  obtain ⟨h2,h3⟩ := (PartitionZheng.coprime_six_iff m).mp hc
  have hsq := PartitionZheng.sq_emod_24_nat h2 h3
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mul_mod D (m^2), h23, hsq]

variable [CharP R 2]

private lemma jacobi_mod {D : ℕ} (hD : 1 < D) (l : ℕ) :
    (jacobiSym (l : ℤ) D : R) = if l.Coprime D then 1 else 0 := by
  have hz : jacobiSym (l : ℤ) D = 0 ↔ ¬ l.Coprime D := by
    rw [jacobiSym.eq_zero_iff, and_iff_right (by omega : D ≠ 0)]
    simp [Int.gcd, Nat.Coprime]
  split_ifs with h
  · rcases jacobiSym.trichotomy (l : ℤ) D with e|e|e
    · exact (hz.mp e h).elim
    · rw [e, Int.cast_one]
    · rw [e, Int.cast_neg, Int.cast_one, CharTwo.neg_eq]
  · rw [hz.mpr h, Int.cast_zero]

private lemma lambert_term {D : ℕ} (hD : 1 < D) (h23 : D % 24 = 23) (m l : ℕ) (hl : l ≠ 0) :
    (if 3 ∣ m then 0 else (m : R) * (jacobiSym (l : ℤ) D : R) *
      coeff (D*m^2+1) (expand 24 (by decide) (mock R))) =
    away D (zeta : ArithmeticFunction R) l * values R D m := by
  simp only [away, values, coe_mk, natCoe_apply, zeta_apply_ne hl, Nat.cast_one]
  by_cases h3 : 3 ∣ m
  · simp [h3, PartitionZheng.coprime_six_iff]
  rw [if_neg h3]
  by_cases h2 : 2 ∣ m
  · have hm : (m : R) = 0 := (CharP.cast_eq_zero_iff R 2 m).mpr h2
    simp [hm, PartitionZheng.coprime_six_iff, h2]
  have hc := (PartitionZheng.coprime_six_iff m).mpr ⟨h2,h3⟩
  have hm : (m : R) = 1 := by
    obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
    rw [ha, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero,
      zero_mul, zero_add, Nat.cast_one]
  rw [hm, one_mul, jacobi_mod hD, coeff_expand, if_pos (numerator h23 hc),
    mock_coeff, if_pos hc]

private lemma lambert_formula {D : ℕ} (hD : 1 < D) (h23 : D % 24 = 23) (n : ℕ) :
    coeff n (fourier R D) = (away D (zeta : ArithmeticFunction R) * values R D) n := by
  rw [fourier, coeff_mk, ArithmeticFunction.mul_apply, ← Nat.map_div_left_divisors, sum_map]
  refine sum_congr rfl fun m hm => lambert_term hD h23 m (n/m) ?_
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2)
    (Nat.dvd_of_mem_divisors hm)) (Nat.pos_of_mem_divisors hm)).ne'

/-- Inversion at every index, including multiples of primes dividing D. -/
private lemma invert_lambert {D : ℕ} (hD : 1 < D) (h23 : D % 24 = 23) (n : ℕ) :
    values R D n = ∑ m ∈ n.divisors,
      away D (moebius : ArithmeticFunction R) (n/m) * coeff m (fourier R D) := by
  simp_rw [lambert_formula hD h23]
  have he := congrArg (fun f : ArithmeticFunction R => f n)
    (show away D (moebius : ArithmeticFunction R) *
      (away D (zeta : ArithmeticFunction R) * values R D) = values R D by
        rw [← mul_assoc, away_inverse, one_mul])
  rw [ArithmeticFunction.mul_apply, ← Nat.map_div_left_divisors, sum_map] at he
  exact he.symm

private lemma first_term {D B : ℕ} (hD : 1 < D) (h23 : D % 24 = 23)
    (hb : order (fourier R D) ≤ (B : ℕ∞)) :
    ∃ m : ℕ, m.Coprime 6 ∧ m ≤ B ∧ Odd (Nat.partitionNumber ((D*m^2+1)/24)) := by
  let n := (fourier R D).order.toNat
  have hf := order_finite_iff_ne_zero.mp (lt_of_le_of_lt hb (WithTop.coe_lt_top B))
  have hn : coeff n (fourier R D) ≠ 0 := coeff_order hf
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, lambert_formula hD h23] at hn
    simp at hn
  have hval : values R D n ≠ 0 := by
    rw [invert_lambert hD h23, sum_eq_single n]
    · simpa [Nat.div_self (Nat.pos_of_ne_zero hn0), away] using hn
    · intro j hj hne
      have hlt := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
        (Nat.dvd_of_mem_divisors hj)) hne
      rw [coeff_of_lt_order_toNat _ hlt, mul_zero]
    · exact fun hh => (hh (Nat.mem_divisors.mpr ⟨dvd_rfl,hn0⟩)).elim
  simp only [values, coe_mk] at hval
  split_ifs at hval with hc
  · refine ⟨n, hc, ?_, ?_⟩
    · have h : (n : ℕ∞) ≤ B := by rw [show (n : ℕ∞) = _ from coe_toNat_order hf]; exact hb
      exact_mod_cast h
    · by_contra h
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp h
      rw [ha, Nat.cast_add, CharTwo.add_self_eq_zero] at hval
      exact hval rfl
  · exact (hval rfl).elim

end Lambert

section Twist

open ArithmeticFunction

variable {R : Type} [Field R] [CharP R 2]

/-- The logarithmic derivative of an individual Euler factor. -/
private noncomputable def geom (R : Type) [Field R] (l : ℕ) : R⟦X⟧ :=
  mk fun n => if l ∣ n ∧ n ≠ 0 then (l : R) else 0

private lemma geom_deriv {l : ℕ} (hl : 0 < l) :
    geom R l * (1 - X^l) = X * derivative R (1 - X^l) := by
  have h : X * derivative R (1 - X^l) = C (l : R) * X^l := by
    rw [map_sub, derivative_one, zero_sub, mul_neg, derivative_pow, derivative_X, mul_one,
      mul_left_comm, ← pow_succ', Nat.sub_add_cancel hl]
    rw [← map_natCast (C : R →+* R⟦X⟧), ← neg_mul, ← map_neg, CharTwo.neg_eq]
  rw [h, mul_sub, mul_one, mul_comm _ (X^l)]
  ext n
  rw [map_sub, coeff_X_pow_mul', coeff_C_mul, coeff_X_pow, geom, coeff_mk]
  by_cases hn : l ≤ n
  · rw [if_pos hn, coeff_mk]
    rcases hn.eq_or_lt with e|e
    · subst n
      simp [hl.ne']
    · have he : l ∣ n-l ↔ l ∣ n := Nat.dvd_sub_iff_left hn dvd_rfl
      simp [he, e.ne', (Nat.sub_pos_of_lt e).ne', (hl.trans e).ne']
  · have he : ¬ (l ∣ n ∧ n ≠ 0) := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1)
    simp [he, hn, (Nat.lt_of_not_ge hn).ne]

omit [CharP R 2] in
private lemma prod_deriv {ι : Type} (I : Finset ι) (g u : ι → R⟦X⟧)
    (h : ∀ i ∈ I, g i * u i = X * derivative R (u i)) :
    (∑ i ∈ I, g i) * (∏ i ∈ I, u i) = X * derivative R (∏ i ∈ I, u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [sum_insert ha, prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hi := ih fun i hi => h i (mem_insert_of_mem hi)
    linear_combination (∏ i ∈ I, u i) * h a (mem_insert_self a I) + u a * hi

private theorem divisor_sieve {D : ℕ} (hD : 1 < D) (hs : Squarefree D) (l : ℕ) :
    (∑ d ∈ D.divisors, if d ∣ l then (1 : R) else 0) = (jacobiSym (l : ℤ) D : R) := by
  have hD0 : D ≠ 0 := by omega
  have hg : Nat.gcd l D ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right l (by omega))
  have he : D.divisors.filter (fun d => d ∣ l) = (Nat.gcd l D).divisors := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hD0, hg, and_comm]
  rw [← sum_filter, he, jacobi_mod hD]
  have hmu : ∑ d ∈ (Nat.gcd l D).divisors, (1 : R) =
      ((moebius : ArithmeticFunction R) * (zeta : ArithmeticFunction R)) (Nat.gcd l D) := by
    rw [coe_mul_zeta_apply]
    refine sum_congr rfl fun d hd => ?_
    have hsf := hs.squarefree_of_dvd ((Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_right _ _))
    rw [intCoe_apply, moebius_apply_of_squarefree hsf, Int.cast_pow, Int.cast_neg, Int.cast_one,
      CharTwo.neg_eq, one_pow]
  rw [hmu, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private noncomputable def logs (R : Type) [Field R] (D N : ℕ) : R⟦X⟧ :=
  ∑ m ∈ Icc 1 N, C (exponent D m : R) * ∑ d ∈ D.divisors, geom R (m*d)

omit [CharP R 2] in
private lemma power_deriv (u g : R⟦X⟧) (e : ℕ) (hg : g*u = X * derivative R u) :
    (C (e : R) * g) * u^e = X * derivative R (u^e) := by
  cases e with
  | zero => simp
  | succ e =>
    rw [derivative_pow, Nat.succ_sub_one, map_natCast, pow_succ]
    linear_combination ((e+1 : ℕ) : R⟦X⟧) * u^e * hg

private lemma twist_deriv (D N : ℕ) :
    logs R D N * twist R D N = X * derivative R (twist R D N) := by
  refine prod_deriv _ _ _ fun m hm => power_deriv _ _ _ ?_
  refine prod_deriv _ _ _ fun d hd => geom_deriv ?_
  exact Nat.mul_pos (mem_Icc.mp hm).1 (Nat.pos_of_mem_divisors hd)

private lemma odd_divisor {D : ℕ} (h23 : D % 24 = 23) {d : ℕ} (hd : d ∈ D.divisors) :
    (d : R) = 1 := by
  have h : ¬ 2 ∣ d := fun h => (show ¬ 2 ∣ D by omega) (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [CharTwo.natCast_eq_mod, show d % 2 = 1 by omega, Nat.cast_one]

private lemma block_coeff {D n m : ℕ} (hD : 1 < D) (hs : Squarefree D) (h23 : D % 24 = 23)
    (hm : m ∈ n.divisors) :
    coeff n (∑ d ∈ D.divisors, geom R (m*d)) = (m : R) * jacobiSym ((n/m : ℕ) : ℤ) D := by
  obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hm
  rw [map_sum, ← divisor_sieve hD hs, mul_sum]
  refine sum_congr rfl fun d he => ?_
  simp only [geom, coeff_mk, hn, ne_eq, not_false_eq_true, and_true, Nat.cast_mul,
    odd_divisor h23 he, mul_one, Nat.dvd_div_iff_mul_dvd hd, mul_ite, mul_zero]

private lemma exponent_cast (D m : ℕ) (hc : ¬3 ∣ m) :
    (exponent D m : R) = coeff (D*m^2+1) (expand 24 (by decide) (mock R)) := by
  rw [exponent, if_neg hc, coeff_expand, coeff_expand]
  split_ifs
  · rw [mock_coeff, mock_coeff, ZMod.val_natCast]
    exact (CharTwo.natCast_eq_mod _).symm
  · simp

/-- The finite logarithmic derivative agrees with the mock Lambert series
through the cutoff. This is computed in characteristic two, without a
choice of Gauss sum or a square root of the discriminant. -/
private lemma logs_coeff {D n N : ℕ} (hD : 1 < D) (hs : Squarefree D)
    (h23 : D % 24 = 23) (hn : n ≤ N) :
    coeff n (logs R D N) = coeff n (fourier R D) := by
  rw [logs, map_sum, fourier, coeff_mk]
  have hsub : n.divisors ⊆ Icc 1 N := by
    intro m hm
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hm).2) (Nat.dvd_of_mem_divisors hm)).trans hn⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun m hm => ?_
    rw [coeff_C_mul, block_coeff hD hs h23 hm, mul_comm]
    split_ifs with hc
    · simp [exponent, hc]
    · rw [exponent_cast D m hc]
  · intro m _ hmn
    rw [coeff_C_mul, map_sum]
    have he : ∀ d, ¬ (m*d ∣ n ∧ n ≠ 0) :=
      fun d h => hmn (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right m d) h.1,h.2⟩)
    simp only [geom, coeff_mk, if_neg (he _), sum_const_zero, mul_zero]

/-- Squares disappear under the Euler derivation, also in each truncation. -/
private lemma square_descent {N : ℕ} {L B U G : R⟦X⟧}
    (hb : L*B = X * derivative R B)
    (hg : IsUnit G) (he : X^(N+1) ∣ B - U * G^2) :
    X^(N+1) ∣ L*U - X * derivative R U := by
  have hd : X^(N+1) ∣ X * derivative R (B - U * G^2) := by
    rw [X_pow_dvd_iff] at he ⊢
    intro j hj
    cases j with
    | zero => exact coeff_zero_X_mul _
    | succ j => rw [coeff_succ_X_mul, coeff_derivative, he _ hj, zero_mul]
  have hz : derivative R (G^2) = 0 := by
    rw [derivative_pow, ← map_natCast (C : R →+* R⟦X⟧), CharP.cast_eq_zero R 2,
      _root_.map_zero, zero_mul, zero_mul]
  have h := dvd_sub hd (dvd_mul_of_dvd_right he L)
  rw [map_sub, Derivation.leibniz, hz, smul_zero, zero_add, smul_eq_mul, mul_sub X, ← hb] at h
  apply (hg.pow 2).dvd_mul_right.mp
  convert h using 1
  ring

private theorem from_twist {D : ℕ} (hD : 1 < D) (hs : Squarefree D) (h23 : D % 24 = 23)
    {U : R⟦X⟧}
    (ht : ∀ N : ℕ, ∃ G : R⟦X⟧, IsUnit G ∧ X^(N+1) ∣ twist R D N - U * G^2) :
    fourier R D * U = X * derivative R U := by
  ext n
  obtain ⟨G,hg,he⟩ := ht n
  have hd := square_descent (twist_deriv D n) hg he
  have hf : X^(n+1) ∣ fourier R D - logs R D n := by
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    rw [map_sub, logs_coeff hD hs h23 (Nat.lt_succ_iff.mp hj), sub_self]
  have hh := dvd_add (dvd_mul_of_dvd_left hf U) hd
  rw [sub_mul, sub_add_sub_cancel] at hh
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp hh n (by omega))

end Twist

/-- The degree argument already gives a cutoff of four times the class number. -/
theorem four_class_bound : H1 → H2 → H3 →
    ∀ (D : ℕ) (hD : 1 < D), Squarefree D → D % 24 = 23 →
    haveI : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) :=
      ⟨Polynomial.irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩
    ∃ m : ℕ, m.Coprime 6 ∧
      m ≤ 4 * classNumber (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) ∧
      Odd (Nat.partitionNumber ((D*m^2+1)/24)) := by
  intro hB hCM hJ D hD hs hm
  let K := AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))
  let : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (D : ℚ))) :=
    ⟨Polynomial.irreducible_X_sq_add_C_of_pos (Nat.cast_pos.2 (by omega))⟩
  obtain ⟨J, hJval⟩ := hCM D hD hs hm
  have hc : ∀ s ∈ points D, ∃ i, singular D (J i) ∧ (J i : ℂ)*s^3 = (s+27)*(s+243)^3 := by
    rintro s ⟨a,b,c,ha,hd,_,_,w,rfl,rfl⟩
    let z : UpperHalfPlane := ⟨_, cm_im hD ha b⟩
    obtain ⟨i, hi, hj⟩ := hJval a b c ha hd z rfl
    exact ⟨i, ⟨a,b,c,ha,hd,z,rfl,hi⟩, hj⟩
  obtain ⟨S,hS,hne,hcard,hj⟩ := collect (points D) (points_nonempty hm) J hc
  change S.card ≤ classNumber K * 4 at hcard
  obtain ⟨ρ, htw⟩ := hB D hD hs hm S hS
  obtain ⟨h0, hi⟩ := hJ D hD hs hm ρ
  have hdiff := from_twist (U := ∏ s ∈ S, (1 - C (ρ s) * parameter k)) hD hs hm htw
  obtain ⟨hu, hinj⟩ := specialize (D := D) S ρ hj h0 hi
  have hb := pole_bound S ρ hne hu hinj (fourier k D) (parameter k)
    (by simp [parameter]) (parameter_linear k) hdiff
  obtain ⟨m, hc, hle, ho⟩ := first_term hD hm hb
  exact ⟨m, hc, hle.trans (show S.card ≤ 4 * classNumber K by omega), ho⟩

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_zheng_odd_R1_H1_R1.H1 := by
  intro hB hCM hJ D hD hs hm
  obtain ⟨m, hc, hle, ho⟩ := four_class_bound hB hCM hJ D hD hs hm
  exact ⟨m, hc, by omega, ho⟩

end OMA.R_PartitionParity_zheng_odd_R1_H1_R1_H1_R1
