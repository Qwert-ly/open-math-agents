import OMAReductions.R_arxiv_2406_01778_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-!
# Torsion coordinates and directional profiles

Based on Zikang Deng, arXiv:2609.13221. The four open inputs concern the
classical Poisson problem, Airy stress on supporting lines, regularity and
flux of convex levels, and a purely geometric inner collar estimate.

The lower argument uses a strict differential comparison on each support
flank and a compact-test Riccati comparison. The upper argument compares a
primitive directly with a cosine in the cubic-root level coordinate. Thus
neither an eigenfunction nor a second-moment inequality is required.
All energy comparisons below use the two coordinate derivatives, even
though the ambient norm on Plane is the supremum norm.
-/

namespace OMA.R_arxiv_2406_01778_R1_H1_R1

open OMA.S_arxiv_2406_01778
open OMA.R_arxiv_2406_01778_R1
open MeasureTheory Set Real Filter
open scoped ContDiff Topology

-- Classical Poisson solvability only. No assumption on boundary derivatives,
-- on the variational extrema, or on attainment in the test space.
def H1 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω → ∃ u : Plane → ℝ,
    Continuous u ∧ (∀ x ∉ Ω, u x = 0) ∧ (∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) ∧
    ∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1

-- Airy stress traces. L and Z are the normal components of position and
-- negative Airy gradient relative to the pole. The two integral identities
-- are the flux formulae for divergences 2 and 4u. On a support flank,
-- q is the normalized square root of the fiber maximum, p its derivative.
def H2 : Prop :=
  ∀ (Ω : Set Plane) (u : Plane → ℝ) (M : ℝ), IsConvexDomain Ω →
    Continuous u → (∀ x, 0 < u x ↔ x ∈ Ω) → (∀ x ∉ Ω, u x = 0) →
    (∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) → (∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1) →
    (∀ x, u x ≤ M) → (∃ x ∈ Ω, u x = M) →
    ∃ (μ : Measure Plane) (L Z : Plane → ℝ), Integrable L μ ∧ Integrable Z μ ∧
      (∫ x, L x ∂μ) = 2 * (volume Ω).toReal ∧
      (∫ x, Z x ∂μ) = 4 * (∫ x in Ω, u x) ∧
      ∀ᵐ x ∂μ, 0 < L x ∧ ∃ q p z : ℝ → ℝ,
        (x ∈ frontier Ω ∧ ∃ n : Plane, (∑ i, n i ^ 2) = 1 ∧
          (∀ y ∈ Ω, 0 < ∑ i, n i * (y i - x i)) ∧
          ∀ a ∈ Ioo 0 (L x), IsGreatest
            (u '' {y ∈ Ω | (∑ i, n i * (y i - x i)) = a}) (M * q a ^ 2)) ∧
        ContinuousOn q (Icc 0 (L x)) ∧ ContinuousOn z (Icc 0 (L x)) ∧
        ContinuousOn p (Ioc 0 (L x)) ∧
        q 0 = 0 ∧ q (L x) = 1 ∧ p (L x) = 0 ∧ z (L x) - z 0 = Z x ∧
        ∀ a ∈ Ioo 0 (L x),
          HasDerivAt q (p a) a ∧
          (∃ b < 0, -1 < 2 * M * (p a ^ 2 + q a * b) ∧ HasDerivAt p b a) ∧
          HasDerivAt z (2 * M * q a ^ 2 - 4 * M ^ 2 * q a ^ 2 * p a ^ 2) a

-- Regularity and flux on interior levels. Euclidean length is taken after
-- the change of norm because Plane itself carries the supremum norm.
def H3 : Prop :=
  ∀ (Ω : Set Plane) (u : Plane → ℝ) (M : ℝ), IsConvexDomain Ω →
    Continuous u → (∀ x, 0 < u x ↔ x ∈ Ω) → (∀ x ∉ Ω, u x = 0) →
    (∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) → (∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1) →
    (∀ x, u x ≤ M) → (∃ x ∈ Ω, u x = M) →
    let S := fun t : ℝ => ((volume.restrict Ω) {x | t < u x}).toReal
    Continuous S ∧ ∀ t ∈ Ioo 0 M,
      let D := {x | t < u x}
      let P := (Measure.hausdorffMeasure 1 ((fun x : Plane =>
        (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))) '' frontier D)).toReal
      Convex ℝ D ∧ (∀ x ∈ frontier D, fderiv ℝ u x ≠ 0) ∧
      DifferentiableAt ℝ S t ∧ P ^ 2 ≤ S t * (-deriv S t)

-- Only the area of the inner collar remains as geometric input. Its width
-- is measured in the Euclidean metric, as is the boundary length.
def H4 : Prop :=
  ∀ D : Set Plane, IsConvexDomain D →
    (∃ w : Plane → ℝ, D = {x | 0 < w x} ∧
      ∀ x ∈ frontier D, ContDiffAt ℝ ∞ w x ∧ fderiv ℝ w x ≠ 0) →
    let U := (WithLp.toLp 2 '' D : Set (EuclideanSpace ℝ (Fin 2)))
    let P := (Measure.hausdorffMeasure 1 ((fun x : Plane =>
        (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))) '' frontier D)).toReal
    0 < P ∧ ∀ t ∈ Ioo 0 ((volume D).toReal / P),
      (volume {x | x ∈ D ∧ Metric.infDist (WithLp.toLp 2 x) Uᶜ < t}).toReal < P * t

-- Fubini for signed continuous densities. No regularity of the level curves is needed.
lemma layer {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {u : E → ℝ} (hu : Measurable u) {M : ℝ} (hm : 0 < M)
    (hb : ∀ᵐ x ∂μ, u x ∈ Icc 0 M) {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ x, (∫ t in (0:ℝ)..u x, h t) ∂μ) = ∫ t in (0:ℝ)..M, (μ {x | t < u x}).toReal * h t := by
  let f : E → ℝ → ℝ := fun x t => if t < u x then h t else 0
  have hi : Integrable h (volume.restrict (Ioc 0 M)) := hh.integrableOn_Ioc
  have hf : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc 0 M))) := by
    have hs : MeasurableSet {p : E × ℝ | p.2 < u p.1} :=
      measurableSet_lt measurable_snd (hu.comp measurable_fst)
    have he : Function.uncurry f = {p : E × ℝ | p.2 < u p.1}.indicator (fun p => h p.2) := by
      ext p
      simp [Function.uncurry, f, Set.indicator]
    rw [he]
    exact (hi.comp_snd μ).indicator hs
  rw [intervalIntegral.integral_of_le hm.le]
  refine Eq.trans ?_ ((integral_integral_swap hf).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hb] with x hx
    have he : f x = (Iio (u x)).indicator h := by
      ext t
      simp [f, Set.indicator]
    have hs : Iio (u x) ∩ Ioc 0 M = Ioo 0 (u x) := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.le.trans hx.2⟩⟩
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo, he,
      integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs]
  · apply integral_congr_ae
    filter_upwards with t
    have he : (fun x => f x t) = {x | t < u x}.indicator (fun _ => h t) := by
      ext x
      simp [f, Set.indicator]
    rw [he, integral_indicator_const _ (measurableSet_lt measurable_const hu)]
    rfl

lemma dct_interval {M : ℝ} (hm : 0 ≤ M) {g : ℕ → ℝ → ℝ} {h b : ℝ → ℝ}
    (hg : ∀ n, Continuous (g n)) (hb : Continuous b)
    (hbound : ∀ n, ∀ t ∈ Ioc 0 M, ‖g n t‖ ≤ b t)
    (hlim : ∀ t ∈ Ioc 0 M, Tendsto (fun n => g n t) atTop (𝓝 (h t))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..M, g n t) atTop (𝓝 (∫ t in (0:ℝ)..M, h t)) := by
  simp only [intervalIntegral.integral_of_le hm]
  exact tendsto_integral_of_dominated_convergence b (fun n => (hg n).aestronglyMeasurable)
    hb.integrableOn_Ioc (fun n => (ae_restrict_mem measurableSet_Ioc).mono (hbound n))
    ((ae_restrict_mem measurableSet_Ioc).mono hlim)

lemma smooth_trials {h : ℝ → ℝ} (hh : Continuous h) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n, ∃ d : ℝ, 0 < d ∧ ∀ x ≤ d, g n x = 0) ∧
      (∀ n t, ‖g n t‖ ≤ ‖h t‖ + 1) ∧
      (∀ t, 0 < t → Tendsto (fun n => g n t) atTop (𝓝 (h t))) := by
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hz : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f hf using fun n => hh.exists_contDiff_approx ⊤
    (continuous_const (y := δ n)) (fun _ => hp n)
  let g := fun n t => Real.smoothTransition (t / δ n - 1) * f n t
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_fun_id.div_const (δ n)).sub contDiff_const)).mul (hf n).1
  · intro n
    refine ⟨δ n, hp n, fun x hx => ?_⟩
    have hx' : x / δ n - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one (hp n)).mpr hx)
    simp [g, Real.smoothTransition.zero_of_nonpos hx']
  · intro n t
    have hd : δ n ≤ 1 := (div_le_one (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr
      (by simp)
    have hft := ((hf n).2.1 t).le.trans hd
    unfold g
    rw [norm_mul, Real.norm_eq_abs (Real.smoothTransition _),
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
      (norm_le_norm_add_const_of_dist_le hft)
  · intro t ht
    have hft : Tendsto (fun n => f n t) atTop (𝓝 (h t)) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
        (fun n => ((hf n).2.1 t).le) hz
    apply hft.congr'
    filter_upwards [hz.eventually (gt_mem_nhds (half_pos ht))] with n hn
    have ht' : 1 ≤ t / δ n - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (hp n)]
      linarith
    simp [g, Real.smoothTransition.one_of_one_le ht']

lemma weighted_limits {M : ℝ} (hm : 0 < M) {S : ℝ → ℝ} (hs : Continuous S)
    {g : ℕ → ℝ → ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hg : ∀ n, Continuous (g n)) (hb : ∀ n t, ‖g n t‖ ≤ ‖h t‖ + 1)
    (ht : ∀ t, 0 < t → Tendsto (fun n => g n t) atTop (𝓝 (h t))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..M, S t * g n t) atTop (𝓝 (∫ t in (0:ℝ)..M, S t * h t)) ∧
    Tendsto (fun n => ∫ t in (0:ℝ)..M, S t * (g n t)^2) atTop
      (𝓝 (∫ t in (0:ℝ)..M, S t * (h t)^2)) := by
  have hb' : Continuous fun t => ‖h t‖ + 1 := hh.norm.add continuous_const
  constructor
  · apply dct_interval hm.le (fun n => hs.mul (hg n)) (hs.norm.mul hb')
    · intro n t _
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (hb n t) (norm_nonneg _)
    · exact fun t htm => tendsto_const_nhds.mul (ht t htm.1)
  · apply dct_interval hm.le (fun n => hs.mul ((hg n).pow 2)) (hs.norm.mul (hb'.pow 2))
    · intro n t _
      simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb n t) 2) (norm_nonneg _)
    · exact fun t htm => tendsto_const_nhds.mul ((ht t htm.1).pow 2)

lemma extend_ray {M l : ℝ} (hm : 0 < M) {S : ℝ → ℝ} (hs : Continuous S)
    (hr : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∃ d : ℝ, 0 < d ∧ ∀ x ≤ d, h x = 0) →
      l * (∫ t in (0:ℝ)..M, S t * (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ≤
        ∫ t in (0:ℝ)..M, S t * (h t)^2) :
    ∀ h : ℝ → ℝ, Continuous h →
      l * (∫ t in (0:ℝ)..M, S t * (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ≤
        ∫ t in (0:ℝ)..M, S t * (h t)^2 := by
  intro h hh
  obtain ⟨g, hd, hz, hb, ht⟩ := smooth_trials hh
  have hg : ∀ n, Continuous (g n) := fun n => (hd n).continuous
  let b := fun t => ‖h t‖ + 1
  let A := fun (f : ℝ → ℝ) t => ∫ s in (0:ℝ)..t, f s
  have bc : Continuous b := hh.norm.add continuous_const
  have ac (f : ℝ → ℝ) (hf : Continuous f) : Continuous (A f) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable _ _) 0
  have hA (t : ℝ) (ht' : 0 < t) : Tendsto (fun n => A (g n) t) atTop (𝓝 (A h t)) :=
    dct_interval ht'.le hg bc (fun n s _ => hb n s) (fun s hst => ht s hst.1)
  have hbA (n : ℕ) (t : ℝ) (ht' : 0 < t) : ‖A (g n) t‖ ≤ A b t :=
    intervalIntegral.norm_integral_le_of_norm_le ht'.le
      (Eventually.of_forall fun s _ => hb n s) (bc.intervalIntegrable _ _)
  refine le_of_tendsto_of_tendsto' (Tendsto.const_mul l ?_)
    (weighted_limits hm hs hh hg hb ht).2 (fun n => hr (g n) (hd n) (hz n))
  apply dct_interval hm.le (fun n =>
    hs.mul ((continuous_const.mul (ac _ (hg n))).mul (hg n)))
    (hs.norm.mul (((continuous_const (y := ‖(2:ℝ)‖)).mul (ac b bc)).mul bc))
  · intro n t htm
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (hbA n t htm.1) (norm_nonneg (2 : ℝ)))
        (hb n t) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
          ((norm_nonneg _).trans (hbA n t htm.1)))) (norm_nonneg _)
  · exact fun t htm => tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (hA t htm.1)).mul (ht t htm.1))

-- A second derivative test along affine lines, also at noncritical
-- points of the ambient function.
lemma scalar_second_nonneg {g p : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (p t) t)
    (hp : HasDerivAt p a 0) (hm : ∀ᶠ t in 𝓝 (0:ℝ), g 0 ≤ g t) : 0 ≤ a := by
  have h0 : p 0 = 0 := hd.self_of_nhds.deriv.symm.trans
    (show IsLocalMin g 0 from hm).deriv_eq_zero
  by_contra! ha
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), p t < 0 ∧ HasDerivAt g (p t) t ∧ g 0 ≤ g t := by
    filter_upwards [hp.tendsto_slope_zero_right.eventually (gt_mem_nhds ha),
      self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds,
      hm.filter_mono nhdsWithin_le_nhds] with t ht ht0 hdt hmt
    refine ⟨?_, hdt, hmt⟩
    have hpos : 0 < t := ht0
    change t⁻¹ • (p (0 + t) - p 0) < 0 at ht
    rw [zero_add, h0, sub_zero, smul_eq_mul] at ht
    exact neg_of_mul_neg_right ht (by positivity)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  have hanti : StrictAntiOn g (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro t ht
      rcases ht.1.eq_or_lt with h | h
      · subst t
        exact hd.self_of_nhds.continuousAt.continuousWithinAt
      · exact (hsub ⟨h, ht.2⟩).2.1.continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨h1, h2, _⟩ := hsub (Ioo_subset_Ioc_self ht)
    rw [h2.deriv]
    exact h1
  exact (not_lt_of_ge (hsub ⟨hb, le_rfl⟩).2.2)
    (hanti (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb)

lemma line_derivs {u : Plane → ℝ} {x : Plane} (hd : ContDiffAt ℝ ∞ u x) (w : Plane) :
    let g := fun t : ℝ => u (x + t • w)
    let p := fun t : ℝ => fderiv ℝ u (x + t • w) w
    (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (p t) t) ∧
      HasDerivAt p (fderiv ℝ (fun y => fderiv ℝ u y w) x w) 0 := by
  intro g p
  let l := fun t : ℝ => x + t • w
  have hl (t : ℝ) : HasDerivAt l w t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const w).const_add x
  have hl0 : l 0 = x := by simp [l]
  have hlim : Tendsto l (𝓝 (0:ℝ)) (𝓝 x) := hl0 ▸ (hl 0).continuousAt.tendsto
  constructor
  · filter_upwards [hlim.eventually ((hd.of_le (by decide : (1:ℕ∞ω) ≤ ∞)).eventually
      (by decide))] with t ht
    exact (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)
  · have hp : ContDiffAt ℝ 1 (fun y => fderiv ℝ u y w) (l 0) := by
      rw [hl0]
      exact (hd.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
    have d := (hp.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hl 0)
    rw [hl0] at d
    exact d

lemma line_second_nonneg {u : Plane → ℝ} {x : Plane} (hd : ContDiffAt ℝ ∞ u x)
    (w : Plane) (hmin : ∀ᶠ t : ℝ in 𝓝 0, u x ≤ u (x + t • w)) :
    0 ≤ fderiv ℝ (fun y => fderiv ℝ u y w) x w := by
  obtain ⟨hg, hp⟩ := line_derivs hd w
  apply scalar_second_nonneg hg hp
  simpa using hmin

lemma line_second_nonpos {u : Plane → ℝ} {x : Plane} (hd : ContDiffAt ℝ ∞ u x)
    (w : Plane) (hmax : ∀ᶠ t : ℝ in 𝓝 0, u (x + t • w) ≤ u x) :
    fderiv ℝ (fun y => fderiv ℝ u y w) x w ≤ 0 := by
  obtain ⟨hg, hp⟩ := line_derivs hd w
  apply neg_nonneg.mp
  refine scalar_second_nonneg (hg.mono fun t ht => ht.neg) hp.neg ?_
  simpa using hmax

lemma poisson_positive {Ω : Set Plane} {u : Plane → ℝ}
    (hΩ : IsConvexDomain Ω) (hc : Continuous u) (hz : ∀ x ∉ Ω, u x = 0)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hpde : ∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ
      (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x (Pi.single i (1 : ℝ))) = -1) :
    (∀ x, 0 < u x ↔ x ∈ Ω) ∧ ∃ M : ℝ, (∀ x, u x ≤ M) ∧ (∃ x ∈ Ω, u x = M) := by
  have hno (x : Plane) (hx : x ∈ Ω) (hmin : IsMinOn u (closure Ω) x) : False := by
    have hess (w : Plane) : 0 ≤ fderiv ℝ (fun y => fderiv ℝ u y w) x w := by
      apply line_second_nonneg (hd x hx)
      have hlim : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + t • w) by fun_prop).continuousAt
          (x := 0) |>.tendsto
      filter_upwards [hlim (hΩ.1.mem_nhds hx)] with t ht
      exact hmin (subset_closure ht)
    have h := hpde x hx
    rw [Fin.sum_univ_two] at h
    exact (not_lt_of_ge (add_nonneg (hess _) (hess _))) (h.trans_lt (by norm_num))
  have hk : IsCompact (closure Ω) := hΩ.2.2.1.isCompact_closure
  obtain ⟨a, _, ha⟩ := hk.exists_isMinOn hΩ.2.1.closure hc.continuousOn
  have haz := hz a (fun ha' => hno a ha' ha)
  have hp (x : Plane) : 0 < u x ↔ x ∈ Ω := by
    constructor
    · intro h
      by_contra hx
      exact h.ne' (hz x hx)
    · intro hx
      by_contra! h
      exact hno x hx fun y hy => h.trans (haz.symm.le.trans (ha hy))
  obtain ⟨b, _, hb⟩ := hk.exists_isMaxOn hΩ.2.1.closure hc.continuousOn
  obtain ⟨x, hx⟩ := hΩ.2.1
  have hbp : 0 < u b := ((hp x).mpr hx).trans_le (hb (subset_closure hx))
  refine ⟨hp, u b, ?_, b, (hp b).mp hbp, rfl⟩
  intro y
  by_cases hy : y ∈ Ω
  · exact hb (subset_closure hy)
  · exact (hz y hy).trans_le hbp.le

-- Integration by parts only differentiates the torsion gradient on the
-- support of the test. No boundary traces enter the weak formulation.
set_option maxHeartbeats 700000 in
lemma poisson_weak {Ω : Set Plane} {u : Plane → ℝ}
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hpde : ∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ
      (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x (Pi.single i (1 : ℝ))) = -1) :
    ∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x := by
  intro v hv hk hs
  let e := fun i : Fin 2 => (Pi.single i (1 : ℝ) : Plane)
  let f := fun (i : Fin 2) (x : Plane) => fderiv ℝ u x (e i)
  have hf (i : Fin 2) (x : Plane) (hx : x ∈ tsupport v) : ContDiffAt ℝ 1 (f i) x :=
    ((hd x (hs hx)).fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have hz (x : Plane) (hx : x ∉ tsupport v) : v x = 0 ∧ fderiv ℝ v x = 0 := by
    have he : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    exact ⟨he.eq_of_nhds, by simpa using he.fderiv_eq⟩
  have prodInt {a b : Plane → ℝ} (ha : ∀ x ∈ tsupport v, ContinuousAt a x)
      (hb : Continuous b) (hbz : ∀ x ∉ tsupport v, b x = 0) :
      Integrable (fun x => a x * b x) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.of_support_subset_isCompact hk ?_)
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport v
      · exact (ha x hx).mul hb.continuousAt
      · apply (show ContinuousAt (fun _ : Plane => (0 : ℝ)) x from continuousAt_const).congr
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hx] with y hy
        simp [hbz y hy]
    · intro x hx
      by_contra h
      exact hx (by simp [hbz x h])
  have hleft (i : Fin 2) :
      Integrable (fun x => f i x * fderiv ℝ v x (e i)) volume :=
    prodInt (fun x hx => (hf i x hx).continuousAt)
      ((hv.continuous_fderiv (by decide)).clm_apply continuous_const)
      (fun x hx => by simp [(hz x hx).2])
  have hright (i : Fin 2) :
      Integrable (fun x => fderiv ℝ (f i) x (e i) * v x) volume :=
    prodInt (fun x hx => ((hf i x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
      hv.continuous (fun x hx => (hz x hx).1)
  have hibp (i : Fin 2) : (∫ x, f i x * fderiv ℝ v x (e i)) =
      -(∫ x, fderiv ℝ (f i) x (e i) * v x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i)
      (prodInt (fun x hx => (hf i x hx).continuousAt) hv.continuous
        (fun x hx => (hz x hx).1))
      (fun x hx => (hf i x hx).differentiableAt one_ne_zero)
      (fun x _ => hv.differentiable (by decide) x)
  change (∫ x in Ω, ∑ i, f i x * fderiv ℝ v x (e i)) = ∫ x in Ω, v x
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [(hz x (mt (@hs x) hx)).2]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => (hz x (mt (@hs x) hx)).1),
      integral_finsetSum _ (fun i _ => hleft i)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hright i), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ Ω
  · have h : (∑ i, fderiv ℝ (f i) x (e i)) = -1 := hpde x hx
    simp [h]
  · simp [(hz x (mt (@hs x) hx)).1]

lemma tangent_rise {u : Plane → ℝ} {x v : Plane} (hd : ContDiffAt ℝ ∞ u x)
    (hz : fderiv ℝ u x v = 0) (h2 : 0 < fderiv ℝ (fderiv ℝ u) x v v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, u x < u (x + t • v) := by
  let p := fun t : ℝ => x + t • v
  let f := u ∘ p
  let g := fun t => fderiv ℝ u (p t) v
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id t).smul_const v).const_add x
  have p0 : p 0 = x := by simp [p]
  have hg0 : g 0 = 0 := by simp [g, p0, hz]
  have hd' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hd.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hg : HasDerivAt g (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
    have hD := hd'.hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ))
    rw [← p0] at hD
    simpa [p0, Function.comp_def, g] using hD.comp_hasDerivAt 0 (hp 0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.eventually
      (eventually_gt_nhds h2)), self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    rw [slope_def_field, hg0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht').mp ht
  have h1 : ContDiffAt ℝ 1 u x := hd.of_le (by decide)
  have hder : ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt f (g t) t := by
    have hc : Tendsto p (𝓝[>] 0) (𝓝 x) := p0 ▸ (hp 0).continuousAt.continuousWithinAt
    filter_upwards [hc.eventually (h1.eventually (by decide))] with t ht
    exact (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (hp t)
  obtain ⟨d, hd0, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hpos.and hder)
  filter_upwards [Ioo_mem_nhdsGT hd0] with t ht
  have hcont : ContinuousOn f (Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs'
    · exact (hd.continuousAt.comp_of_eq (hp 0).continuousAt p0).continuousWithinAt
    · exact (hsub ⟨hs', hs.2.trans_lt ht.2⟩).2.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope f g ht.1 hcont
    (fun s hs => (hsub ⟨hs.1, hs.2.trans ht.2⟩).2)
  have hrp : 0 < g r := (hsub ⟨hr.1, hr.2.trans ht.2⟩).1
  rw [hr', sub_zero, div_pos_iff_of_pos_right ht.1, sub_pos] at hrp
  simpa [f, p] using hrp

lemma tangent {Ω : Set Plane} {u : Plane → ℝ} {M : ℝ}
    (hp : ∀ x, 0 < u x ↔ x ∈ Ω) (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hb : ∀ x, u x ≤ M) (hconv : ∀ t ∈ Ioo 0 M, Convex ℝ {x | t < u x}) :
    ∀ x ∈ Ω, ∀ v : Plane, v ≠ 0 → fderiv ℝ u x v = 0 →
      (∑ i : Fin 2, v i * fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x v) ≤ 0 := by
  intro x hx v _ hz
  have hd' : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hd x hx).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hq (w : Plane) : fderiv ℝ (fun y => fderiv ℝ u y w) x v =
      fderiv ℝ (fderiv ℝ u) x v w := by
    rw [fderiv_clm_apply hd' (differentiableAt_const w)]
    simp
  have hv : v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) = v := by
    ext i
    fin_cases i <;> simp
  have he := congrArg (fderiv ℝ (fderiv ℝ u) x v) hv
  simp only [map_add, map_smul, smul_eq_mul] at he
  rw [Fin.sum_univ_two, hq, hq, he]
  by_contra! h2
  have hplus := tangent_rise (hd x hx) hz h2
  have hminus := tangent_rise (v := -v) (hd x hx) (by simp [hz]) (by simpa using h2)
  obtain ⟨t, ht, ht'⟩ := (hplus.and hminus).exists
  have h := hconv (u x) ⟨(hp x).mpr hx, ht.trans_le (hb _)⟩
  have hmid := h (show x + t • v ∈ {z | u x < u z} from ht)
    (show x + t • -v ∈ {z | u x < u z} from ht') (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • (x + t • v) + (1 / 2 : ℝ) • (x + t • -v) = x := by module
  rw [heq] at hmid
  exact lt_irrefl (u x) hmid

-- Cubic-root level coordinate. The strict flux inequality forces S / y
-- to decrease, so the strip comparison is strict at every interior level.
set_option maxHeartbeats 1000000 in
lemma level_coordinate {M : ℝ} (hm : 0 < M) {S : ℝ → ℝ} (hs : Continuous S)
    (h0 : 0 < S 0) (hpos : ∀ t ∈ Ioo 0 M, 0 < S t)
    (hd : ∀ t ∈ Ioo 0 M, DifferentiableAt ℝ S t ∧
      S t ^ 2 < 3 * (∫ x in t..M, S x) * (-deriv S t)) :
    let T := ∫ x in (0:ℝ)..M, S x
    0 < T ∧ ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = 1 ∧ y M = 0 ∧
      (∀ t ∈ Ioo 0 M, 0 < S t ∧ 0 < y t ∧ y t < 1 ∧ S t < S 0 * y t) ∧
      ∀ t ∈ Ioo 0 M, HasDerivAt y (-(S t) / (3*T*(y t)^2)) t := by
  intro T
  let I : ℝ → ℝ := fun t => ∫ x in t..M, S x
  have hI (t : ℝ) : HasDerivAt I (-S t) t :=
    intervalIntegral.integral_hasDerivAt_left (hs.intervalIntegrable _ _)
      (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt
  have hIc : Continuous I := continuous_iff_continuousAt.mpr fun t => (hI t).continuousAt
  have hsub : closure (Ioo 0 M) ⊆ {t | 0 ≤ S t} :=
    closure_minimal (fun t htm => (hpos t htm).le) (isClosed_le continuous_const hs)
  rw [closure_Ioo hm.ne] at hsub
  have hIp (t : ℝ) (htm : t ∈ Ico 0 M) : 0 < I t := by
    refine intervalIntegral.integral_pos htm.2 hs.continuousOn
      (fun z hz => hsub ⟨htm.1.trans hz.1.le, hz.2⟩) ⟨t, left_mem_Icc.mpr htm.2.le, ?_⟩
    rcases htm.1.eq_or_lt with h | h
    · rwa [← h]
    · exact hpos t ⟨h, htm.2⟩
  have ht : 0 < T := hIp 0 ⟨le_rfl, hm⟩
  let y : ℝ → ℝ := fun t => (I t / T) ^ ((1:ℝ)/3)
  have hy : Continuous y :=
    (hIc.div_const T).rpow_const (fun _ => Or.inr (by norm_num))
  have hy0 : y 0 = 1 := by
    change (T / T) ^ ((1:ℝ)/3) = 1
    rw [div_self ht.ne', Real.one_rpow]
  have hyM : y M = 0 := by simp [y, I, Real.zero_rpow]
  have hyp (t : ℝ) (htm : t ∈ Ioo 0 M) : 0 < y t :=
    Real.rpow_pos_of_pos (div_pos (hIp t (Ioo_subset_Ico_self htm)) ht) _
  have hcube (t : ℝ) (htm : t ∈ Ioo 0 M) : y t ^ 3 = I t / T := by
    unfold y
    rw [← Real.rpow_mul_natCast (div_pos (hIp t (Ioo_subset_Ico_self htm)) ht).le]
    norm_num
  have hdy (t : ℝ) (htm : t ∈ Ioo 0 M) :
      HasDerivAt y (-(S t) / (3*T*(y t)^2)) t := by
    have hy1 := hyp t htm
    have d := (hI t).div_const T
    have dy : DifferentiableAt ℝ y t := d.differentiableAt.rpow_const
      (Or.inl (div_pos (hIp t (Ioo_subset_Ico_self htm)) ht).ne')
    have e : (fun z => y z ^ 3) =ᶠ[𝓝 t] (fun z => I z / T) := by
      filter_upwards [isOpen_Ioo.mem_nhds htm] with z hz using hcube z hz
    have hq := (dy.hasDerivAt.pow 3).unique (d.congr_of_eventuallyEq e)
    refine dy.hasDerivAt.congr_deriv ?_
    norm_num at hq
    field_simp at hq ⊢
    linarith only [hq]
  refine ⟨ht, y, hy, hy0, hyM, ?_, hdy⟩
  intro t htm
  have hsub' : Ioo 0 t ⊆ Ioo 0 M := Ioo_subset_Ioo le_rfl htm.2.le
  have hyt (z : ℝ) (hz : z ∈ Icc 0 t) : 0 < y z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h, hy0]; exact one_pos
    · exact hyp z ⟨h, hz.2.trans_lt htm.2⟩
  have hylt : StrictAntiOn y (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hy.continuousOn ?_
    intro z hz
    rw [interior_Icc] at hz
    have h1 := hpos z (hsub' hz)
    have h2 := hyp z (hsub' hz)
    rw [(hdy z (hsub' hz)).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h1) (by positivity)
  have hrat : StrictAntiOn (fun z => S z / y z) (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      (hs.continuousOn.div hy.continuousOn fun z hz => (hyt z hz).ne') ?_
    intro z hz
    rw [interior_Icc] at hz
    have hz' := hsub' hz
    have h2 := hyp z hz'
    obtain ⟨hdz, hneg⟩ := hd z hz'
    have hmul : I z = T * y z ^ 3 := by rw [hcube z hz', mul_div_cancel₀ _ ht.ne']
    change S z ^ 2 < 3 * I z * (-deriv S z) at hneg
    rw [hmul] at hneg
    have d := hdz.hasDerivAt.div (hdy z hz') h2.ne'
    erw [d.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos h2)
    field_simp
    linarith only [hneg]
  have hstart := left_mem_Icc.mpr htm.1.le
  have hend := right_mem_Icc.mpr htm.1.le
  refine ⟨hpos t htm, hyp t htm, ?_, ?_⟩
  · simpa [hy0] using hylt hstart hend htm.1
  · apply (div_lt_iff₀ (hyp t htm)).mp
    simpa [hy0] using hrat hstart hend htm.1

-- Direct trigonometric comparison in the original torsion coordinate.
-- The sinc test is continuous even at the maximal level. Comparing its
-- primitive with a cosine avoids any change of variables at that endpoint.
set_option maxHeartbeats 1200000 in
lemma trig_upper {V T M lam : ℝ} (hv : 0 < V) (ht : 0 < T) (hm : 0 < M) (hl : 0 < lam)
    {S y : ℝ → ℝ} (hs : Continuous S) (hy : Continuous y) (h0 : y 0 = 1) (hM : y M = 0)
    (hpos : ∀ t ∈ Ioo 0 M, 0 < S t ∧ 0 < y t ∧ y t < 1 ∧ S t < V * y t)
    (hdy : ∀ t ∈ Ioo 0 M, HasDerivAt y (-(S t) / (3*T*(y t)^2)) t)
    (hr : ∀ h : ℝ → ℝ, Continuous h →
      lam * (∫ t in (0:ℝ)..M, S t * (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ≤
        ∫ t in (0:ℝ)..M, S t * (h t)^2) :
    lam * T / V < Real.pi^2 / 12 := by
  let h : ℝ → ℝ := fun t => (π / 2) * Real.sinc ((π / 2) * y t)
  let H : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, h s
  let C := 6 * T / (V * π)
  have hp := Real.pi_pos
  have hc : Continuous h := continuous_const.mul
    (Real.continuous_sinc.comp (continuous_const.mul hy))
  have hd : ∀ t, HasDerivAt H (h t) t :=
    fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hH : Continuous H := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hh (t : ℝ) (hyt : 0 < y t) : h t = sin ((π / 2) * y t) / y t := by
    unfold h
    rw [Real.sinc_of_ne_zero (by positivity)]
    field_simp
  have hp' (t : ℝ) (htm : t ∈ Ioo 0 M) : 0 < h t := by
    obtain ⟨_, hy1, hy2, _⟩ := hpos t htm
    rw [hh t hy1]
    exact div_pos (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)) hy1
  have hgap : StrictMonoOn (fun t => H t - C * cos ((π / 2) * y t)) (Icc 0 M) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 M) (by fun_prop) ?_
    intro t htm
    rw [interior_Icc] at htm
    obtain ⟨_, hy1, _, hlt⟩ := hpos t htm
    have d := (hd t).sub ((((hdy t htm).const_mul (π / 2)).cos).const_mul C)
    have d' := d.congr_deriv (show _ = h t * (V * y t - S t) / (V * y t) by
      rw [hh t hy1]
      dsimp [C]
      field_simp
      ring)
    erw [d'.deriv]
    exact div_pos (mul_pos (hp' t htm) (sub_pos.mpr hlt)) (mul_pos hv hy1)
  have hgt (t : ℝ) (htm : t ∈ Ioc 0 M) : C * cos ((π / 2) * y t) < H t := by
    have he := hgap (left_mem_Icc.mpr hm.le) (Ioc_subset_Icc_self htm) htm.1
    simpa [H, h0, sub_pos] using he
  let f : ℝ → ℝ := fun t => S t * (2 * (C * cos ((π / 2) * y t)) * h t)
  let g : ℝ → ℝ := fun t => S t * (2 * H t * h t)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hfg (t : ℝ) (htm : t ∈ Ioo 0 M) : f t < g t :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (hgt t (Ioo_subset_Ioc_self htm)) two_pos)
        (hp' t htm)) (hpos t htm).1
  have hstrict : (∫ t in (0:ℝ)..M, f t) < ∫ t in (0:ℝ)..M, g t := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hm
      hf.continuousOn hg.continuousOn
    · have hsub : closure (Ioo 0 M) ⊆ {t | f t ≤ g t} :=
        closure_minimal (fun t htm => (hfg t htm).le) (isClosed_le hf hg)
      rw [closure_Ioo hm.ne] at hsub
      exact fun t ht => hsub (Ioc_subset_Icc_self ht)
    · exact ⟨M/2, ⟨by linarith, by linarith⟩, hfg _ ⟨by linarith, by linarith⟩⟩
  have hnum : (∫ t in (0:ℝ)..M, S t * (h t)^2) = 3*T/2 := by
    let F : ℝ → ℝ := fun t => (3*T/2) * (sin (π * y t) / π - y t)
    have hF : Continuous F := by unfold F; fun_prop
    have hdF (t : ℝ) (htm : t ∈ Ioo 0 M) : HasDerivAt F (S t * (h t)^2) t := by
      have d := hdy t htm
      have hy1 := (hpos t htm).2.1
      refine (((((d.const_mul π).sin).div_const π).sub d).const_mul (3*T/2)).congr_deriv ?_
      rw [hh t hy1, show π * y t = 2 * (π/2 * y t) by ring, Real.cos_two_mul_eq_one_sub]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.le hF.continuousOn hdF
      ((hs.mul (hc.pow 2)).intervalIntegrable _ _)]
    simp [F, h0, hM]
  have hden : (∫ t in (0:ℝ)..M, f t) = 18*T^2/(V*π^2) := by
    let G : ℝ → ℝ := fun t =>
      (C * 3 * T) * (y t * cos (π * y t) / π - sin (π * y t) / π^2)
    have hG : Continuous G := by unfold G; fun_prop
    have hdG (t : ℝ) (htm : t ∈ Ioo 0 M) : HasDerivAt G (f t) t := by
      have d := hdy t htm
      have hy1 := (hpos t htm).2.1
      have dp := d.const_mul π
      refine ((((d.mul dp.cos).div_const π).sub (dp.sin.div_const (π^2))).const_mul
        (C*3*T)).congr_deriv ?_
      unfold f
      rw [hh t hy1, show π * y t = 2 * (π/2 * y t) by ring, Real.sin_two_mul]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hm.le hG.continuousOn hdG
      (hf.intervalIntegrable _ _)]
    simp [G, C, h0, hM]
    field_simp
    ring
  have hr' : lam * (∫ t in (0:ℝ)..M, g t) ≤ ∫ t in (0:ℝ)..M, S t * (h t)^2 := hr h hc
  have hh' := (mul_lt_mul_of_pos_left hstrict hl).trans_le hr'
  rw [hnum, hden] at hh'
  field_simp at hh' ⊢
  linarith

-- Integrating the inner tube estimate gives the sharp quadratic deficit
-- for the distance trial. Its distribution may have jumps.
set_option maxHeartbeats 700000 in
lemma collar {D : Set Plane} (hD : IsConvexDomain D) {L P : ℝ} (hl : 0 < L)
    {d : Plane → ℝ} (hc : Continuous d) (hd : ∀ x, 0 ≤ d x)
    (h : ∀ t ∈ Ioo 0 L, (volume {x | x ∈ D ∧ d x < t}).toReal < P * t) :
    (∫ x in D, (L - min L (d x)) ^ 2) < P * L ^ 3 / 3 := by
  let _ : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (volume_pos_and_lt_top_of_isConvexDomain hD).2.ne
  let u := fun x => L - min L (d x)
  let S := fun t => ((volume.restrict D) {x | t < u x}).toReal
  have hu : Continuous u := by unfold u; fun_prop
  have hb : ∀ᵐ x ∂volume.restrict D, u x ∈ Icc 0 L := by
    filter_upwards with x
    exact ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min hl.le (hd x))⟩
  have hsq (x : ℝ) : (∫ t in (0:ℝ)..x, 2*t) = x ^ 2 := by
    have hd' (t : ℝ) : HasDerivAt (fun z : ℝ => z ^ 2) (2*t) t := by
      exact ((hasDerivAt_id' t).pow 2).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd' t)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _)]
    simp
  have he := layer hu.measurable hl hb (show Continuous (fun t : ℝ => 2*t) by fun_prop)
  simp_rw [hsq] at he
  let g := fun t => P * (L-t) * (2*t)
  have hg : Continuous g := by unfold g; fun_prop
  have hval : (∫ t in (0:ℝ)..L, g t) = P * L ^ 3 / 3 := by
    let F := fun t : ℝ => P * (L * t ^ 2 - 2 * t ^ 3 / 3)
    have hd' (t : ℝ) : HasDerivAt F (g t) t := by
      have d := hasDerivAt_id' t
      refine ((((d.pow 2).const_mul L).sub (((d.pow 3).const_mul 2).div_const 3)).const_mul
        P).congr_deriv ?_
      unfold g
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd' t)
      (hg.intervalIntegrable _ _)]
    unfold F
    ring
  have hS : Antitone S := by
    intro a b hab
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (show {x | b < u x} ⊆ {x | a < u x} from fun x hx => hab.trans_lt hx))
  have hlt (t : ℝ) (ht : t ∈ Ioo 0 L) : S t * (2*t) < g t := by
    have ht' : L - t ∈ Ioo 0 L := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have hset : {x | t < u x} ∩ D = {x | x ∈ D ∧ d x < L - t} := by
      ext x
      change (t < L - min L (d x) ∧ x ∈ D) ↔ x ∈ D ∧ d x < L - t
      rw [lt_sub_comm, min_lt_iff]
      exact ⟨fun h => ⟨h.2, h.1.resolve_left (not_lt_of_ge ht'.2.le)⟩,
        fun h => ⟨Or.inr h.2, h.1⟩⟩
    unfold S g
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hu.measurable), hset]
    exact mul_lt_mul_of_pos_right (h _ ht') (mul_pos two_pos ht.1)
  refine lt_of_eq_of_lt he (lt_of_lt_of_eq ?_ hval)
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hl.le
    (hS.intervalIntegrable.mul_continuousOn (by fun_prop)) (hg.intervalIntegrable _ _)
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hlt t ht).le
  · have hpos : 0 < volume.restrict (Ioc 0 L) (Ioo 0 L) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
      exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hl)
    exact (hpos.trans_le (measure_mono fun t ht => hlt t ht)).ne'

-- The comparison term vanishes at both ends, including a possibly
-- singular boundary endpoint where p need not have a finite limit.
set_option maxHeartbeats 700000 in
lemma flank_continuity {M L : ℝ} (hM : 0 < M)
    {q p : ℝ → ℝ} (hq₀ : q 0 = 0) (hqL : q L = 1) (hpL : p L = 0)
    (hc : ContinuousOn q (Icc 0 L))
    (h : ∀ x ∈ Ioo 0 L, 0 < q x ∧ 0 < p x ∧
      2 * M * q x ^ 2 * p x ^ 2 < 1 - q x ^ 2 ∧
      HasDerivAt q (p x) x ∧ ∃ d : ℝ, d < 0 ∧ HasDerivAt p d x) :
    ContinuousOn (fun x => q x * (1 - q x ^ 2) / p x +
      2 * M * q x ^ 3 * p x) (Icc 0 L) := by
  let B := fun x => q x * (1 - q x ^ 2) / p x + 2 * M * q x ^ 3 * p x
  let G := fun x => q x * (1 + q x) * (L - x) +
    Real.sqrt (2 * M * q x ^ 4 * (1 - q x ^ 2))
  have hG : ContinuousOn G (Icc 0 L) := by
    dsimp [G]
    fun_prop
  have hanti : StrictAntiOn p (Ioo 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro x hx
      obtain ⟨_, _, _, _, d, _, dp⟩ := h x hx
      exact dp.continuousAt.continuousWithinAt
    rw [isOpen_Ioo.interior_eq]
    intro x hx
    obtain ⟨_, _, _, _, d, hd, dp⟩ := h x hx
    exact dp.deriv.symm ▸ hd
  have bound : ∀ x ∈ Icc 0 L, 0 ≤ B x ∧ B x ≤ G x := by
    rintro x ⟨hx, hxL⟩
    rcases hx.eq_or_lt with rfl | hx
    · simp [B, G, hq₀]
    rcases hxL.eq_or_lt with rfl | hxL
    · simp [B, G, hqL, hpL]
    obtain ⟨hq, hp, hP, _⟩ := h x ⟨hx, hxL⟩
    have hq' : 0 < 1 - q x ^ 2 := lt_trans (by positivity) hP
    constructor
    · dsimp [B]; positivity
    obtain ⟨y, hy, hpy⟩ := exists_hasDerivAt_eq_slope q p hxL
      (hc.mono (Icc_subset_Icc hx.le le_rfl))
      (fun t ht => (h t ⟨hx.trans ht.1, ht.2⟩).2.2.2.1)
    have hm := hanti ⟨hx, hxL⟩ ⟨hx.trans hy.1, hy.2⟩ hy.1
    rw [hpy, hqL, div_lt_iff₀ (sub_pos.mpr hxL)] at hm
    apply add_le_add
    · rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left hm.le
        (show 0 ≤ q x * (1 + q x) by positivity)]
    apply Real.le_sqrt_of_sq_le
    linarith only [mul_le_mul_of_nonneg_left hP.le
      (show 0 ≤ 2 * M * q x ^ 4 by positivity)]
  intro x hx
  by_cases hxi : x ∈ Ioo 0 L
  · obtain ⟨_, hp, _, dq, d, _, dp⟩ := h x hxi
    have hq := dq.continuousAt
    have hp' := dp.continuousAt
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact hp.ne')
  have hx' : x = 0 ∨ x = L := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxi
    exact hxi.imp (fun h0 => le_antisymm h0 hx.1) (fun h1 => le_antisymm hx.2 h1)
  have hB₀ : B x = 0 := by rcases hx' with rfl | rfl <;> simp [B, hq₀, hqL, hpL]
  have hG₀ : G x = 0 := by rcases hx' with rfl | rfl <;> simp [G, hq₀, hqL]
  change Tendsto B (𝓝[Icc 0 L] x) (𝓝 (B x))
  rw [hB₀]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hG₀ ▸ (hG x hx).tendsto)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using (bound y hy).1)
    (by filter_upwards [self_mem_nhdsWithin] with y hy using (bound y hy).2)

-- A differential form of the one-sided estimate in Deng, Lemma 3.1.
-- The derivative of the corrected Airy projection factors into the
-- gradient deficit and the concavity of the square root profile.
set_option maxHeartbeats 700000 in
lemma flank_calibration {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {q p z : ℝ → ℝ} (hq₀ : q 0 = 0) (hqL : q L = 1) (hpL : p L = 0)
    (hz : ContinuousOn z (Icc 0 L))
    (hc : ContinuousOn q (Icc 0 L))
    (h : ∀ x ∈ Ioo 0 L, 0 < q x ∧ 0 < p x ∧
      2 * M * q x ^ 2 * p x ^ 2 < 1 - q x ^ 2 ∧
      HasDerivAt q (p x) x ∧
      HasDerivAt z (2 * M * q x ^ 2 - 4 * M ^ 2 * q x ^ 2 * p x ^ 2) x ∧
      ∃ d : ℝ, d < 0 ∧ HasDerivAt p d x) :
    2 * M / 3 * L < z L - z 0 := by
  have hb := flank_continuity hM hq₀ hqL hpL hc (fun x hx => by
    obtain ⟨a, b, c, d, _, e⟩ := h x hx
    exact ⟨a, b, c, d, e⟩)
  let F := fun x => z x - 2 * M / 3 * x + 2 * M / 3 *
    (q x * (1 - q x ^ 2) / p x + 2 * M * q x ^ 3 * p x)
  have hF : StrictMonoOn F (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (hz.sub (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul hb)
    rw [interior_Icc]
    intro x hx
    obtain ⟨hq, hp, hP, dq, dz, d, hd, dp⟩ := h x hx
    have dh : HasDerivAt F
        (2 * M / 3 * q x * ((1 - q x ^ 2) - 2 * M * q x ^ 2 * p x ^ 2) *
          (-d) / p x ^ 2) x := by
      have da := (dq.mul ((hasDerivAt_const x (1 : ℝ)).sub (dq.pow 2))).div dp hp.ne'
      have db := ((dq.pow 3).const_mul (2 * M)).mul dp
      refine ((dz.sub ((hasDerivAt_id x).const_mul (2 * M / 3))).add
        ((da.add db).const_mul (2 * M / 3))).congr_deriv ?_
      norm_num
      field_simp
      ring
    rw [dh.deriv]
    have hP' := sub_pos.mpr hP
    have hd' := neg_pos.mpr hd
    positivity
  have ht := hF (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL
  simp [F, hq₀, hqL, hpL] at ht
  linarith

-- Along a fiber maximum v = M q² the transverse curvature is negative.
-- The resulting v'' > -1 makes v + v'² / 2 strictly increasing.
lemma flank_gradient {M L : ℝ} {q p : ℝ → ℝ} (hqL : q L = 1) (hpL : p L = 0)
    (hc : ContinuousOn q (Icc 0 L)) (hpc : ContinuousOn p (Ioc 0 L))
    (h : ∀ x ∈ Ioo 0 L, 0 < q x ∧ 0 < p x ∧ HasDerivAt q (p x) x ∧
      ∃ d : ℝ, -1 < 2 * M * (p x ^ 2 + q x * d) ∧ HasDerivAt p d x) :
    ∀ x ∈ Ioo 0 L, 2 * M * q x ^ 2 * p x ^ 2 < 1 - q x ^ 2 := by
  let E := fun x => q x ^ 2 + 2 * M * q x ^ 2 * p x ^ 2
  have hm : StrictMonoOn E (Ioc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · have hq := hc.mono (Ioc_subset_Icc_self (a := 0) (b := L))
      dsimp [E]
      fun_prop
    rw [interior_Ioc]
    intro x hx
    obtain ⟨hq, hp, dq, d, hd, dp⟩ := h x hx
    have dh : HasDerivAt E (2 * q x * p x * (1 + 2 * M * (p x ^ 2 + q x * d))) x := by
      refine ((dq.pow 2).add (((dq.pow 2).const_mul (2 * M)).mul (dp.pow 2))).congr_deriv ?_
      norm_num
      ring
    rw [dh.deriv]
    have hd' : 0 < 1 + 2 * M * (p x ^ 2 + q x * d) := by linarith
    positivity
  intro x hx
  have hi := hm (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr (hx.1.trans hx.2)) hx.2
  simp [E, hqL, hpL] at hi
  linarith

lemma efficiency (h2 : H2) {Ω : Set Plane} {u : Plane → ℝ} {M : ℝ}
    (hΩ : IsConvexDomain Ω) (hc : Continuous u) (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hz : ∀ x ∉ Ω, u x = 0) (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hpde : ∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1)
    (hb : ∀ x, u x ≤ M) (he : ∃ x ∈ Ω, u x = M) :
    (volume Ω).toReal * M / 3 < ∫ x in Ω, u x := by
  have hM : 0 < M := by
    obtain ⟨x, hx⟩ := hΩ.2.1
    exact ((hp x).mpr hx).trans_le (hb x)
  obtain ⟨μ, L, Z, hL, hZ, iL, iZ, ha⟩ := h2 Ω u M hΩ hc hp hz hd hpde hb he
  have hlt : ∀ᵐ x ∂μ, 2 * M / 3 * L x < Z x := by
    filter_upwards [ha] with x hx
    obtain ⟨hl, q, p, z, _, hq, hzc, hpc, hq₀, hqL, hpL, hzL, hs⟩ := hx
    have hdec : StrictAntiOn p (Ioc 0 (L x)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) hpc ?_
      rw [interior_Ioc]
      intro a h
      obtain ⟨_, ⟨d, hd', _, dp⟩, _⟩ := hs a h
      exact dp.deriv.symm ▸ hd'
    have hpp (a : ℝ) (h : a ∈ Ioo 0 (L x)) : 0 < p a := by
      rw [← hpL]
      exact hdec (Ioo_subset_Ioc_self h) (right_mem_Ioc.mpr hl) h.2
    have hinc : StrictMonoOn q (Icc 0 (L x)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hq ?_
      rw [interior_Icc]
      intro a h
      rw [(hs a h).1.deriv]
      exact hpp a h
    have hqp (a : ℝ) (h : a ∈ Ioo 0 (L x)) : 0 < q a := by
      rw [← hq₀]
      exact hinc (left_mem_Icc.mpr hl.le) (Ioo_subset_Icc_self h) h.1
    have hP := flank_gradient (M := M) hqL hpL hq hpc (fun a h => by
      obtain ⟨dq, ⟨d, _, hd', dp⟩, _⟩ := hs a h
      exact ⟨hqp a h, hpp a h, dq, d, hd', dp⟩)
    rw [← hzL]
    refine flank_calibration hM hl hq₀ hqL hpL hzc hq ?_
    intro a h
    obtain ⟨dq, ⟨d, hd', _, dp⟩, dz⟩ := hs a h
    exact ⟨hqp a h, hpp a h, hP a h, dq, dz, d, hd', dp⟩
  have : (ae μ).NeBot := by
    apply ae_neBot.mpr
    intro h
    rw [h, integral_zero_measure] at iL
    linarith [(volume_pos_and_lt_top_of_isConvexDomain hΩ).1]
  have hle : (fun x => 2 * M / 3 * L x) ≤ᵐ[μ] Z := hlt.mono fun _ h => h.le
  have hi := hL.const_mul (2 * M / 3)
  have hstrict : (∫ x, 2 * M / 3 * L x ∂μ) < ∫ x, Z x ∂μ := by
    refine lt_of_le_of_ne (integral_mono_ae hi hZ hle) ?_
    intro heq
    have heq' := (integral_eq_iff_of_ae_le hi hZ hle).mp heq
    obtain ⟨x, hx, hx'⟩ := (hlt.and heq').exists
    exact hx.ne hx'
  rw [integral_const_mul, iL, iZ] at hstrict
  linarith only [hstrict]

-- The logarithmic derivative of cos(c * sqrt(2 * (L - t))).
-- Using L strictly above the maximum avoids any singularity there.
set_option maxHeartbeats 500000 in
lemma ric_spec {L : ℝ} (hL : 0 < L) :
    ∃ r : ℝ → ℝ, ∀ t : ℝ, 0 < t → t < L → ContDiffAt ℝ ∞ r t ∧
      ∀ g : ℝ, 0 ≤ g → g ≤ 2 * (L - t) →
        Real.pi ^ 2 / (8 * L) ≤ r t - (deriv r t + r t ^ 2) * g := by
  let b := Real.sqrt (2 * L)
  let c := Real.pi / (2 * b)
  let s : ℝ → ℝ := fun x => Real.sqrt (2 * (L - x))
  let r : ℝ → ℝ := fun x => c * Real.tan (c * s x) / s x
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : c ^ 2 = Real.pi ^ 2 / (8 * L) := by
    dsimp [c, b]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨r, fun t ht htL => ?_⟩
  have hLt : 0 < 2 * (L - t) := by linarith
  have hs : 0 < s t := Real.sqrt_pos.mpr hLt
  have hs2 : s t ^ 2 = 2 * (L - t) := Real.sq_sqrt hLt.le
  have hsb : s t < b := Real.sqrt_lt_sqrt hLt.le (by linarith)
  have hcs := mul_pos hc hs
  have hcs' : c * s t < Real.pi / 2 := by
    calc
      _ < c * b := mul_lt_mul_of_pos_left hsb hc
      _ = Real.pi / 2 := by dsimp [c]; field_simp
  have hcos := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hcs'⟩).ne'
  have hsC : ContDiffAt ℝ ∞ s t := by
    exact (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)).sqrt hLt.ne'
  refine ⟨(contDiffAt_const.mul ((Real.contDiffAt_tan.mpr hcos).comp t
    (contDiffAt_const.mul hsC))).div hsC hs.ne', ?_⟩
  intro g _ hg
  have hrt : c ^ 2 ≤ r t := by
    rw [show r t = c * Real.tan (c * s t) / s t from rfl, le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_left (Real.le_tan hcs.le hcs') hc.le]
  have ds : HasDerivAt s (-1 / s t) t := by
    refine ((((hasDerivAt_id t).const_sub L).const_mul 2).sqrt hLt.ne').congr_deriv ?_
    dsimp [s]
    ring
  have dt : HasDerivAt Real.tan (1 + Real.tan (c * s t) ^ 2) (c * s t) := by
    refine (Real.hasDerivAt_tan hcos).congr_deriv ?_
    exact (div_eq_iff (pow_ne_zero 2 hcos)).mpr
      (Real.one_add_tan_sq_mul_cos_sq_eq_one hcos).symm
  have dr : HasDerivAt r ((r t - c ^ 2) / s t ^ 2 - r t ^ 2) t := by
    refine (((dt.comp t (ds.const_mul c)).const_mul c).div ds hs.ne').congr_deriv ?_
    simp only [Function.comp_apply, r]
    field_simp
    ring
  rw [dr.deriv, sub_add_cancel, ← hc2]
  have hh := mul_le_mul_of_nonneg_left (hg.trans_eq hs2.symm)
    (div_nonneg (sub_nonneg.mpr hrt) (sq_nonneg (s t)))
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne')] at hh
  linarith only [hh]

-- A positive superlevel is compactly contained in the domain. Maximizing
-- the Payne function there only requires a common direction of increase.
lemma gradient_estimate {Ω : Set Plane} {u : Plane → ℝ} {M : ℝ}
    (hΩ : IsConvexDomain Ω) (hc : Continuous u) (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hb : ∀ x, u x ≤ M)
    (hrise : ∀ ε : ℝ, 0 < ε → ∀ x ∈ Ω,
      fderiv ℝ u x ≠ 0 → ∃ v : Plane, 0 < fderiv ℝ u x v ∧
      0 < fderiv ℝ (fun y => (∑ i : Fin 2, (fderiv ℝ u y (Pi.single i (1 : ℝ))) ^ 2) +
        (2 + ε) * u y) x v) :
    ∀ x ∈ Ω, (∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) ≤ 2 * (M - u x) := by
  intro x hx
  have hlim : Tendsto (fun ε : ℝ => (2 + ε) * (M - u x))
      (𝓝[>] 0) (𝓝 (2 * (M - u x))) := by
    have hcont : Continuous (fun ε : ℝ => (2 + ε) * (M - u x)) := by fun_prop
    simpa only [add_zero] using
      (hcont.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ))).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let K := {y | u x ≤ u y}
  let P := fun y => (∑ i : Fin 2, (fderiv ℝ u y (Pi.single i (1 : ℝ))) ^ 2) + (2 + ε) * u y
  have hk : K ⊆ Ω := fun y hy => (hp y).mp (((hp x).mpr hx).trans_le hy)
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const hc) (hΩ.2.2.1.subset hk)
  have hP : ContinuousOn P K := by
    intro y hy
    have hd' := (hd y (hk hy)).continuousAt_fderiv (by decide)
    apply ContinuousAt.continuousWithinAt
    dsimp [P]
    fun_prop
  have hxK : x ∈ K := show u x ≤ u x from le_rfl
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨x, hxK⟩ hP
  have hzero : fderiv ℝ u y = 0 := by
    by_contra hne
    obtain ⟨v, h₁, h₂⟩ := hrise ε hε y (hk hy) hne
    have increase (f : Plane → ℝ) (h : 0 < fderiv ℝ f y v) :
        ∀ᶠ t : ℝ in 𝓝[>] 0, f y < f (y + t • v) := by
      have hdf : DifferentiableAt ℝ f y := by
        by_contra hn
        simp [fderiv_zero_of_not_differentiableAt hn] at h
      have hdv : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hf : HasDerivAt (fun t : ℝ => f (y + t • v)) (fderiv ℝ f y v) 0 := by
        have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
          simpa using hdf.hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hdv
      filter_upwards [hf.tendsto_slope_zero_right.eventually (lt_mem_nhds h),
        self_mem_nhdsWithin] with t ht ht'
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
      exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt ht')))
    obtain ⟨t, ht, ht'⟩ := ((increase u h₁).and (increase P h₂)).exists
    exact ht'.not_ge (hmax (show y + t • v ∈ K from le_trans hy ht.le))
  have hle : P x ≤ P y := hmax hxK
  simp [P, hzero] at hle
  rw [Fin.sum_univ_two]
  linarith only [hle, mul_le_mul_of_nonneg_left (hb y) (show 0 ≤ 2 + ε by positivity)]

lemma lp_domain {D : Set Plane} (h : IsConvexDomain D) :
    IsOpen (WithLp.toLp 2 '' D : Set (EuclideanSpace ℝ (Fin 2))) ∧
    Bornology.IsBounded (WithLp.toLp 2 '' D : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  exact ⟨e.toHomeomorph.isOpenMap D h.1, e.toContinuousLinearMap.lipschitz.isBounded_image h.2.2.1⟩

lemma cap_to_plane {D : Set Plane} {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ (WithLp.toLp 2 '' D : Set (EuclideanSpace ℝ (Fin 2))))
    (hl : LipschitzWith 1 w) :
    let v := fun x : Plane => w (WithLp.toLp 2 x)
    ContDiff ℝ ∞ v ∧ tsupport v ⊆ D ∧
      ∀ x, (∑ i : Fin 2, (fderiv ℝ v x (Pi.single i (1 : ℝ))) ^ 2) ≤ 1 := by
  let e : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let v := fun x : Plane => w (e x)
  refine ⟨hd.comp e.toContinuousLinearMap.contDiff, ?_, ?_⟩
  · have ht : tsupport v ⊆ e ⁻¹' tsupport w :=
      closure_minimal (fun _ h => subset_tsupport w h) ((isClosed_tsupport w).preimage e.continuous)
    intro x hx
    obtain ⟨y, hy, he⟩ := hs (ht hx)
    exact (e.injective he : y = x) ▸ hy
  intro x
  let f := fderiv ℝ v x
  let g : Plane := fun i => f (Pi.single i (1 : ℝ))
  have he : f g = ‖e g‖ ^ 2 := by
    have hg : g = ∑ i : Fin 2, g i • (Pi.single i (1 : ℝ) : Plane) := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two]
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ = f (∑ i : Fin 2, g i • (Pi.single i (1 : ℝ) : Plane)) := congrArg f hg
      _ = ∑ i : Fin 2, (g i) ^ 2 := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, sq]
      _ = _ := rfl
  have hdf : f g = fderiv ℝ w (e x) (e g) := by
    have hw := (hd.differentiable (by decide) (e x)).hasFDerivAt
    exact DFunLike.congr_fun (hw.comp x (e.toContinuousLinearMap.hasFDerivAt)).fderiv g
  have hw : ‖fderiv ℝ w (e x)‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ hl
  have hle : ‖e g‖ ^ 2 ≤ ‖e g‖ := by
    calc
      _ = fderiv ℝ w (e x) (e g) := he.symm.trans hdf
      _ ≤ ‖fderiv ℝ w (e x) (e g)‖ := le_abs_self _
      _ ≤ ‖fderiv ℝ w (e x)‖ * ‖e g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖e g‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = _ := one_mul _
  change (∑ i : Fin 2, (e g i) ^ 2) ≤ 1
  rw [← EuclideanSpace.real_norm_sq_eq]
  nlinarith [sq_nonneg (‖e g‖ - 1)]

section Variational

variable {Ω D : Set Plane} {u v : Plane → ℝ} {M : ℝ}

lemma bounded_int (hΩ : IsConvexDomain Ω) (hv : Continuous v) :
    IntegrableOn v Ω volume :=
  (hv.continuousOn.integrableOn_compact hΩ.2.2.1.isCompact_closure).mono_set subset_closure

lemma grad_int (hΩ : IsConvexDomain Ω) (hv : ContDiff ℝ ∞ v) :
    IntegrableOn (fun x => ∑ i : Fin 2, (fderiv ℝ v x (Pi.single i (1 : ℝ))) ^ 2) Ω volume := by
  apply bounded_int hΩ
  exact continuous_finsetSum _ fun i _ =>
    ((hv.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2

-- Integration against the first coordinate gives the coercive estimate
-- squaredMass Ω v ≤ 4 R² energy Ω v on a bounded domain.
set_option maxHeartbeats 600000 in
lemma eigenvalue_pos {Ω : Set Plane} (hΩ : IsConvexDomain Ω) : 0 < firstEigenvalue Ω := by
  obtain ⟨r, hr⟩ := hΩ.2.2.1.exists_norm_le
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h4 : 0 < 4 * R ^ 2 := by positivity
  refine lt_of_lt_of_le (one_div_pos.mpr h4) ?_
  unfold firstEigenvalue
  apply le_csInf
  · obtain ⟨v, hv, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
    exact ⟨_, v, hv, rfl⟩
  rintro _ ⟨v, ⟨hd, hk, hs, hm⟩, rfl⟩
  rw [div_le_div_iff₀ h4 hm, one_mul]
  let e : Plane := Pi.single 0 (1 : ℝ)
  let A := fun x : Plane => x 0 * (2 * v x * fderiv ℝ v x e)
  have hA : Integrable A volume := by
    have hv := hd.continuous
    have hdf := hd.continuous_fderiv (by decide)
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_support_subset_isCompact hk ?_)
    · dsimp [A]; fun_prop
    intro x hx
    exact subset_tsupport v (fun h => hx (by simp [A, h]))
  have hB : Integrable (fun x => v x ^ 2) volume :=
    (hd.continuous.pow 2).integrable_of_hasCompactSupport (hk.comp_left (zero_pow two_ne_zero))
  have ha : (fun x : Plane => x 0 * fderiv ℝ (v * v) x e) = A := by
    ext x
    have dx := hd.differentiable (by decide) x
    rw [fderiv_mul dx dx]
    simp only [A, add_apply, smul_apply, smul_eq_mul]
    ring
  have hb : (fun x : Plane => fderiv ℝ (fun y : Plane => y 0) x e * (v * v) x) =
      fun x => v x ^ 2 := by
    ext x
    rw [(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    simp [e, sq]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun y : Plane => y 0) (g := v * v) (v := e) (μ := volume)
    (by rw [hb]; exact hB) (by rw [ha]; exact hA)
    (((continuous_apply 0).mul (hd.continuous.mul hd.continuous)).integrable_of_hasCompactSupport
      (hk.mul_right.mul_left))
    (fun x _ => (hasFDerivAt_apply 0 x).differentiableAt)
    (fun x _ => (hd.differentiable (by decide) x).mul (hd.differentiable (by decide) x))
  rw [ha, hb] at hibp
  have hid : (∫ x in Ω, A x) = -(∫ x in Ω, v x ^ 2) := by
    rw [setIntegral_eq_integral_of_support_subset (fun x hx =>
        hs (subset_tsupport v (fun h => hx (by simp [A, h])))),
      setIntegral_eq_integral_of_support_subset (fun x hx =>
        hs (subset_tsupport v (fun h => hx (by simp [h]))))]
    exact hibp
  have hle := setIntegral_mono_on (hA.integrableOn.const_mul (-2))
    (hB.integrableOn.add ((grad_int hΩ hd).const_mul (4 * R ^ 2))) hΩ.1.measurableSet (by
      intro x hx
      have hxR := (norm_le_pi_norm x 0).trans ((hr x hx).trans (le_max_right 1 r))
      rw [Real.norm_eq_abs] at hxR
      have hsR : x 0 ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (hxR.trans (le_abs_self _))
      dsimp [A, e]
      rw [Fin.sum_univ_two]
      linarith only [sq_nonneg (v x + 2 * x 0 * fderiv ℝ v x (Pi.single 0 (1 : ℝ))),
        mul_le_mul_of_nonneg_right hsR (sq_nonneg (fderiv ℝ v x (Pi.single 0 (1 : ℝ)))),
        sq_nonneg (R * fderiv ℝ v x (Pi.single 1 (1 : ℝ)))])
  simp only [Pi.add_apply] at hle
  rw [integral_const_mul, hid, integral_add hB.integrableOn
    ((grad_int hΩ hd).const_mul (4 * R ^ 2)), integral_const_mul] at hle
  unfold squaredMass energy
  linarith only [hle]

lemma grad_zero (hs : tsupport v ⊆ D) {x : Plane} (hx : x ∉ D) : fderiv ℝ v x = 0 := by
  have he : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)
  simpa using he.fderiv_eq

lemma weak_restrict (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    (hsub : D ⊆ Ω) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ D) :
    (∫ x in D, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in D, v x := by
  have h := hw v hv hk (hs.trans hsub)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [grad_zero (hs.trans hsub) hx]),
      setIntegral_eq_integral_of_support_subset ((subset_tsupport v).trans (hs.trans hsub))] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [grad_zero hs hx]),
    setIntegral_eq_integral_of_support_subset ((subset_tsupport v).trans hs)]
  exact h

lemma mixed_int (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    Integrable (fun x => ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) volume := by
  have hz : ∀ x ∉ tsupport v, (∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
      fderiv ℝ v x (Pi.single i (1 : ℝ))) = 0 := by
    intro x hx
    simp [grad_zero (v := v) (Subset.refl _) hx]
  refine Continuous.integrable_of_hasCompactSupport ?_
    (HasCompactSupport.of_support_subset_isCompact hk (fun x hx => by
      by_contra hh
      exact hx (hz x hh)))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x ∈ tsupport v
  · have hu' := (hd x (hs h)).continuousAt_fderiv (by decide)
    have hv' := (hv.continuous_fderiv (by decide)).continuousAt (x := x)
    simp only [Fin.sum_univ_two]
    exact ((hu'.clm_apply continuousAt_const).mul (hv'.clm_apply continuousAt_const)).add
      ((hu'.clm_apply continuousAt_const).mul (hv'.clm_apply continuousAt_const))
  · apply continuousAt_const.congr
    filter_upwards [isClosed_tsupport v |>.isOpen_compl.mem_nhds h] with y hy
    exact (hz y hy).symm

-- Picone comparison in the test space. The factor r need only be smooth
-- near values on D. The test vanishes locally everywhere else.
set_option maxHeartbeats 800000 in
lemma comparison (hD : IsConvexDomain D) (hs : D ⊆ Ω)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    (hv : DirichletTest D v) (c : ℝ) (r : ℝ → ℝ)
    (hr : ∀ x ∈ D, ContDiffAt ℝ ∞ r (u x)) {F : Plane → ℝ}
    (hi : IntegrableOn F D volume)
    (hf : ∀ x ∈ D, F x ≤ (c * v x) ^ 2 * (r (u x) -
      (deriv r (u x) + r (u x) ^ 2) *
        (∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2))) :
    (∫ x in D, F x) ≤ c ^ 2 * energy D v := by
  let w := fun x => (c * v x) ^ 2 * r (u x)
  have hws : tsupport w ⊆ tsupport v := by
    refine closure_minimal ?_ (isClosed_tsupport v)
    intro x hx
    apply subset_tsupport
    intro he
    exact hx (by simp [w, he])
  have hwk : HasCompactSupport w := hv.2.1.of_isClosed_subset (isClosed_tsupport w) hws
  have hwD := hws.trans hv.2.2.1
  have hwd : ContDiff ℝ ∞ w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D
    · exact (((contDiffAt_const.mul hv.1.contDiffAt).pow 2).mul
        ((hr x hx).comp x (hd x (hs hx))))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hwD x) hx))
  have hwI := (hwd.continuous.integrable_of_hasCompactSupport hwk (μ := volume)).integrableOn
    (s := D)
  have hm := (mixed_int hd hwd hwk (hwD.trans hs)).integrableOn (s := D)
  have he := (grad_int hD hv.1).const_mul (c^2)
  have eq := weak_restrict hw hs hwd hwk hwD
  have step : (∫ x in D, F x) ≤ ∫ x in D, (c ^ 2 *
      (∑ i : Fin 2, (fderiv ℝ v x (Pi.single i (1 : ℝ))) ^ 2) + w x -
      ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ w x (Pi.single i (1 : ℝ))) := by
    refine setIntegral_mono_on hi ((he.add hwI).sub hm) hD.1.measurableSet ?_
    intro x hx
    have dv := (hv.1.differentiable (by decide) x).hasFDerivAt
    have du := ((hd x (hs hx)).differentiableAt (by decide)).hasFDerivAt
    have dr := ((hr x hx).differentiableAt (by decide)).hasDerivAt.comp_hasFDerivAt x du
    have dw := (((dv.const_mul c).pow 2).mul dr)
    have dwi (i : Fin 2) : fderiv ℝ w x (Pi.single i (1 : ℝ)) =
        (c * v x)^2 * (deriv r (u x) * fderiv ℝ u x (Pi.single i (1 : ℝ))) +
        r (u x) * (2 * (c*v x) * (c * fderiv ℝ v x (Pi.single i (1 : ℝ)))) := by
      change fderiv ℝ ((fun y => (c * v y)^2) * (r ∘ u)) x _ = _
      rw [dw.fderiv]
      simp [smul_eq_mul, two_mul]
    apply (hf x hx).trans
    simp only [Fin.sum_univ_two, dwi]
    dsimp [w]
    linarith only [sq_nonneg (c * fderiv ℝ v x (Pi.single 0 (1 : ℝ)) -
        c * v x * r (u x) * fderiv ℝ u x (Pi.single 0 (1 : ℝ))),
      sq_nonneg (c * fderiv ℝ v x (Pi.single 1 (1 : ℝ)) -
        c * v x * r (u x) * fderiv ℝ u x (Pi.single 1 (1 : ℝ)))]
  have hsum : Integrable (fun x => c ^ 2 *
      (∑ i : Fin 2, (fderiv ℝ v x (Pi.single i (1 : ℝ))) ^ 2) + w x) (volume.restrict D) :=
    he.add hwI
  rw [integral_sub hsum hm, integral_add he hwI, eq, add_sub_cancel_right,
    integral_const_mul] at step
  exact step

-- The reciprocal r(s) = 1/(s-t) gives the torsion comparison even when
-- the boundary of the superlevel is irregular.
lemma rigidity_le (hD : IsConvexDomain D) (hs : D ⊆ Ω)
    (hc : Continuous u) (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    {t : ℝ} (hp : ∀ x ∈ D, t < u x) :
    torsionalRigidity D ≤ ∫ x in D, (u x - t) := by
  obtain ⟨v₀, hv₀, he₀, _⟩ := exists_dirichletTest_pos hD.1 hD.2.1
  unfold torsionalRigidity
  refine csSup_le ⟨_, v₀, hv₀, he₀, rfl⟩ ?_
  rintro _ ⟨v, hv, he, rfl⟩
  let c := (∫ x in D, v x) / energy D v
  let r := fun s : ℝ => (s - t)⁻¹
  have hr : ∀ x ∈ D, ContDiffAt ℝ ∞ r (u x) := fun x hx =>
    (contDiffAt_id.sub contDiffAt_const).inv (sub_pos.mpr (hp x hx)).ne'
  have h1 := (bounded_int hD hv.1.continuous).const_mul (2*c)
  have h2 : IntegrableOn (fun x => u x - t) D volume := bounded_int hD (hc.sub (continuous_const (y := t)))
  have hstep : (∫ x in D, (2*c*v x - (u x - t))) ≤ c^2 * energy D v := by
    refine comparison hD hs hd hw hv c r hr (h1.sub h2) ?_
    intro x hx
    have hxt := sub_pos.mpr (hp x hx)
    have heq : deriv r (u x) + r (u x) ^ 2 = 0 := by
      have dd : HasDerivAt r (-1 / (u x - t)^2) (u x) :=
        ((hasDerivAt_id (u x)).sub_const t).inv hxt.ne'
      rw [dd.deriv]
      dsimp [r]
      field_simp
      ring
    rw [heq, zero_mul, sub_zero, show r (u x) = (u x - t)⁻¹ from rfl, ← div_eq_mul_inv,
      le_div_iff₀ hxt]
    linarith only [sq_nonneg (c * v x - (u x - t))]
  rw [integral_sub h1 h2, integral_const_mul] at hstep
  dsimp [c] at hstep
  field_simp at hstep ⊢
  linarith only [hstep]

-- Use L strictly above the maximum so that the comparison is nonsingular
-- throughout each compact support. No ground state existence is needed.
lemma payne (hΩ : IsConvexDomain Ω) (hm : 0 < M)
    (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    (hb : ∀ x, u x ≤ M)
    (hg : ∀ x ∈ Ω, (∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) ≤ 2 * (M - u x)) :
    π ^ 2 / (8 * M) ≤ firstEigenvalue Ω := by
  have hlim : Tendsto (fun L : ℝ => π ^ 2 / (8 * L)) (𝓝[>] M) (𝓝 (π ^ 2 / (8 * M))) :=
    (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (show (8:ℝ) * M ≠ 0 by positivity)).continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with L (hL : M < L)
  obtain ⟨r, hr⟩ := ric_spec (hm.trans hL)
  obtain ⟨v₀, hv₀, _, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  unfold firstEigenvalue
  refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  rw [le_div_iff₀ hv.2.2.2]
  have hx (x : Plane) (h : x ∈ Ω) := hr (u x) ((hp x).mpr h) ((hb x).trans_lt hL)
  have hi := (bounded_int hΩ (hv.1.continuous.pow 2)).const_mul (π ^ 2 / (8 * L))
  unfold squaredMass
  rw [← integral_const_mul]
  have step := comparison hΩ (Subset.refl _) hd hw hv 1 r (fun x h => (hx x h).1) hi
    (fun x h => by
      simp only [one_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((hx x h).2 _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          ((hg x h).trans (by linarith))) (sq_nonneg _))
  simpa using step

-- Primitive compositions give actual smooth compact trials, including
-- when u itself has no boundary derivative.
lemma primitive_trial (hΩ : IsConvexDomain Ω) (hc : Continuous u)
    (hp : ∀ x, 0 < u x ↔ x ∈ Ω) (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hz : ∃ d : ℝ, 0 < d ∧ ∀ x ≤ d, h x = 0) :
    let A := fun t => ∫ s in (0:ℝ)..t, h s
    ContDiff ℝ ∞ (A ∘ u) ∧ HasCompactSupport (A ∘ u) ∧ tsupport (A ∘ u) ⊆ Ω ∧
    ∀ x ∈ Ω, fderiv ℝ (A ∘ u) x = h (u x) • fderiv ℝ u x := by
  intro A
  obtain ⟨d, hd₀, hz⟩ := hz
  have hA (t : ℝ) : HasDerivAt A (h t) t :=
    (hh.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have ha : ContDiff ℝ ∞ A := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun t => (hA t).differentiableAt, ?_⟩
    rwa [show deriv A = h from funext fun t => (hA t).deriv]
  have hs : tsupport (A ∘ u) ⊆ Ω := by
    refine Subset.trans (b := {x | d ≤ u x}) (closure_minimal ?_
      (isClosed_le continuous_const hc)) (fun x hx => (hp x).mp (hd₀.trans_le hx))
    intro x hx
    change d ≤ u x
    by_contra! he
    apply hx
    change (∫ s in (0:ℝ)..u x, h s) = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_]
    · simp
    intro s hs
    exact hz s (hs.2.trans (max_le hd₀.le he.le))
  refine ⟨?_, hΩ.2.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hs.trans subset_closure), hs, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact ha.contDiffAt.comp x (hd x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))
  · exact ((hA (u x)).comp_hasFDerivAt x
      ((hd x hx).differentiableAt (by decide)).hasFDerivAt).fderiv

lemma trial_integrals (hΩ : IsConvexDomain Ω) (hm : 0 < M)
    (hc : Continuous u) (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    (hb : ∀ x, u x ≤ M)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hz : ∃ d : ℝ, 0 < d ∧ ∀ x ≤ d, h x = 0) :
    let S := fun t : ℝ => ((volume.restrict Ω) {x | t < u x}).toReal
    ∃ v : Plane → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      (∫ x in Ω, v x) = (∫ t in (0:ℝ)..M, S t * h t) ∧
      squaredMass Ω v = (∫ t in (0:ℝ)..M, S t * (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ∧
      energy Ω v = ∫ t in (0:ℝ)..M, S t * (h t)^2 := by
  intro S
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hΩ.2.2.1.measure_lt_top⟩
  have hae : ∀ᵐ x ∂volume.restrict Ω, u x ∈ Icc 0 M := by
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    exact ⟨((hp x).mpr hx).le, hb x⟩
  let A := fun t => ∫ s in (0:ℝ)..t, h s
  obtain ⟨hv, hk, hs, df⟩ := primitive_trial hΩ hc hp hd hh hz
  refine ⟨A ∘ u, hv, hk, hs, layer hc.measurable hm hae hh.continuous, ?_, ?_⟩
  · have hA (t : ℝ) : HasDerivAt A (h t) t :=
      (hh.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
    have ha : Continuous A := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
    have hg : Continuous (fun t => 2 * A t * h t) :=
      (continuous_const.mul ha).mul hh.continuous
    rw [← layer hc.measurable hm hae hg]
    apply integral_congr_ae
    filter_upwards with x
    have dg (t : ℝ) : HasDerivAt (fun s => A s ^ 2) (2 * A t * h t) t := by
      exact ((hA t).pow 2).congr_deriv (by norm_num)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dg t)
      (hg.intervalIntegrable _ _)]
    simp [A]
  · let B := fun t => ∫ s in (0:ℝ)..t, (h s) ^ 2
    have hz' : ∃ d : ℝ, 0 < d ∧ ∀ x ≤ d, (h x) ^ 2 = 0 := by
      obtain ⟨d, h1, h2⟩ := hz
      exact ⟨d, h1, fun x hx => by simp [h2 x hx]⟩
    obtain ⟨hw', hk', hs', df'⟩ := primitive_trial hΩ hc hp hd (hh.pow 2) hz'
    rw [← layer (h := fun s => h s ^ 2) hc.measurable hm hae (hh.continuous.pow 2)]
    change energy Ω (A ∘ u) = ∫ x in Ω, (B ∘ u) x
    rw [← hw (B ∘ u) hw' hk' hs']
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A, B]
    rw [df x hx, df' x hx]
    simp only [smul_apply, smul_eq_mul]
    ring

lemma variation (hΩ : IsConvexDomain Ω) (hl : 0 < firstEigenvalue Ω)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hs : tsupport v ⊆ Ω) :
    firstEigenvalue Ω * squaredMass Ω v ≤ energy Ω v ∧
    (∫ x in Ω, v x)^2 ≤ torsionalRigidity Ω * energy Ω v := by
  by_cases hn : ∃ x, v x ≠ 0
  · obtain ⟨x, hx⟩ := hn
    have hmass : 0 < squaredMass Ω v := by
      unfold squaredMass
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hz : v y = 0 := by
          by_contra h
          exact hy (hs (subset_tsupport v h))
        simp [hz])]
      exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hv.continuous.pow 2)
        (hk.comp_left (zero_pow two_ne_zero)) (fun _ => sq_nonneg _) (x := x) (pow_ne_zero _ hx)
    have hd : DirichletTest Ω v := ⟨hv, hk, hs, hmass⟩
    have hspect : firstEigenvalue Ω * squaredMass Ω v ≤ energy Ω v := by
      rw [← le_div_iff₀ hmass]
      unfold firstEigenvalue
      refine csInf_le ⟨0, ?_⟩ ⟨v, hd, rfl⟩
      rintro _ ⟨w, hw, rfl⟩
      exact div_nonneg (energy_nonneg _ _) hw.2.2.2.le
    have he := (mul_pos hl hmass).trans_le hspect
    refine ⟨hspect, (div_le_iff₀ he).mp ?_⟩
    have ht := (polyaFunctional_le_one_of_pos_eigenvalue hΩ hl).1
    unfold torsionalRigidity at ht ⊢
    refine le_csSup ?_ ⟨v, hd, he, rfl⟩
    by_contra hb
    exact ht.ne' (Real.sSup_of_not_bddAbove hb)
  · push Not at hn
    have hv0 : v = 0 := funext hn
    subst v
    simp [squaredMass, energy]

lemma variational_coordinate (hΩ : IsConvexDomain Ω) (hm : 0 < M)
    (hl : 0 < firstEigenvalue Ω) (hc : Continuous u) (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hw : (∀ v : Plane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
      (∫ x in Ω, ∑ i : Fin 2, fderiv ℝ u x (Pi.single i (1 : ℝ)) *
        fderiv ℝ v x (Pi.single i (1 : ℝ))) = ∫ x in Ω, v x))
    (hb : ∀ x, u x ≤ M)
    (hs : Continuous (fun t : ℝ => ((volume.restrict Ω) {x | t < u x}).toReal)) :
    let S := fun t : ℝ => ((volume.restrict Ω) {x | t < u x}).toReal
    torsionalRigidity Ω = (∫ x in Ω, u x) ∧
    ∀ h : ℝ → ℝ, Continuous h →
      firstEigenvalue Ω * (∫ t in (0:ℝ)..M, S t * (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ≤
        ∫ t in (0:ℝ)..M, S t * (h t)^2 := by
  intro S
  constructor
  · have ht : torsionalRigidity Ω ≤ ∫ x in Ω, u x := by
      simpa using rigidity_le hΩ (Subset.refl _) hc hd hw (t := 0) (fun x hx => (hp x).mpr hx)
    refine le_antisymm ht ?_
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hΩ.2.2.1.measure_lt_top⟩
    have hae : ∀ᵐ x ∂volume.restrict Ω, u x ∈ Icc 0 M := by
      filter_upwards [ae_restrict_mem hΩ.1.measurableSet] with x hx
      exact ⟨((hp x).mpr hx).le, hb x⟩
    have h1 : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
    obtain ⟨g, hg, hz, hbound, hlim⟩ := smooth_trials h1
    obtain ⟨hlin, hsq⟩ := weighted_limits hm hs h1 (fun n => (hg n).continuous) hbound hlim
    have heq : (∫ x in Ω, u x) = ∫ t in (0:ℝ)..M, S t := by
      simpa [S] using layer hc.measurable hm hae h1
    simp only [one_pow, mul_one] at hlin hsq
    have hineq : (∫ t in (0:ℝ)..M, S t)^2 ≤ torsionalRigidity Ω * ∫ t in (0:ℝ)..M, S t := by
      refine le_of_tendsto_of_tendsto' (hlin.pow 2) (hsq.const_mul _) ?_
      intro n
      obtain ⟨w, hwd, hk, hs', hi, _, he⟩ :=
        trial_integrals hΩ hm hc hp hd hw hb (hg n) (hz n)
      rw [← hi, ← he]
      exact (variation hΩ hl hwd hk hs').2
    rw [← heq, sq] at hineq
    exact le_of_mul_le_mul_right hineq
      ((polyaFunctional_le_one_of_pos_eigenvalue hΩ hl).1.trans_le ht)
  · apply extend_ray hm hs
    intro h hh hz
    obtain ⟨w, hwd, hk, hs', _, hm', he⟩ := trial_integrals hΩ hm hc hp hd hw hb hh hz
    rw [← hm', ← he]
    exact (variation hΩ hl hwd hk hs').1

end Variational

open ContinuousLinearMap Metric in
open scoped Convolution in
lemma smooth_cap {D : Set (EuclideanSpace ℝ (Fin 2))}
    (_ho : IsOpen D) (_hb : Bornology.IsBounded D) {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ w ∧ tsupport w ⊆ D ∧ LipschitzWith 1 w ∧
      ∀ x, |w x - min L (Metric.infDist x Dᶜ)| ≤ ε := by
  let q := fun x : EuclideanSpace ℝ (Fin 2) => min L (infDist x Dᶜ)
  let g := fun x : EuclideanSpace ℝ (Fin 2) => max 0 (q x - ε / 2)
  have hq : LipschitzWith 1 q := (lipschitz_infDist_pt Dᶜ).const_min L
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.const_max
    apply LipschitzWith.mk_one
    intro x y
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    simpa using hq.dist_le_mul x y
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨ε / 8, ε / 4, by linarith, by linarith⟩
  let w := (φ.normed volume ⋆[lsmul ℝ ℝ, volume] g : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hi : Integrable (φ.normed volume) volume := φ.integrable_normed
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.continuous.locallyIntegrable
  · intro x hx
    by_contra hx'
    have hzero (y : EuclideanSpace ℝ (Fin 2)) (hy : dist y x ≤ ε / 2) : g y = 0 := by
      have hle : q y ≤ ε / 2 :=
        (min_le_right _ _).trans ((infDist_le_dist_of_mem (show x ∈ Dᶜ from hx')).trans hy)
      exact max_eq_left (sub_nonpos.mpr hle)
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
    filter_upwards [ball_mem_nhds x (by linarith : 0 < ε / 4)] with y hy
    have hy' := mem_ball.mp hy
    have hw : w y = g y := by
      apply φ.normed_convolution_eq_right
      intro z hz
      have hz' : dist z y < ε / 4 := mem_ball.mp hz
      rw [hzero z (by linarith [dist_triangle z y x]), hzero y (by linarith)]
    exact hw.trans (hzero y (by linarith))
  · apply LipschitzWith.mk_one
    intro x y
    have hconv := φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) hi.locallyIntegrable hg.continuous
    unfold w
    simp only [convolution_def, dist_eq_norm]
    rw [← integral_sub (hconv x).integrable (hconv y).integrable]
    refine (norm_integral_le_of_norm_le (hi.mul_const ‖x - y‖)
      (Eventually.of_forall ?_)).trans_eq ?_
    · intro z
      simp only [lsmul_apply, smul_eq_mul, ← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
      apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed _)
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right] using
        hg.dist_le_mul (x - z) (y - z)
    · rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    have hw : dist (w x) (g x) ≤ ε / 4 := by
      apply φ.dist_normed_convolution_le hg.continuous.aestronglyMeasurable
      intro y hy
      have hxy : dist y x < ε / 4 := mem_ball.mp hy
      exact (show dist (g y) (g x) ≤ dist y x by simpa using hg.dist_le_mul y x).trans hxy.le
    have hnn : 0 ≤ q x := le_min hL.le infDist_nonneg
    have hd : dist (g x) (q x) ≤ ε / 2 := by
      rw [Real.dist_eq, abs_le]
      unfold g
      constructor
      · linarith [le_max_right 0 (q x - ε / 2)]
      · rw [sub_le_iff_le_add]
        exact max_le (by linarith) (by linarith)
    rw [← Real.dist_eq]
    exact (dist_triangle (w x) (g x) (q x)).trans (by linarith)

-- In the gradient direction, the derivative of the P-function is
-- minus twice the tangential Hessian evaluated on the rotated gradient, plus ε times the squared gradient.
set_option maxHeartbeats 550000 in
lemma gradient_rise {Ω : Set Plane} {u : Plane → ℝ}
    (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x) (hpde : (∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1))
    (hcurv : (∀ x ∈ Ω, fderiv ℝ u x ≠ 0 → ∀ v : Plane, v ≠ 0 → fderiv ℝ u x v = 0 →
      (∑ i : Fin 2, v i * fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x v) ≤ 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ x ∈ Ω, fderiv ℝ u x ≠ 0 → ∃ v : Plane, 0 < fderiv ℝ u x v ∧
      0 < fderiv ℝ (fun y => (∑ i : Fin 2, (fderiv ℝ u y (Pi.single i (1:ℝ)))^2) +
        (2 + ε) * u y) x v := by
  intro ε hε x hx hn
  let e := fun i : Fin 2 => (Pi.single i (1 : ℝ) : Plane)
  let a := fderiv ℝ u x (e 0)
  let b := fderiv ℝ u x (e 1)
  let g := a • e 0 + b • e 1
  let v := (-b) • e 0 + a • e 1
  have he (z : Plane) : z = z 0 • e 0 + z 1 • e 1 := by
    ext i
    fin_cases i <;> simp [e]
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    have ha : a = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg b, sq_nonneg a])
    have hb : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg b, sq_nonneg a])
    apply hn
    ext z
    simp only [zero_apply]
    rw [he z, map_add, map_smul, map_smul, show fderiv ℝ u x (e 0) = 0 from ha,
      show fderiv ℝ u x (e 1) = 0 from hb]
    simp
  have v0 : v 0 = -b := by simp [v, e]
  have v1 : v 1 = a := by simp [v, e]
  have hv : v ≠ 0 := by
    intro h
    rw [h, Pi.zero_apply] at v0 v1
    rw [← v1, ← neg_neg b, ← v0] at hab
    norm_num at hab
  have htg : fderiv ℝ u x v = 0 := by
    simp only [v, map_add, map_smul, smul_eq_mul]
    change -b * a + a * b = 0
    ring
  have hc := hcurv x hx hn v hv htg
  refine ⟨g, ?_, ?_⟩
  · simp only [g, map_add, map_smul, smul_eq_mul]
    exact (show 0 < a * a + b * b by simpa [sq] using hab)
  let D := fun (i : Fin 2) (y : Plane) => fderiv ℝ u y (e i)
  have hD (i : Fin 2) : ContDiffAt ℝ 1 (D i) x :=
    ((hd x hx).fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffAt_const
  have d (i : Fin 2) := ((hD i).differentiableAt one_ne_zero).hasFDerivAt.pow 2
  have dP := ((d 0).add (d 1)).add
    (((hd x hx).differentiableAt (by decide)).hasFDerivAt.const_mul (2 + ε))
  simp only [Fin.sum_univ_two] at hc ⊢
  change 0 < fderiv ℝ (((fun y => D 0 y ^ 2) + (fun y => D 1 y ^ 2)) +
    (fun y => (2 + ε) * u y)) x g
  rw [dP.fderiv]
  rw [v0, v1] at hc
  have htrace : fderiv ℝ (D 0) x (e 0) + fderiv ℝ (D 1) x (e 1) = -1 := by
    simpa only [Fin.sum_univ_two] using hpde x hx
  change -b * fderiv ℝ (D 0) x v + a * fderiv ℝ (D 1) x v ≤ 0 at hc
  simp only [g, v, map_add, map_smul, smul_apply, add_apply,
    smul_eq_mul, Nat.reduceSub, pow_one, two_smul] at hc ⊢
  rw [show D 0 x = a from rfl, show D 1 x = b from rfl,
      show fderiv ℝ u x (e 0) = a from rfl, show fderiv ℝ u x (e 1) = b from rfl]
  linarith only [hc, mul_pos hε hab, congrArg (fun r => r * (a^2 + b^2)) htrace]

-- Separate a compact core from each boundary point. A finite exponential sum
-- plus a quadratic then gives a smooth strictly convex defining function.
lemma affine_barrier {Ω K : Set Plane} (hΩ : IsConvexDomain Ω) (hK : IsCompact K)
    (hn : K.Nonempty) (hs : K ⊆ Ω) {p : Plane} (hp : p ∉ Ω) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ (∀ z ∈ K, g z ≤ 0) ∧ 1 < g p ∧
      ∀ (x y : Plane) (a b : ℝ), a + b = 1 → g (a • x + b • y) = a * g x + b * g y := by
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hΩ.2.2.2 hΩ.1 hp
  obtain ⟨m, hm, hm'⟩ := hK.exists_isMaxOn hn L.continuous.continuousOn
  have h : 0 < L p - L m := sub_pos.mpr (hL m (hs hm))
  let d := 2 / (L p - L m)
  refine ⟨fun z => (L z - L m) * d, (L.contDiff.sub contDiff_const).mul contDiff_const,
    fun z hz => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm' hz))
      (div_pos two_pos h).le, ?_, ?_⟩
  · change 1 < (L p - L m) * (2 / (L p - L m))
    rw [mul_div_cancel₀ _ h.ne']
    norm_num
  · intro x y a b hab
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination (L m * d) * hab

lemma round_strict :
    StrictConvexOn ℝ univ (fun x : Plane => (x 0)^2 + (x 1)^2) := by
  let q := fun x : Plane => (x 0)^2 + (x 1)^2
  change StrictConvexOn ℝ univ q
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hp : 0 < q (x - y) := by
    simp only [q, Pi.sub_apply]
    by_contra! hn
    apply hxy
    ext i
    fin_cases i <;> dsimp <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
      linarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have he : q (a • x + b • y) + a * b * q (x - y) =
      (a + b) * (a * q x + b * q y) := by
    simp only [q, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hab, one_mul] at he
  simp only [smul_eq_mul]
  linarith only [he, mul_pos (mul_pos ha hb) hp]

set_option maxHeartbeats 800000 in
lemma smooth_inside {Ω K : Set Plane} (hΩ : IsConvexDomain Ω) (hK : IsCompact K)
    (hn : K.Nonempty) (hs : K ⊆ Ω) :
    ∃ (F : Plane → ℝ) (c : ℝ), ContDiff ℝ ∞ F ∧ StrictConvexOn ℝ univ F ∧
      K ⊆ {z | F z < c} ∧ {z | F z ≤ c} ⊆ Ω := by
  classical
  let E := closure Ω \ Ω
  have hE : IsCompact E := hΩ.2.2.1.isCompact_closure.diff hΩ.1
  choose g hg using fun i : E => affine_barrier hΩ hK hn hs i.property.2
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover (fun i : E => {z | 1 < g i z})
    (fun i => isOpen_lt continuous_const (hg i).1.continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (hg ⟨x, hx⟩).2.2.1⟩)
  let q := fun x : Plane => (x 0)^2 + (x 1)^2
  have hq : ContDiff ℝ ∞ q :=
    ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hn hq.continuous.continuousOn
  let c := q m + (t.card : ℝ) + 1
  have hc : 0 < c := by unfold c q; positivity
  let G := fun z : Plane => ∑ i ∈ t, Real.exp (c * g i z)
  have hd : ContDiff ℝ ∞ G := by
    apply ContDiff.sum
    intro i _
    exact (contDiff_const.mul (hg i).1).exp
  have hconv : ConvexOn ℝ univ G := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [G, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [(hg i).2.2.2 x y a b hab, show c * (a * g i x + b * g i y) =
      a • (c * g i x) + b • (c * g i y) by simp only [smul_eq_mul]; ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  let F := q + G
  have hF : StrictConvexOn ℝ univ F := round_strict.add_convexOn hconv
  have hin : K ⊆ {z | F z < c} := by
    intro z hz
    have hG : G z ≤ (t.card : ℝ) := by
      calc
        G z ≤ ∑ _i ∈ t, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le ((hg i).2.1 z hz))
        _ = _ := by simp
    change q z + G z < q m + (t.card : ℝ) + 1
    linarith only [hG, show q z ≤ q m from hmax hz]
  refine ⟨F, c, hq.add hd, hF, hin, ?_⟩
  have hsub : Convex ℝ {z | F z ≤ c} := by simpa using hF.convexOn.convex_le c
  refine hsub.isPreconnected.subset_of_closure_inter_subset hΩ.1
    ⟨m, (show F m < c from hin hm).le, hs hm⟩ ?_
  rintro z ⟨hz, hz'⟩
  by_contra hnz
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (ht (show z ∈ E from ⟨hz, hnz⟩))
  have hlarge : c < c * g i z := lt_mul_of_one_lt_right hc hi'
  have hle : Real.exp (c * g i z) ≤ G z :=
    Finset.single_le_sum (f := fun j => Real.exp (c * g j z))
      (fun j _ => (Real.exp_pos _).le) hi
  change q z + G z ≤ c at hz'
  have hnn : 0 ≤ q z := by unfold q; positivity
  linarith only [hlarge, hle, hz', hnn, Real.add_one_le_exp (c * g i z)]

lemma regular_level {F : Plane → ℝ} (hd : ContDiff ℝ ∞ F) (hc : ConvexOn ℝ univ F)
    {x y : Plane} (h : F y < F x) : fderiv ℝ F x ≠ 0 := by
  intro hz
  let L : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x y
  have hL : HasDerivAt L (y - x) 0 := AffineMap.hasDerivAt_lineMap
  have ht := ((hd.differentiable (by decide)) (L 0)).hasFDerivAt.comp_hasDerivAt 0 hL
  have hs := (hc.comp_affineMap L).le_slope_of_hasDerivAt (by simp) (by simp)
    (show (0 : ℝ) < 1 by norm_num) ht
  simp [L, slope_def_field, hz] at hs
  linarith

lemma exhaust_inside {Ω : Set Plane} (hΩ : IsConvexDomain Ω) (P : Set Plane → Prop)
    (h : ∀ K : Set Plane, IsCompact K → K.Nonempty → K ⊆ Ω →
      ∃ U : Set Plane, P U ∧ K ⊆ U ∧ closure U ⊆ Ω) :
    ∃ D : ℕ → Set Plane, (∀ n, P (D n)) ∧ (∀ n, closure (D n) ⊆ D (n+1)) ∧
      ⋃ n, D n = Ω := by
  classical
  let : LocallyCompactSpace Ω := hΩ.1.locallyCompactSpace
  have hσ : IsSigmaCompact Ω := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K, hK, hcov⟩ := hσ
  obtain ⟨x, hx⟩ := hΩ.2.1
  let S := {U : Set Plane // closure U ⊆ Ω}
  have hstep : ∀ (n : ℕ) (U : S), ∃ V : S,
      P V.val ∧ closure U.val ⊆ V.val ∧ K n ⊆ V.val := by
    intro n U
    have hb := hΩ.2.2.1.subset (subset_closure.trans U.property)
    have hs : K n ⊆ Ω := (subset_iUnion K n).trans hcov.subset
    obtain ⟨V, hV, hi, hcl⟩ := h (insert x (closure U.val ∪ K n))
      ((hb.isCompact_closure.union (hK n)).insert x) ⟨x, mem_insert _ _⟩
      (insert_subset hx (union_subset U.property hs))
    exact ⟨⟨V, hcl⟩, hV, fun z hz => hi (Or.inr (Or.inl hz)), fun z hz => hi (Or.inr (Or.inr hz))⟩
  choose f hf using hstep
  let u : ℕ → S := Nat.rec (motive := fun _ => S) ⟨∅, by simp⟩ f
  refine ⟨fun n => (u (n + 1)).val, fun n => (hf n (u n)).1,
    fun n => (hf (n+1) (u (n+1))).2.1, Subset.antisymm ?_ ?_⟩
  · exact iUnion_subset fun n => subset_closure.trans (u (n+1)).property
  · exact hcov.symm.subset.trans (iUnion_mono fun n => (hf n (u n)).2.2)

lemma smooth_exhaust {Ω : Set Plane} (hΩ : IsConvexDomain Ω) :
    ∃ D : ℕ → Set Plane, (∀ n, IsConvexDomain (D n) ∧
      ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧ D n = {x | 0 < w x} ∧
        ∀ x ∈ frontier (D n), fderiv ℝ w x ≠ 0) ∧
      (∀ n, closure (D n) ⊆ D (n+1)) ∧ ⋃ n, D n = Ω := by
  apply exhaust_inside hΩ (fun U => IsConvexDomain U ∧
      ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧ U = {x | 0 < w x} ∧
        ∀ x ∈ frontier U, fderiv ℝ w x ≠ 0)
  intro K hK hn hs
  obtain ⟨F, c, hd, hc, hi, ho⟩ := smooth_inside hΩ hK hn hs
  let D := {z | F z < c}
  have hcl : closure D ⊆ Ω := (closure_minimal
    (show D ⊆ {z | F z ≤ c} from fun z hz => (show F z < c from hz).le)
    (isClosed_le hd.continuous continuous_const)).trans ho
  obtain ⟨y, hy⟩ := hn
  have hD : IsConvexDomain D :=
    ⟨isOpen_lt hd.continuous continuous_const, ⟨y, hi hy⟩,
      hΩ.2.2.1.subset (subset_closure.trans hcl), by simpa [D] using hc.convexOn.convex_lt c⟩
  refine ⟨D, ⟨hD, fun z => c - F z, contDiff_const.sub hd, ?_, ?_⟩, hi, hcl⟩
  · ext z
    simp [D]
  · intro z hz
    have he : F z = c := frontier_lt_subset_eq hd.continuous continuous_const hz
    rw [fderiv_const_sub, neg_ne_zero]
    exact regular_level hd hc.convexOn (y := y) (by rw [he]; exact hi hy)

-- A test supported on an inner domain has unchanged quotients.
lemma transfer {D Ω : Set Plane} {v : Plane → ℝ}
    (hs : D ⊆ Ω) (hv : DirichletTest D v) :
    DirichletTest Ω v ∧ energy Ω v = energy D v ∧
      squaredMass Ω v = squaredMass D v ∧ (∫ x in Ω, v x) = ∫ x in D, v x := by
  have hD := hv.2.2.1
  have hΩ := hD.trans hs
  have hsub : Function.support (fun x => v x ^ 2) ⊆ D := by
    intro x hx
    exact hD (subset_tsupport v (fun he => hx (by simp [he])))
  have hm : squaredMass Ω v = squaredMass D v := by
    unfold squaredMass
    rw [setIntegral_eq_integral_of_support_subset (hsub.trans hs),
      setIntegral_eq_integral_of_support_subset hsub]
  refine ⟨⟨hv.1, hv.2.1, hΩ, hv.2.2.2.trans_eq hm.symm⟩, ?_, hm, ?_⟩
  · unfold energy
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [grad_zero hΩ hx]), setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [grad_zero hD hx])]
  · rw [setIntegral_eq_integral_of_support_subset ((subset_tsupport v).trans hΩ),
      setIntegral_eq_integral_of_support_subset ((subset_tsupport v).trans hD)]

lemma eigen_le_rayleigh {D : Set Plane} {v : Plane → ℝ} (hv : DirichletTest D v) :
    firstEigenvalue D ≤ energy D v / squaredMass D v := by
  unfold firstEigenvalue
  refine csInf_le ⟨0, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact div_nonneg (energy_nonneg _ _) hw.2.2.2.le

lemma eigen_anti {D Ω : Set Plane} (hD : IsConvexDomain D) (hs : D ⊆ Ω) :
    firstEigenvalue Ω ≤ firstEigenvalue D := by
  obtain ⟨v, hv, _, _⟩ := exists_dirichletTest_pos hD.1 hD.2.1
  unfold firstEigenvalue
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hw', he, hm, _⟩ := transfer hs hw
  rw [← he, ← hm]
  exact eigen_le_rayleigh hw'

lemma rigidity_mono {D Ω : Set Plane} (hD : IsConvexDomain D) (hΩ : IsConvexDomain Ω)
    (hl : 0 < firstEigenvalue Ω) (hs : D ⊆ Ω) :
    torsionalRigidity D ≤ torsionalRigidity Ω := by
  obtain ⟨v, hv, he, _⟩ := exists_dirichletTest_pos hD.1 hD.2.1
  unfold torsionalRigidity
  refine csSup_le ⟨_, v, hv, he, rfl⟩ ?_
  rintro _ ⟨w, hw, he', rfl⟩
  obtain ⟨hw', hwE, _, hwI⟩ := transfer hs hw
  have h := (variation hΩ hl hw'.1 hw'.2.1 hw'.2.2.1).2
  rw [hwE, hwI] at h
  exact (div_le_iff₀ he').mpr h

-- Compact capture is sufficient for convergence of both extrema. There
-- is no regularity assumption on the boundary and no minimizing sequence
-- has to converge in a function space.
lemma compact_limits {ι : Type*} {l : Filter ι} {D : ι → Set Plane} {Ω : Set Plane}
    (hΩ : IsConvexDomain Ω) (hl : 0 < firstEigenvalue Ω)
    (hd : ∀ᶠ i in l, IsConvexDomain (D i) ∧ D i ⊆ Ω)
    (hcap : ∀ K : Set Plane, IsCompact K → K ⊆ Ω → ∀ᶠ i in l, K ⊆ D i) :
    Tendsto (fun i => firstEigenvalue (D i)) l (𝓝 (firstEigenvalue Ω)) ∧
    Tendsto (fun i => torsionalRigidity (D i)) l (𝓝 (torsionalRigidity Ω)) := by
  have htest (v : Plane → ℝ) (hv : DirichletTest Ω v) :
      ∀ᶠ t in l, DirichletTest (D t) v ∧
        energy (D t) v = energy Ω v ∧
        squaredMass (D t) v = squaredMass Ω v ∧
        (∫ x in (D t), v x) = ∫ x in Ω, v x := by
    filter_upwards [hcap _ hv.2.1 hv.2.2.1, hd] with t hs ht
    have h2 : Function.support (fun x => v x ^ 2) ⊆ tsupport v := by
      intro x hx
      exact subset_tsupport v (fun he => hx (by simp [he]))
    have hm' : squaredMass (D t) v = squaredMass Ω v := by
      unfold squaredMass
      rw [setIntegral_eq_integral_of_support_subset (h2.trans hs),
        setIntegral_eq_integral_of_support_subset (h2.trans hv.2.2.1)]
    have hv' : DirichletTest (D t) v :=
      ⟨hv.1, hv.2.1, hs, hv.2.2.2.trans_eq hm'.symm⟩
    obtain ⟨_, h1, _, h3⟩ := transfer (ht.2) hv'
    exact ⟨hv', h1.symm, hm', h3.symm⟩
  obtain ⟨v, hv, he, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    filter_upwards [hd] with t ht
    exact ha.trans_le (eigen_anti (ht.1) (ht.2))
  · intro b hb
    unfold firstEigenvalue at hb
    obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := exists_lt_of_csInf_lt
      (s := {q | ∃ w : Plane → ℝ, DirichletTest Ω w ∧ q = energy Ω w / squaredMass Ω w})
      ⟨_, v, hv, rfl⟩ hb
    filter_upwards [htest w hw] with t h
    have hq := eigen_le_rayleigh h.1
    rw [h.2.1, h.2.2.1] at hq
    exact hq.trans_lt hw'
  · intro a ha
    unfold torsionalRigidity at ha
    obtain ⟨_, ⟨w, hw, he', rfl⟩, hw'⟩ := exists_lt_of_lt_csSup
      (s := {q | ∃ w : Plane → ℝ, DirichletTest Ω w ∧ 0 < energy Ω w ∧
        q = (∫ x in Ω, w x)^2 / energy Ω w}) ⟨_, v, hv, he, rfl⟩ ha
    filter_upwards [htest w hw, hd] with t h ht
    have hq := (variation (ht.1) (hl.trans_le (eigen_anti (ht.1) (ht.2)))
      h.1.1 h.1.2.1 h.1.2.2.1).2
    rw [h.2.1, h.2.2.2] at hq
    exact hw'.trans_le ((div_le_iff₀ he').mpr hq)
  · intro b hb
    filter_upwards [hd] with t ht
    exact (rigidity_mono (ht.1) hΩ hl (ht.2)).trans_lt hb

lemma exhaustion_convergence {Ω : Set Plane} (hΩ : IsConvexDomain Ω)
    (hl : 0 < firstEigenvalue Ω) {D : ℕ → Set Plane}
    (hD : ∀ n, IsConvexDomain (D n)) (hmono : Monotone D) (hcov : ⋃ n, D n = Ω) :
    Tendsto (fun n => (volume (D n)).toReal) atTop (𝓝 (volume Ω).toReal) ∧
    Tendsto (fun n => firstEigenvalue (D n)) atTop (𝓝 (firstEigenvalue Ω)) ∧
    Tendsto (fun n => torsionalRigidity (D n)) atTop (𝓝 (torsionalRigidity Ω)) ∧
    Tendsto (fun n => polyaFunctional (D n)) atTop (𝓝 (polyaFunctional Ω)) := by
  have hcap (K : Set Plane) (hk : IsCompact K) (hs : K ⊆ Ω) : ∀ᶠ n in atTop, K ⊆ D n := by
    obtain ⟨m, h⟩ := hk.elim_directed_cover D (fun n => (hD n).1)
      (hs.trans hcov.symm.subset) hmono.directed_le
    exact (eventually_ge_atTop m).mono fun _ hi => h.trans (hmono hi)
  have hd : ∀ᶠ i in atTop, IsConvexDomain (D i) ∧ D i ⊆ Ω :=
    Eventually.of_forall fun i => ⟨hD i, (subset_iUnion D i).trans hcov.subset⟩
  obtain ⟨hEV, hT⟩ := compact_limits hΩ hl hd hcap
  obtain ⟨hv, hf⟩ := volume_pos_and_lt_top_of_isConvexDomain hΩ
  have hm := tendsto_measure_iUnion_atTop (μ := volume) hmono
  rw [hcov] at hm
  have ha := (ENNReal.tendsto_toReal hf.ne).comp hm
  exact ⟨ha, hEV, hT, (hEV.mul hT).div ha hv.ne'⟩

-- Smooth inner exhaustion with simultaneous convergence in the original
-- variational definitions. It is independent of all four hypotheses.
theorem smooth_variational_exhaustion {Ω : Set Plane} (hΩ : IsConvexDomain Ω) :
    ∃ D : ℕ → Set Plane,
      (∀ n, IsConvexDomain (D n) ∧ ∃ w : Plane → ℝ, ContDiff ℝ ∞ w ∧
        D n = {x | 0 < w x} ∧ ∀ x ∈ frontier (D n), fderiv ℝ w x ≠ 0) ∧
      (∀ n, closure (D n) ⊆ D (n+1)) ∧ (⋃ n, D n) = Ω ∧
      Tendsto (fun n => (volume (D n)).toReal) atTop (𝓝 (volume Ω).toReal) ∧
      Tendsto (fun n => firstEigenvalue (D n)) atTop (𝓝 (firstEigenvalue Ω)) ∧
      Tendsto (fun n => torsionalRigidity (D n)) atTop (𝓝 (torsionalRigidity Ω)) ∧
      Tendsto (fun n => polyaFunctional (D n)) atTop (𝓝 (polyaFunctional Ω)) := by
  obtain ⟨D, hD, hn, hu⟩ := smooth_exhaust hΩ
  have hm : Monotone D := monotone_nat_of_le_succ fun n => subset_closure.trans (hn n)
  exact ⟨D, hD, hn, hu, exhaustion_convergence hΩ (eigenvalue_pos hΩ)
    (fun n => (hD n).1) hm hu⟩

section Web

variable {D : Set Plane} {L P : ℝ}

-- The trial Lw - w²/2 uses a smooth approximation w to the truncated
-- distance. Its gradient costs at most the squared distance deficit.
lemma web_energy (hD : IsConvexDomain D) (hl : 0 < firstEigenvalue D)
    {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ D)
    (hg : ∀ x, (∑ i : Fin 2, (fderiv ℝ w x (Pi.single i (1 : ℝ)))^2) ≤ 1) (L : ℝ) :
    L ^ 2 * (volume D).toReal - 2 * (∫ x in D, (L - w x)^2) ≤ torsionalRigidity D := by
  let v := fun x => L * w x - (1/2) * w x ^ 2
  have hv : ContDiff ℝ ∞ v := (contDiff_const.mul hw).sub (contDiff_const.mul (hw.pow 2))
  have hvs : tsupport v ⊆ D := by
    refine Subset.trans (b := tsupport w) (closure_minimal ?_ (isClosed_tsupport w)) hs
    intro x hx
    apply subset_tsupport
    intro hz
    exact hx (by simp [v, hz])
  have hk : HasCompactSupport v := hD.2.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hvs.trans subset_closure)
  have hi : IntegrableOn (fun x => (L - w x)^2) D volume :=
    bounded_int hD ((continuous_const.sub hw.continuous).pow 2)
  have hev : energy D v ≤ ∫ x in D, (L - w x)^2 := by
    refine setIntegral_mono_on (grad_int hD hv) hi hD.1.measurableSet ?_
    intro x _
    have dw := (hw.differentiable (by decide) x).hasFDerivAt
    have dv := (dw.const_mul L).sub ((dw.pow 2).const_mul (1/2))
    have dvi (i : Fin 2) : fderiv ℝ v x (Pi.single i (1 : ℝ)) =
        (L - w x) * fderiv ℝ w x (Pi.single i (1 : ℝ)) := by
      change fderiv ℝ ((fun y => L * w y) - (fun y => (1/2) * w y ^ 2)) x _ = _
      rw [dv.fderiv]
      simp [smul_eq_mul]
      ring
    simp only [dvi, mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (hg x)
  have hsum : 2 * (∫ x in D, v x) + (∫ x in D, (L - w x)^2) =
      L^2 * (volume D).toReal := by
    rw [← integral_const_mul, ← integral_add ((bounded_int hD hv.continuous).const_mul _) hi]
    have he : (fun x => 2 * v x + (L - w x)^2) = fun _ => L^2 := by
      ext x
      dsimp [v]
      ring
    rw [he]
    simp [Measure.real, mul_comm]
  have ht := (variation hD hl hv hk hvs).2
  have hdual : 2 * (∫ x in D, v x) ≤ torsionalRigidity D + energy D v := by
    by_contra! h
    have he := energy_nonneg D v
    have hT := (polyaFunctional_le_one_of_pos_eigenvalue hD hl).1
    have hsq := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [hsq, ht, sq_nonneg (torsionalRigidity D - energy D v)]
  linarith only [hdual, hsum, hev]

lemma web_approx (hD : IsConvexDomain D) (hL : 0 < L) {d : Plane → ℝ}
    (hc : Continuous d) (hd : ∀ x, 0 ≤ d x)
    (hi : (∫ x in D, (L - min L (d x))^2) < P * L ^ 3 / 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Plane → ℝ, Continuous w →
      (∀ x, |w x - min L (d x)| ≤ ε) →
      (∫ x in D, (L - w x)^2) < P * L ^ 3 / 3 := by
  let A := (volume D).toReal
  let I := ∫ x in D, (L - min L (d x)) ^ 2
  have hlim : Continuous (fun e : ℝ => I + (2*L+e)*e*A) := by fun_prop
  have he0 : I + (2*L+0)*0*A < P * L ^ 3 / 3 := by simpa [I] using hi
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hlt : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), I + (2*L+e)*e*A < P * L ^ 3 / 3 :=
    (hlim.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) (gt_mem_nhds he0)
  obtain ⟨ε, he, hgap⟩ := (hpos.and hlt).exists
  change 0 < ε at he
  change I + (2*L+ε)*ε*A < _ at hgap
  refine ⟨ε, he, fun w hw hw' => lt_of_le_of_lt ?_ hgap⟩
  have hiw : IntegrableOn (fun x => (L-w x)^2) D volume :=
    bounded_int hD ((continuous_const.sub hw).pow 2)
  have hid : IntegrableOn (fun x => (L-min L (d x))^2) D volume :=
    bounded_int hD ((continuous_const.sub (continuous_const.min hc)).pow 2)
  have hic : IntegrableOn (fun _ => (2*L+ε)*ε) D volume := bounded_int hD continuous_const
  have hcval : (2*L+ε)*ε*A = ∫ _ in D, (2*L+ε)*ε := by simp [A, Measure.real, mul_comm]
  dsimp [I]
  rw [hcval, ← integral_add hid hic]
  apply setIntegral_mono_on hiw (hid.add hic) hD.1.measurableSet
  intro x _
  have hab := abs_le.mp (hw' x)
  have hu : min L (d x) ≤ L := min_le_left _ _
  have hb := le_min hL.le (hd x)
  have hsq : (L - w x)^2 ≤ (L - min L (d x) + ε)^2 := by
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ L - min L (d x) + ε by linarith)]
    exact abs_le.mpr ⟨by linarith [hab.2], by linarith [hab.1]⟩
  simp only [Pi.add_apply]
  linarith only [hsq, mul_nonneg hb he.le]

-- Strict Polya torsion-perimeter inequality from a linear collar estimate.
lemma torsion_perimeter (h4 : H4) (hD : IsConvexDomain D)
    (hl : 0 < firstEigenvalue D)
    (hs : ∃ w : Plane → ℝ, D = {x | 0 < w x} ∧
      ∀ x ∈ frontier D, ContDiffAt ℝ ∞ w x ∧ fderiv ℝ w x ≠ 0) :
    let P := (Measure.hausdorffMeasure 1 ((fun x : Plane =>
        (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))) '' frontier D)).toReal
    (volume D).toReal ^ 3 < 3 * torsionalRigidity D * P ^ 2 := by
  intro P
  let e : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let U := e '' D
  let d := fun x => Metric.infDist (e x) Uᶜ
  let A := (volume D).toReal
  let L := A/P
  obtain ⟨hP, hcoll⟩ := h4 D hD hs
  have hA : 0 < A := (volume_pos_and_lt_top_of_isConvexDomain hD).1
  have hL : 0 < L := div_pos hA hP
  have hc : Continuous d := (Metric.lipschitz_infDist_pt Uᶜ).continuous.comp e.continuous
  have hd : ∀ x, 0 ≤ d x := fun _ => Metric.infDist_nonneg
  obtain ⟨ε, he, ha⟩ := web_approx hD hL hc hd (collar hD hL hc hd hcoll)
  obtain ⟨ho, hb⟩ := lp_domain hD
  obtain ⟨w, hw, hs', hLip, herr⟩ := smooth_cap ho hb hL he
  obtain ⟨hv, ht, hg⟩ := cap_to_plane hw hs' hLip
  have hweb := web_energy hD hl hv ht hg L
  have herror := ha _ hv.continuous (fun x => herr (e x))
  have hlt : L ^ 2 * A - 2 * (P * L ^ 3 / 3) < torsionalRigidity D :=
    lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_left herror two_pos) _) hweb
  change A ^ 3 < _
  change 0 < P at hP
  dsimp [L] at hlt
  field_simp at hlt
  linarith only [hlt]

end Web

-- Transfer the levelwise perimeter inequality to the cubic-root coordinate.
set_option maxHeartbeats 1500000 in
lemma upper_bound (h3 : H3) (h4 : H4) {Ω : Set Plane} {u : Plane → ℝ} {M : ℝ}
    (hΩ : IsConvexDomain Ω) (hc : Continuous u) (hp : ∀ x, 0 < u x ↔ x ∈ Ω)
    (hz : ∀ x ∉ Ω, u x = 0) (hd : ∀ x ∈ Ω, ContDiffAt ℝ ∞ u x)
    (hpde : ∀ x ∈ Ω, (∑ i : Fin 2, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i (1 : ℝ))) x
      (Pi.single i (1 : ℝ))) = -1)
    (hb : ∀ x, u x ≤ M) (he : ∃ x ∈ Ω, u x = M)
    (hl : 0 < firstEigenvalue Ω)
    (ht : torsionalRigidity Ω ≤ ∫ x in Ω, u x)
    (sub : ∀ t ∈ Ioo 0 M, IsConvexDomain {x | t < u x} →
      torsionalRigidity {x | t < u x} ≤ ∫ x in {x | t < u x}, (u x - t))
    (hr : ∀ h : ℝ → ℝ, Continuous h →
      firstEigenvalue Ω * (∫ t in (0:ℝ)..M, ((volume.restrict Ω) {x | t < u x}).toReal *
          (2 * (∫ s in (0:ℝ)..t, h s) * h t)) ≤
        ∫ t in (0:ℝ)..M, ((volume.restrict Ω) {x | t < u x}).toReal * (h t)^2) :
    polyaFunctional Ω < Real.pi ^ 2 / 12 := by
  let S := fun t => ((volume.restrict Ω) {x | t < u x}).toReal
  obtain ⟨hs, hlev⟩ := h3 Ω u M hΩ hc hp hz hd hpde hb he
  obtain ⟨x₀, hx₀, heq⟩ := he
  have hm : 0 < M := ((hp x₀).mpr hx₀).trans_eq heq
  have hv := volume_pos_and_lt_top_of_isConvexDomain hΩ
  have hmeas (t : ℝ) : MeasurableSet {x | t < u x} :=
    measurableSet_lt measurable_const hc.measurable
  have hinc (t : ℝ) (ht : 0 ≤ t) : {x | t < u x} ⊆ Ω :=
    fun x hx => (hp x).mp (ht.trans_lt hx)
  have heS (t : ℝ) (ht : 0 ≤ t) : S t = (volume {x | t < u x}).toReal := by
    unfold S
    rw [Measure.restrict_apply (hmeas t), inter_eq_left.mpr (hinc t ht)]
  have hS0 : S 0 = (volume Ω).toReal := by
    rw [heS 0 le_rfl, show {x | 0 < u x} = Ω from Set.ext hp]
  have hΩt (t : ℝ) (htm : t ∈ Ioo 0 M) : IsConvexDomain {x | t < u x} := by
    refine ⟨isOpen_lt continuous_const hc, ⟨x₀, htm.2.trans_eq heq.symm⟩,
      hΩ.2.2.1.subset (hinc t htm.1.le), (hlev t htm).1⟩
  have hSp (t : ℝ) (htm : t ∈ Ioo 0 M) : 0 < S t := by
    rw [heS t htm.1.le]
    exact (volume_pos_and_lt_top_of_isConvexDomain (hΩt t htm)).1
  have htail (t : ℝ) (htm : t ∈ Ioo 0 M) :
      torsionalRigidity {x | t < u x} ≤ ∫ s in t..M, S s := by
    let D := {x | t < u x}
    have hD := hΩt t htm
    let _ : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr (volume_pos_and_lt_top_of_isConvexDomain hD).2.ne
    have htm' := sub_pos.mpr htm.2
    have hb' : ∀ᵐ x ∂volume.restrict D, u x - t ∈ Icc 0 (M-t) := by
      filter_upwards [ae_restrict_mem (hmeas t)] with x hx
      exact ⟨sub_nonneg.mpr (le_of_lt hx), sub_le_sub_right (hb x) _⟩
    have hc' := layer (hc.sub continuous_const).measurable htm' hb'
      (continuous_const (y := (1:ℝ)))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hc'
    refine (sub t htm hD).trans_eq (hc'.trans ?_)
    have hshift := intervalIntegral.integral_comp_add_right S (a := 0) (b := M-t) t
    rw [zero_add, sub_add_cancel] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr_Ioo_of_le htm'.le
    intro s hs'
    have hset : {x | s < u x - t} = {x | s+t < u x} := by
      ext x
      change s < u x - t ↔ s + t < u x
      exact lt_sub_iff_add_lt
    have hset' : {x | s+t < u x} ⊆ D :=
      fun x hx => lt_trans (lt_add_of_pos_left _ hs'.1) hx
    dsimp only [Pi.sub_apply]
    rw [hset, Measure.restrict_apply (hmeas _), inter_eq_left.mpr hset',
      heS _ (add_pos hs'.1 htm.1).le]
  have hflux (t : ℝ) (htm : t ∈ Ioo 0 M) :
      DifferentiableAt ℝ S t ∧ S t ^ 2 < 3 * (∫ x in t..M, S x) * (-deriv S t) := by
    obtain ⟨_, hreg, hdiff, hP⟩ := hlev t htm
    refine ⟨hdiff, ?_⟩
    let D := {x | t < u x}
    let P := (Measure.hausdorffMeasure 1 ((fun x : Plane =>
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2))) '' frontier D)).toReal
    have hweb : (volume D).toReal ^ 3 < 3 * torsionalRigidity D * P ^ 2 := by
      apply torsion_perimeter h4 (hΩt t htm)
        (hl.trans_le (eigen_anti (hΩt t htm) (hinc _ htm.1.le)))
      refine ⟨fun x => u x - t, ?_, ?_⟩
      · ext x
        change t < u x ↔ 0 < u x - t
        exact sub_pos.symm
      intro x hx
      have hi : closure D ⊆ {x | t ≤ u x} :=
        closure_minimal (fun z hz => (show t < u z from hz).le) (isClosed_le continuous_const hc)
      have hxΩ := (hp x).mp (htm.1.trans_le (hi (frontier_subset_closure hx)))
      refine ⟨(hd x hxΩ).sub contDiffAt_const, ?_⟩
      rw [fderiv_sub_const]
      exact hreg x hx
    rw [show (volume D).toReal = S t from (heS t htm.1.le).symm] at hweb
    have hi : 0 < ∫ x in t..M, S x := by
      have hprod : 0 < 3 * torsionalRigidity D * P ^ 2 :=
        (pow_pos (hSp t htm) _).trans hweb
      have hT : 0 < torsionalRigidity D := by
        by_contra! hn
        exact (not_le.mpr hprod) (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (sq_nonneg _))
      exact hT.trans_le (htail t htm)
    apply lt_of_mul_lt_mul_left _ (hSp t htm).le
    have hmain := hweb.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htail t htm) (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg _))
    have hprod := hmain.trans_le (mul_le_mul_of_nonneg_left hP
      (mul_nonneg (by norm_num) hi.le))
    linarith only [hprod]
  have hS0p : 0 < S 0 := hv.1.trans_eq hS0.symm
  obtain ⟨hT, y, hy, hy0, hyM, hpos, hdy⟩ := level_coordinate hm hs hS0p hSp hflux
  have hbound := trig_upper hS0p hT hm hl hs hy hy0 hyM hpos hdy hr
  change firstEigenvalue Ω * (∫ x in 0..M, S x) / S 0 < _ at hbound
  rw [hS0] at hbound
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hv.2.ne
  have hb' : ∀ᵐ x ∂volume.restrict Ω, u x ∈ Icc 0 M :=
    (ae_restrict_mem hΩ.1.measurableSet).mono fun x hx => ⟨((hp x).mpr hx).le, hb x⟩
  have hmass := layer hc.measurable hm hb' (continuous_const (y := (1:ℝ)))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmass
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht.trans_eq hmass) hl.le) hv.1.le) hbound

-- The Airy hypothesis is used only for the lower bound. Only the
-- upper bound needs the collar estimate.
theorem separate_bounds (h1 : H1) (h3 : H3) {Ω : Set Plane} (hΩ : IsConvexDomain Ω) :
    (H2 → π ^ 2 / 24 < polyaFunctional Ω) ∧
    (H4 → polyaFunctional Ω < π ^ 2 / 12) := by
  obtain ⟨u, hc, hz, hd, hpde⟩ := h1 Ω hΩ
  obtain ⟨hp, M, hb, he⟩ := poisson_positive hΩ hc hz hd hpde
  have hw := poisson_weak hd hpde
  obtain ⟨hs, hlev⟩ := h3 Ω u M hΩ hc hp hz hd hpde hb he
  have htan := tangent hp hd hb (fun t ht => (hlev t ht).1)
  have hg := gradient_estimate hΩ hc hp hd hb
    (gradient_rise hd hpde (fun x hx _ => htan x hx))
  have hm : 0 < M := by
    obtain ⟨x, hx⟩ := hΩ.2.1
    exact ((hp x).mpr hx).trans_le (hb x)
  have hpay := payne hΩ hm hp hd hw hb hg
  have hl : 0 < firstEigenvalue Ω := lt_of_lt_of_le (by positivity) hpay
  obtain ⟨ht, hr⟩ := variational_coordinate hΩ hm hl hc hp hd hw hb hs
  constructor
  · intro h2
    have hv := (volume_pos_and_lt_top_of_isConvexDomain hΩ).1
    have heff := efficiency h2 hΩ hc hp hz hd hpde hb he
    unfold polyaFunctional
    rw [ht, lt_div_iff₀ hv]
    have hstep := mul_lt_mul_of_pos_left heff hl
    rw [div_le_iff₀ (by positivity : 0 < 8 * M)] at hpay
    linarith only [hstep, mul_le_mul_of_nonneg_right hpay hv.le]
  · intro h4
    refine upper_bound h3 h4 hΩ hc hp hz hd hpde hb he hl ht.le ?_ hr
    intro t htm hD
    exact rigidity_le hD (fun x hx => (hp x).mp (htm.1.trans hx)) hc hd hw (t := t)
      (fun _ hx => hx)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2406_01778_R1.H1 := by
  intro h1 h2 h3 h4 Ω hΩ
  obtain ⟨lo, hi⟩ := separate_bounds h1 h3 hΩ
  exact ⟨lo h2, hi h4⟩

end OMA.R_arxiv_2406_01778_R1_H1_R1
