import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1

/-!
Step Erdos820.erdos_820.variants.erdos_lower.R1.H1.R1.H1.R1.H2:
Chebyshev lower bound theta(y) >= y / 2 for all sufficiently large y.
Credit: @Qwert-ly
-/

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  rw [OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2, Filter.eventually_atTop]
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K : ℝ := max C 0 + 4
  refine ⟨Nat.ceil ((6 * K) ^ 2) + 1, fun y hy => ?_⟩
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hsq : (6 * K) ^ 2 ≤ (y : ℝ) := by
    have h1 : Nat.ceil ((6 * K) ^ 2) ≤ y := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hsqrt_ge : 6 * K ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hsq
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
  have hKy : K * Real.sqrt y ≤ (y : ℝ) / 6 := by
    have hmul : 6 * K * Real.sqrt y ≤ Real.sqrt y * Real.sqrt y :=
      mul_le_mul_of_nonneg_right hsqrt_ge hsqrt_pos.le
    rw [Real.mul_self_sqrt hy0] at hmul
    linarith
  have hlog_ub : Real.log ((y : ℝ) + 1) ≤ 4 * Real.sqrt y := by
    have hle4 : (y : ℝ) + 1 ≤ (2 * Real.sqrt y) ^ 2 := by
      calc (y : ℝ) + 1 ≤ 4 * y := by linarith
        _ = 4 * (Real.sqrt y ^ 2) := by rw [Real.sq_sqrt hy0]
        _ = (2 * Real.sqrt y) ^ 2 := by ring
    calc Real.log ((y : ℝ) + 1)
        ≤ Real.log ((2 * Real.sqrt y) ^ 2) := Real.log_le_log (by positivity) hle4
      _ = 2 * Real.log (2 * Real.sqrt y) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 * Real.sqrt y - 1) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.sqrt y)]
      _ ≤ 4 * Real.sqrt y := by linarith
  have hpsi := Chebyshev.psi_ge y
  have hdiff := hC y
  have hCK : C * Real.sqrt y ≤ (K - 4) * Real.sqrt y := by
    have hle : C ≤ K - 4 := by simp [K]
    exact mul_le_mul_of_nonneg_right hle hsqrt_pos.le
  have hl2 := Real.log_two_gt_d9
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  nlinarith
