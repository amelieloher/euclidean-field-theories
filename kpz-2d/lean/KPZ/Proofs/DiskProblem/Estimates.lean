module

public import KPZ.Proofs.DiskProblem.LogarithmicTail
import KPZ.Proofs.Sanity

/-!
# Cutoff profile estimates

The norm estimate for the Neumann series and the mass-one normalization of
the autocorrelation give the bounds of the proof of Proposition 5.4.
-/

open Filter MeasureTheory Set

namespace KPZ.DiskProblem

public noncomputable section

/-- On the unit disk, the cutoff solution is uniformly bounded by two. -/
theorem norm_cutoffSolution_le (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (x : Plane) (hx : ‖x‖ ≤ 1) : ‖cutoffSolution η v x‖ ≤ 2 := by
  rw [cutoffSolution_eq_neumannProfile η (hv.trans_lt (by norm_num)) x hx]
  exact ((neumannProfile (potentialProfile η) v).norm_coe_le_norm _).trans
    (norm_neumannProfile_le (potentialProfile η) hv)

/-- On the unit disk, the cutoff solution differs from one by an amount linear in the coupling. -/
theorem norm_cutoffSolution_sub_one_le (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (x : Plane) (hx : ‖x‖ ≤ 1) :
    ‖cutoffSolution η v x - 1‖ ≤ 2 * ‖v‖ * ‖potentialProfile η‖ := by
  rw [cutoffSolution_eq_neumannProfile η (hv.trans_lt (by norm_num)) x hx]
  exact ((neumannProfile (potentialProfile η) v - 1).norm_coe_le_norm
    ⟨‖x‖, norm_nonneg _, hx⟩).trans
    (norm_neumannProfile_sub_one_le (potentialProfile η) hv)

/-- For nonnegative coupling the entire cutoff profile is at least one on the disk. -/
theorem one_le_cutoffSolution (η : Mollifier) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1)
    (x : Plane) (hx : ‖x‖ ≤ 1) : 1 ≤ cutoffSolution η v x := by
  rw [cutoffSolution_eq_neumannProfile η hv x hx]
  exact one_le_neumannProfile (potentialProfile η) (potentialProfile_nonneg η) hv₀ hv _

private theorem norm_autocorr_le_profile (η : Mollifier) (x : Plane) (hx : ‖x‖ ≤ 1) :
    ‖η.autocorr x‖ ≤ ‖potentialProfile η‖ := by
  rw [diskAutocorr_radial η x (‖x‖ • diskAxis) (by
    rw [norm_smul, norm_diskAxis, mul_one, Real.norm_of_nonneg (norm_nonneg x)]),
    ← potentialProfile_apply η ⟨‖x‖, norm_nonneg _, hx⟩]
  exact (potentialProfile η).norm_coe_le_norm _

/-- The gradient is linearly small, with an extra radius factor at the origin. -/
theorem norm_gradient_cutoffSolution_le (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (x : Plane) (hx : ‖x‖ ≤ 1) :
    ‖gradient (cutoffSolution η v) x‖ ≤ 2 * ‖v‖ * ‖potentialProfile η‖ * ‖x‖ := by
  rw [gradient_cutoffSolution η (hv.trans_lt (by norm_num)), norm_smul, norm_neg, norm_mul]
  have hA : ‖segmentAverage (fun y => η.autocorr y * cutoffSolution η v y) x‖ ≤
      ‖potentialProfile η‖ * 2 := by
    rw [segmentAverage_apply]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖potentialProfile η‖ * 2) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have htx : ‖t • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
      rw [norm_smul, norm_mul, Real.norm_of_nonneg ht.1.le, ← one_mul (‖potentialProfile η‖ * 2)]
      exact mul_le_mul ht.2
        (mul_le_mul (norm_autocorr_le_profile η _ htx) (norm_cutoffSolution_le η hv _ htx)
          (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        zero_le_one
    · norm_num
  calc
    _ ≤ ‖v‖ * (‖potentialProfile η‖ * 2) * ‖x‖ := by gcongr
    _ = _ := by ring

/-- For nonnegative coupling, the cutoff flux is between the coupling and its quadratic correction. -/
theorem cutoffFlux_bounds (η : Mollifier) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2) :
    v ≤ cutoffFlux η v ∧ cutoffFlux η v ≤ v + (2 * ‖potentialProfile η‖) * v ^ 2 := by
  let ψ := cutoffSolution η v
  let M := 2 * ‖potentialProfile η‖
  have hp := integrable_cutoffSource η (hv.trans_lt (by norm_num))
  have hi : Integrable η.autocorr := by
    apply (contDiff_diskAutocorr η).continuous.integrable_of_hasCompactSupport
    exact HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) (1 / 4))
      Metric.isClosed_closedBall fun x hx => η.autocorr_eq_zero_of_lt
        (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx)
  have hlo : (∫ x, η.autocorr x) ≤ ∫ x, η.autocorr x * ψ x := by
    apply integral_mono hi hp
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · exact le_mul_of_one_le_right (diskAutocorr_nonneg η x)
        (one_le_cutoffSolution η hv₀ (hv.trans_lt (by norm_num)) x hx)
    · dsimp only
      rw [η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx]), zero_mul]
  have hhi : (∫ x, η.autocorr x * ψ x) ≤ ∫ x, η.autocorr x * (1 + M * v) := by
    apply integral_mono hp (hi.mul_const _)
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · apply mul_le_mul_of_nonneg_left _ (diskAutocorr_nonneg η x)
      have hh := norm_cutoffSolution_sub_one_le η hv x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hv₀, abs_le] at hh
      unfold M
      linarith only [hh.2]
    · dsimp only
      rw [η.autocorr_eq_zero_of_lt (by linarith only [not_le.mp hx]), zero_mul, zero_mul]
  rw [η.integral_autocorr] at hlo
  rw [integral_mul_const, η.integral_autocorr, one_mul] at hhi
  rw [cutoffFlux_eq]
  exact ⟨le_mul_of_one_le_right hv₀ hlo,
    (mul_le_mul_of_nonneg_left hhi hv₀).trans_eq (by unfold M; ring)⟩

end

end KPZ.DiskProblem
