module

public import YMFlow.M1.Proofs.Ibp.Step
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Ibp

open YMFlow

variable {N : ℕ} {L : ℕ+}

theorem eLpNorm_two_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (f : Ω → ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h1 : ∀ x, ‖f x‖ₑ ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal (f x ^ 2) := by
    intro x
    rw [Real.enorm_eq_ofReal_abs]
    simp only [ENNReal.toReal_ofNat]
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [h1]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

theorem integrable_of_continuous (μ : Measure (Field (Torus L) (SU N))) [IsFiniteMeasure μ]
    {g : Field (Torus L) (SU N) → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem l2_step (μ : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure μ]
    (u u1 u2 h : Field (Torus L) (SU N) → ℝ) (hu : Continuous u) (hu1 : Continuous u1)
    (hu2 : Continuous u2) (hh : Continuous h) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ U, |u1 U * h U - u2 U| ≤ K)
    (hid : ∫ U, u1 U ^ 2 ∂μ = ∫ U, u U * (u1 U * h U - u2 U) ∂μ) :
    eLpNorm u1 2 μ ^ 2 ≤ ENNReal.ofReal K * eLpNorm u 2 μ := by
  rw [eLpNorm_two_sq]
  have hi1 : Integrable (fun U => u1 U ^ 2) μ := integrable_of_continuous μ (hu1.pow 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun U => sq_nonneg _)]
  have hi2 : Integrable (fun U => u U * (u1 U * h U - u2 U)) μ :=
    integrable_of_continuous μ (hu.mul ((hu1.mul hh).sub hu2))
  have hi3 : Integrable (fun U => K * |u U|) μ :=
    integrable_of_continuous μ (continuous_const.mul hu.abs)
  have hle : ∫ U, u1 U ^ 2 ∂μ ≤ K * ∫ U, |u U| ∂μ := by
    rw [hid, ← integral_const_mul]
    refine integral_mono hi2 hi3 fun U => ?_
    calc u U * (u1 U * h U - u2 U) ≤ |u U * (u1 U * h U - u2 U)| := le_abs_self _
      _ = |u U| * |u1 U * h U - u2 U| := abs_mul _ _
      _ ≤ |u U| * K := mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
      _ = K * |u U| := mul_comm _ _
  refine (ENNReal.ofReal_le_ofReal hle).trans ?_
  rw [ENNReal.ofReal_mul hK]
  refine mul_le_mul_right ?_ _
  have hi4 : Integrable u μ := integrable_of_continuous μ hu
  have : ENNReal.ofReal (∫ U, |u U| ∂μ) = eLpNorm u 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi4]
    simp only [Real.norm_eq_abs]
  rw [this]
  exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hu.aestronglyMeasurable

end YMFlow.M1.Ibp
