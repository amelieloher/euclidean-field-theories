module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The conditional product estimate in Step 6

For a fixed posterior law, subtract the mean of the lifted test
and use Cauchy–Schwarz on the centered product. This is the
sitewise estimate underlying lines 5317–5320.
-/

open Filter MeasureTheory

namespace Phi44.Proofs.TwoGrad

variable {X : Type*} [MeasurableSpace X]

/-- A bounded amplitude times the fluctuation of a corrector can be
estimated using only the amplitude's conditional variance and the
corrector's conditional second moment. -/
public theorem conditional_product_le (μ : Measure X) [IsProbabilityMeasure μ]
    (θ u : X → ℂ) (hθ : MemLp θ 2 μ) (hu : MemLp u 2 μ)
    (a : ℝ) (hb : ∀ᵐ x ∂μ, ‖θ x‖ ≤ a) :
    ‖∫ x, θ x * u x ∂μ‖ ≤
      a * ‖∫ x, u x ∂μ‖ +
      Real.sqrt (∫ x, ‖θ x - ∫ y, θ y ∂μ‖ ^ 2 ∂μ) *
        Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) := by
  let m := ∫ x, θ x ∂μ
  let v (x : X) := θ x - m
  have hv : MemLp v 2 μ := hθ.sub (memLp_const m)
  have hvu : Integrable (fun x => v x * u x) μ := hv.integrable_mul hu
  have hmu : Integrable (fun x => m * u x) μ := (hu.integrable (by norm_num)).const_mul m
  have he (x : X) : θ x * u x = m * u x + v x * u x := by dsimp [v]; ring
  have hMb : ‖m‖ ≤ a := by
    exact (norm_integral_le_integral_norm θ).trans
      ((integral_mono_ae (hθ.integrable (by norm_num)).norm (integrable_const a) hb).trans_eq (by simp))
  have hcs := integral_mul_norm_le_Lp_mul_Lq (μ := μ)
    (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    (by simpa using hv : MemLp v (ENNReal.ofReal 2) μ)
    (by simpa using hu : MemLp u (ENNReal.ofReal 2) μ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  simp_rw [he]
  rw [integral_add hmu hvu, integral_const_mul]
  calc
    _ ≤ ‖m * (∫ x, u x ∂μ)‖ + ‖∫ x, v x * u x ∂μ‖ := norm_add_le _ _
    _ ≤ a * ‖∫ x, u x ∂μ‖ + ∫ x, ‖v x‖ * ‖u x‖ ∂μ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hMb (norm_nonneg _))
        (by simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => v x * u x))
    _ ≤ _ := add_le_add_right hcs _

end Phi44.Proofs.TwoGrad
