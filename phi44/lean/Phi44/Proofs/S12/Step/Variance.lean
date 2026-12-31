module

public import Phi44.Defs.S12.WeakCalculus
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-! Conditional variance and squared error about a prescribed conditional value,
as used at paper lines 4379–4383. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.S12Step

open TwoGrad

variable {ι : Type*} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

/-- At each posterior, the mean is the orthogonal projection onto constants. -/
theorem conditional_sq_error {F : (ι → ℝ) → ℂ} (hF : MemLp F 2 μ) (a : ℂ) :
    (∫⁻ φ, ‖F φ - a‖ₑ ^ 2 ∂μ) =
      (∫⁻ φ, ‖F φ - ∫ x, F x ∂μ‖ₑ ^ 2 ∂μ) +
        ‖(∫ x, F x ∂μ) - a‖ₑ ^ 2 := by
  let m := ∫ x, F x ∂μ
  let H := fun φ => F φ - a
  let K := fun φ => F φ - m
  have ha : MemLp (fun _ : ι → ℝ => a) 2 μ := memLp_const _
  have hm : MemLp (fun _ : ι → ℝ => m) 2 μ := memLp_const _
  have hH : MemLp H 2 μ := hF.sub ha
  have hK : MemLp K 2 μ := hF.sub hm
  have hmean : ∫ φ, H φ ∂μ = m - a := by
    exact (integral_sub (hF.integrable (by norm_num)) (integrable_const a)).trans (by simp [m])
  have he (φ : ι → ℝ) : H φ - (∫ x, H x ∂μ) = K φ := by
    rw [hmean]
    simp only [H, K]
    abel
  have h := complex_variance_eq_sub hH
  simp_rw [he] at h
  rw [hmean, ← OneForm.sqNormReal hK, ← OneForm.sqNormReal hH] at h
  change sqNorm μ H = sqNorm μ K + ‖m - a‖ₑ ^ 2
  apply (ENNReal.toReal_eq_toReal_iff' (scalar_sqNorm_ne_top hH)
    (ENNReal.add_ne_top.mpr ⟨scalar_sqNorm_ne_top hK, ENNReal.pow_ne_top enorm_ne_top⟩)).mp
  rw [ENNReal.toReal_add (scalar_sqNorm_ne_top hK) (ENNReal.pow_ne_top enorm_ne_top),
    ENNReal.toReal_pow, toReal_enorm]
  change (sqNorm μ K).toReal = (sqNorm μ H).toReal - ‖m - a‖ ^ 2 at h
  linarith only [h]

end Phi44.Proofs.S12Step
