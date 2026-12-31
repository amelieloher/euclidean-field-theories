module

public import SigmaModel.Statements.Prob.Kernels

/-! Proof of ProbDensityDisintegration, P2:L1866–1876, L5778.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbDensityDisintegration.proof : ProbDensityDisintegration.Stmt := by
  intro A X _ _ μ _ ν _ w K _ hw h0 hfin hK
  have hc : Measurable fun a => ∫⁻ x, w a x ∂ν := hw.lintegral_prod_right'
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((hw.indicator hs).aemeasurable),
    Measure.compProd_apply hs,
    lintegral_withDensity_eq_lintegral_mul₀ hc.aemeasurable
      (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
  refine lintegral_congr fun a => ?_
  have hsa : MeasurableSet (Prod.mk a ⁻¹' s) := measurable_prodMk_left hs
  have hu : (ν.withDensity (w a)) Set.univ = ∫⁻ x, w a x ∂ν := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := h0 a
  have h2 := hfin a
  rw [hu] at h1 h2
  simp only [Pi.mul_apply]
  rw [hK, normalize, Measure.smul_apply, smul_eq_mul, hu, ← mul_assoc,
    ENNReal.mul_inv_cancel h1 h2, one_mul, withDensity_apply _ hsa, ← lintegral_indicator hsa]
  rfl

end SigmaModel
