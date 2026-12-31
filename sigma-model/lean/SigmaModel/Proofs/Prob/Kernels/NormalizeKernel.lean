module

public import SigmaModel.Statements.Prob.Kernels

/-! Proof of ProbNormalizeKernel, P2:L1791–1798, L1866.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbNormalizeKernel.proof : ProbNormalizeKernel.Stmt := by
  intro A X _ _ ν _ w hw h0 hfin
  let μ (a : A) := ν.withDensity (w a)
  have hm : Measurable μ := measurable_withDensity hw
  have hnorm : Measurable (fun a => normalize (μ a)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [normalize, Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hm).inv.mul
      ((Measure.measurable_coe hs).comp hm)
  let K : Kernel A X := ⟨fun a => normalize (μ a), hnorm⟩
  have hK : ∀ a, K a = normalize (ν.withDensity (w a)) := by
    intro a
    simp only [K, Kernel.coe_mk, μ]
  refine ⟨K, ⟨fun a => ?_⟩, hK⟩
  rw [hK]
  exact isProbabilityMeasure_normalize (h0 a) (hfin a)

end SigmaModel
