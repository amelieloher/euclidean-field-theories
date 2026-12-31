module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Splitting a factored density on a product into a marginal and a conditional
For `CalRestrictedCoupling`, P2:L4782: the law of the new observations given the incoming field.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedCoupling

/-- A density which factors into a function of the first variable and a density in the second
splits the law into its first marginal and the normalized second density. -/
theorem lintegral_disintegrate {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (w ρ : α × β → ℝ≥0∞)
    (hw : Measurable w) (hρ : Measurable ρ) (a : α → ℝ≥0∞)
    (hwa : ∀ q v, w (q, v) = a q * ρ (q, v))
    (hZ : ∀ q, ∫⁻ v, ρ (q, v) ∂ν ≠ ⊤) (N : Kernel α β) [IsSFiniteKernel N]
    (hN : ∀ q, ∫⁻ v, ρ (q, v) ∂ν ≠ 0 →
      N q = (∫⁻ v, ρ (q, v) ∂ν)⁻¹ • ν.withDensity (fun v => ρ (q, v)))
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂(μ.prod ν).withDensity w =
      ∫⁻ q, ∫⁻ v, f (q, v) ∂N q ∂((μ.prod ν).withDensity w).map Prod.fst := by
  have hE : Measurable (fun q => ∫⁻ v, f (q, v) ∂N q) := hf.lintegral_kernel_prod_right'
  have hE' : Measurable (fun z : α × β => ∫⁻ v, f (z.1, v) ∂N z.1) := hE.comp measurable_fst
  rw [lintegral_map hE measurable_fst, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_withDensity_eq_lintegral_mul _ hw hE',
    lintegral_prod _ (hw.mul hf).aemeasurable, lintegral_prod _ (hw.mul hE').aemeasurable]
  refine lintegral_congr fun q => ?_
  change ∫⁻ v, w (q, v) * f (q, v) ∂ν = ∫⁻ v, w (q, v) * ∫⁻ v', f (q, v') ∂N q ∂ν
  have hρq : Measurable (fun v => ρ (q, v)) := hρ.comp measurable_prodMk_left
  have hfq : Measurable (fun v => f (q, v)) := hf.comp measurable_prodMk_left
  have h1 : ∫⁻ v, w (q, v) * f (q, v) ∂ν = a q * ∫⁻ v, ρ (q, v) * f (q, v) ∂ν := by
    rw [← lintegral_const_mul (a q) (f := fun v => ρ (q, v) * f (q, v)) (hρq.mul hfq)]
    exact lintegral_congr fun v => by rw [hwa, mul_assoc]
  have h2 : ∫⁻ v, w (q, v) * ∫⁻ v', f (q, v') ∂N q ∂ν =
      a q * ((∫⁻ v, ρ (q, v) ∂ν) * ∫⁻ v', f (q, v') ∂N q) := by
    rw [← lintegral_mul_const _ hρq,
      ← lintegral_const_mul (a q) (f := fun v => ρ (q, v) * ∫⁻ v', f (q, v') ∂N q)
        (hρq.mul_const _)]
    exact lintegral_congr fun v => by rw [hwa, mul_assoc]
  rw [h1, h2]
  congr 1
  by_cases h0 : ∫⁻ v, ρ (q, v) ∂ν = 0
  · rw [h0, zero_mul]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    exact ((lintegral_eq_zero_iff hρq).mp h0).mono fun v hv => by
      change ρ (q, v) * f (q, v) = 0
      rw [show ρ (q, v) = 0 from hv, zero_mul]
  · rw [hN q h0, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hρq hfq,
      smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (hZ q), one_mul]
    rfl

end SigmaModel.CalRestrictedCoupling
