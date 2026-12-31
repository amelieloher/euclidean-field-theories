module

public import Mathlib.MeasureTheory.Function.L2Space
import Phi44.Proofs.S1314.TwoGrad.ConditionalProduct
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Integrated conditional product bound

The variance estimate at line 5317 is uniform in the observing
field. Integrating the conditional Cauchy–Schwarz bound then
controls the squared norm used at line 5319.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

/-- Integrated conditional product estimate with true conditional
integrals and a uniform bound on the conditional centered moment. -/
public theorem conditional_product_sq_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (κ : Kernel Y X) [IsMarkovKernel κ]
    (θ u : X → ℂ) (hθ : MemLp θ 2 (κ ∘ₘ ν)) (hu : MemLp u 2 (κ ∘ₘ ν))
    {a v : ℝ} (_ha : 0 ≤ a) (hv : 0 ≤ v)
    (hB : ∀ x, ‖θ x‖ ≤ a)
    (hV : ∀ᵐ y ∂ν, ∫ x, ‖θ x - ∫ z, θ z ∂κ y‖ ^ 2 ∂κ y ≤ v) :
    (∫⁻ y, ‖∫ x, θ x * u x ∂κ y‖ₑ ^ 2 ∂ν) ≤
      ENNReal.ofReal (2 * a ^ 2) * (∫⁻ y, ‖∫ x, u x ∂κ y‖ₑ ^ 2 ∂ν) +
      ENNReal.ofReal (2 * v) * (∫⁻ x, ‖u x‖ₑ ^ 2 ∂κ ∘ₘ ν) := by
  let k := (κ : Y → Measure X)
  have hk : Measurable k := κ.measurable
  have he : ν.bind k = κ ∘ₘ ν := rfl
  have hL (f : X → ℂ) (hf : MemLp f 2 (κ ∘ₘ ν)) : ∀ᵐ y ∂ν, MemLp f 2 (κ y) := by
    have hI := Measure.ae_integrable_of_integrable_comp (OneForm.integrableNormSq hf)
    have hms := hk.aemeasurable.ae_of_bind (he.symm ▸ hf.aestronglyMeasurable.aemeasurable)
    filter_upwards [hI, hms] with y hi hm
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi
  have hS (y : Y) (hθy : MemLp θ 2 (κ y)) (huy : MemLp u 2 (κ y))
      (hV : (∫ x, ‖θ x - ∫ z, θ z ∂κ y‖ ^ 2 ∂κ y) ≤ v) :
      ‖∫ x, θ x * u x ∂κ y‖ ^ 2 ≤
        (2 * a ^ 2) * ‖∫ x, u x ∂κ y‖ ^ 2 + (2 * v) * (∫ x, ‖u x‖ ^ 2 ∂κ y) := by
    let A := a * ‖∫ x, u x ∂κ y‖
    let B := Real.sqrt v * Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂κ y)
    have h : ‖∫ x, θ x * u x ∂κ y‖ ≤ A + B :=
      calc
        ‖∫ x, θ x * u x ∂κ y‖ ≤ A +
            Real.sqrt (∫ x, ‖θ x - ∫ z, θ z ∂κ y‖ ^ 2 ∂κ y) *
              Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂κ y) := conditional_product_le _ _ _ hθy huy a (ae_of_all _ hB)
        _ ≤ A + B := by
          dsimp only [B]
          gcongr
    calc
      _ ≤ (A + B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h _
      _ ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith only [sq_nonneg (A - B)]
      _ = _ := by
        dsimp only [A, B]
        rw [mul_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
        ring
  have h' : ∀ᵐ y ∂ν, ‖∫ x, θ x * u x ∂κ y‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * a ^ 2) * ‖∫ x, u x ∂κ y‖ₑ ^ 2 +
        ENNReal.ofReal (2 * v) * (∫⁻ x, ‖u x‖ₑ ^ 2 ∂κ y) := by
    filter_upwards [hL θ hθ, hL u hu, hV] with y hθy huy hVy
    have h := ENNReal.ofReal_le_ofReal (hS y hθy huy hVy)
    have heq : ENNReal.ofReal (∫ x, ‖u x‖ ^ 2 ∂κ y) = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂κ y := by
      rw [ofReal_integral_eq_lintegral_ofReal (OneForm.integrableNormSq huy) (ae_of_all _ fun _ => sq_nonneg _)]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * a ^ 2), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * v),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ofReal_norm, heq] at h
  have hm : AEMeasurable (fun y => ‖∫ x, u x ∂κ y‖ₑ ^ 2) ν := by
    have hMeas := hu.aestronglyMeasurable
    have hh : (fun y => ∫ x, u x ∂κ y) =ᵐ[ν] fun y => ∫ x, hMeas.mk u x ∂κ y := by
      have hh' : u =ᵐ[ν.bind k] hMeas.mk u := hMeas.ae_eq_mk
      filter_upwards [Measure.ae_ae_of_ae_bind hk.aemeasurable hh'] with y hy
      exact integral_congr_ae hy
    exact ((hMeas.stronglyMeasurable_mk.integral_kernel.aemeasurable.congr hh.symm).enorm).pow_const _
  have hn : AEMeasurable (fun y => ∫⁻ x, ‖u x‖ₑ ^ 2 ∂κ y) ν :=
    (Measure.aemeasurable_lintegral ((he.symm ▸ hu).aestronglyMeasurable.aemeasurable.enorm.pow_const _)).comp_aemeasurable
      hk.aemeasurable
  refine (lintegral_mono_ae h').trans_eq ?_
  rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul'' _ hm, lintegral_const_mul'' _ hn,
    ← Measure.lintegral_bind hk.aemeasurable ((he.symm ▸ hu).aestronglyMeasurable.aemeasurable.enorm.pow_const _), he]

end Phi44.Proofs.TwoGrad
