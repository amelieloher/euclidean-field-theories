module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional variance across a reverse step

The variance decomposition in Proposition 12.3, paper lines 4092–4096,
for complex observables and probability kernels.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.Transfers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Variance of a complex observable. -/
@[expose] public noncomputable def varianceC (μ : Measure X) (F : X → ℂ) : ℝ :=
  ∫ x, ‖F x - ∫ y, F y ∂μ‖ ^ 2 ∂μ

private theorem integrable_centered_sq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    Integrable (fun x => ‖F x - ∫ y, F y ∂μ‖ ^ 2) μ :=
  (hF.sub (memLp_const _)).integrable_norm_pow (by decide)

/-- The variance is the second moment minus the squared mean. -/
public theorem varianceC_eq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    varianceC μ F = (∫ x, ‖F x‖ ^ 2 ∂μ) - ‖∫ x, F x ∂μ‖ ^ 2 := by
  let m := ∫ x, F x ∂μ
  have hi := hF.integrable (by norm_num)
  have hc : Integrable (fun x => F x * conj m) μ := hi.mul_const _
  have hs : Integrable (fun x => ‖F x‖ ^ 2) μ := hF.integrable_norm_pow (by decide)
  have hn : (m * conj m).re = ‖m‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  calc
    varianceC μ F =
        ∫ x, (‖F x‖ ^ 2 + ‖m‖ ^ 2 - 2 * (F x * conj m).re) ∂μ := by
      unfold varianceC
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [Complex.sq_norm, Complex.normSq_sub, m])
    _ = _ := by
      have hsum : Integrable (fun x => ‖F x‖ ^ 2 + ‖m‖ ^ 2) μ :=
        hs.add (integrable_const _)
      have hr : Integrable (fun x => (F x * conj m).re) μ := hc.re
      have hre : (∫ x, (F x * conj m).re ∂μ) = (∫ x, F x * conj m ∂μ).re :=
        integral_re hc
      rw [integral_sub hsum (hr.const_mul (2 : ℝ)),
        integral_add hs (integrable_const _), integral_const_mul, hre,
        integral_mul_const, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
      change _ + ‖m‖ ^ 2 - 2 * (m * conj m).re = _ - ‖m‖ ^ 2
      rw [hn]
      ring

/-- The nonnegative lower integral of the centered square agrees with the real
variance, for a square-integrable observable. -/
public theorem lintegral_centered_sq (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → ℂ} (hF : MemLp F 2 μ) :
    (∫⁻ x, ‖F x - ∫ y, F y ∂μ‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (varianceC μ F) := by
  rw [varianceC, ofReal_integral_eq_lintegral_ofReal (integrable_centered_sq μ hF)
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- One step of the reverse martingale decomposition. Iteration splits the
conditional variance into the variances at successive links. -/
public theorem varianceC_comp (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Kernel Y X) [IsMarkovKernel κ]
    {F : X → ℂ} (hF : MemLp F 2 (κ ∘ₘ μ))
    (hκF : ∀ᵐ y ∂μ, MemLp F 2 (κ y))
    (hm : MemLp (fun y => ∫ x, F x ∂κ y) 2 μ) :
    varianceC (κ ∘ₘ μ) F =
      (∫ y, varianceC (κ y) F ∂μ) + varianceC μ (fun y => ∫ x, F x ∂κ y) := by
  let G (y : Y) := ∫ x, F x ∂κ y
  let s (y : Y) := ∫ x, ‖F x‖ ^ 2 ∂κ y
  have hFi := hF.integrable (by norm_num)
  have hFs : Integrable (fun x => ‖F x‖ ^ 2) (κ ∘ₘ μ) := hF.integrable_norm_pow (by decide)
  have hsi : Integrable s μ := by
    simpa only [s, Real.norm_of_nonneg (sq_nonneg _)] using
      Measure.integrable_integral_norm_of_integrable_comp hFs
  have hmean : ∫ x, F x ∂(κ ∘ₘ μ) = ∫ y, G y ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hFi ⊢
    exact Kernel.integral_comp hFi
  have hsecond : ∫ x, ‖F x‖ ^ 2 ∂(κ ∘ₘ μ) = ∫ y, s y ∂μ := by
    rw [Measure.comp_eq_comp_const_apply] at hFs ⊢
    exact Kernel.integral_comp hFs
  have hvariance : (∫ y, varianceC (κ y) F ∂μ) = ∫ y, (s y - ‖G y‖ ^ 2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hκF] with y hy
    exact varianceC_eq (κ y) hy
  rw [varianceC_eq _ hF, varianceC_eq μ hm, hmean, hsecond, hvariance,
    integral_sub hsi (hm.integrable_norm_pow (by decide))]
  ring

end Phi44.Proofs.Transfers
