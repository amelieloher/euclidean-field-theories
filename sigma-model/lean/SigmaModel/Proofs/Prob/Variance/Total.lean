module

public import SigmaModel.Statements.Prob.Variance
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Kernel total variance, P2:L3592–3596. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbTotalVariance.proof : ProbTotalVariance.Stmt := by
  intro A X _ _ μ _ K _ f hf h₂
  let g := fun a => ∫ x, f (a, x) ∂K a
  let q := fun a => ∫ x, f (a, x) ^ 2 ∂K a
  have hq : Integrable q μ := by
    have h := (Measure.integrable_compProd_iff h₂.integrable_sq.aestronglyMeasurable).mp
      h₂.integrable_sq
    simpa [q, Real.norm_eq_abs, abs_sq] using h.2
  have hs : ∀ᵐ a ∂μ, MemLp (fun x => f (a, x)) 2 (K a) := by
    have h := (Measure.integrable_compProd_iff h₂.integrable_sq.aestronglyMeasurable).mp
      h₂.integrable_sq
    filter_upwards [h.1] with a ha
    exact (memLp_two_iff_integrable_sq
      (hf.comp measurable_prodMk_left).aestronglyMeasurable).mpr ha
  have hv : ∀ᵐ a ∂μ, variance (fun x => f (a, x)) (K a) = q a - g a ^ 2 := by
    filter_upwards [hs] with a ha
    exact variance_eq_sub ha
  have hg : MemLp g 2 μ := by
    have hgm : StronglyMeasurable g := hf.stronglyMeasurable.integral_kernel_prod_right'
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr
    apply hq.mono' (hgm.pow 2).aestronglyMeasurable
    filter_upwards [hv] with a ha
    have hn := variance_nonneg (fun x => f (a, x)) (K a)
    rw [ha] at hn
    simpa [Real.norm_eq_abs, abs_sq] using sub_nonneg.mp hn
  rw [variance_eq_sub h₂, variance_eq_sub hg,
    integral_congr_ae hv, integral_sub hq hg.integrable_sq]
  simp only [Pi.pow_apply]
  rw [Measure.integral_compProd h₂.integrable_sq,
    Measure.integral_compProd (h₂.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞)))]
  change (∫ a, q a ∂μ) - (∫ a, g a ∂μ) ^ 2 =
    (∫ a, g a ^ 2 ∂μ) - (∫ a, g a ∂μ) ^ 2 +
      ((∫ a, q a ∂μ) - ∫ a, g a ^ 2 ∂μ)
  ring

end SigmaModel

