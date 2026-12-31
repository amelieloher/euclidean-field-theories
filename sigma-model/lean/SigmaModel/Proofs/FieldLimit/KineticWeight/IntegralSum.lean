module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute integral bounds for a countable family, used in L8064–L8066.
The integrability argument follows the repository's
`SigmaModel.Proofs.Bg.Lattice.GreenBounds.FourierSeries`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldKineticWeight

/-- Absolute summability of the integrals of the norms gives an integrable
pointwise sum and bounds its integral norm. -/
theorem integral_norm_tsum_bound {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {F : ι → α → ℝ}
    (hm : ∀ j, Measurable (F j)) (hFi : ∀ j, Integrable (F j) μ)
    (hs : Summable (fun j => ∫ u, ‖F j u‖ ∂μ)) :
    Integrable (fun u => ∑' j, F j u) μ ∧
      (∫ u, ‖∑' j, F j u‖ ∂μ) ≤ ∑' j, ∫ u, ‖F j u‖ ∂μ := by
  have hh (j : ι) : (∫⁻ u, ‖F j u‖ₑ ∂μ) = ‖∫ u, ‖F j u‖ ∂μ‖ₑ := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hFi j),
      Real.enorm_eq_ofReal (integral_nonneg (fun u => norm_nonneg (F j u)))]
  have hme : ∀ j, AEMeasurable (fun u => ‖F j u‖ₑ) μ := fun j =>
    (hm j).enorm.aemeasurable
  have ht : (∑' j, (∫⁻ u, ‖F j u‖ₑ ∂μ)) ≠ ∞ := by
    simp_rw [hh]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hs.abs
  have hbd : (∫⁻ u, ∑' j, ‖F j u‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum hme]
    exact lt_top_iff_ne_top.mpr ht
  have hle (u : α) : ‖∑' j, F j u‖ₑ ≤ ∑' j, ‖F j u‖ₑ := enorm_tsum_le_tsum_enorm
  have hm' : Measurable (fun u => ∑' j, F j u) := Measurable.tsum hm
  have hi : Integrable (fun u => ∑' j, F j u) μ :=
    ⟨hm'.aestronglyMeasurable, (lintegral_mono hle).trans_lt hbd⟩
  refine ⟨hi, ?_⟩
  have h := lintegral_mono (μ := μ) hle
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi, lintegral_tsum hme] at h
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hFi _)] at h
  have he : (∑' j, ENNReal.ofReal (∫ u, ‖F j u‖ ∂μ)) =
      ENNReal.ofReal (∑' j, ∫ u, ‖F j u‖ ∂μ) := by
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs |>.symm
  rw [he] at h
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ =>
    integral_nonneg fun _ => norm_nonneg _)).mp h

end SigmaModel.FieldKineticWeight
