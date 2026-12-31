module

public import SigmaModel.Statements.Count.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # CountContinuityMarginal (L7080–L7092)
Integrate a bounded measurable multiplier against the difference of two densities. -/

public section

open MeasureTheory

namespace SigmaModel

theorem CountContinuityMarginal.proof : CountContinuityMarginal.Stmt := by
  intro Ω _ μ S hS A f g M a b C hA hf hg hM ha hb hC hbound hlocal hfinite htail
  have hd : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hnorm := hd.norm
  have hmain : (∫ x in S, ‖f x - g x‖ ∂μ) ≤ C * a := by
    calc
      _ ≤ ∫ _ in S, a ∂μ :=
        setIntegral_mono_on hnorm.integrableOn
          (integrableOn_const hfinite.ne) hS hlocal
      _ = μ.real S * a := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ C * a := mul_le_mul_of_nonneg_right hC ha
  refine ⟨hd.bdd_mul hA.aestronglyMeasurable (Filter.Eventually.of_forall hbound), ?_⟩
  calc
    _ ≤ ∫ x, ‖A x * (f x - g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖f x - g x‖ ∂μ := by
      apply integral_mono_ae
        (hd.bdd_mul hA.aestronglyMeasurable (Filter.Eventually.of_forall hbound)).norm
        (hnorm.const_mul M)
      exact Filter.Eventually.of_forall fun x => by
        change ‖A x * (f x - g x)‖ ≤ M * ‖f x - g x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ = M * (∫ x, ‖f x - g x‖ ∂μ) := integral_const_mul _ _
    _ ≤ M * (C * a + b) := by
      rw [← integral_add_compl hS hnorm]
      exact mul_le_mul_of_nonneg_left (add_le_add hmain htail) hM

end SigmaModel
