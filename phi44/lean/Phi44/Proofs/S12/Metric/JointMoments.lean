module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Moments under the joint law of consecutive fields

The conditional error bound of Lemma 12.1 gives a joint second moment
by integrating the square of its coarse-field envelope. This is the
moment used for each error factor in paper lines 3980–3986.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure Y} {κ : Kernel Y X}

private theorem metric_eLpNorm_two_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
      (hf : Measurable f) :
      eLpNorm f 2 ν = (∫⁻ a, ‖f a‖ₑ ^ (2 : ℝ) ∂ν) ^ (2 : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num

/-- Domination of the conditional second norm by a coarse observable
passes to the joint second norm. -/
public theorem metric_joint_eLpNorm_two [SFinite μ] [IsSFiniteKernel κ]
    {F : Y × X → ℝ} {G : Y → ℝ} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ᵐ y ∂μ, eLpNorm (fun x => F (y, x)) 2 (κ y) ≤ ‖G y‖ₑ) :
    eLpNorm F 2 (μ ⊗ₘ κ) ≤ eLpNorm G 2 μ := by
  rw [metric_eLpNorm_two_integral hF, metric_eLpNorm_two_integral hG,
    Measure.lintegral_compProd (hF.enorm.pow_const _)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply lintegral_mono_ae
  filter_upwards [h] with y hy
  have hsection : Measurable (fun x => F (y, x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  rw [metric_eLpNorm_two_integral hsection] at hy
  have hh := ENNReal.rpow_le_rpow hy (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul] at hh
  norm_num at hh
  simpa only [ENNReal.rpow_two] using hh

/-- The probability normalization of each conditional law allows the
one-link eighth norm to control the joint second norm. -/
public theorem metric_joint_memLp_two [SFinite μ] [IsMarkovKernel κ]
    {F : Y × X → ℝ} {G : Y → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hG₂ : MemLp G 2 μ)
    (h : ∀ᵐ y ∂μ, eLpNorm (fun x => F (y, x)) 8 (κ y) ≤ ‖G y‖ₑ) :
    MemLp F 2 (μ ⊗ₘ κ) ∧ lpNorm F 2 (μ ⊗ₘ κ) ≤ lpNorm G 2 μ := by
  have h₂ : eLpNorm F 2 (μ ⊗ₘ κ) ≤ eLpNorm G 2 μ := by
    apply metric_joint_eLpNorm_two hF hG
    filter_upwards [h] with y hy
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 8)).trans hy
  have hmem : MemLp F 2 (μ ⊗ₘ κ) :=
    h₂.trans_lt hG₂.eLpNorm_lt_top
  exact And.intro hmem (ENNReal.toReal_mono hG₂.eLpNorm_ne_top h₂)

end Phi44.Proofs
