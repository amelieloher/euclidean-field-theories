module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of a series of integrable functions with summable integrals of the norms
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace YMFlow.M1.ManySteps

variable {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem integrable_tsum_real {ι : Type} [Countable ι] {μ : Measure Ω₀} {F : ι → Ω₀ → ℝ}
    (hF_int : ∀ i, Integrable (F i) μ) (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  have hf'' : ∀ i, AEMeasurable (fun a => ‖F i a‖ₑ) μ := fun i => (hF_int i).1.enorm
  have hf' : ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ ≠ ∞ := by
    have : ∀ i : ι, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) :=
      fun i => (ofReal_integral_norm_eq_lintegral_enorm (hF_int i)).symm
    rw [funext this, ← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _)
      hF_sum]
    exact ENNReal.ofReal_ne_top
  have hhh : ∀ᵐ a ∂μ, Summable fun n => (‖F n a‖₊ : ℝ) := by
    rw [← lintegral_tsum hf''] at hf'
    refine (ae_lt_top' (AEMeasurable.tsum hf'') hf').mono ?_
    intro x hx
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hx.ne
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (fun s => s.aestronglyMeasurable_fun_sum fun n _ => (hF_int n).1) ?_
    filter_upwards [hhh] with x hx
    exact (hx.of_norm).hasSum
  · dsimp [HasFiniteIntegral]
    have : ∫⁻ a, ∑' n, ‖F n a‖ₑ ∂μ < ⊤ := by rwa [lintegral_tsum hf'', lt_top_iff_ne_top]
    refine lt_of_le_of_lt (lintegral_mono fun a => enorm_tsum_le_tsum_enorm) this

end YMFlow.M1.ManySteps
