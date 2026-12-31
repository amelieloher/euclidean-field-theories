module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Jensen: a Borel majorant of a sum of a.e. measurable functions

For a finite family of a.e. strongly measurable `f_a` with `∫⁻ ‖f_a‖ ≤ B` there is a Borel `X''` with
`Σ_a ‖f_a x‖ ≤ X'' x` at every point and `∫⁻ X'' ≤ (card) B`; and `∫⁻ ‖f‖` is at most the `L^p` norm.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Jensen

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {ι : Type*} [Fintype ι]

/-- `∫⁻ ‖f‖ ≤ ‖f‖_{L^p}` for a probability measure and `p ≥ 1`. -/
theorem lintegral_enorm_le_eLpNorm (μ : Measure Ω₀) [IsProbabilityMeasure μ] {f : Ω₀ → ℝ}
    (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ eLpNorm f p μ := by
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_le_eLpNorm_of_exponent_le hp hf

/-- A Borel majorant with the same integral bound. -/
theorem exists_majorant (μ : Measure Ω₀) {f : ι → Ω₀ → ℝ} (hf : ∀ a, AEStronglyMeasurable (f a) μ)
    {B : ℝ≥0∞} (hB : ∀ a, ∫⁻ x, ‖f a x‖ₑ ∂μ ≤ B) :
    ∃ X : Ω₀ → ℝ≥0∞, Measurable X ∧ (∀ x, ∑ a, ‖f a x‖ₑ ≤ X x) ∧
      ∫⁻ x, X x ∂μ ≤ Fintype.card ι * B := by
  have hm : ∀ a, Measurable ((hf a).mk (f a)) := fun a => (hf a).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x ∂μ, ∀ a, f a x = (hf a).mk (f a) x := by
    rw [ae_all_iff]; exact fun a => (hf a).ae_eq_mk
  obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null (s := {x | ¬ ∀ a, f a x = (hf a).mk (f a) x})
    (by simpa [ae_iff] using hae)
  set Y : Ω₀ → ℝ≥0∞ := fun x => ∑ a, ‖(hf a).mk (f a) x‖ₑ with hY
  have hYm : Measurable Y := Finset.measurable_sum _ fun a _ => (hm a).enorm
  refine ⟨fun x => T.indicator (fun _ => ⊤) x + Y x, (measurable_const.indicator hTm).add hYm,
    fun x => ?_, ?_⟩
  · by_cases hx : x ∈ T
    · simp [Set.indicator_of_mem hx]
    · have : ∀ a, f a x = (hf a).mk (f a) x := by
        by_contra h
        exact hx (hTs h)
      simp [Set.indicator_of_notMem hx, hY, this]
  · rw [lintegral_add_left (measurable_const.indicator hTm), lintegral_indicator_const hTm, hT0]
    simp only [mul_zero, zero_add, hY]
    rw [lintegral_finsetSum _ fun a _ => (hm a).enorm]
    calc ∑ a, ∫⁻ x, ‖(hf a).mk (f a) x‖ₑ ∂μ ≤ ∑ _a : ι, B := Finset.sum_le_sum fun a _ => by
          refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hB a)
          filter_upwards [(hf a).ae_eq_mk] with x hx
          rw [← hx]
      _ = Fintype.card ι * B := by simp

end YMFlow.M1.Jensen
