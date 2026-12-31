module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The weighted moment of a doubling step

The normalisation cancellation in Step 2 of the proof of Lemma 8.5, applied on the space
of pairs of paths. The bound on the averaged pair weight comes from the bridge
and kernel estimates of the same step.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace KPZ.Removal

private theorem lintegral_rpow_jensen {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {F : X → ℝ≥0∞} (hF : Measurable F) {m : ℝ} (hm : 1 ≤ m) :
    (∫⁻ x, F x ∂ν) ^ m ≤ ∫⁻ x, F x ^ m ∂ν := by
  rcases hm.eq_or_lt with h | h
  · simp [← h]
  · have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent h)
          (f := F) (g := fun _ => 1) hF.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one,
      measure_univ, ENNReal.one_rpow] at hh
    have hr := ENNReal.rpow_le_rpow hh (by linarith : 0 ≤ m)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : m ≠ 0), ENNReal.rpow_one] at hr

/-- After freezing the previously revealed noise, let `μ` be the original pair law and let
`ν ω` be the pair law reweighted by the new noise. The square of the one-path mass converts
the normalised pair law back to the weighted pair measure. A pointwise bound on the noise
average of the weighted new test then bounds the weighted moment of its pair-law mean. -/
public theorem ratio_doubling {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsFiniteMeasure P] (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Ω → Measure X) (hν : ∀ ω, IsProbabilityMeasure (ν ω))
    {Q : Ω → ℝ≥0∞} {W : Ω × X → ℝ≥0∞} (hW : Measurable W)
    (hnorm : ∀ᵐ ω ∂P, Q ω ^ 2 • ν ω = μ.withDensity (fun x => W (ω, x)))
    {F G : X → ℝ≥0∞} (hF : Measurable F) {m : ℝ} (hm : 1 ≤ m) (C : ℝ≥0∞)
    (hpair : (∫⁻ x, ∫⁻ ω, W (ω, x) * F x ^ m ∂P ∂μ) ≤ ∫⁻ x, C * G x ∂μ) :
    (∫⁻ ω, Q ω ^ 2 * (∫⁻ x, F x ∂ν ω) ^ m ∂P) ≤ ∫⁻ x, C * G x ∂μ := by
  calc
    (∫⁻ ω, Q ω ^ 2 * (∫⁻ x, F x ∂ν ω) ^ m ∂P) ≤
        ∫⁻ ω, ∫⁻ x, W (ω, x) * F x ^ m ∂μ ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hnorm] with ω hω
      let _ := hν ω
      calc
        Q ω ^ 2 * (∫⁻ x, F x ∂ν ω) ^ m ≤ Q ω ^ 2 * (∫⁻ x, F x ^ m ∂ν ω) :=
          mul_le_mul_right (lintegral_rpow_jensen (ν ω) hF hm) _
        _ = ∫⁻ x, F x ^ m ∂(Q ω ^ 2 • ν ω) := by rw [lintegral_smul_measure, smul_eq_mul]
        _ = ∫⁻ x, W (ω, x) * F x ^ m ∂μ := by
          rw [hω]
          have hw : Measurable (fun x => W (ω, x)) := hW.comp measurable_prodMk_left
          exact lintegral_withDensity_eq_lintegral_mul _ hw (hF.pow_const m)
    _ = ∫⁻ x, ∫⁻ ω, W (ω, x) * F x ^ m ∂P ∂μ :=
      lintegral_lintegral_swap (hW.mul ((hF.pow_const m).comp measurable_snd)).aemeasurable
    _ ≤ ∫⁻ x, C * G x ∂μ := hpair

end KPZ.Removal
