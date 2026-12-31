module

public import KPZ.Proofs.Sec05.Comparison.Tail
public import KPZ.Proofs.Sec05.Comparison.Moments
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Averaging the spatial tail

The second moment of the absolute mass bounds its restriction to the
exceptional event of the Gaussian density comparison.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Comparison

public theorem measurable_absoluteMass_kernel {W : Plane → ℝ} (hW : Measurable W)
    (κ : Kernel Height Plane) [IsMarkovKernel κ] : Measurable (fun h => absoluteMass W (κ h)) := by
  let f (z : Plane × Plane) := ENNReal.ofReal ‖W (z.1 - z.2)‖
  have hf : Measurable f := (hW.comp (measurable_fst.sub measurable_snd)).norm.ennreal_ofReal
  have he (h : Height) : absoluteMass W (κ h) = ∫⁻ z, f z ∂(κ.prod κ) h := by
    rw [Kernel.prod_apply]
    rfl
  simp_rw [he]
  exact hf.lintegral_kernel

public theorem aestronglyMeasurable_absoluteMass {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    {s : ℝ} (hs : 0 < s) {W : Plane → ℝ} (hW : Measurable W) :
    AEStronglyMeasurable (fun h : Height => absoluteMass W (maximiser s h 0)) μ := by
  obtain ⟨κ,hκ,he⟩ := Foundations.maximiserMeasurable.2.2.2 s hs l hl hlt 0
  refine (measurable_absoluteMass_kernel hW κ).aestronglyMeasurable.congr ?_
  filter_upwards [hμ] with h hh
  rw [he h hh]

/-- The expected spatial tail at radius at least one is bounded by the
absolute second moments divided by that radius. -/
public theorem spatialTail_average {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {n : ℕ} {μ : Measure Height} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h) {s R L : ℝ}
    (hs : 0 < s) (hs₂ : s ≤ 2) (hR : 1 ≤ R) (hL₀ : 0 ≤ L)
    (hi : Integrable (logLoss s) μ) (hL : (∫ h, logLoss s h ∂μ) ≤ L)
    {W : Plane → ℝ} (hW : Measurable W) {U : ℝ≥0∞}
    (hA : eLpNorm (fun h : Height => absoluteMass W (maximiser s h 0)) 2 μ ≤ U)
    (hB : eLpNorm (fun h : Height => absoluteMass W (maximiser (2 * s) h 0)) 2 μ ≤ U) :
    (∫⁻ h : Height, spatialTail l n R W (maximiser s h 0) ∂μ) ≤
      ENNReal.ofReal ((16 + Real.sqrt (L * (16 * (n + 2 : ℕ)))) / R) * U := by
  let N := n + 2
  let b := R ^ 2 / (16 * (N : ℝ))
  have hR₀ := zero_lt_one.trans_le hR
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let E := {h : Height | b < logLoss s h}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_logLoss s)
  let A (h : Height) := absoluteMass W (maximiser s h 0)
  let B (h : Height) := absoluteMass W (maximiser (2 * s) h 0)
  have hmA := aestronglyMeasurable_absoluteMass hl hlt hμ hs hW
  have hmB := aestronglyMeasurable_absoluteMass hl hlt hμ (show 0 < 2 * s by positivity) hW
  let c := ENNReal.ofReal (Real.exp (-(R ^ 2) / 16))
  have hcomp (h : Height) (hh : IsPeriodic l h) :
      spatialTail l n R W (maximiser s h 0) ≤ E.indicator A h + c * B h := by
    by_cases hE' : h ∈ E
    · let _ := Energy.probability_maximiser hl hlt hs hh 0
      rw [indicator_of_mem hE']
      exact (spatialTail_le_absoluteMass hW).trans (le_self_add)
    · exact (spatialTail_good hl hlt hs hs₂ hR₀.le hh (le_of_not_gt hE') hW).trans
        (le_add_of_nonneg_left bot_le)
  have hprob := logLoss_bad_probability hl hlt hμ hs hb hi hL
  have hroot : (μ E) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (L * (16 * (N : ℝ))) / R) := by
    refine (ENNReal.rpow_le_rpow hprob (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 1 / 2) (div_nonneg hL₀ hb.le) (by norm_num),
      ← Real.sqrt_eq_rpow, show L / b = (L * (16 * (N : ℝ))) / R ^ 2 by
        dsimp [b]; field_simp [hN.ne', hR₀.ne'], Real.sqrt_div (by positivity), Real.sqrt_sq hR₀.le]
  have hc : c ≤ ENNReal.ofReal (16 / R) := by
    apply ENNReal.ofReal_le_ofReal
    have H := Real.add_one_le_exp (R ^ 2 / 16)
    rw [neg_div, Real.exp_neg]
    apply inv_le_of_inv_le₀ (by positivity)
    rw [inv_div]
    exact (show R / 16 ≤ R ^ 2 / 16 + 1 by nlinarith only [hR, sq_nonneg (R - 1)]).trans H
  calc
    _ ≤ ∫⁻ h, E.indicator A h + c * B h ∂μ :=
      lintegral_mono_ae (hμ.mono hcomp)
    _ = (∫⁻ h in E, A h ∂μ) + c * ∫⁻ h, B h ∂μ := by
      rw [lintegral_add_left' (hmA.aemeasurable.indicator hE),
        lintegral_indicator hE, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ U * ENNReal.ofReal (Real.sqrt (L * (16 * (N : ℝ))) / R) +
        ENNReal.ofReal (16 / R) * U := add_le_add
          ((lintegral_restrict_le_secondMoment hmA hE).trans (mul_le_mul' hA hroot))
          (mul_le_mul' hc ((lintegral_le_secondMoment hmB).trans hB))
    _ = _ := by
      rw [mul_comm U, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2
      rw [add_div, add_comm]

end KPZ.Comparison
