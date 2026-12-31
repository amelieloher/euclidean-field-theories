module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import KPZ.Proofs.Foundations.Flow.Adapted.IntegralMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments of the time-integrated drift in (2.4)
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ItoMean

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {D : ℝ → Ω → E} {s t : ℝ}

/-- The time integral is a measurable function of the sample. -/
public theorem drift_measurable (hD : Measurable (Function.uncurry D)) (hst : s ≤ t) :
    Measurable (fun ω => ∫ q in s..t, D q ω) := by
  simp only [intervalIntegral.integral_of_le hst]
  exact (hD.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc s t))).measurable

/-- If `p ≥ 1` and `‖D_q‖_{L^p} ≤ B < ∞` for `q ∈ (s, t]`, then almost every path
`q ↦ D_q` is integrable on `[s, t]` and `‖∫_s^t D_q dq‖_{L^p} ≤ B (t - s)`. -/
public theorem drift_moment (hD : Measurable (Function.uncurry D)) (hst : s ≤ t)
    {p : ℝ} (hp : 1 ≤ p) {B : ℝ≥0∞} (hB : B < ∞)
    (h : ∀ q ∈ Ioc s t, eLpNorm (D q) (ENNReal.ofReal p) P ≤ B) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun q => D q ω) volume s t) ∧
    eLpNorm (fun ω => ∫ q in s..t, D q ω) (ENNReal.ofReal p) P ≤
      B * ENNReal.ofReal (t - s) := by
  let Λ := volume.restrict (Ioc s t)
  let f : ℝ × Ω → ℝ := fun z => ‖D z.1 z.2‖
  let g : ℝ × Ω → ℝ := (Prod.fst ⁻¹' Ioc s t).indicator f
  have hg : Measurable g := hD.norm.indicator (measurable_fst measurableSet_Ioc)
  have he (q : ℝ) (hq : q ∈ Ioc s t) : (fun ω => g (q, ω)) = fun ω => ‖D q ω‖ := by
    funext ω
    exact indicator_of_mem (s := Prod.fst ⁻¹' Ioc s t) hq f
  have hb (q : ℝ) : eLpNorm (fun ω => g (q, ω)) (ENNReal.ofReal p) P ≤ B := by
    by_cases hq : q ∈ Ioc s t
    · rw [he q hq, eLpNorm_norm]
      · exact h q hq
      · exact (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · have hz : (fun ω => g (q, ω)) = 0 := by
        funext ω
        exact indicator_of_notMem (s := Prod.fst ⁻¹' Ioc s t) hq f
      rw [hz, eLpNorm_zero]
      exact zero_le
  have hprod := KPZ.Foundations.Adapted.integrable_prod_of_uniform
    (Λ := Λ) hp hB hg hb
  have ha : ∀ᵐ ω ∂P, Integrable (fun q => D q ω) Λ := by
    filter_upwards [hprod.prod_left_ae] with ω hω
    have hm : Measurable (fun q => D q ω) :=
      hD.comp (measurable_id.prodMk measurable_const)
    apply (integrable_norm_iff hm.aestronglyMeasurable).mp
    apply hω.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact congrFun (he q hq) ω
  constructor
  · exact ha.mono fun ω hω => (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hω
  · have hn := KPZ.Foundations.Adapted.eLpNorm_integral_le_uniform
      (Λ := Λ) hp hg hb
    have hΛ : Λ univ = ENNReal.ofReal (t - s) := by simp [Λ, Real.volume_Ioc]
    rw [← hΛ]
    refine le_trans (eLpNorm_mono_ae (drift_measurable hD hst).aestronglyMeasurable ?_) hn
    filter_upwards [ha] with ω _
    rw [intervalIntegral.integral_of_le hst]
    calc
      ‖∫ q, D q ω ∂Λ‖ ≤ ∫ q, ‖D q ω‖ ∂Λ := norm_integral_le_integral_norm _
      _ = ∫ q, g (q, ω) ∂Λ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
        exact (congrFun (he q hq) ω).symm
      _ ≤ ‖∫ q, g (q, ω) ∂Λ‖ := Real.le_norm_self _

end KPZ.Foundations.ItoMean
