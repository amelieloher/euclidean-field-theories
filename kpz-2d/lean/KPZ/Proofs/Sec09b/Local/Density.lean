module

public import KPZ.Defs.Sec09b.OneInterval
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The density bound for low-height endpoints in Step 3 of the proof of Lemma 9.22. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

/-- On low-height endpoints with small discarded prior mass and with a
sufficiently large total mass, the normalized discarded mass is exponentially small. -/
public theorem density_loss {X : Type} [MeasurableSpace X] {ν : Measure X}
    {B : Set X} (hB : MeasurableSet B) {U : X → ℝ≥0∞} (hU : Measurable U)
    {T : ℝ≥0∞} (hT₀ : T ≠ 0) (hT : T ≠ ⊤)
    {γ M : ℝ} (hMass : -M / 3 ≤ Real.log T.toReal - γ)
    (hprior : ν B ≤ ENNReal.ofReal (Real.exp (-M))) :
    (∫⁻ z in B ∩ {z | U z ≤ ENNReal.ofReal (Real.exp (γ + M / 3))}, U z ∂ν) / T ≤
      ENNReal.ofReal (Real.exp (-M / 3)) := by
  let L := ENNReal.ofReal (Real.exp (γ + M / 3))
  have hs : B ∩ {z | U z ≤ L} ⊆ B := inter_subset_left
  have hbound : (∫⁻ z in B ∩ {z | U z ≤ L}, U z ∂ν) ≤ L * ν B := by
    calc
      _ ≤ ∫⁻ _ in B ∩ {z | U z ≤ L}, L ∂ν := by
        apply lintegral_mono_ae
        exact (ae_restrict_iff' (hB.inter (measurableSet_le hU measurable_const))).2
          (.of_forall fun _ h => h.2)
      _ ≤ _ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact mul_le_mul_right (measure_mono (μ := ν) hs) L
  have hlower : ENNReal.ofReal (Real.exp (γ - M / 3)) ≤ T := by
    rw [← ENNReal.ofReal_toReal hT]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_log (ENNReal.toReal_pos hT₀ hT), Real.exp_le_exp]
    linarith only [hMass]
  calc
    _ ≤ (L * ENNReal.ofReal (Real.exp (-M))) / T :=
      ENNReal.div_le_div_right (hbound.trans (mul_le_mul_right hprior L)) _
    _ ≤ (L * ENNReal.ofReal (Real.exp (-M))) / ENNReal.ofReal (Real.exp (γ - M / 3)) :=
      ENNReal.div_le_div_left hlower _
    _ = _ := by
      rw [show L = ENNReal.ofReal (Real.exp (γ + M / 3)) from rfl, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_add, ← Real.exp_sub]
      congr 2
      ring

end KPZ.IntervalLocal
