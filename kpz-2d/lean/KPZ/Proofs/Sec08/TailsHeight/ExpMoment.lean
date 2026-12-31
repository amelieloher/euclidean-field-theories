module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating exponential tails

This is the layer-cake calculation for the exponential moment in
Step 4 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

/-- An exponential tail bound controls the Laplace transform below its decay rate. -/
public theorem lintegral_exp_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ ω, 0 ≤ Y ω)
    {B k r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hrk : r < k)
    (ht : ∀ u : ℝ, 0 ≤ u → P {ω | u < Y ω} ≤ ENNReal.ofReal (B * Real.exp (-k * u))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (r * Y ω)) ∂P) ≤
      ENNReal.ofReal (1 + B * r / (k - r)) := by
  let g := fun t : ℝ => r * Real.exp (r * t)
  have hg : Continuous g := by unfold g; fun_prop
  have he (ω : Ω) : (∫ t in 0..Y ω, g t) = Real.exp (r * Y ω) - 1 := by
    have hd (t : ℝ) : HasDerivAt (fun x => Real.exp (r * x)) (g t) t := by
      simpa only [g, id_eq, mul_one, mul_comm] using (((hasDerivAt_id t).const_mul r).exp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable _ _),
      mul_zero, Real.exp_zero]
  have hi := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hY₀) hY.aemeasurable
    (g := g) (fun u _ => hg.intervalIntegrable _ u) (ae_of_all _ fun _ => by unfold g; positivity)
  have hnon (ω : Ω) : 0 ≤ Real.exp (r * Y ω) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hr.le (hY₀ ω)))
  have he2 (ω : Ω) : ENNReal.ofReal (Real.exp (r * Y ω)) =
      1 + ENNReal.ofReal (Real.exp (r * Y ω) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hnon ω)]
    congr 1
    ring
  simp_rw [he] at hi
  simp_rw [he2]
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, hi]
  have hk : 0 < k - r := sub_pos.mpr hrk
  have hbound : (∫⁻ t in Ioi 0, P {ω | t < Y ω} * ENNReal.ofReal (g t)) ≤
      ∫⁻ t in Ioi 0, ENNReal.ofReal (B * r * Real.exp (-(k - r) * t)) := by
    apply lintegral_mono_ae
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact ae_of_all _ fun t ht₀ => calc
      _ ≤ ENNReal.ofReal (B * Real.exp (-k * t)) * ENNReal.ofReal (g t) :=
        mul_le_mul_of_nonneg_right (ht t ht₀.le) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hB (Real.exp_pos _).le)]
        unfold g
        congr 1
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
  have hInt : IntegrableOn (fun t => B * r * Real.exp (-(k - r) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hk).const_mul _
  have hev : ∫ t : ℝ in Ioi 0, Real.exp (-(k - r) * t) = (k - r)⁻¹ := by
    simpa only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using
      integral_exp_mul_Ioi (a := -(k - r)) (neg_neg_of_pos hk) 0
  have hI : (∫⁻ t in Ioi 0, ENNReal.ofReal (B * r * Real.exp (-(k - r) * t))) =
      ENNReal.ofReal (B * r / (k - r)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => by positivity),
      integral_const_mul, hev, div_eq_mul_inv]
  rw [hI] at hbound
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  exact add_le_add le_rfl hbound

end KPZ.TailsHeight
