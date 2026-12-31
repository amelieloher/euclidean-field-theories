module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A stopping probability from excess energy

The deterministic truncation in Step 2 of the proof of Proposition 5.10 costs half the
stopping threshold. The time integrals are taken on `(0,T]`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Energy

public theorem stopping_excess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T b : ℝ} (hT : 0 < T) (hb : 0 < b)
    {Y : ℝ × Ω → ℝ} (hm : Measurable Y) (hn : ∀ p, 0 ≤ Y p)
    {B : ℝ} (hB : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂P, Y (t, ω) ≤ B) :
    ENNReal.ofReal (b / 2) * P {ω | b ≤ ∫ t in (0 : ℝ)..T, Y (t, ω)} ≤
      ∫⁻ t in Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (max (Y (t, ω) - b / (2 * T)) 0) ∂P := by
  let c : Measure ℝ := volume.restrict (Ioc 0 T)
  let A (ω : Ω) := ∫ t, Y (t, ω) ∂c
  let Z (p : ℝ × Ω) := max (Y p - b / (2 * T)) 0
  let W (ω : Ω) := ∫⁻ t, ENNReal.ofReal (Z (t, ω)) ∂c
  have hc : IsFiniteMeasure c := by
    constructor
    simp only [c, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let _ := hc
  have hZm : Measurable Z := (hm.sub_const _).max measurable_const
  have hWm : Measurable W := hZm.ennreal_ofReal.lintegral_prod_left'
  have hYae : ∀ᵐ p ∂c.prod P, Y p ≤ B := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm measurable_const)).2
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := T))]
      with t ht
    exact hB t ht
  have hYi : Integrable Y (c.prod P) := by
    refine Integrable.of_bound hm.aestronglyMeasurable B ?_
    exact hYae.mono fun p hp => by rwa [Real.norm_eq_abs, abs_of_nonneg (hn p)]
  have hZi : Integrable Z (c.prod P) := by
    refine Integrable.of_bound hZm.aestronglyMeasurable (max (B - b / (2 * T)) 0) ?_
    exact hYae.mono fun p hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_right hp _) le_rfl
  have hA (ω : Ω) : A ω = ∫ t in (0 : ℝ)..T, Y (t, ω) := by
    rw [intervalIntegral.integral_of_le hT.le]
  have hpoint : ∀ᵐ ω ∂P, b ≤ A ω → ENNReal.ofReal (b / 2) ≤ W ω := by
    filter_upwards [hYi.prod_left_ae, hZi.prod_left_ae] with ω hi hj hω
    have H := integral_mono hi (hj.add (integrable_const (b / (2 * T)))) (fun t => by
      change Y (t, ω) ≤ Z (t, ω) + b / (2 * T)
      dsimp only [Z]
      linarith only [le_max_left (Y (t, ω) - b / (2 * T)) (0 : ℝ)])
    change A ω ≤ ∫ t, Z (t, ω) + b / (2 * T) ∂c at H
    rw [integral_add hj (integrable_const _), integral_const, smul_eq_mul] at H
    have hlen : c.real univ = T := by
      simp only [c, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT.le]
    rw [hlen, show T * (b / (2 * T)) = b / 2 by field_simp] at H
    change ENNReal.ofReal (b / 2) ≤ ∫⁻ t, ENNReal.ofReal (Z (t, ω)) ∂c
    rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ fun _ => le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [H, hω])
  have hs : P {ω | b ≤ A ω} ≤ P {ω | ENNReal.ofReal (b / 2) ≤ W ω} :=
    measure_mono_ae hpoint
  simp_rw [← hA]
  calc
    _ ≤ ENNReal.ofReal (b / 2) * P {ω | ENNReal.ofReal (b / 2) ≤ W ω} :=
      mul_le_mul_of_nonneg_left hs bot_le
    _ ≤ ∫⁻ ω, W ω ∂P := mul_meas_ge_le_lintegral hWm _
    _ = _ := lintegral_lintegral_swap (hZm.ennreal_ofReal.comp measurable_swap).aemeasurable

end KPZ.Energy
