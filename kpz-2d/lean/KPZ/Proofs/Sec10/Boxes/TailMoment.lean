module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KPZ.Proofs.Sec10.Boxes.Moments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! Exponential tails control moments in the upper box and cut bounds. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

/-- An exponential upper tail controls the absolute moments of a nonnegative variable. -/
public theorem norm_of_tail {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf : Measurable f) (hn : ∀ ω, 0 ≤ f ω)
    {B C c p : ℝ} (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p)
    (htail : ∀ z ≥ 0, Q.real {ω | z * B < f ω} ≤ C * Real.exp (-(c * z))) :
    eLpNorm f (ENNReal.ofReal p) Q ≤
      ENNReal.ofReal ((p / (c / 2) * (1 + C) ^ (1 / p)) * B) := by
  let k := c / 2
  have hk : 0 < k := by dsimp [k]; positivity
  let g := fun t : ℝ => k * Real.exp (k * t)
  let Y := fun ω => f ω / B
  have hY : Measurable Y := hf.div_const _
  have hg : Continuous g := by fun_prop
  have hgn : ∀ t, 0 ≤ g t := fun t => mul_nonneg hk.le (Real.exp_pos _).le
  have hs := lintegral_comp_eq_lintegral_meas_lt_mul Q
    (f := Y) (g := g) (ae_of_all _ fun ω => div_nonneg (hn ω) hB.le) hY.aemeasurable
    (fun t _ => hg.intervalIntegrable 0 t) (ae_of_all _ hgn)
  have he (ω : Ω) : (∫ t in 0..Y ω, g t) = Real.exp (k * Y ω) - 1 := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => Real.exp (k * t)) (f' := g)
      (a := 0) (b := Y ω) (fun t _ => by
        simpa only [g, id_eq, one_mul, mul_comm] using ((hasDerivAt_id t).const_mul k).exp)
      (hg.intervalIntegrable 0 (Y ω))
    simpa only [mul_zero, Real.exp_zero] using hh
  simp_rw [he] at hs
  have hr : (∫⁻ t in Ioi (0 : ℝ), Q {ω | t < Y ω} * ENNReal.ofReal (g t)) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * k * Real.exp ((-k) * t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hreal := htail t ht.le
        have ht' : Q {ω | t < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
          have hset : {ω | t < Y ω} = {ω | t * B < f ω} := by
            ext ω
            exact lt_div_iff₀ hB
          rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top Q _)]
          exact ENNReal.ofReal_le_ofReal hreal
        refine (mul_le_mul_left ht' _).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [g]
        rw [show C * Real.exp (-(c * t)) * (k * Real.exp (k * t)) =
          C * k * (Real.exp (-(c * t)) * Real.exp (k * t)) by ring, ← Real.exp_add]
        congr 2
        dsimp [k]
        ring
      _ = _ := by
        have hi := (integrableOn_exp_mul_Ioi (a := -k) (neg_lt_zero.mpr hk) (0 : ℝ)).const_mul (C * k)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (by intro t; positivity))]
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
        simp only [mul_zero, Real.exp_zero, neg_div]
        congr 1
        field_simp
  have hExp : (∫⁻ ω, ENNReal.ofReal (Real.exp (k * |f ω| / B)) ∂Q) ≤ ENNReal.ofReal (1 + C) := by
    have harg (ω : Ω) : k * |f ω| / B = k * Y ω := by dsimp only [Y]; rw [abs_of_nonneg (hn ω), mul_div_assoc]
    simp_rw [harg, show ∀ ω, ENNReal.ofReal (Real.exp (k * Y ω)) =
        ENNReal.ofReal (Real.exp (k * Y ω) - 1) + 1 from fun ω => by
      have hh := Real.one_le_exp (show 0 ≤ k * Y ω from
        mul_nonneg hk.le (div_nonneg (hn ω) hB.le))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hh) zero_le_one,
        sub_add_cancel]]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hs]
    rw [ENNReal.ofReal_add zero_le_one hC.le, ENNReal.ofReal_one]
    rw [add_comm 1 (ENNReal.ofReal C)]
    exact add_le_add hr (le_refl 1)
  exact norm_of_exp hf hk hB (by positivity) hp hExp

end KPZ.Boxes
