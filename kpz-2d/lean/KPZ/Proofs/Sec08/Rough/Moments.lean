module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lemma 8.6: moments from an exponential moment

From the proof of Lemma 8.6: "Lemma 8.2 gives all the moments."

If `E[e^{c|X|/A}] ≤ C`, then `‖X‖_p ≤ (A p / c) C^{1/p}` for `p ≥ 1`, from `y^p ≤ p^p e^y`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Rough

/-- `y^p ≤ p^p e^y` for `y ≥ 0` and `p > 0`. -/
theorem rpow_le_rpow_mul_exp {y p : ℝ} (hy : 0 ≤ y) (hp : 0 < p) :
    y ^ p ≤ p ^ p * Real.exp y := by
  have h1 : y / p ≤ Real.exp (y / p - 1) := by linarith [Real.add_one_le_exp (y / p - 1)]
  have h2 : (y / p) ^ p ≤ Real.exp y := by
    calc (y / p) ^ p ≤ (Real.exp (y / p - 1)) ^ p :=
          Real.rpow_le_rpow (div_nonneg hy hp.le) h1 hp.le
      _ = Real.exp ((y / p - 1) * p) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp y := by
          refine Real.exp_le_exp.2 ?_
          have : (y / p - 1) * p = y - p := by field_simp
          linarith
  calc y ^ p = (p * (y / p)) ^ p := by rw [mul_div_cancel₀ _ hp.ne']
    _ = p ^ p * (y / p) ^ p := Real.mul_rpow hp.le (div_nonneg hy hp.le)
    _ ≤ p ^ p * Real.exp y := by gcongr

/-- **`L^p` bound from an exponential moment.** -/
theorem eLpNorm_le_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {A c C : ℝ} (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
    (hexp : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω| / A)) ∂P ≤ ENNReal.ofReal C)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * p / c * C ^ (1 / p)) := by
  have hp0 : 0 < p := by linarith
  have hB : 0 < A * p / c := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) (by simp) hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hpt : ∀ ω, ‖X ω‖ₑ ^ p ≤ ENNReal.ofReal ((A * p / c) ^ p) *
      ENNReal.ofReal (Real.exp (c * |X ω| / A)) := by
    intro ω
    rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hy : 0 ≤ c * |X ω| / A := by positivity
    have h1 := rpow_le_rpow_mul_exp hy hp0
    have h2 : |X ω| = (A / c) * (c * |X ω| / A) := by field_simp
    calc |X ω| ^ p = ((A / c) * (c * |X ω| / A)) ^ p := by rw [← h2]
      _ = (A / c) ^ p * (c * |X ω| / A) ^ p := Real.mul_rpow (by positivity) hy
      _ ≤ (A / c) ^ p * (p ^ p * Real.exp (c * |X ω| / A)) := by gcongr
      _ = (A * p / c) ^ p * Real.exp (c * |X ω| / A) := by
          rw [show A * p / c = (A / c) * p by field_simp, Real.mul_rpow (by positivity) hp0.le]
          ring
  have hint : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ ENNReal.ofReal ((A * p / c) ^ p * C) := by
    calc ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ ∫⁻ ω, ENNReal.ofReal ((A * p / c) ^ p) *
          ENNReal.ofReal (Real.exp (c * |X ω| / A)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal ((A * p / c) ^ p) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |X ω| / A)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((A * p / c) ^ p) * ENNReal.ofReal C := by gcongr
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  calc (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ^ (1 / p) ≤ (ENNReal.ofReal ((A * p / c) ^ p * C)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (A * p / c * C ^ (1 / p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC.le, ← Real.rpow_mul hB.le, mul_one_div_cancel hp0.ne',
          Real.rpow_one]

end KPZ.Rough
