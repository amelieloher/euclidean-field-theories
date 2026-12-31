module

public import SigmaModel.Statements.Loc.Chords
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Weighted terminal estimates for `LocChordWindow` (L3102-L3106). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem weightedEvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} (hW : Measurable W) {S : Set Ω} (hS : MeasurableSet S) :
    (∫⁻ q, ENNReal.ofReal (W q) * S.indicator (fun _ => (1 : ℝ≥0∞)) q ∂μ) ≤
      eLpNorm W 2 μ * μ S ^ (2 : ℝ)⁻¹ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hW.ennreal_ofReal.aemeasurable
    (measurable_const.indicator hS : Measurable (S.indicator fun _ => (1 : ℝ≥0∞))).aemeasurable
  have hind : ∀ q, S.indicator (fun _ => (1 : ℝ≥0∞)) q ^ (2 : ℝ) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) q := by
    intro q
    by_cases hq : q ∈ S <;> simp [hq]
  simp only [hind, one_div, lintegral_indicator hS, setLIntegral_const, one_mul] at h
  refine h.trans ?_
  gcongr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hW.aestronglyMeasurable]
  norm_num
  gcongr with q
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)


private theorem momentOnGoodAndBad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y : Ω → ℝ} (hW : Measurable W) {S : Set Ω} (hS : MeasurableSet S)
    {p a M : ℝ} (hp : 0 < p)
    (hgood : ∀ q ∉ S, |Y q| ≤ a) (hbound : ∀ q, |Y q| ≤ M) :
    (∫⁻ q, ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ p ∂μ) ≤
      ENNReal.ofReal a ^ p * (∫⁻ q, ENNReal.ofReal (W q) ∂μ) +
      ENNReal.ofReal M ^ p * (eLpNorm W 2 μ * μ S ^ (2 : ℝ)⁻¹) := by
  let f := fun q => ENNReal.ofReal (W q)
  let ind := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := hW.ennreal_ofReal
  have hind : Measurable ind := measurable_const.indicator hS
  have hpoint (q : Ω) : f q * ENNReal.ofReal |Y q| ^ p ≤
      ENNReal.ofReal a ^ p * f q + ENNReal.ofReal M ^ p * (f q * ind q) := by
    by_cases hq : q ∈ S
    · simp only [ind, Set.indicator_of_mem hq, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      rw [mul_comm (ENNReal.ofReal M ^ p)]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hbound q)) hp.le) _
    · simp only [ind, Set.indicator_of_notMem hq, mul_zero, add_zero]
      rw [mul_comm (ENNReal.ofReal a ^ p)]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hgood q hq)) hp.le) _
  have hi := lintegral_mono (μ := μ) hpoint
  have hfm : Measurable (fun q => ENNReal.ofReal a ^ p * f q) := measurable_const.mul hf
  have hfi : Measurable (fun q => f q * ind q) := hf.mul hind
  rw [lintegral_add_left hfm, lintegral_const_mul _ hf, lintegral_const_mul _ hfi] at hi
  exact hi.trans (add_le_add_right (mul_le_mul_right (weightedEvent hW hS) _) _)


theorem LocChordWindow.momentFromTail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y : Ω → ℝ} (hW : Measurable W) {S : Set Ω} (hS : MeasurableSet S)
    {p a M R : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hgood : ∀ q ∉ S, |Y q| ≤ a) (hbound : ∀ q, |Y q| ≤ M)
    (hbad : μ S ≤ ENNReal.ofReal (Real.exp (-R))) :
    locMoment μ p W Y ≤ ENNReal.ofReal a * locMoment μ p W (fun _ => 1) +
      ENNReal.ofReal (M * Real.exp (-R / (2 * p))) * eLpNorm W 2 μ ^ p⁻¹ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpr : 0 ≤ p⁻¹ := inv_nonneg.mpr hp₀.le
  have hpr₁ : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  have h := ENNReal.rpow_le_rpow (momentOnGoodAndBad (μ := μ) hW hS hp₀ hgood hbound) hpr
  refine h.trans ((ENNReal.rpow_add_le_add_rpow _ _ hpr hpr₁).trans ?_)
  simp only [locMoment, ENNReal.mul_rpow_of_nonneg _ _ hpr, ENNReal.rpow_rpow_inv hp₀.ne',
    abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
  apply add_le_add_right
  rw [← ENNReal.rpow_mul, mul_left_comm, mul_comm (eLpNorm W 2 μ ^ p⁻¹),
    ENNReal.ofReal_mul hM]
  apply mul_le_mul_left
  apply mul_le_mul_right
  refine (ENNReal.rpow_le_rpow hbad (mul_nonneg (by norm_num) hpr)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) hpr),
    ← Real.exp_mul]
  congr 2
  ring

end SigmaModel
