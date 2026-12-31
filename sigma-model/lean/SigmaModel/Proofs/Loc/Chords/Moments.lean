module

public import SigmaModel.Defs.Loc.Chords
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Weighted Minkowski and norm comparisons for the chord recurrence (L3085, L3091–L3098). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocChordWindow

theorem moment_eq_weightedNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {W Y : Ω → ℝ} (hW : Measurable W) (hY : Measurable Y) {p : ℝ} (hp : 0 < p) :
    locMoment μ p W Y =
      eLpNorm Y (ENNReal.ofReal p) (μ.withDensity (fun q => ENNReal.ofReal (W q))) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hY.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    lintegral_withDensity_eq_lintegral_mul _ hW.ennreal_ofReal (hY.enorm.pow_const p)]
  simp only [locMoment, ← ofReal_norm, Real.norm_eq_abs, one_div, Pi.mul_apply]

theorem moment_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (W Y : Ω → ℝ) : locMoment μ p W (fun q => |Y q|) = locMoment μ p W Y := by
  simp only [locMoment, abs_abs]

theorem moment_mono_of_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y Z : Ω → ℝ} {p : ℝ} (hp : 0 ≤ p) (h : ∀ q, |Y q| ≤ |Z q|) :
    locMoment μ p W Y ≤ locMoment μ p W Z := by
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp)
  exact lintegral_mono fun q => mul_le_mul_right
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h q)) hp) _

theorem moment_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y Z : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hW : Measurable W)
    (hY : Measurable Y) (hZ : Measurable Z) :
    locMoment μ p W (fun q => Y q + Z q) ≤ locMoment μ p W Y + locMoment μ p W Z := by
  change locMoment μ p W (Y + Z) ≤ _
  rw [moment_eq_weightedNorm μ hW (hY.add hZ) (by linarith),
    moment_eq_weightedNorm μ hW hY (by linarith), moment_eq_weightedNorm μ hW hZ (by linarith)]
  exact eLpNorm_add_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

theorem moment_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p) (hW : Measurable W)
    {I : Type*} (s : Finset I) (Y : I → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) :
    locMoment μ p W (fun q => ∑ i ∈ s, Y i q) ≤ ∑ i ∈ s, locMoment μ p W (Y i) := by
  have hp₀ : 0 < p := by linarith
  rw [moment_eq_weightedNorm μ hW (Finset.measurable_sum _ fun i _ => hY i) hp₀]
  simp_rw [moment_eq_weightedNorm μ hW (hY _) hp₀]
  have hsum : (fun q => ∑ i ∈ s, Y i q) = ∑ i ∈ s, Y i := by
    funext q
    simp only [Finset.sum_apply]
  rw [hsum]
  exact eLpNorm_sum_le (f := Y) (s := s)
    (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

theorem moment_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W Y : Ω → ℝ} {p a : ℝ} (hp : 0 < p) (hW : Measurable W)
    (hY : Measurable Y) (ha : 0 ≤ a) :
    locMoment μ p W (fun q => a * Y q) = ENNReal.ofReal a * locMoment μ p W Y := by
  change locMoment μ p W ((fun _ => a) * Y) = _
  rw [moment_eq_weightedNorm μ hW (measurable_const.mul hY) hp,
    moment_eq_weightedNorm μ hW hY hp]
  change eLpNorm (a • Y) _ _ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ha]

end SigmaModel.LocChordWindow
