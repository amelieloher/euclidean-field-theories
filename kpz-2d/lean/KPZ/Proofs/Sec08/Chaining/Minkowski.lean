module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Minkowski's inequality for series of `ℝ≥0∞`-valued functions

`eLpNorm` of a pointwise `tsum` of `ℝ≥0∞`-valued almost-everywhere measurable functions is at
most the `tsum` of the norms, for an exponent `1 ≤ p < ∞`.  Used by `KPZ.chaining`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Chaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Minkowski's inequality for a series of nonnegative extended functions. -/
public theorem eLpNorm_tsum_le (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ j, AEMeasurable (Y j) P)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (fun ω => ∑' j, Y j ω) p P ≤ ∑' j, eLpNorm (Y j) p P := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp'
  have hp0 : p ≠ 0 := by positivity
  set S : ℕ → Ω → ℝ≥0∞ := fun N ω => ∑ j ∈ Finset.range N, Y j ω with hS
  have hSm : ∀ N, AEMeasurable (S N) P := fun N => Finset.aemeasurable_fun_sum _ fun j _ => hY j
  have hSmono : ∀ ω, Monotone fun N => S N ω := fun ω N M h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hlim : ∀ ω, ∑' j, Y j ω = ⨆ N, S N ω := fun ω => ENNReal.tsum_eq_iSup_nat
  have hSn : ∀ N, eLpNorm (S N) p P ≤ ∑' j, eLpNorm (Y j) p P := by
    intro N
    have h1 : S N = ∑ j ∈ Finset.range N, Y j := by
      funext ω; simp [hS]
    rw [h1]
    refine (eLpNorm_sum_le hp).trans ?_
    exact ENNReal.sum_le_tsum _
  have hpow : ∀ ω, (∑' j, Y j ω) ^ p.toReal = ⨆ N, (S N ω) ^ p.toReal := by
    intro ω
    rw [hlim ω]
    exact (ENNReal.monotone_rpow_of_nonneg hq.le).map_iSup_of_continuousAt
      ((ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt) (by simp [ENNReal.zero_rpow_of_pos hq])
  have hq' : 0 ≤ 1 / p.toReal := by positivity
  have hAE : AEStronglyMeasurable (fun ω => ∑' j, Y j ω) P := by
    simp_rw [hlim]
    exact (AEMeasurable.iSup hSm).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hAE]
  simp only [enorm_eq_self]
  simp_rw [hpow]
  rw [lintegral_iSup' (fun N => (hSm N).pow_const _)
    (Filter.Eventually.of_forall fun ω N M h =>
      ENNReal.rpow_le_rpow (hSmono ω h) hq.le)]
  rw [(ENNReal.monotone_rpow_of_nonneg hq').map_iSup_of_continuousAt
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt
      (ENNReal.zero_rpow_of_pos (by positivity))]
  refine iSup_le fun N => (le_of_eq ?_).trans (hSn N)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hSm N).aestronglyMeasurable]
  simp only [enorm_eq_self]

end KPZ.Chaining
