module

public import SigmaModel.Proofs.Loc.Far.Moment
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Moment estimates on exceptional events (L3017–L3021, L4100–L4104).
Use these for normed-space-valued tests or for direct integrals of a nonnegative
test; the real-valued exponential version is `LocFar.exponentialMomentWithException`.
For the actual sparse failure event, use `LocNear.measurable_sparse_failure` in
`Loc/Near/GoodSet.lean` (L2990–L3000).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.Tools

/-- A bounded test with a sharper bound off a small event has a controlled Lᵖ norm. -/
theorem integral_exceptional_event {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} {bad : Set Ω} {p A B m : ℝ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 ≤ m)
    (hf : AEStronglyMeasurable f μ) (hbad : MeasurableSet bad)
    (hμ : μ bad ≤ ENNReal.ofReal m)
    (hall : ∀ q, ‖f q‖ ≤ B) (hgood : ∀ q ∉ bad, ‖f q‖ ≤ A) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (A + B * m ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have ht : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hc : 0 ≤ 1 / p := by positivity
  let majorant : Ω → ℝ := (fun _ => A) + bad.indicator (fun _ => B)
  have hdom (q : Ω) : ‖f q‖ ≤ ‖majorant q‖ := by
    by_cases hq : q ∈ bad
    · simpa [majorant, Real.norm_eq_abs, Set.indicator_of_mem hq, abs_of_nonneg hB,
        abs_of_nonneg (add_nonneg hA hB)] using (hall q).trans (le_add_of_nonneg_left hA)
    · simpa [majorant, Real.norm_eq_abs, Set.indicator_of_notMem hq, abs_of_nonneg hA]
        using hgood q hq
  calc
    _ ≤ eLpNorm majorant (ENNReal.ofReal p) μ := eLpNorm_mono hf hdom
    _ ≤ eLpNorm (fun _ : Ω => A) (ENNReal.ofReal p) μ +
        eLpNorm (bad.indicator (fun _ => B)) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
    _ = ENNReal.ofReal A + ENNReal.ofReal B * μ bad ^ (1 / p) := by
      rw [eLpNorm_const _ h0 (IsProbabilityMeasure.ne_zero μ),
        eLpNorm_indicator_const hbad.nullMeasurableSet h0 ht, ENNReal.toReal_ofReal hp0.le]
      simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hA,
        Real.enorm_eq_ofReal hB]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B * ENNReal.ofReal m ^ (1 / p) := by
      gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hm hc, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add hA (by positivity)]

end SigmaModel.Tools
