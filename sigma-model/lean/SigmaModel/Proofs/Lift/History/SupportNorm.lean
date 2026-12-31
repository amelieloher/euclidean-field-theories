module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The two-moment Hölder bound on the disagreement set (L3844). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LiftHistoryProof

/-- A test supported on a measurable event gains its probability to the power `1/(2p)`. -/
theorem supported_memLp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {F : Ω → ℝ} {s : Set Ω} (hs : MeasurableSet s)
    (hzero : ∀ v ∉ s, F v = 0) {p : ℝ} (hp : 1 ≤ p)
    (hF : MemLp F (ENNReal.ofReal (2 * p)) ν) :
    MemLp F (ENNReal.ofReal p) ν ∧
      eLpNorm F (ENNReal.ofReal p) ν ≤
        ν s ^ (1 / (2 * p)) * eLpNorm F (ENNReal.ofReal (2 * p)) ν := by
  have hp' : 0 < p := by linarith
  have hq : 0 < 2 * p := by positivity
  let q := ENNReal.ofReal (2 * p)
  let I : Ω → ℝ := s.indicator fun _ => 1
  have hI : Measurable I := measurable_const.indicator hs
  have hprod : I • F = F := by
    funext v
    by_cases hv : v ∈ s
    · simp [I, hv]
    · simp [I, hv, hzero v hv]
  let : ENNReal.HolderTriple q q (ENNReal.ofReal p) := by
    rw [ENNReal.holderTriple_iff]
    dsimp [q]
    rw [← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hp',
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hnorm := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := q) (r := ENNReal.ofReal p)
    hI.aestronglyMeasurable hF.aestronglyMeasurable
  rw [hprod] at hnorm
  have hInorm : eLpNorm I q ν = ν s ^ (1 / (2 * p)) := by
    unfold I q
    rw [eLpNorm_indicator_const hs.nullMeasurableSet
      (by simp [hp']) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
    simp
  rw [hInorm] at hnorm
  refine ⟨hF.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)), hnorm⟩

end SigmaModel.LiftHistoryProof
