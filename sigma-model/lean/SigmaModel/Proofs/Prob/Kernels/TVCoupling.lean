module

public import SigmaModel.Statements.Prob.Disintegration

/-! Proof of ProbTVCoupling, P2:L5945–5950.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbTVCoupling.proof : ProbTVCoupling.Stmt := by
  intro X _ _ μ ν _ _ γ h
  refine iSup₂_le fun A hA => ?_
  have hμ : μ A = γ (Prod.fst ⁻¹' A) := by
    rw [← h.1, Measure.map_apply measurable_fst hA]
  have hν : ν A = γ (Prod.snd ⁻¹' A) := by
    rw [← h.2, Measure.map_apply measurable_snd hA]
  have e1 : μ A - ν A ≤ γ {p | p.1 ≠ p.2} := by
    rw [tsub_le_iff_left, hμ, hν]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp
    by_cases hpp : p.1 = p.2
    · left
      simpa [← hpp] using hp
    · right
      exact hpp
  have e2 : ν A - μ A ≤ γ {p | p.1 ≠ p.2} := by
    rw [tsub_le_iff_left, hμ, hν]
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp
    by_cases hpp : p.1 = p.2
    · left
      simpa [hpp] using hp
    · right
      exact hpp
  rcases le_total (μ A) (ν A) with hle | hle
  · simpa [tsub_eq_zero_of_le hle] using e2
  · simpa [tsub_eq_zero_of_le hle] using e1

end SigmaModel
