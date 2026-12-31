module

public import SigmaModel.Statements.Prob.Jump

/-!
# ProbJumpHolding
P2:L2054–2058, L2082. Complete the jump kernel and use incoming/outgoing balance.

-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

theorem ProbJumpHolding.proof : ProbJumpHolding.Stmt := by
  intro S _ jump μ _ h1 hb
  have hap : ∀ x (A : Set S), probHoldKernel jump x A =
      jump x A + (1 - jump x Set.univ) * Measure.dirac x A := fun x A => by
    change (jump x + (1 - jump x Set.univ) • Measure.dirac x) A = _
    simp [Measure.add_apply]
  refine ⟨⟨fun x => ⟨by rw [hap]; simp [add_tsub_cancel_of_le (h1 x)]⟩⟩, ?_⟩
  ext A hA
  have hm : Measurable fun x => jump x Set.univ := jump.measurable_coe MeasurableSet.univ
  rw [Measure.bind_apply hA (probHoldKernel jump).measurable.aemeasurable]
  simp_rw [hap]
  rw [lintegral_add_left (jump.measurable_coe hA)]
  have h2 : (∫⁻ x, jump x A ∂μ) =
      ∫⁻ x, A.indicator (fun x => jump x Set.univ) x ∂μ := by
    rw [← Measure.bind_apply hA jump.measurable.aemeasurable, hb, withDensity_apply _ hA,
      lintegral_indicator hA]
  rw [h2, ← lintegral_add_left (hm.indicator hA)]
  calc
    (∫⁻ x, A.indicator (fun x => jump x Set.univ) x +
        (1 - jump x Set.univ) * Measure.dirac x A ∂μ) =
        ∫⁻ x, A.indicator 1 x ∂μ := by
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ A <;>
        simp [hx, Measure.dirac_apply' _ hA, add_tsub_cancel_of_le (h1 x)]
    _ = μ A := lintegral_indicator_one hA

end SigmaModel
