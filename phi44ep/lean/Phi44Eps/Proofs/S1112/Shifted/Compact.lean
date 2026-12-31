module

public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Inequalities between measures from test functions

Paper `paper/phi44eps.tex`, lines 4278–4282: the inequalities between the measures `𝒫_r` and `𝒢(x)dx` are inequalities between their integrals of nonnegative functions in `C_c(ℝ³)`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Shifted

/-- If `∫ψ dμ ≤ ∫ψ dν` for all nonnegative `ψ ∈ C_c(ℝ³)`, then `μ ≤ ν`. -/
theorem le_of_forall_isCc {μ ν : Measure Space} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ ψ : Space → ℝ, IsCc ψ → (∀ x, 0 ≤ ψ x) → ∫⁻ x, ENNReal.ofReal (ψ x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν) : μ ≤ ν := by
  have hU (U : Set Space) (hU : IsOpen U) : μ U ≤ ν U := by
    rw [hU.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.2 hKU)
    refine le_trans ?_ ((h f ⟨f.continuous, h3⟩ fun x => (h4 x).1).trans ?_)
    · rw [← lintegral_indicator_one hK.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · simp [hx, h1 hx]
      · simp [hx]
    · rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ U
      · simpa [hx] using (h4 x).2
      · simp [hx, h2 hx]
  refine Measure.le_iff.2 fun A _ => ?_
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun U hAU => le_iInf fun hO => (measure_mono hAU).trans (hU U hO)

end Phi44Eps.Proofs.Shifted
