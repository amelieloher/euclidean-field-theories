module

public import SigmaModel.Proofs.Point.Copy.Sum

/-! `PointProjectLift.Stmt`, L7582–L7587 and L8004–L8012.
The finite copy telescope is estimated by Minkowski, including zero summands. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open FormCalc PointCopy

/-- The projection bound for the sum follows from the contractive resolvent and
the finite sum of its slow components. -/
theorem PointProjectLift.proof_of (hC : PointProjectContract.Stmt) : PointProjectLift.Stmt := by
  classical
  intro n R N _ hn hR β r p hβ hr hp μ Q U V hsum hV A hA
  have hn₀ : 0 < n := by omega
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn₀ β R R
  have hUm : Measurable U := by
    apply Measurable.of_eval
    intro I
    simp_rw [hsum]
    exact Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply I).comp (hV j).1
  obtain ⟨hPm, hPle⟩ := hC n R hn hR β r hβ hr Q U hUm
  refine ⟨eLpNorm_mono_real hPm.aestronglyMeasurable fun η => ?_, ?_⟩
  · rw [Real.norm_of_nonneg (show 0 ≤ pointProjectionNorm β Q U η from norm_nonneg _)]
    exact hPle η
  · have h₂ j : MemLp (fun q => arr (boxArr Q (V j) q (Q.restrict q))) 2 μ :=
      (hV j).2.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp.le)
    have hfib : ∀ᵐ η ∂μ, ∀ j,
        MemLp (fun q => arr (boxArr Q (V j) η q)) 2 (condLaw β Q η) :=
      ae_all_iff.mpr fun j => restricted_memLp_ae hn₀ β Q
        ((Bg.TorusDisintegration.proof n hn₀ β R R).2 Q) (V j) (hV j).1 (h₂ j)
    have hm := CostPathLength.measurable_slow_component hn₀ β r Q U hUm
    have hU : U = fun q I => ∑ j, V j q I := funext fun q => funext (hsum q)
    have hpt : ∀ᵐ η ∂μ, ‖‖(boxPair β r Q U η).fst‖‖ ≤
        ∑ j, ‖(boxPair β r Q (V j) η).fst‖ := by
      filter_upwards [hfib] with η hη
      rw [Real.norm_of_nonneg (norm_nonneg _), hU, slow_component_sum β r Q V η hη]
      exact norm_sum_le _ _
    exact (eLpNorm_mono_ae_real hm.aestronglyMeasurable hpt).trans
      (CostTraceLow.finite_moment (ENNReal.one_le_ofReal.mpr (by linarith))
        Finset.univ (fun j η => ‖(boxPair β r Q (V j) η).fst‖) A
        (fun j _ => (hA j).1) (fun j _ => (hA j).2))

end SigmaModel
