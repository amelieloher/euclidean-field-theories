module

public import SigmaModel.Proofs.Cost.Printed.Labels
public import SigmaModel.Proofs.Cost.Printed.LiftLabels
import SigmaModel.Proofs.Cost.ExteriorTwo.Closed.CostTwoExterior
import SigmaModel.Proofs.Lift.History.Closed.LiftResample
import SigmaModel.Proofs.Lift.Gradient.Closed.LiftGradient
import SigmaModel.Proofs.Lift.OneSmooth.Proof

/-! `CostLabelsOrder.Stmt` (l.cost.labels, L4808). -/

public section

namespace SigmaModel

open FormCalc CostLabelOne

/-- l.cost.labels with `q₀` depending only on `p` and `p_-`, chosen before the thresholds. -/
theorem CostLabelsOrder.proof : CostLabelsOrder.Stmt := by
  intro n hn
  let q₁ := fun p m : ℝ => 2 * coefficientOrder p m
  let q₂ := fun p m : ℝ => 2 * (2 / (m⁻¹ - 2 / (⌈4 * p⌉₊ : ℝ)))
  let q₀ := fun p m => max (q₁ p m) (q₂ p m)
  have h₀ (p m : ℝ) (_hp : 2 ≤ p) (hm : 1 < m) (hmp : m < p) : 2 ≤ q₀ p m := by
    have := coefficientOrder_ge hm hmp
    exact le_max_of_le_left (by dsimp only [q₁]; linarith)
  have one : CostLabelOneCopyAt n q₀ := by
    intro φ Ag Fclass hφ
    obtain ⟨L₀, hL₀, h⟩ := CostLabelOneCopyAt.proof_of LiftResample.proof hn φ Ag Fclass hφ
    refine ⟨L₀, hL₀, fun L _ hL hdy K A σ hr P D H M₀ p₀ hA hP hH hM hp₀ p m hp hm hmp q hq => ?_⟩
    exact h L hL hdy K A σ hr P D H M₀ p₀ hA hP hH hM hp₀ p m hp hm hmp q
      ((le_max_left _ _).trans hq)
  have two : CostLabelTwoCopyAt n q₀ := by
    intro φ hφ Ag Fclass cg cs Cst hcg hcs hCst
    obtain ⟨L₀, hL₀, h⟩ := CostLabelTwoCopyAt.proof_of CostTwoExterior.proof LiftResample.proof
      hn φ hφ Ag Fclass cg cs Cst hcg hcs hCst
    refine ⟨L₀, hL₀, fun L _ hL hdy K A σ hA hr κ Cf O ε P D M₀ hP hM => ?_⟩
    obtain ⟨H₀, hH₀, h⟩ := h L hL hdy K A σ hA hr κ Cf O ε P D M₀ hP hM
    exact ⟨H₀, hH₀, fun H hH p₀ hp₀ Cstar hCs p m hp hm hmp q hq =>
      h H hH p₀ hp₀ Cstar hCs p m hp hm hmp q ((le_max_right _ _).trans hq)⟩
  exact ⟨q₀, h₀, one, two,
    CostLabelOneLiftAt.proof_of hn h₀ one LiftGradient.proof LiftOneSmooth.proof,
    CostLabelTwoLiftAt.proof_of hn h₀ two LiftGradient.proof LiftOneSmooth.proof⟩

end SigmaModel
