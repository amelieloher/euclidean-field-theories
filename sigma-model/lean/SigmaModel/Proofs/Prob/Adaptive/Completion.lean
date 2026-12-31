module

public import SigmaModel.Statements.Prob.Adaptive

/-!
# Adaptive completion: `ProbAdaptiveCompletion`

P2:L5933, L6097. Associativity of measure bind iterates the one-step
completion identity.

-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel

theorem ProbAdaptiveCompletion.proof : ProbAdaptiveCompletion.Stmt := by
  intro S X _ _ K _ T _ μ hT hμ _ j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [hμ, Measure.bind_bind (T j).measurable.aemeasurable K.measurable.aemeasurable, ← ih]
    exact Measure.bind_congr_right (Filter.Eventually.of_forall fun s => hT j s)

end SigmaModel
