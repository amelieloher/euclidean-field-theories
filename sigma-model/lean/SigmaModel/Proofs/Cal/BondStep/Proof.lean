module

public import SigmaModel.Proofs.Cal.BondStep.Analytic
public import SigmaModel.Proofs.Grad.CompactLift.Limit
public import SigmaModel.Proofs.Stiff.Assembled.Closed.ChainConditional
public import SigmaModel.Statements.Cal.Assembly

/-!
# CalBondStep, P2:L4828–4864.
Signed prediction and the conditional compact moment give both one-step bounds.
-/

public section

namespace SigmaModel

open Cal

/-- P2:L4854–4864, with the regular-to-wall inverse and coupling estimates as an open input. -/
theorem CalBondStep.proof_of (inverse : ConditionalInverse.Stmt) : CalBondStep.Stmt := by
  unfold CalBondStep.Stmt
  apply Cal.forLargeRules_mono _ (Cal.forLargeRules_and CalBondStep.large_prediction
    (CalBondStep.large_residual ChainConditional.proof inverse GradCompactLift.proof))
  rintro r - ⟨⟨prediction⟩, ⟨residual⟩⟩
  exact CalBondStep.run_estimate prediction residual

end SigmaModel
