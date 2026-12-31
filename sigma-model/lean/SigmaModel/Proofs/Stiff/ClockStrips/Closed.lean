module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Stiff.ClockStrips.Proof
import SigmaModel.Proofs.Stiff.StepRegularEnergy.Proof

/-!
# `ClockStrips`, with its input

P2:L2887–2940. `ClockStrips.proof_of` applied to `StepRegularEnergy`.
-/

public section

namespace SigmaModel

/-- `t.grad.scales`, the strip bound of the new level. -/
theorem ClockStrips.proof : ClockStrips.Stmt :=
  ClockStrips.proof_of StepRegularEnergy.proof

end SigmaModel
