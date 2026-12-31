module

public import SigmaModel.Proofs.Cal.Assembled.CalCancelSmoothing
public import SigmaModel.Proofs.Cal.CancelLocalisation.First
public import SigmaModel.Proofs.Cal.CancelLocalisation.Proof
public import SigmaModel.Proofs.Cal.CancelRecursion.Proof

/-! `CalCancelSmoothing.Stmt`: the inputs of `CalCancelSmoothing.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalCancelSmoothing.Stmt` without open inputs. -/
theorem CalCancelSmoothing.proof : CalCancelSmoothing.Stmt :=
  CalCancelSmoothing.proof_of
    SigmaModel.CalCancelRecursion.proof
    SigmaModel.CalCancelLocalisation.proof
    SigmaModel.CalCancelFirstDerivative.proof

end SigmaModel
