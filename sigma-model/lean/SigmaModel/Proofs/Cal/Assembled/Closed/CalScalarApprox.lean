module

public import SigmaModel.Proofs.Cal.Assembled.CalScalarApprox
public import SigmaModel.Proofs.Cal.Assembled.Closed.CalScalarControlled
public import SigmaModel.Proofs.Cal.EndBond

/-! `CalScalarApprox.Stmt`: the inputs of `CalScalarApprox.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarApprox.Stmt` without open inputs. -/
theorem CalScalarApprox.proof : CalScalarApprox.Stmt :=
  CalScalarApprox.proof_of
    SigmaModel.CalScalarControlled.proof
    SigmaModel.CalEndBondBound.proof

end SigmaModel
