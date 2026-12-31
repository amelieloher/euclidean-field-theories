module

public import SigmaModel.Proofs.Cal.BondStep.Closed.CalBondStep
public import SigmaModel.Proofs.Cal.Bonds

/-! `CalBonds.Stmt`: the inputs of `CalBonds.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalBonds.Stmt` without open inputs. -/
theorem CalBonds.proof : CalBonds.Stmt :=
  CalBonds.proof_of
    SigmaModel.CalBondStep.proof

end SigmaModel
