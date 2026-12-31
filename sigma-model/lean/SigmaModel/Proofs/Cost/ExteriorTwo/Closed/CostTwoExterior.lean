module

public import SigmaModel.Proofs.Cost.ExteriorTwo.Proof
public import SigmaModel.Proofs.FormCalc.Restrict.Proof
public import SigmaModel.Proofs.FormCalc.TwoRotations.Proof

/-! `CostTwoExterior.Stmt`: the inputs of `CostTwoExterior.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostTwoExterior.Stmt` without open inputs. -/
theorem CostTwoExterior.proof : CostTwoExterior.Stmt :=
  CostTwoExterior.proof_of
    SigmaModel.FormCalc.HodgeRestrict.proof
    SigmaModel.FormCalc.TwoRotations.proof

end SigmaModel
