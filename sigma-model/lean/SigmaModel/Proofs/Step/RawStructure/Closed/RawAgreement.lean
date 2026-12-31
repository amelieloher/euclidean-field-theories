module

public import SigmaModel.Proofs.Exp.Agreement.Closed.OutputAgrees
public import SigmaModel.Proofs.Step.RawStructure.Proof

/-! `RawAgreement.Stmt`: the inputs of `RawAgreement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RawAgreement.Stmt` without open inputs. -/
theorem RawAgreement.proof : RawAgreement.Stmt :=
  RawAgreement.proof_of
    SigmaModel.OutputAgrees.proof

end SigmaModel
