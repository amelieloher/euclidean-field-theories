module

public import SigmaModel.Proofs.Exp.Agreement.Closed.OutputAgrees
public import SigmaModel.Proofs.Exp.OutputSymmetry.Closed.OutputSymmetry
public import SigmaModel.Proofs.Step.RawStructure.Proof

/-! `RawStructure.Stmt`: the inputs of `RawStructure.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RawStructure.Stmt` without open inputs. -/
theorem RawStructure.proof : RawStructure.Stmt :=
  RawStructure.proof_of
    SigmaModel.OutputAgrees.proof
    SigmaModel.OutputSymmetry.proof

end SigmaModel
