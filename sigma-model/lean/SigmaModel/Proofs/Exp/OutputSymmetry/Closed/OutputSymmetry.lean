module

public import SigmaModel.Proofs.Exp.OutputSymmetry.Proof
public import SigmaModel.Proofs.Exp.SquareSymmetry.Proof
public import SigmaModel.Proofs.Exp.Translation.Proof

/-! `OutputSymmetry.Stmt`: the inputs of `OutputSymmetry.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OutputSymmetry.Stmt` without open inputs. -/
theorem OutputSymmetry.proof : OutputSymmetry.Stmt :=
  OutputSymmetry.proof_of
    SigmaModel.WeightTranslation.proof
    SigmaModel.WeightSquareSymmetry.proof

end SigmaModel
