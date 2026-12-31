module

public import SigmaModel.Proofs.Exp.Agreement.Proof
public import SigmaModel.Proofs.Exp.TorusWeights.Proof

/-! `OutputAgrees.Stmt`: the inputs of `OutputAgrees.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OutputAgrees.Stmt` without open inputs. -/
theorem OutputAgrees.proof : OutputAgrees.Stmt :=
  OutputAgrees.proof_of
    SigmaModel.TorusSelectionIntegral.proof

end SigmaModel
