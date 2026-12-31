module

public import SigmaModel.Proofs.Pred.Prediction.Assembly
public import SigmaModel.Proofs.Pred.Supremum.Proof

/-! `CutGridPrediction.Stmt`: the inputs of `CutGridPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CutGridPrediction.Stmt` without open inputs. -/
theorem CutGridPrediction.proof : CutGridPrediction.Stmt :=
  CutGridPrediction.proof_of
    SigmaModel.CutSupremum.proof

end SigmaModel
