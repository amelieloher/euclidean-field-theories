module

public import SigmaModel.Statements.Pred.Assembly
import SigmaModel.Proofs.Pred.Prediction.Columns
import SigmaModel.Proofs.Pred.Prediction.Fold
import SigmaModel.Proofs.Pred.Forms.Proof
import SigmaModel.Proofs.Pred.Divergence.Proof
import SigmaModel.Proofs.Pred.WeightedInverse.Weighted

/-! CutGridPrediction, P2:L2363–2433, from the named matrix estimates. -/

public section

namespace SigmaModel

theorem CutGridPrediction.proof_of (hsup : CutSupremum.Stmt) :
    CutGridPrediction.Stmt :=
  cutGridPrediction_of CutForms.proof CutDivergence.proof CutWeightedInverse.proof
    hsup CutPredictionColumns.proof CutPredictionFold.proof

end SigmaModel
