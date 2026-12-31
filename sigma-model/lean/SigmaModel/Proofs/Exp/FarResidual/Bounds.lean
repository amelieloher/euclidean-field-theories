module

public import SigmaModel.Statements.Exp.PredictionAssembly
public import SigmaModel.Proofs.Exp.FarResidual.Proof

/-!
# FarBounds

Combine the predictor and stationary residual estimates of L1345–L1350 and L1378–L1395.
-/

public section

namespace SigmaModel

theorem FarBounds.proof_of (hFarPrediction : FarPrediction.Stmt) (hPrediction : Prediction.Stmt)
    (hLarge : LargeStep.Stmt) : FarBounds.Stmt :=
  farBounds hFarPrediction (FarResidual.proof_of hPrediction hLarge)

end SigmaModel
