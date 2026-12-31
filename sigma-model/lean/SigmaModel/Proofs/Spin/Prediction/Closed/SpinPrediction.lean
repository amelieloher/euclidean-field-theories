module

public import SigmaModel.Proofs.Spin.Contraction.Closed.SpinCentredContraction
public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Grouped.Scales
public import SigmaModel.Proofs.Spin.Prediction.Prediction
public import SigmaModel.Proofs.Spin.Source.Proof

/-! `SpinPrediction.Stmt`: the inputs of `SpinPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinPrediction.Stmt` without open inputs. -/
theorem SpinPrediction.proof : SpinPrediction.Stmt :=
  SpinPrediction.proof_of
    SigmaModel.SpinCentredContraction.proof
    SigmaModel.SpinContractionSource.proof
    SigmaModel.SpinDivergenceTransfer.proof
    SigmaModel.SpinErrorSum.proof

end SigmaModel
