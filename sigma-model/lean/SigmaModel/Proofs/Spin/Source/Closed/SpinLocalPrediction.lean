module

public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Source.Assembly

/-! `SpinLocalPrediction.Stmt`: the inputs of `SpinLocalPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinLocalPrediction.Stmt` without open inputs. -/
theorem SpinLocalPrediction.proof : SpinLocalPrediction.Stmt :=
  SpinLocalPrediction.proof_of
    SigmaModel.SpinDivergenceTransfer.proof

end SigmaModel
