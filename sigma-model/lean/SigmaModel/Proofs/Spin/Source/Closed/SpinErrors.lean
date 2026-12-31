module

public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.Source.Assembly

/-! `SpinErrors.Stmt`: the inputs of `SpinErrors.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinErrors.Stmt` without open inputs. -/
theorem SpinErrors.proof : SpinErrors.Stmt :=
  SpinErrors.proof_of
    SigmaModel.SpinDivergenceTransfer.proof

end SigmaModel
