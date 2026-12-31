module

public import SigmaModel.Proofs.Spin.Divergence.Proof
public import SigmaModel.Proofs.Spin.ErrorFields.ErrorFields

/-! `SpinErrorFields.Stmt`: the inputs of `SpinErrorFields.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinErrorFields.Stmt` without open inputs. -/
theorem SpinErrorFields.proof : SpinErrorFields.Stmt :=
  SpinErrorFields.proof_of
    SigmaModel.SpinDivergenceTransfer.proof

end SigmaModel
