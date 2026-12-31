module

public import SigmaModel.Proofs.Spin.Cutoff.Proof
public import SigmaModel.Proofs.Spin.Linear.Value

/-! `SpinCutoff.Stmt`: the inputs of `SpinCutoff.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinCutoff.Stmt` without open inputs. -/
theorem SpinCutoff.proof : SpinCutoff.Stmt :=
  SpinCutoff.proof_of
    SigmaModel.SpinValue.proof

end SigmaModel
