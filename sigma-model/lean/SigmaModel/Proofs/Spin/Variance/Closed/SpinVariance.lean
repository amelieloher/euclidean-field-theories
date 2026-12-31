module

public import SigmaModel.Proofs.Spin.Accumulation.Proof
public import SigmaModel.Proofs.Spin.Variance.Proof

/-! `SpinVariance.Stmt`: the inputs of `SpinVariance.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `SpinVariance.Stmt` without open inputs. -/
theorem SpinVariance.proof : SpinVariance.Stmt :=
  SpinVariance.proof_of
    SigmaModel.SpinVarianceAccumulation.proof

end SigmaModel
