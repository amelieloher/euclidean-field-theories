module

public import SigmaModel.Proofs.Cal.Closed.CalBonds
public import SigmaModel.Proofs.Cal.DeepNorm.Proof
public import SigmaModel.Proofs.Cal.ScalarRelative.Closed.CalScalarRelative

/-! `CalDeepNorm.Stmt`: the inputs of `CalDeepNorm.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalDeepNorm.Stmt` without open inputs. -/
theorem CalDeepNorm.proof : CalDeepNorm.Stmt :=
  CalDeepNorm.proof_of
    SigmaModel.CalBonds.proof
    SigmaModel.CalScalarRelative.proof

end SigmaModel
