module

public import SigmaModel.Proofs.Cal.ScalarLong.Closed.CalScalarLong
public import SigmaModel.Proofs.Cal.ScalarRelative.Proof
public import SigmaModel.Proofs.Cal.ScalarShort.Proof

/-! `CalScalarRelative.Stmt`: the inputs of `CalScalarRelative.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CalScalarRelative.Stmt` without open inputs. -/
theorem CalScalarRelative.proof : CalScalarRelative.Stmt :=
  CalScalarRelative.proof_of
    SigmaModel.CalScalarShort.proof
    SigmaModel.CalScalarLong.proof

end SigmaModel
