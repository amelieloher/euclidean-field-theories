module

public import SigmaModel.Proofs.Moves.RemainderTrace.Proof
public import SigmaModel.Proofs.Moves.SpinTrace.Spin

/-! `CompactSpinTrace.Stmt`: the inputs of `CompactSpinTrace.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactSpinTrace.Stmt` without open inputs. -/
theorem CompactSpinTrace.proof : CompactSpinTrace.Stmt :=
  CompactSpinTrace.proof_of
    SigmaModel.CompactRemainderTrace.proof

end SigmaModel
