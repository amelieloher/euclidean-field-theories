module

public import SigmaModel.Proofs.Stiff.BlockFineMatch.Proof
public import SigmaModel.Proofs.Stiff.BlockIncrement.Proof

/-! `BlockIncrement.Stmt`: the inputs of `BlockIncrement.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `BlockIncrement.Stmt` without open inputs. -/
theorem BlockIncrement.proof : BlockIncrement.Stmt :=
  BlockIncrement.proof_of
    SigmaModel.BlockFineMatch.proof

end SigmaModel
