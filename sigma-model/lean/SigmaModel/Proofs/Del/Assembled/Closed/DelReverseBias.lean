module

public import SigmaModel.Proofs.Del.Assembled.DelReverseBias
public import SigmaModel.Proofs.Del.ReverseDecomposition.Proof
public import SigmaModel.Proofs.Del.ReverseHistoryBias.Proof
public import SigmaModel.Proofs.Del.ReverseResidualBias.Proof

/-! `DelReverseBias.Stmt`: the inputs of `DelReverseBias.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelReverseBias.Stmt` without open inputs. -/
theorem DelReverseBias.proof : DelReverseBias.Stmt :=
  DelReverseBias.proof_of
    SigmaModel.DelReverseDecomposition.proof
    SigmaModel.DelReverseHistoryBias.proof
    SigmaModel.DelReverseResidualBias.proof

end SigmaModel
