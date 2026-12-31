module

public import SigmaModel.Proofs.Del.MinimumPrediction.Proof
public import SigmaModel.Proofs.Gap.ChainPrediction

/-! `GapChainPrediction.Stmt`: the inputs of `GapChainPrediction.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapChainPrediction.Stmt` without open inputs. -/
theorem GapChainPrediction.proof : GapChainPrediction.Stmt :=
  GapChainPrediction.proof_of
    SigmaModel.DelMinimumPrediction.proof

end SigmaModel
