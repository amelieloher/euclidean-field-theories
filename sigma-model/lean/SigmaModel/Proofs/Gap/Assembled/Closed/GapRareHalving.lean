module

public import SigmaModel.Proofs.Gap.Assembled.GapRareHalving
public import SigmaModel.Proofs.Gap.PairFactor.Closed.GapPairFactor
public import SigmaModel.Proofs.Gap.PairsFail.Proof
public import SigmaModel.Proofs.Gap.RareStep.Proof

/-! `GapRareHalving.Stmt`: the inputs of `GapRareHalving.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRareHalving.Stmt` without open inputs. -/
theorem GapRareHalving.proof : GapRareHalving.Stmt :=
  GapRareHalving.proof_of
    SigmaModel.GapPairFactor.proof
    SigmaModel.GapPairsFail.proof
    SigmaModel.GapRareStep.proof

end SigmaModel
