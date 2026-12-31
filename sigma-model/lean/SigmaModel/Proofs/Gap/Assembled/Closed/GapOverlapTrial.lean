module

public import SigmaModel.Proofs.Gap.Assembled.GapOverlapTrial
public import SigmaModel.Proofs.Gap.MatchProduct.Proof
public import SigmaModel.Proofs.Gap.MixedInfluence.Influence
public import SigmaModel.Proofs.Gap.OverlapStrip.Closed.GapOverlapStrip
public import SigmaModel.Proofs.Gap.OverlapTails.Proof

/-! `GapOverlapTrial.Stmt`: the inputs of `GapOverlapTrial.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapOverlapTrial.Stmt` without open inputs. -/
theorem GapOverlapTrial.proof : GapOverlapTrial.Stmt :=
  GapOverlapTrial.proof_of
    SigmaModel.GapOverlapStrip.proof
    SigmaModel.GapOverlapTails.proof
    SigmaModel.GapMatchProduct.proof
    SigmaModel.GapMixedInfluence.proof

end SigmaModel
