module

public import SigmaModel.Proofs.Gap.AheadEnds.OpeningScalar
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapCutEntropy
public import SigmaModel.Proofs.Gap.Assembled.GapOpeningCoupling
public import SigmaModel.Proofs.Gap.MatchProduct.Proof
public import SigmaModel.Proofs.Gap.MixedInfluence.EntropyMatch
public import SigmaModel.Proofs.Gap.MixedInfluence.Influence
public import SigmaModel.Proofs.Gap.OpeningTails.Proof
public import SigmaModel.Proofs.Gap.TrialRecursion.Proof
public import SigmaModel.Proofs.Gap.WallSeparation.Proof

/-! `GapOpeningCoupling.Stmt`: the inputs of `GapOpeningCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapOpeningCoupling.Stmt` without open inputs. -/
theorem GapOpeningCoupling.proof : GapOpeningCoupling.Stmt :=
  GapOpeningCoupling.proof_of
    SigmaModel.GapWallSeparation.proof
    SigmaModel.GapOpeningTails.proof
    SigmaModel.GapOpeningScalar.proof
    SigmaModel.GapCutEntropy.proof
    SigmaModel.GapEntropyMatch.proof
    SigmaModel.GapMatchProduct.proof
    SigmaModel.GapMixedInfluence.proof
    SigmaModel.GapTrialRecursion.proof

end SigmaModel
