module

public import SigmaModel.Proofs.Cost.AngleChord.Closed.CostAngleChord
public import SigmaModel.Proofs.Cost.FixedRotation.Closed.CostFixedRotation
public import SigmaModel.Proofs.Cost.PathLength.LossProof
public import SigmaModel.Proofs.Cost.PathMoments.Closed.CostPathMoments

/-! `CostPathLoss.Stmt`: the inputs of `CostPathLoss.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostPathLoss.Stmt` without open inputs. -/
theorem CostPathLoss.proof : CostPathLoss.Stmt :=
  CostPathLoss.proof_of
    SigmaModel.CostPathMoments.proof
    SigmaModel.CostAngleChord.proof
    SigmaModel.CostFixedRotation.proof

end SigmaModel
