module

public import SigmaModel.Proofs.Grad.MassPair.Closed.GradVelocityMassPair
public import SigmaModel.Proofs.Grad.PathEstimates.Proof
public import SigmaModel.Proofs.Grad.PositiveForms.Closed.GradVelocityPositiveForms
public import SigmaModel.Proofs.Grad.VelocityCost.Proof

/-! `GradVelocityCost.Stmt`: the inputs of `GradVelocityCost.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradVelocityCost.Stmt` without open inputs. -/
theorem GradVelocityCost.proof : GradVelocityCost.Stmt :=
  GradVelocityCost.proof_of
    SigmaModel.GradVelocityMassPair.proof
    SigmaModel.GradVelocityPositiveForms.proof
    SigmaModel.GradPathEstimates.proof

end SigmaModel
