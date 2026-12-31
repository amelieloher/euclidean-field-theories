module

public import SigmaModel.Proofs.Grad.MassPair.Proof
public import SigmaModel.Proofs.Grad.VelocityExpansion.Closed.GradVelocityExpansion

/-! `GradVelocityMassPair.Stmt`: the inputs of `GradVelocityMassPair.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradVelocityMassPair.Stmt` without open inputs. -/
theorem GradVelocityMassPair.proof : GradVelocityMassPair.Stmt :=
  GradVelocityMassPair.proof_of
    SigmaModel.GradVelocityExpansion.proof

end SigmaModel
