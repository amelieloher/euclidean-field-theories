module

public import SigmaModel.Proofs.Grad.FrameRule.NormalizedWallLimit
public import SigmaModel.Proofs.Grad.ResidualPoincare.Main

/-! `GradResidualPoincare.Stmt`: the inputs of `GradResidualPoincare.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GradResidualPoincare.Stmt` without open inputs. -/
theorem GradResidualPoincare.proof : GradResidualPoincare.Stmt :=
  GradResidualPoincare.proof_of
    SigmaModel.GradNormalizedWallLimit.proof

end SigmaModel
