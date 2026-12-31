module

public import SigmaModel.Proofs.Mass.Cylinder.Moments
public import SigmaModel.Proofs.Mass.CylinderTop.CovarianceLimit
public import SigmaModel.Proofs.Screen.Decay.Closed.ScreenDecay
public import SigmaModel.Proofs.Stable.Comparison.Torus

/-! `MassCylinderMoments.Stmt`: the inputs of `MassCylinderMoments.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassCylinderMoments.Stmt` without open inputs. -/
theorem MassCylinderMoments.proof : MassCylinderMoments.Stmt :=
  MassCylinderMoments.proof_of
    SigmaModel.ScreenDecay.proof
    SigmaModel.TorusPolynomialComparison.proof
    SigmaModel.MassCylinderCovarianceLimit.proof

end SigmaModel
