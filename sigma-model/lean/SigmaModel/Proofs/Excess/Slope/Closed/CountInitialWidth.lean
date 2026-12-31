module

public import SigmaModel.Proofs.Excess.Slope.Closed.CountSlope
public import SigmaModel.Proofs.Excess.Slope.CountInitialWidth
public import SigmaModel.Proofs.Mass.Cylinder.Closed.MassCylinder

/-! `CountInitialWidth.Stmt`: the inputs of `CountInitialWidth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CountInitialWidth.Stmt` without open inputs. -/
theorem CountInitialWidth.proof : CountInitialWidth.Stmt :=
  CountInitialWidth.proof_of
    SigmaModel.CountSlope.proof
    SigmaModel.MassCylinder.proof

end SigmaModel
