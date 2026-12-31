module

public import SigmaModel.Proofs.Drift.ColourVariance.QuadraticVariance
public import SigmaModel.Proofs.Drift.ColourVariance.WickDecomposition
public import SigmaModel.Proofs.Drift.MicroscopicMoments.Colour
public import SigmaModel.Proofs.Drift.QuarticColour.Proof

/-! `DriftColour.Stmt`: the inputs of `DriftColour.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DriftColour.Stmt` without open inputs. -/
theorem DriftColour.proof : DriftColour.Stmt :=
  DriftColour.proof_of
    SigmaModel.DriftWickDecomposition.proof
    SigmaModel.DriftQuadraticVariance.proof
    SigmaModel.DriftQuarticColour.proof

end SigmaModel
