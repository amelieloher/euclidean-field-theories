module

public import SigmaModel.Proofs.Step.ChangeBounds.Component
public import SigmaModel.Proofs.Step.ChangeBounds.Geometry

/-! ChangeBounds (L2075–L2080, L2133–L2137), from the geometry and component estimates. -/

public section

namespace SigmaModel

theorem ChangeBounds.proof_of (hE : ExpLogDisk.Stmt)
    (hRaw : RawError.Stmt) (hR : RestoreBounds.Stmt)
    (hN : NominalTerms.Stmt) (hS : LargeStep.Stmt) :
    ChangeBounds.Stmt :=
  changeBounds (ChangeGeometry.proof_of hS hE EnergyTerms.proof)
    (changeSiteBounds (ChangeComponentBounds.proof_of hE hRaw hR hN hS))

end SigmaModel
