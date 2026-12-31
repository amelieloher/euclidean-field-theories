module

public import SigmaModel.Proofs.Loc.Filling.Closed.LocFill
public import SigmaModel.Proofs.Loc.RegionFilling.Main
public import SigmaModel.Proofs.Loc.Regions.RegionGeometry

/-! `LocRegionFilling.Stmt`: the inputs of `LocRegionFilling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocRegionFilling.Stmt` without open inputs. -/
theorem LocRegionFilling.proof : LocRegionFilling.Stmt :=
  LocRegionFilling.proof_of
    SigmaModel.LocRegionGeometry.proof
    SigmaModel.LocFill.proof

end SigmaModel
