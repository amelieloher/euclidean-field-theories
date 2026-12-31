module

public import SigmaModel.Proofs.Loc.Difference.RegionDifference
public import SigmaModel.Proofs.Loc.Difference.SparseFootprint

/-! # LocCoverDifference (L2932–L2988) -/

public section

namespace SigmaModel

theorem LocCoverDifference.proof_of (region : LocRegionDifference.Stmt) :
    LocCoverDifference.Stmt :=
  locCoverDifferenceAssembly region LocSparseFootprint.proof

theorem LocCoverDifference.proof : LocCoverDifference.Stmt :=
  LocCoverDifference.proof_of LocRegionDifference.proof

end SigmaModel
