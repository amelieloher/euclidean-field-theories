module

public import SigmaModel.Proofs.Loc.Far.Far
import SigmaModel.Proofs.Loc.Bonds.Moment
import SigmaModel.Proofs.Loc.Bonds.Tail
import SigmaModel.Proofs.Loc.Chessboard.Chessboard
import SigmaModel.Proofs.Loc.Difference.CoverDifference
import SigmaModel.Proofs.Loc.Difference.RegionDifference
import SigmaModel.Proofs.Loc.History.Marginals
import SigmaModel.Proofs.Loc.Reflection.Observation
import SigmaModel.Proofs.Loc.Rough.Moment

/-! LocDerivativeFar (L2866–L2870, L3010–L3021) with the cover and bond-tail inputs discharged. -/

public section

namespace SigmaModel

theorem LocDerivativeFar.proof : LocDerivativeFar.Stmt :=
  LocDerivativeFar.proof_of
    (LocBondTail.proof_of
      (LocBondMoment.proof_of LocRoughMoment.proof LocObservationReflection.proof
        LocChessboardLaw.proof LocHistoryMarginals.proof)
      LocHistoryMarginals.proof)
    (LocCoverDifference.proof_of LocRegionDifference.proof)

end SigmaModel
