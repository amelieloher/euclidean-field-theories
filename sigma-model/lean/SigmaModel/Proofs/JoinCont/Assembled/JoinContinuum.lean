module

public import SigmaModel.Statements.JoinCont.Assembly

/-!
# JoinContinuum from the statements of its parts

The assembly stands beside the statements.
-/

public section

namespace SigmaModel



/-- `JoinContinuum` from its parts. -/
theorem JoinContinuum.proof_of
    (hc : JoinContHomotopyCalculus.Stmt)
    (hbound : JoinContDiskBound.Stmt)
    (hcrude : JoinContCrudeJoin.Stmt)
    (hstages : JoinContExteriorStages.Stmt)
    (hdensity : JoinContExteriorDensity.Stmt)
    (hinterior : JoinContContract.Stmt) : JoinContinuum.Stmt :=
  joinContinuum_of_localPaths hc hbound hcrude hstages hdensity hinterior

end SigmaModel
