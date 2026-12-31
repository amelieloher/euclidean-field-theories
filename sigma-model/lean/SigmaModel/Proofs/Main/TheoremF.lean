module

public import SigmaModel.Statements.Point.Assembly

/-! t.point: Theorem F from the named statements, through the checked assembly `assembleTheoremF`. -/

public section

namespace SigmaModel

/-- Theorem F (t.point), with inputs that are proved elsewhere. -/
theorem TheoremF.proof_of
    (hHeat : PointHeat.Stmt)
    (hEarly : PointEarly.Stmt)
    (hShort : PointDiagonalShort.Stmt)
    (hPath : Bg.TorusPaths.Stmt)
    (hPlane : PointRelativePlane.Stmt)
    (hSpace : PointSusceptibility.Stmt)
    (hTime : PointTimeIntegral.Stmt) :
    TheoremF.Stmt :=
  assembleTheoremF hHeat hEarly hShort hPath hPlane hSpace hTime

end SigmaModel
