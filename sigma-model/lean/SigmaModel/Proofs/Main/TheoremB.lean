module

public import SigmaModel.Statements.Drift.Assembly

/-! t.stiff: Theorem B from the named statements, through the checked assembly `assembleTheoremB`. -/

public section

namespace SigmaModel

/-- Theorem B (t.stiff), with inputs that are proved elsewhere. -/
theorem TheoremB.proof_of
    (hTower : OrdinaryTower.Stmt)
    (hBox : FormalBox.Stmt)
    (hRate : DriftRate.Stmt)
    (hRun : OrdinaryRun.Stmt)
    (hBridge : SquarePrefix.Stmt)
    (hClass : SquareDensityClass.Stmt)
    (hSide : DriftFiniteSide.Stmt)
    (hExit : DriftNoExit.Stmt)
    (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt)
    (hGrid : DriftGridCalculus.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt) :
    TheoremB.Stmt :=
  (assembleTheoremB hTower hBox hRate hRun hBridge hClass hSide hExit hInc hCompare hGrid
    hIntrinsic).1

/-- The light form of Theorem B from the same inputs. -/
theorem TheoremB.light_of
    (hTower : OrdinaryTower.Stmt)
    (hBox : FormalBox.Stmt)
    (hRate : DriftRate.Stmt)
    (hRun : OrdinaryRun.Stmt)
    (hBridge : SquarePrefix.Stmt)
    (hClass : SquareDensityClass.Stmt)
    (hSide : DriftFiniteSide.Stmt)
    (hExit : DriftNoExit.Stmt)
    (hInc : DriftRegularIncrement.Stmt)
    (hCompare : DriftGridComparison.Stmt)
    (hGrid : DriftGridCalculus.Stmt)
    (hIntrinsic : DriftIntrinsicStrength.Stmt) :
    TheoremB.LightStmt :=
  (assembleTheoremB hTower hBox hRate hRun hBridge hClass hSide hExit hInc hCompare hGrid
    hIntrinsic).2

end SigmaModel
