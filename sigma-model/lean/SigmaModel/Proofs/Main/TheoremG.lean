module

public import SigmaModel.Statements.FieldLimit.Assembly

/-! t.field: Theorem G from the named statements, through the checked assembly `assembleFieldLimit`. -/

public section

namespace SigmaModel

/-- Theorem G (t.field), with inputs that are proved elsewhere. -/
theorem TheoremG.proof_of
    (grid : FieldProfilePathCoupling.Stmt)
    (fourier : FieldSobolevPathCoupling.Stmt)
    (coupling : FieldCoupling.Stmt)
    (modes : FieldFourierCutoff.Stmt)
    (bound : FieldSpinSobolevBound.Stmt)
    (inc : FieldIncrements.Stmt)
    (vals : FieldIncrementValues.Stmt)
    (moments : FieldLimitMoments.Stmt)
    (anchorNonzero : FieldAnchorNonzero.Stmt)
    (spin : FieldSpinPaths.Stmt)
    (limitProfiles : FieldProfilePaths.Stmt)
    (limitCutoff : FieldCutoffPaths.Stmt)
    (process : Bg.TorusProcessExists.Stmt)
    (noise : Bg.Isonormal.Stmt)
    (separable : Bg.HNegSeparable.Stmt)
    (past : Bg.PlaneHeatPast.Stmt)
    (unique : FieldCutoffVersionUnique.Stmt) :
    TheoremG.Stmt :=
  assembleFieldLimit grid fourier coupling modes bound inc vals moments anchorNonzero spin
    limitProfiles limitCutoff process noise separable past unique

end SigmaModel
