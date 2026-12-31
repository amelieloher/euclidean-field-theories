module

public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Proofs.Spin.Smoothing.Action
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Lift.Chart.Precision

/-!
# LiftFamilyExists

The common family of local formulas, L3989–L3995, L4003–L4020 and L4240–L4247.
-/

public section

namespace SigmaModel

theorem LiftFamilyExists.proof : LiftFamilyExists.Stmt :=
  liftFamilyExists SpinActionSmoothing.proof LocPrefixExtension.proof LiftChart.proof

end SigmaModel
