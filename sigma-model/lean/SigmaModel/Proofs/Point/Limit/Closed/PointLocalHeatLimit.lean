module

public import SigmaModel.Proofs.Point.FreeHeat.HeatApprox
public import SigmaModel.Proofs.Point.Limit.LocalHeat

/-! `PointLocalHeatLimit.Stmt`: the inputs of `PointLocalHeatLimit.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PointLocalHeatLimit.Stmt` without open inputs. -/
theorem PointLocalHeatLimit.proof : PointLocalHeatLimit.Stmt :=
  PointLocalHeatLimit.proof_of
    SigmaModel.PointFreeHeatApprox.proof

end SigmaModel
