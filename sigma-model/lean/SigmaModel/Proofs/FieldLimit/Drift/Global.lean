module

public import SigmaModel.Statements.FieldLimit.Drift
import SigmaModel.Proofs.Bg.Laws.Tower.Tower
import SigmaModel.Proofs.Field.Dual.Global

/-! # FieldDriftGlobal (L8077–L8082)
The conditional dual bound controls the full-law resolvent via Gibbs disintegration.
-/

public section

namespace SigmaModel

theorem FieldDriftGlobal.proof : FieldDriftGlobal.Stmt :=
  fieldDriftGlobal_of Bg.TorusDisintegration.proof PointGlobal.proof

end SigmaModel
