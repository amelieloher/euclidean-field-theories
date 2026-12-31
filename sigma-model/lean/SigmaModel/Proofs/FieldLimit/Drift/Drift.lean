module

public import SigmaModel.Statements.FieldLimit.DriftPatch
import SigmaModel.Proofs.FieldLimit.Drift.Global

/-! # FieldDrift (L7971–L7975, L8082–L8083)
Transfer the conditional estimate between periods and apply the global comparison.
-/

public section

namespace SigmaModel

theorem FieldDrift.proof_of (patch : FieldDriftPatch.Stmt)
    (transfer : FieldTransfer.Stmt) : FieldDrift.Stmt :=
  fieldDrift_of_patch patch transfer FieldDriftGlobal.proof

end SigmaModel
