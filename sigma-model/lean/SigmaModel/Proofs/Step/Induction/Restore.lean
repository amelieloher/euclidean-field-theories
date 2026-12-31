module

public import SigmaModel.Statements.Step.RestoreAssembly
public import SigmaModel.Proofs.Exp.CoverChanges.Proof
public import SigmaModel.Proofs.Step.BulkTests.Proof

/-! # Restore (L1992–L2137)

Assemble the ordinary and disk restoration results from the named inputs.
-/

public section

namespace SigmaModel

theorem Restore.proof_of (hlog : ExpLogDisk.Stmt) (hraw : RawError.Stmt)
    (hbound : RestoreBounds.Stmt) (hstruct : RestoreStructure.Stmt)
    (hexp : RestoreExponent.Stmt) (hchange : ChangeBounds.Stmt)
    (hlarge : LargeStep.Stmt) : Restore.Stmt := by
  intro disk
  cases disk
  · exact restore hlog CoverChanges.proof hraw hbound hstruct hexp hchange
      RawBulkTests.proof hlarge
  · exact restoreDisk hlog CoverChanges.proof hraw hbound hstruct hexp hchange
      RawBulkTests.proof hlarge

end SigmaModel
