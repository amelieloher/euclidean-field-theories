module

public import SigmaModel.Proofs.Step.Structure.SmoothStructure
public import SigmaModel.Proofs.Step.Structure.Agreement

/-! Assembly of the restored structure (l.step.restore/periods, L2116–L2137). -/

public section

namespace SigmaModel

theorem RestoreStructure.proof : RestoreStructure.Stmt :=
  restoreStructure RestoreSmoothStructure.proof
    (RestoredAgreement.proof false) (RestoredAgreement.proof true)

end SigmaModel
