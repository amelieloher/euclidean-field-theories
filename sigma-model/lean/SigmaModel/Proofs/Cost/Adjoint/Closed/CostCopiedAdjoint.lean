module

public import SigmaModel.Proofs.Cost.Adjoint.CopiedAdjoint
public import SigmaModel.Proofs.FormCalc.NormDual.Proof

/-! `CostCopiedAdjoint.Stmt`: the inputs of `CostCopiedAdjoint.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CostCopiedAdjoint.Stmt` without open inputs. -/
theorem CostCopiedAdjoint.proof : CostCopiedAdjoint.Stmt :=
  CostCopiedAdjoint.proof_of
    SigmaModel.FormCalc.NormDual.proof

end SigmaModel
