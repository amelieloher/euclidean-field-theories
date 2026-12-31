module

public import SigmaModel.Proofs.Drift.Rate.OrdinaryRun
public import SigmaModel.Proofs.Obs.Valid.GridStrength
public import SigmaModel.Proofs.Step.Induction.Closed.Step

/-! `OrdinaryRun.Stmt`: the inputs of `OrdinaryRun.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `OrdinaryRun.Stmt` without open inputs. -/
theorem OrdinaryRun.proof : OrdinaryRun.Stmt :=
  OrdinaryRun.proof_of
    SigmaModel.Step.proof
    SigmaModel.GridStrength.proof

end SigmaModel
