module

public import SigmaModel.Proofs.Exp.CentreChords.Closed.CentreChords
public import SigmaModel.Proofs.Exp.LargeStep.Margins
public import SigmaModel.Proofs.Obs.Valid.LargeScales

/-! `Margins.Stmt`: the inputs of `Margins.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `Margins.Stmt` without open inputs. -/
theorem Margins.proof : Margins.Stmt :=
  Margins.proof_of
    SigmaModel.LargeScales.proof
    SigmaModel.CentreChords.proof

end SigmaModel
