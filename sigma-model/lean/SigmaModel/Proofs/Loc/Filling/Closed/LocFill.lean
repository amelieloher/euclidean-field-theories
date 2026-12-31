module

public import SigmaModel.Proofs.Loc.Feasible.Main
public import SigmaModel.Proofs.Loc.Filling.Measurable

/-! `LocFill.Stmt`: the inputs of `LocFill.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LocFill.Stmt` without open inputs. -/
theorem LocFill.proof : LocFill.Stmt :=
  LocFill.proof_of
    SigmaModel.LocFillFeasible.proof

end SigmaModel
