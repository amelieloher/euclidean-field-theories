module

public import SigmaModel.Proofs.Step.BoxComparison.Box
public import SigmaModel.Proofs.Step.FormalContraction.Closed.FormalBoxSame
public import SigmaModel.Proofs.Step.Symmetry.Average

/-! `FormalBox.Stmt`: the inputs of `FormalBox.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FormalBox.Stmt` without open inputs. -/
theorem FormalBox.proof : FormalBox.Stmt :=
  FormalBox.proof_of
    SigmaModel.FormalBoxSame.proof
    SigmaModel.FormalAverage.proof

end SigmaModel
