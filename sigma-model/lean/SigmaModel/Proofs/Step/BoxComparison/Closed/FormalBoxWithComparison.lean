module

public import SigmaModel.Proofs.Step.BoxComparison.Box
public import SigmaModel.Proofs.Step.FormalContraction.Closed.FormalBoxSame
public import SigmaModel.Proofs.Step.Symmetry.Average

/-! `FormalBoxWithComparison.Stmt`: the inputs of `FormalBoxWithComparison.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `FormalBoxWithComparison.Stmt` without open inputs. -/
theorem FormalBoxWithComparison.proof : FormalBoxWithComparison.Stmt :=
  FormalBoxWithComparison.proof_of
    SigmaModel.FormalBoxSame.proof
    SigmaModel.FormalAverage.proof

end SigmaModel
