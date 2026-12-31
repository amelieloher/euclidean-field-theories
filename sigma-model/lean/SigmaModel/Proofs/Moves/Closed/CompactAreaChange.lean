module

public import SigmaModel.Proofs.Moves.Bridge
public import SigmaModel.Proofs.Prob.Jacobian.Chain
public import SigmaModel.Proofs.Prob.Substitution.Global

/-! `CompactAreaChange.Stmt`: the inputs of `CompactAreaChange.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactAreaChange.Stmt` without open inputs. -/
theorem CompactAreaChange.proof : CompactAreaChange.Stmt :=
  CompactAreaChange.proof_of
    SigmaModel.ProbSphereSubstitution.proof
    SigmaModel.ProbSphereJacobianChain.proof

end SigmaModel
