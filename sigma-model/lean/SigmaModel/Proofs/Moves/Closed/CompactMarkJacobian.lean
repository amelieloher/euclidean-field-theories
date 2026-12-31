module

public import SigmaModel.Proofs.Moves.Bridge
public import SigmaModel.Proofs.Prob.Jacobian.Measurable

/-! `CompactMarkJacobian.Stmt`: the inputs of `CompactMarkJacobian.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `CompactMarkJacobian.Stmt` without open inputs. -/
theorem CompactMarkJacobian.proof : CompactMarkJacobian.Stmt :=
  CompactMarkJacobian.proof_of
    SigmaModel.ProbSphereJacobianMeasurable.proof

end SigmaModel
