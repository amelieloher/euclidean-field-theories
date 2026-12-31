module

public import SigmaModel.Proofs.Mass.Nondegenerate.Proof
public import SigmaModel.Proofs.Mass.TestScore.Bound

/-! `MassAngleNondegenerate.Stmt`: the inputs of `MassAngleNondegenerate.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `MassAngleNondegenerate.Stmt` without open inputs. -/
theorem MassAngleNondegenerate.proof : MassAngleNondegenerate.Stmt :=
  MassAngleNondegenerate.proof_of
    SigmaModel.MassTestScoreBound.proof

end SigmaModel
