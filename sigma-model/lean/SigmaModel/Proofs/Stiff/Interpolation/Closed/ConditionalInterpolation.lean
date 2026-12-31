module

public import SigmaModel.Proofs.Stiff.Interpolation.Proof
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-! `ConditionalInterpolation.Stmt`: the inputs of `ConditionalInterpolation.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ConditionalInterpolation.Stmt` without open inputs. -/
theorem ConditionalInterpolation.proof : ConditionalInterpolation.Stmt :=
  ConditionalInterpolation.proof_of
    SigmaModel.ConditionalTaylor.proof

end SigmaModel
