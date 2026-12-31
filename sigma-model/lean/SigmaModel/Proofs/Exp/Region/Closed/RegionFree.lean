module

public import SigmaModel.Proofs.Exp.Integrands.Closed.IntegrandBounded
public import SigmaModel.Proofs.Exp.LargeStep.Closed.LargeStep
public import SigmaModel.Proofs.Exp.Region.Proof

/-! `RegionFree.Stmt`: the inputs of `RegionFree.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RegionFree.Stmt` without open inputs. -/
theorem RegionFree.proof : RegionFree.Stmt :=
  RegionFree.proof_of
    SigmaModel.LargeStep.proof
    SigmaModel.IntegrandBounded.proof

end SigmaModel
