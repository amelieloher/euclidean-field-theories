module

public import SigmaModel.Proofs.Gap.Assembled.GapLower
public import SigmaModel.Proofs.Gap.Closed.GapTorusHigher
public import SigmaModel.Proofs.Gap.Closed.GapTorusThree
public import SigmaModel.Proofs.Gap.Plane.Proof
public import SigmaModel.Proofs.Range.Gap.Closure

/-! `GapLower.Stmt`: the inputs of `GapLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapLower.Stmt` without open inputs. -/
theorem GapLower.proof : GapLower.Stmt :=
  GapLower.proof_of
    SigmaModel.GapTorusHigher.proof
    SigmaModel.GapTorusThree.proof
    SigmaModel.RelaxGapPlane.proof
    SigmaModel.RelaxGapClosure.proof

end SigmaModel
