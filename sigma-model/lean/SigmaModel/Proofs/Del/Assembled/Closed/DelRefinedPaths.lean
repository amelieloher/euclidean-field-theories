module

public import SigmaModel.Proofs.Del.Assembled.Closed.DelRefinementMollification
public import SigmaModel.Proofs.Del.Assembled.DelRefinedPaths
public import SigmaModel.Proofs.Del.SampleJoin.Proof

/-! `DelRefinedPaths.Stmt`: the inputs of `DelRefinedPaths.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelRefinedPaths.Stmt` without open inputs. -/
theorem DelRefinedPaths.proof : DelRefinedPaths.Stmt :=
  DelRefinedPaths.proof_of
    SigmaModel.DelRefinementMollification.proof
    SigmaModel.DelSampleJoin.proof

end SigmaModel
