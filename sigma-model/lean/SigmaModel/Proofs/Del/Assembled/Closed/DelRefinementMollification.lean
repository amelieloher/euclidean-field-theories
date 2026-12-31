module

public import SigmaModel.Proofs.Del.Assembled.DelRefinementMollification
public import SigmaModel.Proofs.Del.RefinementEstimates.Proof
public import SigmaModel.Proofs.Del.SampleMollification.Proof

/-! `DelRefinementMollification.Stmt`: the inputs of `DelRefinementMollification.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelRefinementMollification.Stmt` without open inputs. -/
theorem DelRefinementMollification.proof : DelRefinementMollification.Stmt :=
  DelRefinementMollification.proof_of
    SigmaModel.DelRefinementEstimates.proof
    SigmaModel.DelSampleMollification.proof

end SigmaModel
