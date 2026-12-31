module

public import SigmaModel.Proofs.Del.PairedReverse.Closed.DelPairedReverse
public import SigmaModel.Proofs.Del.RefinedLaws.Proof

/-! `DelRefinedLaws.Stmt`: the inputs of `DelRefinedLaws.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `DelRefinedLaws.Stmt` without open inputs. -/
theorem DelRefinedLaws.proof : DelRefinedLaws.Stmt :=
  DelRefinedLaws.proof_of
    SigmaModel.DelPairedReverse.proof

end SigmaModel
