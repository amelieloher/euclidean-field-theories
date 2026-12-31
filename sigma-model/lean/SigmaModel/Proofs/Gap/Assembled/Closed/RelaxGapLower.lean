module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapLower
public import SigmaModel.Proofs.Gap.Assembled.RelaxGapLower

/-! `RelaxGapLower.Stmt`: the inputs of `RelaxGapLower.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RelaxGapLower.Stmt` without open inputs. -/
theorem RelaxGapLower.proof : RelaxGapLower.Stmt :=
  RelaxGapLower.proof_of
    SigmaModel.GapLower.proof

end SigmaModel
