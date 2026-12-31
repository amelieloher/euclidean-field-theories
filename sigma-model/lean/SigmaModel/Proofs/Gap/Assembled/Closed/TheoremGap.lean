module

public import SigmaModel.Proofs.Gap.Assembled.Closed.GapLower
public import SigmaModel.Proofs.Gap.Assembled.TheoremGap
public import SigmaModel.Proofs.Main.Closed.TheoremE

/-! `TheoremGap.Stmt`: the inputs of `TheoremGap.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TheoremGap.Stmt` without open inputs. -/
theorem TheoremGap.proof : TheoremGap.Stmt :=
  TheoremGap.proof_of
    SigmaModel.GapLower.proof
    SigmaModel.TheoremE.proof

end SigmaModel
