module

public import SigmaModel.Proofs.Exp.Precision.Precision
public import SigmaModel.Proofs.Exp.WindowDomain.Domain

/-! `RestrictedWindowDomain.Stmt`: the inputs of `RestrictedWindowDomain.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `RestrictedWindowDomain.Stmt` without open inputs. -/
theorem RestrictedWindowDomain.proof : RestrictedWindowDomain.Stmt :=
  RestrictedWindowDomain.proof_of
    SigmaModel.PrecisionAt.proof

end SigmaModel
