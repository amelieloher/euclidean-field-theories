module

public import SigmaModel.Proofs.Screen.Bad.Closed.ScreenBadReplace
public import SigmaModel.Proofs.Screen.Bad.Probability
public import SigmaModel.Proofs.Screen.Sparse.TraceProduct

/-! `ScreenBadProbability.Stmt`: the inputs of `ScreenBadProbability.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `ScreenBadProbability.Stmt` without open inputs. -/
theorem ScreenBadProbability.proof : ScreenBadProbability.Stmt :=
  ScreenBadProbability.proof_of
    SigmaModel.ScreenBadReplace.proof
    SigmaModel.ScreenSparseTraceProduct.proof

end SigmaModel
