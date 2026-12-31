module

public import SigmaModel.Proofs.Cluster.Reversal.ScreenReversal
public import SigmaModel.Proofs.Cluster.Joint.SpinPosteriorLaw

/-!
# ScreenConditionalReversal
At L6171–L6177 the normalized spin posterior expresses the conditional moment
as the reversal numerator divided by the positive total weight.
-/

public section

namespace SigmaModel

theorem ScreenConditionalReversal.proof : ScreenConditionalReversal.Stmt :=
  screenConditionalReversal_assembly ScreenReversal.proof ScreenSpinPosteriorLaw.proof

end SigmaModel
