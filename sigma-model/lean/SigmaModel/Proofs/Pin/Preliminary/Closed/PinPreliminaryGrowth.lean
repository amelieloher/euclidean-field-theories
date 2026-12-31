module

public import SigmaModel.Proofs.Pin.Comparison.Closed.PinComparison
public import SigmaModel.Proofs.Pin.Preliminary.Proof

/-! `PinPreliminaryGrowth.Stmt`: the inputs of `PinPreliminaryGrowth.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `PinPreliminaryGrowth.Stmt` without open inputs. -/
theorem PinPreliminaryGrowth.proof : PinPreliminaryGrowth.Stmt :=
  PinPreliminaryGrowth.proof_of
    SigmaModel.PinComparison.proof

end SigmaModel
