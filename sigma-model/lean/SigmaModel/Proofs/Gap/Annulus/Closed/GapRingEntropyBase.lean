module

public import SigmaModel.Proofs.Gap.Annulus.RingEntropy
public import SigmaModel.Proofs.Gap.Assembled.Closed.GapRingEntropy

/-! `GapRingEntropyBase.Stmt`: the inputs of `GapRingEntropyBase.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRingEntropyBase.Stmt` without open inputs. -/
theorem GapRingEntropyBase.proof : GapRingEntropyBase.Stmt :=
  GapRingEntropyBase.proof_of
    SigmaModel.GapRingEntropy.proof

end SigmaModel
