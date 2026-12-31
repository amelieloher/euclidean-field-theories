module

public import SigmaModel.Proofs.Gap.Assembled.GapRingEntropy
public import SigmaModel.Proofs.Gap.RingFamily.Closed.GapRingFamily
public import SigmaModel.Proofs.Gap.StripEntropy.Proof

/-! `GapRingEntropy.Stmt`: the inputs of `GapRingEntropy.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRingEntropy.Stmt` without open inputs. -/
theorem GapRingEntropy.proof : GapRingEntropy.Stmt :=
  GapRingEntropy.proof_of
    SigmaModel.GapStripEntropy.proof
    SigmaModel.GapRingFamily.proof

end SigmaModel
