module

public import SigmaModel.Proofs.Gap.PairFactor.Proof
public import SigmaModel.Proofs.Gap.RingSystem.Proof

/-! `GapPairFactor.Stmt`: the inputs of `GapPairFactor.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapPairFactor.Stmt` without open inputs. -/
theorem GapPairFactor.proof : GapPairFactor.Stmt :=
  GapPairFactor.proof_of
    SigmaModel.GapRingSystem.proof

end SigmaModel
