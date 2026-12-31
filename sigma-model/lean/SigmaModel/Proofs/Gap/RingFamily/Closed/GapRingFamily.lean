module

public import SigmaModel.Proofs.Gap.RingFamily.Proof
public import SigmaModel.Proofs.Gap.RingSystem.Proof

/-! `GapRingFamily.Stmt`: the inputs of `GapRingFamily.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `GapRingFamily.Stmt` without open inputs. -/
theorem GapRingFamily.proof : GapRingFamily.Stmt :=
  GapRingFamily.proof_of
    SigmaModel.GapRingSystem.proof

end SigmaModel
