module

public import SigmaModel.Proofs.Tilt.Assembled.TiltWordCoupling
public import SigmaModel.Proofs.Tilt.OutcomeSampler.Main
public import SigmaModel.Proofs.Tilt.SharedCompare.Closed.TiltSharedCompare
public import SigmaModel.Proofs.Tilt.SharedLaw.Proof
public import SigmaModel.Proofs.Tilt.SharedRestrict.Main
public import SigmaModel.Proofs.Tilt.SharedSplit.Closed

/-! `TiltWordCoupling.Stmt`: the inputs of `TiltWordCoupling.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `TiltWordCoupling.Stmt` without open inputs. -/
theorem TiltWordCoupling.proof : TiltWordCoupling.Stmt :=
  TiltWordCoupling.proof_of
    SigmaModel.TiltOutcomeSampler.proof
    SigmaModel.TiltSharedLaw.proof
    SigmaModel.TiltSharedRestrict.proof
    SigmaModel.TiltSharedCompare.proof
    SigmaModel.TiltSharedSplit.proof

end SigmaModel
