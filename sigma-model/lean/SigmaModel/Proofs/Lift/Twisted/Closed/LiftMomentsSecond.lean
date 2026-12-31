module

public import SigmaModel.Proofs.Lift.MomentDerivative.Proof
public import SigmaModel.Proofs.Lift.Twisted.Second

/-! `LiftMomentsSecond.Stmt`: the inputs of `LiftMomentsSecond.proof_of` are proved. -/

public section

namespace SigmaModel

/-- `LiftMomentsSecond.Stmt` without open inputs. -/
theorem LiftMomentsSecond.proof : LiftMomentsSecond.Stmt :=
  LiftMomentsSecond.proof_of
    SigmaModel.LiftMomentDerivative.proof

end SigmaModel
