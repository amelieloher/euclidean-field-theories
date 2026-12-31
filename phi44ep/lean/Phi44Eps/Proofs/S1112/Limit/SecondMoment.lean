module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingFacts
import Phi44Eps.Proofs.S1112.Moments.LimitMoment

/-! The second moment bound of (e.scal.second), paper lines 3841–3844. -/

public section

namespace Phi44Eps.Proofs

theorem rescaledSecondMoment_of (h1 : FixedPointUniqueness.partFunctional.Stmt)
    (_h2 : FixedPointUniqueness.partDerivatives.Stmt) : RescaledSecondMoment.Stmt :=
  rescaledSecondMoment_of_uniqueness h1

end Phi44Eps.Proofs
