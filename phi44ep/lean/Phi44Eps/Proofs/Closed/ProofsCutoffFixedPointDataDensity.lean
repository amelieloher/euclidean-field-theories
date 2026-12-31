module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMoments
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsFixedPointUniquenessShapes
import Phi44Eps.Proofs.Closed.ProofsLimitCovariance
import Phi44Eps.Proofs.S1112.Shifted.Density

/-!
# `Phi44Eps.Proofs.cutoffFixedPointDataDensity`

The conditional proof `Phi44Eps.Proofs.cutoffFixedPointDataDensity_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44Eps.CutoffFixedPointData.partDensity.Stmt`, without hypotheses. -/
theorem Phi44Eps.Proofs.cutoffFixedPointDataDensity : Phi44Eps.CutoffFixedPointData.partDensity.Stmt :=
  Phi44Eps.Proofs.cutoffFixedPointDataDensity_of
    Phi44Eps.Proofs.fixedPointUniquenessShapes
    Phi44Eps.Proofs.cutoffFixedPointDataMass
    Phi44Eps.Proofs.cutoffFixedPointDataMoments
    Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
    Phi44Eps.Proofs.limitCovariance

end
