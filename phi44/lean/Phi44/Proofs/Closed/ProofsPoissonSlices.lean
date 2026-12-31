module

public import Phi44.Statements.S1011.PoissonSlices
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFreeStateCorrelationsNonnegativeOfLimit
import Phi44.Proofs.Closed.ProofsFreeStateLaw
import Phi44.Proofs.Closed.ProofsGibbsMoments
import Phi44.Proofs.Closed.ProofsTorusBondReflectionPositive
import Phi44.Proofs.Closed.ProofsTunedMass
import Phi44.Proofs.Closed.ProofsTunedTori
import Phi44.Proofs.S1011.Slices

/-!
# `Phi44.Proofs.poissonSlices`

The conditional proof `Phi44.Proofs.poissonSlices_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.PoissonSlices.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.poissonSlices : Phi44.PoissonSlices.Stmt :=
  Phi44.Proofs.poissonSlices_of
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.gibbsMoments
    Phi44.Proofs.tunedTori
    Phi44.Proofs.tunedMass
    Phi44.Proofs.torusBondReflectionPositive
    Phi44.Proofs.freeStateLaw
    Phi44.Proofs.freeStateCorrelationsNonnegativeOfLimit

end
