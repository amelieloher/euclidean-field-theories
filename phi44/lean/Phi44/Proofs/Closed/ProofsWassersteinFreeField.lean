module

public import Phi44.Statements.P1.WassersteinFreeField
import Phi44.Proofs.Closed.ProofsCriticalCovariance
import Phi44.Proofs.Closed.ProofsCriticalFlow
import Phi44.Proofs.Closed.ProofsCriticalPoint
import Phi44.Proofs.Closed.ProofsFlowStiffnessEq
import Phi44.Proofs.Closed.ProofsGaussianCouplingBound
import Phi44.Proofs.Closed.ProofsTunedFlowExists
import Phi44.Proofs.P1.Cont
import Phi44.Proofs.P1.GFF
import Phi44.Proofs.P1.W2

/-!
# `Phi44.Proofs.wassersteinFreeField`

The conditional proof `Phi44.Proofs.wassersteinFreeField_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.WassersteinFreeField.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.wassersteinFreeField : Phi44.WassersteinFreeField.Stmt :=
  Phi44.Proofs.wassersteinFreeField_of
    Phi44.Proofs.gaussianCouplingBound
    Phi44.Proofs.criticalCovariance
    Phi44.Proofs.criticalFlow
    Phi44.Proofs.flowStiffnessEq
    Phi44.Proofs.tunedFlowExists
    Phi44.Proofs.criticalPoint
    Phi44.Proofs.continuumGFFSobolevExists
    Phi44.Proofs.rescaledFieldSobolevDual
    Phi44.Proofs.continuumObjectsWellDefinedOnCubes

end
