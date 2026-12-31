module

public import Phi44.Defs.S7b.TransportedForm
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.Closed.ProofsTransportedFormRegular
import Phi44.Proofs.S7b.Smooth

/-!
# `Phi44.Proofs.transportedFormExists`

The conditional proof `Phi44.Proofs.transportedFormExists_of` applied to the proofs of its hypotheses.
-/

public section

/-- `Phi44.TransportedForm.Exists.Stmt`, without hypotheses. -/
theorem Phi44.Proofs.transportedFormExists : Phi44.TransportedForm.Exists.Stmt :=
  Phi44.Proofs.transportedFormExists_of
    Phi44.Proofs.transferMatrixExistsUnique
    Phi44.Proofs.transportedFormRegular

end
