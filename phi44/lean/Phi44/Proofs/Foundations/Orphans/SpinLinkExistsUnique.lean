module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.Closed.ProofsTransferMatrixExistsUnique
import Phi44.Proofs.S12.SpinPot

/-!
# Spin link existence and uniqueness

The conditional spin potential and its Helffer–Sjöstrand inverse are given at
`paper/phi44.tex:3861` and used in the chain rule at lines 3863–3864.
-/

/-- The spin link exists and is unique under the hypotheses of the statement. -/
public theorem Phi44.Proofs.spinLinkExistsUnique_of : Phi44.SpinLink.ExistsUnique.Stmt :=
  Phi44.SpinLink.ExistsUnique.of_transferMatrix
    Phi44.Proofs.transferMatrixExistsUnique Phi44.Proofs.spinPotentialRegular
