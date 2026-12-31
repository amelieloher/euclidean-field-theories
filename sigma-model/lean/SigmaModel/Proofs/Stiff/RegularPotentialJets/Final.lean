module

public import SigmaModel.Proofs.Stiff.RegularPotentialJets.Proof
public import SigmaModel.Proofs.Stiff.SpinLiftJets.Proof
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Proof

/-!
# RegularPotentialJets (p.grad.regular, P2:L2643–2646)

The statement, from the proofs of its two sources `SpinLiftJets` and `RegularFieldControl`.
-/

public section

namespace SigmaModel

/-- All mixed derivatives of the regular potential through order eight, P2:L2643–2646. -/
theorem RegularPotentialJets.proof : RegularPotentialJets.Stmt :=
  RegularPotentialJets.proof_of SpinLiftJets.proof RegularFieldControl.proof

end SigmaModel
