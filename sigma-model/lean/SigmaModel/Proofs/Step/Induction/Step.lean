module

public import SigmaModel.Statements.Step.Assembly
public import SigmaModel.Proofs.Step.InitialHalf.Proof
public import SigmaModel.Proofs.Step.Induction.StepErrors

/-! # Step (L2141–L2173)

The regular-density induction using the ordinary restoration and the two initial intervals.
-/

public section

namespace SigmaModel

theorem Step.proof_of (hR : Restore.Stmt) (hI : InitialDensity.Stmt) : Step.Stmt :=
  regularDensities (hR false) hI InitialDensityHalf.proof StepErrors.proof

end SigmaModel
