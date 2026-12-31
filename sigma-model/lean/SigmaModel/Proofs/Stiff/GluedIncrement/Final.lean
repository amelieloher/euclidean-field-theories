module

public import SigmaModel.Proofs.Stiff.GluedIncrement.Proof
public import SigmaModel.Proofs.Stiff.MatchedPatch.Proof
public import SigmaModel.Proofs.Stiff.MatchedPatch.DiskIncrement

/-!
# `GluedIncrement` from its open inputs (p.grad.grids, e.clk.outinc, Paper 2, P2:L2859–2873)

`GluedIncrement.proof_of_inputs` with `MatchedPatch.proof` and `DiskIncrement.proof` supplied.
The four hypotheses are the statements which have no proof yet.
-/

public section

namespace SigmaModel

/-- The increment estimate on the glued graph from the four statements which are not proved. -/
theorem GluedIncrement.proof_of (hrep : DiskRepresentation.Stmt) (hcov : GluedCovariance.Stmt)
    (hfield : MatchedChangeField.Stmt) (hgrid : MatchedChangeGrid.Stmt) : GluedIncrement.Stmt :=
  GluedIncrement.proof_of_inputs MatchedPatch.proof hrep hcov DiskIncrement.proof hfield hgrid

end SigmaModel
