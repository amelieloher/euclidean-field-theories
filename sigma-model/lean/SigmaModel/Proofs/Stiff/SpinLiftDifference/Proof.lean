module

public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Assembly
public import SigmaModel.Proofs.Stiff.SpinLiftJets.Proof
public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Proof

/-!
# SpinLiftDifference (P2:L2684–2691)

The composition at two fields, from `SpinLiftJets` and `FrameFieldDifference`. The assembly is
`SpinLiftDifference.of_inputs` in `Assembly.lean`.
-/

public section

namespace SigmaModel

/-- The change of the composed jets between two coarse fields, P2:L2684–2691. -/
theorem SpinLiftDifference.proof : SpinLiftDifference.Stmt :=
  SpinLiftDifference.of_inputs SpinLiftJets.proof FrameFieldDifference.proof

end SigmaModel
