module

public import SigmaModel.Proofs.Gap.Assembled.GapTerminalPathEstimate
public import SigmaModel.Proofs.Gap.TerminalDensity.Proof
public import SigmaModel.Proofs.Gap.TerminalPathLaw.Proof
public import SigmaModel.Proofs.Gap.PathIntegral.Proof

/-!
# GapTerminalPathEstimate, P2:L6209–6228

The four-face path estimate, from the proved parts: the energy comparison
`GapTerminalDensity` (P2:L6209–6216) gives the random path `GapTerminalPathLaw`
(P2:L6209–6224), and `GapPathIntegral` integrates the derivative along it (P2:L6225–6228).
-/

public section

namespace SigmaModel

/-- The four-face path estimate, P2:L6209–6228. -/
theorem GapTerminalPathEstimate.proof : GapTerminalPathEstimate.Stmt :=
  GapTerminalPathEstimate.proof_of
    (GapTerminalPathLaw.proof_of GapTerminalDensity.proof) GapPathIntegral.proof

end SigmaModel
