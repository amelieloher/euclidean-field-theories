module

public import SigmaModel.Proofs.Stiff.Convexity.Main
public import SigmaModel.Proofs.Stiff.Taylor.Proof

/-!
# p.cpt.inverse, p.cpt.convex, u.clk.wall: conditional convexity

`ConditionalConvexity.Stmt`, P2:L2521–2564, with the jet bounds `ConditionalTaylor`.
-/

public section

namespace SigmaModel

theorem ConditionalConvexity.proof : ConditionalConvexity.Stmt :=
  ConditionalConvexity.proof_of ConditionalTaylor.proof

end SigmaModel
