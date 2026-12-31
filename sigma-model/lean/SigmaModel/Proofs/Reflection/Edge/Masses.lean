module

public import SigmaModel.Proofs.Reflection.Edge.All
public import SigmaModel.Proofs.Reflection.Form.Plane
public import SigmaModel.Proofs.Reflection.Neighbour.Angular

/-!
# The three plane masses (L295–L302, L6587, L6625–L6633)

The angular witness gives a positive invariant Rayleigh quotient; restriction
to invariant tests and the unrestricted edge identify the mass ordering.
-/

public section

namespace SigmaModel

theorem PlaneMasses.proof : PlaneMasses.Stmt :=
  planeMasses_assembly PlaneCutPositivity.proof PlaneReflectionTransfer.proof
    PlaneSpinMoments.proof PlaneRayleighExtension.proof PlaneEdgeAll.proof
    PlaneAngularWitness.proof

end SigmaModel
