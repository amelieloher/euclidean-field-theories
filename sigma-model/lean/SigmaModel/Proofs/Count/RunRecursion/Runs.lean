module

public import SigmaModel.Statements.Count.RunAssembly
public import SigmaModel.Proofs.Count.RunRecursion.Main
public import SigmaModel.Proofs.Count.RunGeometry.Main
public import SigmaModel.Proofs.Count.RunMass.MassIdentity
public import SigmaModel.Proofs.Count.Distance.Distance

/-! # CountRuns (L7060, L7094–L7108)
The assembly of the geometry, the restored runs and their mass and distance identities. -/

@[expose] public section

namespace SigmaModel

theorem CountRuns.proof : CountRuns.Stmt :=
  countRuns CountRunGeometry.proof CountRunRecursion.proof
    CountRunMassIdentity.proof CountRunDistance.proof

end SigmaModel
