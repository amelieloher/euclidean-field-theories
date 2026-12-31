module

public import SigmaModel.Statements.Step.ContractAssembly
public import SigmaModel.Proofs.Step.OrbitSupport.Proof
public import SigmaModel.Proofs.Step.Orbit.Jets

/-! Short-orbit assembly (l.step.contract/short, L1824–L1869). -/

public section

namespace SigmaModel

theorem MovedOrbit.proof_of (hJ : MovedOrbitJets.Stmt) : MovedOrbit.Stmt :=
  movedOrbit MovedOrbitSupport.proof (hJ true) (hJ false)

theorem MovedOrbit.proof : MovedOrbit.Stmt :=
  MovedOrbit.proof_of MovedOrbitJets.proof

end SigmaModel
