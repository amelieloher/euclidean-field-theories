module

public import SigmaModel.Proofs.Geom.Sampling.KernelTaylor
public import SigmaModel.Proofs.Geom.CutEnergy.Riemann
public import SigmaModel.Statements.Geom.Assembly

/-!
# InsertionKernelSampling, P2:L3982–3990, L4508–4515
-/

public section

namespace SigmaModel

theorem InsertionKernelSampling.proof : InsertionKernelSampling.Stmt :=
  insertionSampling_of_taylor_riemann InsertionKernelTaylor.proof InsertionProfileRiemann.proof

end SigmaModel
