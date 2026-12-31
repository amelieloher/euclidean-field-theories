module

public import SigmaModel.Proofs.Pred.MassiveGreen.Norms
public import SigmaModel.Proofs.Pred.HeatKernel.Proof

/-!
# CutMassiveGreenPointwise and CutMassiveGreen
P2:L2423–2427. Use the heat kernel.
-/

public section

namespace SigmaModel

theorem CutMassiveGreenPointwise.proof : CutMassiveGreenPointwise.Stmt :=
  CutMassiveGreenPointwise.proof_of CutHeatKernel.proof

theorem CutMassiveGreen.proof : CutMassiveGreen.Stmt :=
  CutMassiveGreen.proof_of CutHeatKernel.proof

end SigmaModel
