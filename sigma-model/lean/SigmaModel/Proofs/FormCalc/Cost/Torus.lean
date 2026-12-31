module

public import SigmaModel.Statements.FormCalc.Assembly
public import SigmaModel.Proofs.FormCalc.Divergence.RotationDivergence
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphComplex

/-!
# Torus rotation cost

Proof of CostTorus, L4737 and L4749, by rotation divergence and the
Hodge difference identity.
-/

public section

namespace SigmaModel

theorem FormCalc.CostTorus.proof : FormCalc.CostTorus.Stmt :=
  costTorus_of FormCalc.RotationDivergence.proof FormCalc.HodgeDifference.proof
    Bg.LawInstances.proof Bg.ExtGraphComplex.proof

end SigmaModel
