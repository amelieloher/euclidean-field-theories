module

public import SigmaModel.Statements.FormCalc.Assembly
public import SigmaModel.Proofs.Bg.Forms.Penalty.PenaltySpeed
public import SigmaModel.Proofs.Bg.Oper.Residual.Operator
public import SigmaModel.Proofs.Bg.Oper.Residual.Variational

/-!
# Cost residuals and the zero-penalty limit

Proofs of CostForms and CostLimit, L4730–L4749, via the Hilbert residual
assemblies.
-/

public section

namespace SigmaModel

theorem FormCalc.CostForms.proof : FormCalc.CostForms.Stmt :=
  costForms_of Bg.ResidualUnique.proof Bg.ResidualValue.proof
    Bg.ResidualSquares.proof Bg.PenaltySpeed.proof

theorem FormCalc.CostLimit.proof : FormCalc.CostLimit.Stmt :=
  costLimit_of Bg.ResidualPenaltyLimit.proof Bg.ResidualZeroProjection.proof
    Bg.PenaltySpeed.proof

end SigmaModel
