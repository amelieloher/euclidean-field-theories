module

public import SigmaModel.Proofs.Cost.FactorTwo.FactorTwo
public import SigmaModel.Statements.Cost.Assembly

/-!
# `CostTraceRate.Stmt`

The trace estimate at L5094–L5099 follows from the second pass at order `2p` in L5142.
-/

public section

namespace SigmaModel

/-- Apply the low-moment estimate at `(2p, p)` with the factor-two induction at `2p`. -/
theorem CostTraceRate.proof_of (hlow : CostTraceLowMoment.Stmt)
    (hhigh : CostHigherMoment.Stmt) (htrace : FormCalc.TraceRatioBounds.Stmt) :
    CostTraceRate.Stmt :=
  costTraceRateOfMoments hlow (CostTraceFactorTwo.proof_of hlow hhigh htrace)

end SigmaModel
