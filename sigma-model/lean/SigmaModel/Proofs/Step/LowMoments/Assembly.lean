module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Exp.LowOrder.Proof
public import SigmaModel.Proofs.Step.Evaluation.StepEvaluation
public import SigmaModel.Proofs.Step.Expectation.Gaussian
public import SigmaModel.Proofs.Step.WindowPolynomial.Polynomial
public import SigmaModel.Proofs.Step.WindowPolynomial.Marginals

/-! The low-order logarithm and its absolute evaluation jets (L2012–L2060). -/

public section

namespace SigmaModel

theorem LowMoments.proof_of (hC : LowWindowComparison.Stmt) (hE : LowExpansion.Stmt) :
    LowMoments.Stmt :=
  lowMoments hC LowOrder.proof hE StepEvaluation.proof FormalWindowPolynomial.proof
    FormalExpectation.proof LowWindowMarginals.proof

end SigmaModel
