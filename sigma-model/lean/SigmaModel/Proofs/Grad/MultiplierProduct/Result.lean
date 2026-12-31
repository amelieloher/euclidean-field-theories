module

public import SigmaModel.Statements.Grad.Assembly
public import SigmaModel.Proofs.Grad.MultiplierProduct.Product
public import SigmaModel.Proofs.Grad.MultiplierProduct.TraceSum

/-!
# p.grad.product (`GradProductResult`, P2:L3467–3474)
Both conclusions, from the trace summation `GradProductResult.traceSum` (P2:L3478–3490)
and the product estimate `GradMultiplierProduct.proof`.
-/

public section

namespace SigmaModel

/-- p.grad.product from any proof of the trace summation. P2:L3467–3474. -/
theorem GradProductResult.proof_of (h₁ : GradTraceSum.Stmt) : GradProductResult.Stmt :=
  gradProductResult_of h₁ GradMultiplierProduct.proof

/-- p.grad.product, P2:L3467–3474. -/
theorem GradProductResult.proof : GradProductResult.Stmt :=
  GradProductResult.proof_of GradProductResult.traceSum

end SigmaModel
