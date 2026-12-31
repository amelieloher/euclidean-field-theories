module

public import SigmaModel.Proofs.Grad.MultiplierProduct.TraceSum

/-!
# p.grad.product/trace (`GradTraceSum.proof : GradTraceSum.Stmt`)
P2:L3469–3471 and L3478–3490. The argument (summation by parts, the logarithmic increment of
the clock and the geometric boundary errors) is the one of
`GradProductResult.traceSum`, proved for p.grad.product; this file gives it the name of its node.
-/

public section

namespace SigmaModel

/-- p.grad.product/trace, P2:L3469–3471 and L3478–3490. -/
theorem GradTraceSum.proof : GradTraceSum.Stmt :=
  GradProductResult.traceSum

end SigmaModel
