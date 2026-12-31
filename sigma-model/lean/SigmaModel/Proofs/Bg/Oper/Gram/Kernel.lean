module

public import SigmaModel.Proofs.Bg.Oper.Kernels.Product

/-!
# HSGramKernel (L3231–L3234)

The reflected factor is represented by the adjoint kernel. The kernel product represents the Gram
operator.
-/

public section

open MeasureTheory

namespace SigmaModel.Bg

theorem HSGramKernel.proof : HSGramKernel.Stmt := by
  intro X Y _ _ μ ν _ _ k hk A hA
  exact (HSKernelProduct.proof X Y μ ν k hk A hA X μ (kernelAdjoint k) A.adjoint
    (KernelProof.memLp_kernelAdjoint hk) (HSKernelAdjoint.proof X Y μ ν k hk A hA)).2

end SigmaModel.Bg
