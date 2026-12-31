module

public import SigmaModel.Statements.Bg.Oper.TraceClass
public import SigmaModel.Proofs.Bg.Oper.Kernels.NormPairing

/-!
# HSEigenvalues (L2779)

The Hilbert–Schmidt norm in an eigenbasis is the sum of the squares of the eigenvalues.
-/

public section

namespace SigmaModel.Bg

theorem HSEigenvalues.proof : HSEigenvalues.Stmt := by
  intro X _ μ _ k hk A hA ι e ev he
  have h := HSKernelNorm.proof X X μ μ k hk A hA ι e
  have hnorm (i : ι) : ‖A (e i)‖ ^ 2 = ev i ^ 2 := by
    rw [(he i).2, norm_smul, e.orthonormal.1 i, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  simpa only [hsNormSq, hnorm] using h

end SigmaModel.Bg

