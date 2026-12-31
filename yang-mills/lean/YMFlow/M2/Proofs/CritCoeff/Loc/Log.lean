module

public import YMFlow.M1.Statements.Facts
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Chebyshev
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08

/-!
# The logarithm near the identity and the change of base point

`λ(p₀, p) = log(exp(A)exp(a)exp(-a₀)exp(-A₀))` for `p = (A, a)`, `p₀ = (A₀, a₀)`: it is `C^∞` for small `p₀`, `p`,
vanishes at `p = p₀`, `exp(λ(p₀,p)) exp(A₀)exp(a₀) = exp(A)exp(a)`, and the derivatives in `p` at `p = p₀` are bounded
uniformly in small `p₀` (compactness).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ}

theorem exists_SUFacts (hN2 : 2 ≤ N) : ∃ c₁, Lib.Critical.SUFacts N c₁ := by
  have hN : 0 < N := by omega
  obtain ⟨c₁, h⟩ := Lib.SUChart.logRadius_exists hN fun _ hV => Lib.SUChart.diag_unitary hV
  exact ⟨c₁, Lib.Resolvent.absSU_mul hN, Lib.Resolvent.absSU_inv, Lib.SUChart.absSU_expSU_le hN, h⟩

namespace SUFacts

variable {c₁ : ℝ}

end SUFacts

namespace SUFacts

variable {c₁ : ℝ}

end SUFacts

end YMFlow.M2.Proofs.CritCoeff
