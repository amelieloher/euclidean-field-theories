module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Lib.Critical.Critical01

/-!
# The logarithm near the identity and the change of base point

`λ(p₀, p) = log(exp(A)exp(a)exp(-a₀)exp(-A₀))` for `p = (A, a)`, `p₀ = (A₀, a₀)`: it is `C^∞` for small `p₀`, `p`,
vanishes at `p = p₀`, `exp(λ(p₀,p)) exp(A₀)exp(a₀) = exp(A)exp(a)`, and the derivatives in `p` at `p = p₀` are bounded
uniformly in small `p₀` (compactness).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ}

theorem exists_SUFacts (h : Facts.SU.Stmt N) (hN : 2 ≤ N) : ∃ c₁, Lib.Critical.SUFacts N c₁ := by
  obtain ⟨h1, -, h3, h4, -, ⟨c₁, h5⟩, -⟩ := h hN
  exact ⟨c₁, h1, h3, h4, h5⟩

namespace SUFacts

variable {c₁ : ℝ}

end SUFacts

namespace SUFacts

variable {c₁ : ℝ}

end SUFacts

end YMFlow.M2.Proofs.CritField
