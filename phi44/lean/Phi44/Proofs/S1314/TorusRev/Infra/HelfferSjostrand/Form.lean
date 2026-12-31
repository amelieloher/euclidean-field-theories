module

public import Phi44.Proofs.S1314.TorusRev.Infra.HelfferSjostrand.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# The Witten operator on square-integrable fields and its inverse

On compactly supported smooth fields `F`, `G` the energy is
`E[tr(DFᵀ DG) + ⟪F, Hess V G⟫]`. Its closure in `L²(μ; E)` is the form of the operator
`ℍ = Hess V + (-L) ⊗ 1`, which is `ℍ_z = ∂*∂ + Ψ_z''` of the Helffer–Sjöstrand operator of the paper. When
`Hess V ≥ c > 0` the operator has a bounded inverse, of norm at most `1 / c`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff Laplacian ENNReal

namespace Phi44.Proofs.TorusRev.Infra.HelfferSjostrand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {V : E → ℝ} {c : ℝ}

/-- An `L²` inner product computed on representatives. -/
theorem inner_eq_integral_of_ae {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : Lp F 2 (gibbs V)} {f g : E → F} (hu : u =ᵐ[gibbs V] f) (hv : v =ᵐ[gibbs V] g) :
    ⟪u, v⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂gibbs V := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy]

end Phi44.Proofs.TorusRev.Infra.HelfferSjostrand
