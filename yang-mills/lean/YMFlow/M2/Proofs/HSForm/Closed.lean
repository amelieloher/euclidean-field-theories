module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Paper.Defs.HS
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import YMFlow.Lib.Haar.Haar02
public import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Haar.Haar05

/-!
# Parts (g) `Smooth` and (a) `Closed` of x.hsform

(g): a smooth function is bounded and continuous with a continuous gradient, and
`∫ ⟪∂_e F, A⟫ φ = ∫ R_a F φ = -∫ F R_a φ` (integration by parts for Haar measure).
(a): the defining identities of `∂*` and `d` pass to `L²` limits (`tendsto_integral_L2`); for `d` the
convergence in `L²(μ)` gives the convergence in `L²(haar)` (`haar ≤ a⁻¹ μ`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSForm

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Part (g)**. -/
theorem smooth_part (N : ℕ) : HSForm.Smooth N := by
  intro ι _ _ μ hμ F hF
  haveI := hμ.1
  have hc := Lib.Haar.IsSmooth.continuous hF
  refine ⟨Lib.Haar.memLp_of_continuous hc μ 2, Lib.Haar.memLp_of_continuous (Lib.Haar.continuous_grad hF) μ 2,
    Lib.Haar.integrable_of_continuous hc _, Lib.Haar.integrable_of_continuous (Lib.Haar.continuous_grad hF) _,
    fun φ hφ a => ?_⟩
  have e : ∀ U, inner ℝ (HS.grad F U a.1) (lieBasis N a.2) = HS.vDeriv F U (HS.basisAt a) :=
    fun U => Lib.Haar.inner_grad hF U a.1 _
  simp_rw [e]
  exact Lib.Haar.integral_vDeriv_mul hF hφ _

end YMFlow.M2.Proofs.HSForm
