module

public import Phi44Eps.Proofs.Foundations.Reversible.Energy.Calculus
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
# Inner products in `L²` of the Gibbs law

The inner product of two classes in terms of representatives.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff Laplacian ENNReal

namespace Phi44Eps.Proofs.Reversible.Energy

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

end Phi44Eps.Proofs.Reversible.Energy
