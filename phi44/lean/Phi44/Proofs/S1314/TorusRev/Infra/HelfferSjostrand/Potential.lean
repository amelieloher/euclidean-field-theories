module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniformly convex potentials and their Gibbs laws

A potential `V` of class `C²` on a finite-dimensional real inner product space with
`Hess V ≥ c > 0`, and the law `Z⁻¹ exp(-V) dx`. This is the setting of the conditional law of
the Helffer–Sjöstrand operator of the paper, where the potential is `Ψ_z`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff

namespace Phi44.Proofs.TorusRev.Infra.HelfferSjostrand

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Hessian of `V` at `x`, as an operator: the derivative of the gradient. -/
@[expose] def hess (V : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (∇ V) x

theorem contDiff_gradient {n m : ℕ∞ω} {f : E → ℝ} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (∇ f) :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hf.fderiv_right h)

theorem continuous_hess {V : E → ℝ} (hV : ContDiff ℝ 2 V) : Continuous (hess V) :=
  (contDiff_gradient hV (m := 1) (by norm_num)).continuous_fderiv (by norm_num)


section Gibbs

variable [MeasurableSpace E] [BorelSpace E]

/-- The law `Z⁻¹ exp(-V(x)) dx` with `Z = ∫ exp(-V)`. -/
@[expose] def gibbs (V : E → ℝ) : Measure E := (volume : Measure E).tilted fun x => -V x

/-- Integration against the law, with its normalization. -/
theorem integral_gibbs (V : E → ℝ) (g : E → ℝ) :
    ∫ x, g x ∂gibbs V = (∫ x, Real.exp (-V x))⁻¹ * ∫ x, Real.exp (-V x) * g x := by
  rw [gibbs, integral_tilted, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

variable {V : E → ℝ} {c : ℝ}

end Gibbs

end Phi44.Proofs.TorusRev.Infra.HelfferSjostrand
