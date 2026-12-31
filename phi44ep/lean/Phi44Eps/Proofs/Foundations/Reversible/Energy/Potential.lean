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
# Potentials, their Hessians and their Gibbs laws

The Hessian of a potential `V` of class `C²` on a finite-dimensional real inner product space, and the law
`Z⁻¹ exp(-V) dx`.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped Gradient ContDiff

namespace Phi44Eps.Proofs.Reversible.Energy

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

end Phi44Eps.Proofs.Reversible.Energy
