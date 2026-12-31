module

public import KPZ.Defs.Plane
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The finite-temperature maximum estimate at a cut -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace KPZ.Foundations

/-- The Laplace estimate (11.6) in Step 2 of the proof of Lemma 11.2, used in Lemma 11.2 at a
two-ended cut and in Theorem 11.1 at a stationary start. The normalization is `r² = T A`. The
paper's maximum is an attained value. Integrability and strict positivity of the integral justify
its real logarithm. -/
def SemiconvexLaplace.Stmt : Prop :=
  ∀ (T A r κ N : ℝ), 0 < T → 0 < A → 0 < r → r ^ 2 = T * A → 0 < κ → 1 ≤ N →
  ∀ (ψ : Plane → ℝ) (x₀ : Plane),
    ConvexOn ℝ univ (fun x => ψ x + 2 * T * ‖x‖ ^ 2) →
    (∀ x, N ≤ ‖x - x₀‖ → ψ x ≤ ψ x₀ - κ * ‖x - x₀‖ ^ 2) →
    Integrable (fun x => Real.exp (A * ψ x)) ∧
    0 < (∫ x, Real.exp (A * ψ x)) ∧
    ∃ x₁ : Plane, (∀ x, ψ x ≤ ψ x₁) ∧
      -1 / A ≤ Real.log (r ^ 2 * (∫ x, Real.exp (A * ψ x))) / A - ψ x₁ ∧
        Real.log (r ^ 2 * (∫ x, Real.exp (A * ψ x))) / A - ψ x₁ ≤
          Real.log (Real.pi * r ^ 2 * (N ^ 2 + 1 / (A * κ))) / A

end KPZ.Foundations
