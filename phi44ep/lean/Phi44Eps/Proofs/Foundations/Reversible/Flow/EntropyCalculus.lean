module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities for semigroup entropy

The Cauchy–Schwarz step for averages, and elementary inequalities for the integrands.

Background for the finite reversible diffusions (paper `paper/phi44eps.tex`, lines 5673, 6137). Ported from
the formalization of the four-dimensional model, `Phi44/Proofs/S1314/TorusRev`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.Reversible.Flow

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A bounded real-valued measurable function is integrable under a finite measure. -/
theorem semigroupIntegrableOfBound [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

/-- Cauchy–Schwarz in the form used for the Fisher information of an average. -/
theorem semigroupWeightedCauchy {f g : α → ℝ} (hf : ∀ x, 0 < f x)
    (hf₁ : Integrable f μ) (hg₁ : Integrable g μ)
    (hquot : Integrable (fun x => g x ^ 2 / f x) μ)
    (hm : 0 < ∫ x, f x ∂μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ (∫ x, f x ∂μ) * ∫ x, g x ^ 2 / f x ∂μ := by
  let r := (∫ x, g x ∂μ) / ∫ x, f x ∂μ
  have h (x : α) : 0 ≤ g x ^ 2 / f x - (2 * r * g x) + r ^ 2 * f x := by
    have he : g x ^ 2 / f x - (2 * r * g x) + r ^ 2 * f x =
        (g x - r * f x) ^ 2 / f x := by
      field_simp [(hf x).ne']
      ring
    rw [he]
    exact div_nonneg (sq_nonneg _) (hf x).le
  have hi : 0 ≤ ∫ x, g x ^ 2 / f x - (2 * r * g x) + r ^ 2 * f x ∂μ :=
    integral_nonneg h
  have hi' := integral_add (hquot.sub (hg₁.const_mul (2 * r))) (hf₁.const_mul (r ^ 2))
  have hs := integral_sub hquot (hg₁.const_mul (2 * r))
  simp only [Pi.sub_apply, integral_const_mul] at hi' hs
  rw [hi', hs] at hi
  have hr : r * (∫ x, f x ∂μ) = ∫ x, g x ∂μ := div_mul_cancel₀ _ hm.ne'
  have he : 0 ≤ (∫ x, g x ^ 2 / f x ∂μ) -
      r * (∫ x, g x ∂μ) := by
    linarith only [hi, congrArg (r * ·) hr]
  have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp he) hm.le
  calc
    (∫ x, g x ∂μ) ^ 2 = (r * ∫ x, g x ∂μ) * ∫ x, f x ∂μ := by calc
      _ = (∫ x, g x ∂μ) * (r * ∫ x, f x ∂μ) := by rw [hr, pow_two]
      _ = _ := by ring
    _ ≤ (∫ x, g x ^ 2 / f x ∂μ) * ∫ x, f x ∂μ := hmul
    _ = _ := mul_comm _ _

end Phi44Eps.Proofs.Reversible.Flow
