module

public import Phi44.Defs.S7b.JointCumulant
import Mathlib.Tactic.Ring

/-!
# Grouping the quadratic cumulant in Step 1

Use (W=V-V_4) to group the covariance difference at paper line
2031 into two terms. Joint-moment hypotheses justify the integral
identities.
-/

open MeasureTheory

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem stepA_moments_pair {F G : Ω → ℝ} (h : HasJointMoments μ ![F, G]) :
    Integrable F μ ∧ Integrable G μ ∧ Integrable (fun u => F u * G u) μ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Finset.prod_singleton, Matrix.cons_val_zero] using h {0}
  · simpa only [Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val_zero] using h {1}
  · simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h Finset.univ

/-- Two mixed cumulants suffice for the residual after retaining the
quartic variance. -/
public theorem stepA_covariance_difference (V Q W : Ω → ℝ) (hV : ∀ u, V u = Q u + W u)
    (hWV : HasJointMoments μ ![W, V]) (hQW : HasJointMoments μ ![Q, W])
    (hQQ : HasJointMoments μ ![Q, Q]) :
    jointCumulant μ ![V, V] - jointCumulant μ ![Q, Q] =
      jointCumulant μ ![W, V] + jointCumulant μ ![Q, W] := by
  obtain ⟨hWi, _, hWVi⟩ := stepA_moments_pair hWV
  obtain ⟨hQi, _, hQWi⟩ := stepA_moments_pair hQW
  obtain ⟨_, _, hQQi⟩ := stepA_moments_pair hQQ
  have he : (fun u => V u * V u) = (fun u => (Q u * Q u + Q u * W u) + W u * V u) := by
    funext u
    calc
      V u * V u = (Q u + W u) * V u := congrArg (· * V u) (hV u)
      _ = _ := by rw [add_mul, hV u, mul_add, ← hV u]
  simp only [jointCumulant_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hi := integral_add (hQQi.add hQWi) hWVi
  simp only [Pi.add_apply, integral_add hQQi hQWi] at hi
  rw [he, hi]
  rw [show (∫ u, V u ∂μ) = (∫ u, Q u ∂μ) + ∫ u, W u ∂μ by
    simpa only [hV] using integral_add hQi hWi]
  ring

end Phi44.Proofs
