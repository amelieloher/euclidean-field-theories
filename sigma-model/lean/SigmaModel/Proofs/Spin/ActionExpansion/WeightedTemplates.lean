module

public import SigmaModel.Proofs.Spin.ActionExpansion.Coefficients
public import SigmaModel.Proofs.Spin.ActionExpansion.Error

/-!
# Weighted template sums for SpinActionExpansion

L3477 sums the local coefficients with their exponential weights. The same
absolute sums control the first-derivative error in the finite action.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

theorem weighted_template_sum {I T : Type} [Fintype I] {m : ℕ}
    (S : Finset T) (a : T → (Fin m → I) → ℝ) (c : T → ℝ)
    (g : T → (I → ℝ) → ℝ) (d : I → I → ℝ) (η B : ℝ)
    (w : T → ℝ) (hc : ∀ t ∈ S, ∀ o, spinWickIncident d η o (a t) ≤ B * w t) :
    let A := fun v => ∑ t ∈ S, c t * a t v
    (∀ o, spinWickIncident d η o A ≤ B * ∑ t ∈ S, |c t| * w t) ∧
    ∀ (s : ℝ) (z : I → ℝ) (C : ℝ),
      (∀ t ∈ S, ErrorLe (fun v => g t v - s * spinWickEval (a t) v) z C) →
      ErrorLe (fun v => (∑ t ∈ S, c t * g t v) - s * spinWickEval A v)
        z (C * ∑ t ∈ S, |c t|) := by
  intro A
  have he (t : T) (v : I → ℝ) :
      spinWickEval (fun u => c t * a t u) v = c t * spinWickEval (a t) v := by
    simp only [spinWickEval, Finset.mul_sum, mul_assoc]
  refine ⟨?_, ?_⟩
  · intro o
    refine (incident_sum_coefficients S (fun t v => c t * a t v) d η o).trans ?_
    have h (t : T) : spinWickIncident d η o (fun v => c t * a t v) =
        |c t| * spinWickIncident d η o (a t) := by
      unfold spinWickIncident
      simp only [abs_mul, Finset.mul_sum, mul_assoc]
    simp_rw [h]
    calc
      _ ≤ ∑ t ∈ S, |c t| * (B * w t) :=
        Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hc t ht o) (abs_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
  · intro s z C h
    have heq : (fun v => (∑ t ∈ S, c t * g t v) - s * spinWickEval A v) =
        fun v => ∑ t ∈ S, c t * (g t v - s * spinWickEval (a t) v) := by
      funext v
      simp only [A, eval_sum_coefficients, he, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hs := ErrorLe.sum S (fun t ht => (h t ht).smul (c t))
    rw [mul_comm C, Finset.sum_mul]
    exact hs

end

end SigmaModel.SpinActionExpansion
